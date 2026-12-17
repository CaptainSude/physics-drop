"""Exact sector diagonalization of coupled Hubbard ladders and a square bilayer.
Within each spin the orbital order is A0,B0,A1,B1,... with the up block first.
"""
import numpy as np
from scipy import sparse as sp
from scipy.linalg import eigh
from scipy.special import logsumexp
from common import write, summary


def spin(N, M, legs, t=1., tp=1., bonding=False):
    states = [i for i in range(1 << (2*M)) if i.bit_count() == N]
    ind = {key:k for k,key in enumerate(states)}
    num = (np.array(states)[:,None] >> np.arange(2*M)) & 1
    H = np.zeros((len(states),)*2)
    edges = [(2*i+l, 2*j+l, t) for i,j in legs for l in (0,1)]
    if not bonding:
        edges.extend((2*i, 2*i+1, tp) for i in range(M))
    for k,n in enumerate(states):
        for i,j,u in edges:
            if num[k,i] != num[k,j]:
                phase = (-1)**int(num[k, min(i,j)+1:max(i,j)].sum())
                H[ind[n ^ (1<<i) ^ (1<<j)], k] = -u*phase
    if bonding:
        H += np.diag(-tp*(num[:,::2]-num[:,1::2]).sum(axis=1))
    # In the physical basis a doubly occupied spin rung has swap eigenvalue -1.
    both = (num[:,::2] * num[:,1::2]).sum(axis=1)
    w = np.array([ind[x] for x in num[:, np.arange(2*M) ^ 1] @ (1<<np.arange(2*M))])
    signs = (-1)**both
    W = sp.csr_matrix((signs,(w,np.arange(len(w)))), shape=H.shape)
    return num, sp.csr_matrix(H), W


def product_model(M, Nu, Nd, U, t=1., tp=1., ring=False):
    legs = [(i,i+1) for i in range(M-1)]
    if ring:
        assert M > 2
        legs.append((M-1,0))
    up, hu, wu = spin(Nu,M,legs,t,tp)
    dn, hd, wd = spin(Nd,M,legs,t,tp)
    H = sp.kronsum(hd,hu,format="csr") + sp.diags(U*(up @ dn.T).ravel())
    Wa = sp.kron(wu, sp.eye(len(dn)), format="csr")
    Wb = sp.kron(sp.eye(len(up)), wd, format="csr")
    T = Wa @ Wb
    zu = up[:,::2] - up[:,1::2]
    zd = dn[:,::2] - dn[:,1::2]
    g = (zu @ zd.T).ravel()
    p = ((zu**2) @ (zd**2).T).ravel()/M
    assert sp.linalg.norm(Wa @ H @ Wa - H + sp.diags(U*g)) < 1.e-9
    assert sp.linalg.norm(T @ H - H @ T) < 1.e-9
    return H, Wa, Wb, T, g, p


def isometry(T,s):
    assert (np.diff(T.indptr)==1).all()
    i = np.arange(T.shape[0])
    partner = T.indices
    rep = i[(partner>i) | ((partner==i) & (T.data==s))]
    inv = partner[rep]
    scale = np.where(inv==rep, .5, 2**(-.5))
    J = sp.coo_matrix((np.r_[scale, scale*T.data[rep]*s],
                       (np.r_[rep, inv], np.tile(np.arange(len(rep)),2))),
                      shape=(len(i),len(rep))).tocsr()
    assert sp.linalg.norm(T@J-s*J) < 1.e-10
    assert sp.linalg.norm(J.T@J-sp.eye(len(rep))) < 1.e-10
    return J, rep


def measure(M, Nu, Nd, U, beta, t=1., tp=1., ring=False):
    H, A, B, T, g, p = product_model(M, Nu, Nd, U, t, tp, ring)
    output = {}
    for s in (+1,-1):
        R, idx = isometry(T,s)
        if not len(idx):
            continue
        Hs = (R.T @ H @ R).toarray(order="F")
        E, V = eigh(Hs, driver="evd", overwrite_a=True, check_finite=False)
        logw = -np.outer(E, beta)
        logZ = logsumexp(logw, axis=0)
        prob = np.square(V,out=V) @ np.exp(logw - logZ)
        for j, b in enumerate(beta):
            a = prob[:,j]
            assert abs(a.sum()-1)<1.e-10
            m = float(g[idx] @ a/M)
            q = float(p[idx] @ a)
            assert q+1.e-10 >= abs(m) and U*m < 1.e-9
            mass = np.bincount(M-g[idx]*int(np.sign(U) or 1),weights=a,minlength=2*M+1)
            outputs = summary(mass)
            v = m/q if q>0 else 0.
            output[s,j] = dict(M=M, Nu=Nu, Nd=Nd, t=t, tp=tp, ring=int(ring), U=U,
                             beta=b, sign=s, dimension=len(idx), log_Z=logZ[j],
                             **outputs, p=q, g=m, S_heralded=2*np.hypot(1,v),
                             S_all=2*(1-q+np.hypot(q,m)),
                             S_collective=2*np.hypot(1,2*outputs["F_count"]-1))
    for s,j in output:
        ls = [output[k,j]["log_Z"] for k in (1,-1) if (k,j) in output]
        a = output[s,j]
        a["sector_weight"] = np.exp(a["log_Z"]-logsumexp(ls))
    return list(output.values())


def main():
    grid = np.array([0., .025, .05, .1, .125, .2, .25, .375, .5, .75,
                     1., 1.25, 1.5, 2., 3., 4., 6., 8.])
    rows = []
    for m, na, nb in [(1,1,1),(2,2,2),(3,2,3),(4,4,4)]:
        for U in (-8., 4., 8.):
            print("rungs =",m," N =",na,nb," U =",U,flush=True)
            rows.extend(measure(m,na,nb,U,grid,ring=(m==4)))
    write("sectors.csv",rows)


if __name__ == "__main__":
    main()
