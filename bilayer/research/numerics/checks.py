"""Independent representation, circuit, transfer, and quadrature cross-checks.
The checks are numerical stress tests, not computer-assisted proofs.
"""
from collections import defaultdict
import numpy as np
from scipy.linalg import expm, eigvalsh
from scipy.integrate import quad
from scipy.special import expit
from common import read, write, summary, limit, h2
import chains
from plaquette import product_model, isometry, measure, spin

ERR = defaultdict(float)
TESTS = defaultdict(int)


def test(name, error, tolerance=3e-10):
    v = float(np.max(np.abs(error)))
    assert np.isfinite(v) and v <= tolerance, (name, v)
    ERR[name] = max(ERR[name], v)
    TESTS[name] += 1


def bitarrays(n, k):
    return np.array([[j for j in range(n) if w & (1<<j)]
                     for w in range(1<<n) if w.bit_count()==k])


def rotate(M, n):
    """Matrix of the orbital change of basis on wedge^n, by determinant minors."""
    O = np.kron(np.eye(M), np.array([[1,1],[1,-1]])/np.sqrt(2))
    I = bitarrays(2*M, n)
    return np.linalg.det(O[I[:, None, :, None], I[None, :, None, :]])


def bonding_check(M, nu, nd, U, ring, full=True):
    """Build H directly in the bonding and antibonding basis.
    A parity block reduces to the parity of a bit count.
    """
    legs = [(j,j+1) for j in range(M-1)] + ([(M-1,0)] if ring else [])
    up, ku, _ = spin(nu, M, legs, bonding=True)
    dn, kd, _ = spin(nd, M, legs, bonding=True)
    mu = up[:,::2] + up[:,1::2]
    md = dn[:,::2] + dn[:,1::2]
    num_m = (up[:,1::2].sum(1)[:,None] + dn[:,1::2].sum(1)).ravel()
    size = num_m.size
    def layer_flip(states, j):
        axes = np.arange(2*M)
        axes[2*j:2*j+2] = axes[2*j:2*j+2][::-1]
        return (np.all(states[:,None] == states[:,axes][None,:,:],axis=-1)
                & (states[:,2*j]!=states[:,2*j+1])[:,None]).astype(float)
    F = [layer_flip(up, j) for j in range(M)]
    G = [layer_flip(dn, j) for j in range(M)]
    if full:
        H = np.kron(ku.toarray(),np.eye(len(dn))) + np.kron(np.eye(len(up)),kd.toarray())
        H += U/2*np.diag((mu @ md.T).ravel())
        for j in range(M):
            H += U/2*np.kron(F[j], G[j])
        Z = np.kron(rotate(M,nu), rotate(M,nd))
        phys, _, _, T, _, _ = product_model(M,nu,nd,U,ring=ring)
        test("bonding basis Hamiltonian", phys @ Z-Z @ H)
        test("bonding basis exchange", T @ Z - Z*((-1.)**num_m))
    else:
        # For the largest size compare actions on a random vector grid.
        rng = np.random.default_rng(825)
        A, B = rotate(M,nu), rotate(M,nd)
        phys, _, _, T, _, _ = product_model(M,nu,nd,U,ring=ring)
        for _ in range(5):
            v = rng.normal(size=(len(up),len(dn)))
            hv = ku @ v + v @ kd.toarray().T + U/2*(mu @ md.T)*v
            for j in range(M):
                hv += U/2 * F[j] @ v @ G[j].T
            zv = (A @ v @ B.T).ravel()
            test("largest bonding action",phys @ zv - (A @ hv @ B.T).ravel())
            test("largest exchange action",T @ zv - (A @ (v*((-1.)**num_m).reshape(v.shape)) @ B.T).ravel())
        db = [d for d in read("sectors.csv")
              if int(d["M"])==M and float(d["U"])==U and float(d["beta"])==.25]
        for row in db:
            test("exchange dimension",int(row["dimension"])
                 -np.sum((-1.)**num_m == int(row["sign"])))
    assert size == len(up)*len(dn)


def circuit_check():
    """Implement controlled exchanges including their fermionic signs, then
    occupation measurements, classical X correction and a Bell projector.
    Include fixed-point occupation orbits and both pure and mixed inputs.
    """
    rng = np.random.default_rng(1736)
    X=np.array([[0.,1.],[1.,0.]])
    Z=np.diag([1.,-1.])
    corr = np.kron(np.eye(2),X)
    for M, nu, nd in [(1,1,1),(2,1,2),(2,2,2),(3,2,3)]:
        for U in (-4.,4.):
            H, A, B, T, g, p = product_model(M,nu,nd,U)
            b = -U*g
            for s in (+1,-1):
                J, idx = isometry(T,s)
                q = np.array([1.,0.,0.,s])/np.sqrt(2)
                for rank in [1,7]:
                    R = J @ (rng.normal(size=(len(idx),rank))
                              + 1j*rng.normal(size=(len(idx),rank)))
                    R /= np.linalg.norm(R)
                    block = .5*np.stack([R,B@R,A@R,T@R],axis=1)
                    out = block @ block.conj().transpose(0,2,1)
                    out[b<0] = corr @ out[b<0] @ corr
                    ans = out.sum(0)
                    inp = (np.abs(R)**2).sum(1)
                    pred = inp @ ((b>0)+.5*(b==0))
                    test("ancilla Bell fidelity", q @ ans @ q-pred)
                    test("phase stabilizer", np.kron(X,X) @ ans-s*ans)
                    test("orientation stabilizer", np.trace(np.kron(Z,Z) @ ans)-(2*pred-1))
                    for k in np.unique(abs(b)):
                        keep = abs(b)==k
                        test("confidence flag", np.trace(out[keep].sum(0))-inp[keep].sum())
                        test("confidence fidelity", q @ out[keep].sum(0) @ q
                              -inp[keep] @ ((b[keep]>0)+.5*(b[keep]==0)))


def single_copy(L, beta, U):
    # Independent dense full Fock calculation with interleaved spin order.
    n = np.arange(4**L)
    occ = ((n[:,None] >> np.arange(2*L)) & 1)
    V = np.sum((occ[:,::2]-.5)*(occ[:,1::2]-.5),axis=1)
    H = np.diag(U*V)
    for j in range(2*L-2):
        col = n[occ[:,j]!=occ[:,j+2]]
        H[col ^ (5<<j),col] = 2*occ[col,j+1]-1
    return expm(-beta*H), occ


def chain_check():
    U = 4.
    grid = np.array([0., .11,.3,.65])
    total, conn = chains.laws_at_orders(U,grid,4)
    for i,beta in enumerate(grid):
        pieces = [None]+[q[:,i] for q in conn[1:]]
        for L in range(1,5):
            P, occ = single_copy(L,beta,U)
            du = occ[:,None,::2]-occ[None,:,::2]
            dd = occ[:,None,1::2]-occ[None,:,1::2]
            score = (-(du*dd).sum(axis=2)).ravel()
            mass = np.bincount(score+L,weights=np.outer(P.diagonal(),P.diagonal()).ravel(),
                               minlength=2*L+1) / (4*np.cosh(.25*U*beta))**(2*L)
            test("open-chain Fourier scores",mass-total[L][:,i])
            test("open-chain renewal",mass-chains.truncate(pieces,L))
            for cutoff in range(1,L):
                trunc = chains.truncate(pieces[:cutoff+1],L)
                TV = .5*np.abs(mass/mass.sum()-trunc/trunc.sum()).sum()
                bound = chains.error_bounds(L,cutoff,beta,U)[0]
                test("positive interval bound", max(TV-bound,0.))
            # Exchange-inserted trace on two independent layers. Only equal
            # spin counts contribute, with fermionic sign (-1)^N in one layer.
            if L <= 3 and beta>0:
                u = occ[:,::2].sum(1)
                d = occ[:,1::2].sum(1)
                restrict = ((u[:,None]+u[None,:]==L) & (d[:,None]+d[None,:]==L))
                un = np.outer(P.diagonal(),P.diagonal())
                ex = P**2*((-1.)**(u+d))[:,None]
                res = measure(L,L,L,U,np.array([beta]),tp=0.)
                for a in res:
                    weight = (un+a["sign"]*ex)*restrict
                    masss = np.bincount(score+L,weights=weight.ravel(),minlength=2*L+1)
                    pred = summary(masss)
                    for key in ["F_count","I_score","wrong","tie"]:
                        test("two-copy sector "+key,pred[key]-a[key])


def information_check():
    for x in [0.,.05,.25,.5,.75,1.,1.5,2.,2.5,3.,3.25]:
        integ, _ = quad(lambda z: h2(expit(2*x*(x+z)))*np.exp(-z*z/2)
                            /np.sqrt(2*np.pi),-12,12,epsabs=1.e-13,epsrel=1.e-13)
        test("Gaussian entropy", 1-integ-limit(x)["I_Gauss"])
    db = read("sectors.csv")
    # At half filling on these bipartite graphs, particle-hole on down
    # maps U to -U; the staggered sign changes across every rung.
    for q in db:
        m, nu, nd = [int(q[k]) for k in ["M","Nu","Nd"]]
        if nd != m or float(q["U"])!=8:
            continue
        other = next(t for t in db if t["M"]==q["M"] and t["beta"]==q["beta"]
                     and t["sign"]==q["sign"] and float(t["U"])==-8.)
        for key in ["F_count", "I_score", "p", "sector_weight", "S_all"]:
            test("particle-hole "+key, float(q[key])-float(other[key]))
        test("particle-hole g", float(q["g"])+float(other["g"]))
    for row in read("chains.csv")+read("sectors.csv"):
        f,i = [float(row[k]) for k in ["F_count","I_score"]]
        test("hard vs soft information",max(0., 1-h2(f)-i))
        if float(row["beta"])==0.:
            test("infinite temperature", [f-.5,i])


def atomic_and_trotter():
    # Exact diagonal limit and finite-volume small-beta comparison.
    for M in [1,2,3]:
        for t,tp in [(0.,0.),(1.,1.)]:
            U = 4.
            H, A, _, T, g, p = product_model(M,M,M,U,t=t,tp=tp)
            for s in (1,-1):
                J, idx = isometry(T,s)
                h = (J.T @ H @ J).toarray()
                K = h-np.diag(h.diagonal())
                b = -U*g[idx]
                D = h.diagonal()+.5*b
                W = (J.T @ A @ J).toarray()
                test("independent swap",W @ h @ W-h-np.diag(b))
                deviations = []
                for beta in [.08,.04,.02]:
                    X = expm(-beta*K/2)*np.exp(-beta*D/2)[None,:]
                    R = (X*np.exp(beta*b/2)[None,:]) @ X.T
                    V = np.exp(beta*b[:,None]/4)*(X.T@X)*np.exp(beta*b[None,:]/4)
                    rho = expm(-beta*h)
                    test("R and V trace",np.trace(R)-np.trace(V))
                    cl = np.diag(V) @ ((b>0)+.5*(b==0))/np.trace(V)
                    guess = .5+.25*np.abs(eigvalsh(R-W@R@W)).sum()/np.trace(R)
                    test("classical upper for R",max(0.,guess-cl))
                    if t==0:
                        test("atomic optimality", guess-cl)
                    Y = expm(.5*beta*h)
                    deviations.append(max(np.max(np.abs(np.log(eigvalsh(Y @ a @ Y))))
                                          for a in [R,V]))
                if max(deviations)>1.e-9:
                    test("cubic comparison ratio exceeds 0.14",
                         max(0., max(np.array(deviations[1:])/deviations[:-1])-.14))


def main():
    for m,nu,nd in [(1,1,1),(2,1,2),(3,2,3),(4,4,4)]:
        bonding_check(m,nu,nd,8.,m==4,m<4)
    circuit_check()
    chain_check()
    information_check()
    atomic_and_trotter()
    result = [dict(check=k, comparisons=TESTS[k], max_abs_residual=ERR[k])
              for k in sorted(TESTS)]
    write("verification.csv",result)
    print("PASS",sum(TESTS.values()),"checks. Largest absolute residual",max(ERR.values()))


if __name__ == "__main__":
    main()
