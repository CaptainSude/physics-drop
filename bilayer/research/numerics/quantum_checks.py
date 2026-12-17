"""Tests of the phase record, two-setting witness and continuous-charge example.

These tests use full density matrices, including coherences between exchange
sectors in the witness test. They do not use the thermodynamic-limit proof.
"""
import itertools
import numpy as np
from scipy.linalg import expm, eigvalsh
from scipy.special import entr
from math import pi
from common import write
from plaquette import product_model
from dimers import spin_pairs, ent

X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0.,-1j],[1j,0.]])
Z=np.diag([1.,-1.])
I=np.eye(2)
ERR={}


def check(key,diff):
    v = float(np.max(abs(np.asarray(diff))))
    assert v<2.e-10,key
    ERR[key]=max(v,ERR.get(key,0.))


def kron(factors):
    a=np.array([[1.]])
    for b in factors:
        a=np.kron(a,b)
    return a


def entropy(rho):
    return ent(np.maximum(0,eigvalsh(rho)))


def signed_tests():
    rng=np.random.default_rng(421388)
    for m,nu,nd in [(2,1,1),(2,2,2),(3,2,3)]:
        H,A,B,T,g,p=product_model(m,nu,nd,4.)
        for rank in [1,9]:
            v=rng.normal(size=(len(g),rank))+1j*rng.normal(size=(len(g),rank))
            v/=np.linalg.norm(v)
            pop=(abs(v)**2).sum(axis=1)
            count=np.sign(-g)
            z=pop @ count
            w=np.vdot(v,T@v).real
            vec=.5*np.stack([v,B@v,A@v,T@v],axis=1)
            out=vec@vec.conj().transpose(0,2,1)
            flip=np.kron(I,X)
            swapped=flip@out@flip
            out[count<0]=swapped[count<0]
            out[count==0]=.5*(out[count==0]+swapped[count==0])
            for sign in [-1,1]:
                u=sign*w
                phase=np.kron(Z if sign==-1 else I,I)
                pair=phase@out.sum(axis=0)@phase
                ket=np.array([1.,0.,0.,1.])/np.sqrt(2.)
                f=ket@pair@ket
                check("arbitrary-state phase", np.trace(pair@np.kron(X,X))-u)
                check("arbitrary-state count", np.trace(pair@np.kron(Z,Z))-z)
                check("arbitrary-state Bell floor",max(0.,.5*(u+z)-f.real))
                check("joint projector fidelity",
                    f - np.vdot(v,(1+count[:,None])*(v+sign*(T@v)))/4)
                r=np.hypot(u,z)
                if r>1.e-10:
                    L=(u*X+z*Z)/r
                    R=(u*X-z*Z)/r
                    check("CHSH axes", np.trace(pair@(np.kron(X,L+R)+np.kron(Z,L-R)))-2*r)


def charge_tests():
    for a in (.2,.4,.8):
        h=-.5*(np.kron(X,X)+np.kron(Y,Y))
        base=expm(-a*h)
        base/=np.trace(base)
        check("one-dimer PPT",max(0.,-eigvalsh(base.reshape(2,2,2,2)
                                    .transpose(0,3,2,1).reshape(4,4))[0]))
        for m,q in [(2,8),(4,16)]:
            # Independent full-basis computation with |L R> on each bond.
            base_m=kron([base]*m)
            ns=np.array(list(itertools.product([0,1],repeat=2*m)))
            num=ns.sum(1)
            left=ns[:,::2].sum(1)
            full=base_m*(left[:,None]==left)
            asym=entropy(full)-entropy(base_m)
            # Resolve total number first, then average the sector information.
            charge_info=0.
            for n in range(2*m+1):
                idx=np.ix_(num==n,num==n)
                mass=np.trace(base_m[idx])
                charge_info+=mass*(entropy(full[idx]/mass)-entropy(base_m[idx]/mass))
            check("orthogonal number flags",charge_info-asym)
            U=np.linalg.eigh(X)[1]
            V=np.linalg.eigh(Y)[1]
            O=kron([U,U]*(m//2)+[V,U]*(m//2))
            equal=(ns[:,::2]==ns[:,1::2])
            L=equal[:,:m//2].sum(1)
            R=equal[:,m//2:].sum(1)
            cond=[]
            for j in range(q):
                angle=2*pi*j/q
                phase=np.exp(1j*angle*left)
                rot=phase[:,None]*base_m*np.conj(phase)
                hist=((rot@O)*np.conj(O)).sum(axis=0).real
                probabilities=np.bincount(L*(m//2+1)+R,weights=hist)
                cond.append(probabilities)
                check("spin product means",
                      [hist @ (L*4/m-1)-np.tanh(a/2)*np.cos(angle),
                       hist @ (R*4/m-1)-np.tanh(a/2)*np.sin(angle)])
            obs=ent(np.mean(cond,axis=0))-ent(np.array(cond))/q
            result=spin_pairs(m,a,q)
            check("dimer likelihood vs direct counting",obs-result["achievable"])
            check("charge information lower inequality",max(0.,obs-asym))
            check("charge information upper inequality",max(0.,asym-result["upper"]))


def witness_pulse():
    # Check the phase and shift convention in the coherent q-label protocol.
    rng=np.random.default_rng(328)
    for q in (2,3,5,8):
        for n in range(6):
            left=np.arange(n+1)
            state=rng.normal(size=n+1)+1j*rng.normal(size=n+1)
            state/=np.linalg.norm(state)
            omega=np.exp(2j*pi/q)
            for a,b in itertools.product(range(q),repeat=2):
                direct=omega**(a*left+b*(n-left))*state/q
                reconstructed=omega**(n*b)*omega**(((a-b)%q)*left)*state/q
                check("q-label phase identity",direct-reconstructed)


def ward():
    # Magnet with a noncommuting on-site term and two exchange links.
    # Work in the sector of two up spins out of four.
    n=np.array(list(itertools.product([0,1],repeat=4)))
    idx=np.ix_(n.sum(1)==2,n.sum(1)==2)
    pauli=lambda a,b,c,d:kron([a,b,c,d])[idx]
    left=n[n.sum(1)==2,:2].sum(1)
    transverse=.5*(pauli(X,I,X,I)+pauli(Y,I,Y,I)+.71*pauli(I,X,I,X)+.71*pauli(I,Y,I,Y))
    tangent=1j*(left[:,None]-left)*transverse
    D=.66*pauli(Z,I,I,I)+.39*pauli(Z,Z,I,I)+.8*pauli(I,Z,I,Z)
    H=D-transverse
    e,w=np.linalg.eigh(H)
    for beta in [.001,.2,.5,1.,4.]:
        prob=np.exp(-beta*e)
        prob/=prob.sum()
        rho=(w*prob)@w.T
        check("zero mean current",np.trace(rho@tangent))
        ratio=np.ones((len(e),len(e)))
        for i,j in np.ndindex(ratio.shape):
            ratio[i,j]=(prob[i] if abs(e[i]-e[j])<1e-10
                        else (prob[i]-prob[j])/(beta*(e[j]-e[i])))
        var=(abs(w.T@tangent@w)**2*ratio).sum()
        check("transverse susceptibility",beta*var-np.trace(rho@transverse))


def main():
    signed_tests()
    charge_tests()
    witness_pulse()
    ward()
    write("quantum_checks.csv",[dict(check=k,max_abs_residual=v) for k,v in ERR.items()])
    print("Quantum checks passed. Largest absolute residual",max(ERR.values()))


if __name__=="__main__":
    main()
