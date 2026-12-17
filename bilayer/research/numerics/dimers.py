"""An exactly tractable check of the continuous-charge law.
m independent exchange bonds, total occupation recorded (all outcomes used).
The two local transverse axes are labelled to give means r cos(theta), r sin(theta).
"""
import numpy as np
from scipy.stats import binom
from scipy.special import entr
from common import write

LOG2 = np.log(2.)


def ent(p, axis=None):
    return entr(p).sum(axis=axis)/LOG2


def spin_pairs(m, a, q):
    # Cross-bond exchange Hamiltonian -J(|01><10|+|10><01|), a=beta J.
    # Each unconditioned dimer is separable when sinh(a) <= 1.
    assert m%2==0 and np.sinh(a)<=1 and q>=2
    r = np.tanh(a/2)
    theta = 2*np.pi*np.arange(q)/q
    k = np.arange(m//2 + 1)
    def pmf(axis):
        f = binom.pmf(k[:,None], m//2, (1+r*axis[None,:])/2)
        assert np.max(np.abs(f.sum(axis=0)-1)) < 1.e-11
        return f/f.sum(axis=0)
    px, py = pmf(np.cos(theta)), pmf(np.sin(theta))
    p = px @ py.T/q
    h_cond = (ent(px)+ent(py))/q
    lower = ent(p)-h_cond
    # Convexity of relative entropy of asymmetry applied to a pure
    # decomposition of the rotated, unlabelled product Gibbs state.
    active = np.cosh(a)/(1+np.cosh(a))
    V = m * active * np.tanh(a)**2/4
    upper = .5*np.log2(2*np.pi*np.e*(V+1/12))
    assert -1.e-10<=lower<=min(upper,np.log2(q))+1.e-9
    return dict(m=m,beta_J=a,labels=q,visibility=r,mean_variance=V,
                achievable=lower,upper=upper)


def main():
    rows = []
    for a in (.2,.4,.8):
        for i in range(1,13):
            m = 1<<i
            q = 1<<((i+1)//2 + 2)
            rows.append(spin_pairs(m,a,q))
    write("spin_dimers.csv",rows)


if __name__=="__main__":
    main()
