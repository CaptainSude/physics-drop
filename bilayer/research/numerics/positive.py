"""Independent check of Table 1 by a nonnegative Taylor expansion.

The calculation uses no spectra and no Fourier transforms. It forms long-double
diagonal moments of l*I-H_l for U/t=4, then multiplies score polynomials
directly. The common weight exp(beta*l) in each chain cancels on normalization.
Only values reported in Table 1 are needed. A directed error estimate for
omitted Taylor coefficients is provided, but this is not interval arithmetic.
"""
import itertools
import math
import numpy as np
from scipy.sparse import csr_matrix
from common import write, read

D = np.longdouble
CASES = [(4,1.),(64,.25),(256,.125),(1024,.0625)]


def choose(l,n):
    return list(itertools.combinations(range(l),n))


def states(l,na,nb):
    # Digits in base four: 0 vacant, 1 up, 2 down, 3 doubly occupied.
    return np.array([sum(4**i for i in a)+sum(2*4**i for i in b)
                     for a in choose(l,na) for b in choose(l,nb)],dtype=int)


def shifted(l, codes):
    # A=l I-H has diagonal 2 for each singly occupied site.
    nb = len(codes)
    ind = {n:k for k,n in enumerate(codes)}
    A = np.zeros((nb,nb),dtype=D)
    for k,n in enumerate(codes):
        digits = [(n//(4**i))%4 for i in range(l)]
        A[k,k] = 2*sum(d in (1,2) for d in digits)
        for i in range(l-1):
            for spin in [1,2]:
                if (digits[i]^digits[i+1]) & spin:
                    A[k,ind[n^(5*spin*4**i)]] = 1.
    assert np.array_equal(A.T,A) and A.sum(axis=1).max()<=4*l-2 and A.min()>=0
    return csr_matrix(A)


def evaluate(l, betas, degree):
    beta=np.array(betas,dtype=D)
    weights=np.empty((degree+1,len(beta)),dtype=D)
    # Dividing by 4**l just keeps the numbers in a comfortable range.
    weights[0]=D(4)**(-l)
    for d in range(1,degree+1):
        weights[d]=weights[d-1]*beta/d
    diag=np.zeros((4**l,len(beta)),dtype=D)
    for a in range(l+1):
        for b in range(a+1):
            codes=states(l,a,b)
            A=shifted(l,codes)
            V=np.eye(len(codes),dtype=D)
            terms=np.empty((len(codes),degree+1),dtype=D)
            terms[:,0]=1.
            for k in range(1,degree//2+1):
                W=A@V
                terms[:,2*k-1]=(V*W).sum(axis=1)
                terms[:,2*k]=(W*W).sum(axis=1)
                V=W
            diag[codes]=terms@weights
            if a!=b:
                swapped = ((codes & 0x55555555)<<1) | ((codes & 0xaaaaaaaa)>>1)
                diag[swapped]=diag[codes]
    assert diag.min()>0
    return diag


def poly(l,d):
    # Add exponents in b+m by successively replacing each input digit.
    shift=np.array([[1,1,1,0],[1,1,2,1],[1,2,1,1],[0,1,1,1]])
    v=d[:,None]
    for i in range(l):
        c=2*i+1
        v=v.reshape(4,-1,c)
        w=np.zeros((v.shape[1],4,c+2),dtype=D)
        for p in range(4):
            for q in range(4):
                j=shift[p,q]
                w[:,p,j:j+c]+=v[q]
        v=w.reshape(len(d),c+2)
    return (d[:,None]*v).sum(axis=0)


def aggregate(values, m):
    if m<len(values):
        return values[m]
    q=[None]
    order=len(values)-1
    for ell in range(1,order+1):
        w=values[ell].copy()
        for i in range(1,ell):
            w-=np.convolve(values[i],q[ell-i])
        assert w.min()>-1.e-10
        q.append(w.clip(0))
    # Build unnormalised coefficients without storing all lengths.
    h={0:np.ones(1,dtype=D)}
    for n in range(1,m+1):
        w=np.zeros(2*n+1,dtype=D)
        for ell in range(1,min(n,order)+1):
            w+=np.convolve(h[n-ell],q[ell])
        if n>=order:
            del h[n-order]
        h[n]=w
    return h[m]


def stats(m,p):
    p=p/p.sum()
    # Compute the mutual information directly as a relative entropy.
    mask=p>0
    mix=(p+p[::-1])*.5
    return (float(p[m+1:].sum()+p[m]/2),
            float((p[mask]*np.log2(p[mask]/mix[mask])).sum()))


def main():
    data=read("chains.csv")
    degree=100
    laws={m:[None] for m,beta in CASES}
    tails={m:0. for m,beta in CASES}
    for l in range(1,8):
        tasks=[(m,beta) for m,beta in CASES if l<=m]
        diag=evaluate(l,[b for m,b in tasks],degree)
        for col,(m,beta) in enumerate(tasks):
            u=beta*(4*l-2)
            # Positive coefficients, row norm <= 4l-2 and diagonal >= 1.
            tail=u**(degree+1)/math.factorial(degree+1)/(1-u/(degree+2))
            tails[m]=max(tails[m],tail)
            laws[m].append(poly(l,diag[:,col]))
        print("nonnegative series completed for l =",l,flush=True)
    outputs=[]
    for m,beta in CASES:
        f,info=stats(m,aggregate(laws[m],m))
        expected=next(r for r in data if r["U"]=="4" and int(r["M"])==m
                      and float(r["beta"])==beta)
        ef,ei=abs(f-float(expected["F_count"])),abs(info-float(expected["I_score"]))
        assert max(ef,ei)<1.e-8
        outputs.append(dict(M=m,beta=beta,degree=degree,
                     max_relative_Taylor_tail_single_chain=tails[m],
                     F_series=f,I_series=info,abs_difference_F=ef,abs_difference_I=ei))
    write("positive_check.csv",outputs)
    print("Positive series agrees with Table 1.")


if __name__=="__main__":
    main()
