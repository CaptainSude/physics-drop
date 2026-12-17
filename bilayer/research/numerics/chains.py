"""Long open chains by a positive expansion in intervals of visited bonds.

The returned probability is for the ordinary ensemble. It is the *outcome
weighted* distribution in the experiment that measures and retains the sign.
The two copies are identical, not coupled to each other. Hopping within a
copy is fully quantum. No finite time step, sampling or fitting is used.
"""
import math
import numpy as np
from scipy.linalg import eigh
from common import write, summary, limit


def subspace(L, N):
    keys = [i for i in range(1 << L) if i.bit_count() == N]
    ind = {k: i for i, k in enumerate(keys)}
    K = np.zeros((len(keys),)*2)
    for i, n in enumerate(keys):
        for x in range(L-1):
            if ((n >> x) & 3) in (1, 2):
                K[ind[n ^ (3 << x)], i] = -1.
    return np.array(keys), K


def dilate_bits(a, length):
    out = np.zeros_like(a)
    for i in range(length):
        out |= ((a >> i) & 1) << (2*i)
    return out


def diagonal(L, U, beta):
    """Single-copy thermal weights divided by the isolated site partition sum^L."""
    z = 4*np.cosh(beta*U/4)
    result = np.empty((4**L, len(beta)))
    counts = np.array([n.bit_count() for n in range(1 << L)])
    blocks = [subspace(L, m) for m in range(L+1)]
    for a, (up, ku) in enumerate(blocks):
        for b, (dn, kd) in enumerate(blocks[:a+1]):
            H = np.kron(ku, np.eye(len(dn))) + np.kron(np.eye(len(up)), kd)
            dou = counts[up[:, None] & dn].ravel()
            H.flat[::len(H)+1] += U * (dou - .5*(a+b) + .25*L)
            E, V = eigh(H, driver="evd", overwrite_a=True, check_finite=False)
            prob = (V**2) @ np.exp(-np.outer(E, beta) - L*np.log(z))
            u = dilate_bits(up, L)[:, None]
            d = dilate_bits(dn, L)[None, :]
            result[(u + 2*d).ravel()] = prob
            if a != b:
                result[(2*u + d).ravel()] = prob
    return result


def all_bonds(L, weights):
    """Sum weights of two configurations by total score by a tensor Fourier transform."""
    n = np.arange(4)
    score = -np.subtract.outer(n & 1, n & 1) * np.subtract.outer(n >> 1, n >> 1)
    freq = []
    for k in range(L+1):
        A = np.exp((-2j*np.pi*k/(2*L+1))*score)
        v = weights
        for _ in range(L):
            # Move the first physical axis after all other physical axes.
            v = (A @ v.reshape(4, -1)).reshape(4, 4**(L-1), -1)
            v = v.transpose(1, 0, 2).reshape(weights.shape)
        freq.append(np.einsum("ij,ij->j", weights, v))
    return np.roll(np.fft.irfft(freq, n=2*L+1, axis=0), L, axis=0)


def laws_at_orders(U, betas, r):
    total, conn = [np.ones((1, len(betas)))], [None]
    for ell in range(1, r+1):
        # At very large beta only diagonalize blocks for lengths needed.
        print("open single chain   L = %d   U = %g" % (ell, U), flush=True)
        w = diagonal(ell, U, betas)
        total.append(all_bonds(ell, w))
        conn.append(total[-1].copy())
        for k in range(1, ell):
            for i in range(len(betas)):
                conn[ell][:, i] -= np.convolve(conn[k][:, i], total[ell-k][:, i])
    return total, conn


def truncate(v, m):
    """Renewal recurrence in a rolling buffer. v[k] scores an uncut k-interval."""
    r = min(len(v)-1, m)
    h = [None]*(r+1)
    h[0] = np.ones(1)
    for n in range(1, m+1):
        cur = np.zeros(2*n+1)
        for k in range(1, min(n, r)+1):
            cur += np.convolve(v[k], h[(n-k) % (r+1)])
        h[n % (r+1)] = cur
    return h[m % (r+1)]


def error_bounds(m, r, beta, U):
    """TV from dropping long intervals, and a separate bound on the effect of fixing s."""
    a = (np.cosh(beta)**4 - 1)/2
    tail = 0. if m <= r else (min(1., (m-r)*a**r/(1-a)) if a < 1 else 1.)
    log_purity = m*np.log(np.cosh(beta*U/2)/(4*np.cosh(beta*U/4)**2))
    log_purity += (m-1)*np.log1p(.5*np.sinh(2*beta)**2)
    purity = np.exp(max(-640., min(0., log_purity)))  # conservative floating point floor
    change = purity/(1-purity) if purity < .5 else 1.
    return tail, change


def main(r=7):
    rows, diagnostics, selected = [], [], []
    for U in (4, 8):
        tasks = {}
        for M in (4, 16, 64, 256, 1024):
            for x in np.arange(25)*.125:
                beta = (4*x/U)/math.sqrt(M)
                if error_bounds(M, r, beta, U)[0] > 2e-4:
                    continue
                # Avoid evaluating large *unused* clusters at very low T.
                tasks.setdefault(beta, []).append((M, x))
        for order in [4, r]:
            betas = np.array(sorted(b for b, cases in tasks.items()
                                    if min(r, max(m for m,x in cases)) == order))
            if not len(betas):
                continue
            total, conn = laws_at_orders(U, betas, order)
            for i, beta in enumerate(betas):
                raw = [None] + [q[:, i] for q in conn[1:]]
                for m, x in tasks[beta]:
                    R = min(order, m)
                    cut = [None] + [np.maximum(q, 0.) for q in raw[1:R+1]]
                    removed = sum(np.abs(q[q<0]).sum() for q in raw[1:R+1])
                    assert removed < 2e-10, (removed, beta, m)
                    mass = truncate(cut, m)
                    obs = summary(mass)
                    if m == 4:
                        assert np.abs(mass-total[m][:, i]).sum() < 1.e-10
                    smaller = summary(truncate(cut[:-1], m))
                    err, sep = error_bounds(m, R, beta, U)
                    bound_lower = error_bounds(m, R-1, beta, U)[0]
                    diff = abs(obs["F_count"]-smaller["F_count"])
                    assert diff <= err + bound_lower + 5.e-10
                    row = dict(U=U, M=m, x=x, beta=beta, **obs, **limit(x),
                               cutoff=R, TV_bound=err, sector_bound=sep)
                    rows.append(row)
                    diagnostics.append(dict(U=U, M=m, x=x, negative_mass_clipped=removed,
                                            cutoff_difference=diff,
                                            shorter_TV_bound=bound_lower))
                    if U == 4 and m in (4, 64, 1024) and x in (0., 1., 2.):
                        for j, p in enumerate(mass/mass.sum()):
                            selected.append(dict(U=U, M=m, x=x, b=j-m, probability=p))
    for path, content in [("chains.csv", rows), ("chain_checks.csv", diagnostics),
                          ("score_distributions.csv", selected)]:
        write(path, sorted(content, key=lambda q: (q["U"], q["M"], q["x"])))
    print("largest TV truncation bound", max(q["TV_bound"] for q in rows))
    print("largest clipping", max(q["negative_mass_clipped"] for q in diagnostics))


if __name__ == "__main__":
    main()
