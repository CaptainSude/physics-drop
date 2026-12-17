"""Shared definitions. All calculations use t = k_B = 1 unless noted."""
from pathlib import Path
import csv
import math
import numpy as np
from scipy.special import ndtr, xlogy, expit, roots_hermitenorm

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
FIG = ROOT / "figures"
DATA.mkdir(exist_ok=True)
FIG.mkdir(exist_ok=True)


def write(name, rows):
    with (DATA / name).open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        for row in rows:
            w.writerow({k: ("%.15g" % v if isinstance(v, (np.floating, float)) else v)
                        for k, v in row.items()})


def read(name):
    with (DATA / name).open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def h2(p):
    p = np.clip(p, 0, 1)
    return -(xlogy(p, p) + xlogy(1-p, 1-p)) / math.log(2)


def summary(mass):
    """Probability vector indexed by signed score b=-M..M, sign chosen favorable.
    Return the decoder fidelity and the binary information kept by saving |b|.
    """
    assert len(mass) % 2 == 1
    a = np.asarray(mass, dtype=float)
    assert a.min() > -1e-9 and a.sum() > 0
    a = np.maximum(a, 0)
    a /= a.sum()
    m = len(a)//2
    plus, minus = a[m+1:], a[m-1::-1]
    total = plus + minus
    post = np.divide(plus, total, out=np.zeros_like(plus), where=(total > 0))
    f = plus.sum() + 0.5 * a[m]
    i = np.dot(total, 1-h2(post))
    return dict(F_count=f, I_score=i, tie=a[m], wrong=minus.sum(),
                mean_b=np.arange(-m, m+1) @ a)


_Z, _W = roots_hermitenorm(768)
_W /= np.sqrt(2*np.pi)


def limit(x):
    """Fidelity and information for a fair binary input through unit Gaussian noise."""
    x = float(x)
    return dict(Phi=ndtr(x), I_Gauss=1-_W @ h2(expit(2*x*(x+_Z))))


def gaussian_curve():
    rows = []
    for x in np.linspace(0, 3.25, 326):
        rows.append(dict(x=x, **limit(x)))
    write("gaussian.csv", rows)


if __name__ == "__main__":
    gaussian_curve()
