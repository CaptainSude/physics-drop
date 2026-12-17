"""Recompute the proposed two-replica CHSH calibration.
Numbers are from the C00 column in Gall et al., OSF nvjwy, not a Bell experiment.
Usage: python numerics/calibration.py --fetch  (verify against the original)
       python numerics/calibration.py          (use the reported values below)
"""
import csv
import math
import hashlib
import argparse
import io
import urllib.request
from common import write

URL = "https://osf.io/download/nvjwy/"
SHA256 = "8674b8e009854c51405174e4e867470fed1f7f138787973f459a9b4c7f5849b8"
# (intra-sample t_perp/t, measured C00, standard error)
INPUT = [(5.164, .149, .001), (4.178, .152, .001), (3.042, .160, .001),
         (2.461, .161, .001), (1.791, .165, .001), (1.056, .177, .001),
         (.621, .188, .001), (.217, .191, .001)]


def verify(content):
    if hashlib.sha256(content).hexdigest() != SHA256:
        raise ValueError("Source has changed. Check the file before using new data.")
    table = csv.DictReader(io.StringIO(content.decode("utf-8")))
    assert [tuple(float(row[key]) for key in ("tperp_t", "C00", "C00_Err"))
            for row in table] == INPUT
    print("Original SHA-256 and all eight input rows agree.")


def chsh(m, flip=0.):
    return 1+math.hypot(1-2*flip, 2*m-1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--file", help="path to the original OSF csv")
    args = parser.parse_args()
    if args.fetch:
        with urllib.request.urlopen(URL, timeout=45) as res:
            verify(res.read())
    if args.file:
        with open(args.file,"rb") as f:
            verify(f.read())
    rows = []
    for ratio, y, sigma in INPUT:
        m, dm = 4*y, 4*sigma
        rows.append(dict(in_sample_tperp_over_t=ratio, C00=y, C00_SE=sigma, singles=m,
                         ideal_all_floor=chsh(m), floor_m_minus_SE=chsh(m-dm),
                         floor_m_plus_SE=chsh(m+dm), ideal_heralded_floor=2*(chsh(m)-1),
                         probability_floor=m*m/2,
                         parity_flip_threshold=(1-math.sqrt(1-(2*m-1)**2))/2))
    write("replica_forecast.csv", rows)


if __name__ == "__main__":
    main()
