"""Rebuild the research data, tests, figures, and manuscript, offline by default.

python reproduce.py                 # data, tests, figures and LaTeX
python reproduce.py --numbers       # data, tests and figures
python reproduce.py --paper         # LaTeX using the included figures
python reproduce.py --verify-source # complete build, plus downloads from OSF and Dataverse
"""
import argparse
import csv
import os
import math
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
           MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1", BLIS_NUM_THREADS="1")


def execute(*cmd, to=None):
    print("+", " ".join(str(a) for a in cmd), flush=True)
    subprocess.run(list(cmd), check=True, cwd=ROOT, env=ENV, stdout=to,
                   stderr=subprocess.STDOUT)


def rows(name):
    with (ROOT / "data" / (name+".csv")).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def table_checks():
    # Compare the numbers printed in both tables with the numerical output.
    for m, F, I in [(4,.85727,.61176), (64,.97037,.89037),
                    (256,.97559,.90732), (1024,.97684,.91146)]:
        entry = next(row for row in rows("chains") if int(row["M"])==m
                     and row["U"]=="4" and row["x"]=="2")
        assert abs(float(entry["F_count"])-F)<=.5e-5
        assert abs(float(entry["I_score"])-I)<=.5e-5
    for beta, sign, vals in [(.25,1,[.393,-.286,2.472,2.186,.803]),
              (.25,-1,[.407,-.296,2.472,2.192,.814]),
              (.50,1,[.484,-.434,2.688,2.333,.890]),
              (.50,-1,[.528,-.476,2.693,2.366,.926])]:
        entry = next(row for row in rows("sectors") if int(row["M"])==4
                     and row["U"]=="8" and float(row["beta"])==beta
                     and int(row["sign"])==sign)
        for key, val in zip(["p","g","S_heralded","S_all","F_count"],vals):
            assert abs(float(entry[key])-val)<=.0005, (key,entry[key],val)
    record = rows("replica_forecast")[-1]
    assert abs(float(record["ideal_all_floor"])-2.13083332105134)<1.e-10
    last = rows("spin_dimers")[-1]
    assert 4.734 < float(last["achievable"]) < float(last["upper"]) < 6.055
    shots=rows("image_order")
    assert sum(int(row[key]) for row in shots if row["parts"]=="1"
               for key in ("n_single","n_up","n_down"))==10944
    for g,gap,lag,halves in [("cold",.9822,-.007,[.983,.981]),
                             ("hot",.9030,.451,[.821,.968])]:
        row=next(x for x in shots if x["group"]==g and x["parts"]=="1")
        assert abs(float(row["gap_up"])-gap)<.00005
        assert abs(float(row["lag1_single"])-lag)<.0005
        split=[float(x["gap_up"]) for x in shots if x["group"]==g and x["parts"]=="2"]
        assert len(split)==2 and all(abs(u-v)<.0005 for u,v in zip(split,halves))
    for spin,slack,threshold,bound in [("up",0,27,.953),("down",0,27,.952),("up",4,25,.912)]:
        row=next(x for x in rows("image_robustness") if x["group"]=="cold"
                 and x["spin"]==spin and int(x["slack"])==slack)
        assert int(row["threshold"])==threshold
        assert bound<=float(row["lower95_before_systematic_tail"])<bound+.001
    u,v=1-2*.05,2*.953-1
    assert abs(.5*(u+v)-.903)<1e-14
    assert 2.554 < 2*math.hypot(u,v) < 2.555
    print("Both tables, image statistics and headline examples checked.")


def main():
    parser=argparse.ArgumentParser()
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--numbers",action="store_true")
    mode.add_argument("--paper",action="store_true")
    parser.add_argument("--verify-source",action="store_true")
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit("This reproduction uses Python assertions. Run without -O.")
    if not args.paper:
        for module in ("common","chains","plaquette","calibration","images","dimers","checks",
                       "quantum_checks","positive","draw"):
            opts=["--fetch"] if module in ("calibration","images") and args.verify_source else []
            execute(sys.executable,"numerics/"+module+".py",*opts)
        table_checks()
        execute(sys.executable,"numerics/witness.py","--illustration")
    if not args.numbers:
        folder=ROOT / "build"
        folder.mkdir(exist_ok=True)
        for i in range(2):
            with (folder / ("pass-%d.log" % (i+1))).open("w") as f:
                execute("pdflatex","-interaction=nonstopmode","-halt-on-error",
                        "-output-directory=build","bilayer.tex",to=f)
        log=(folder / "bilayer.log").read_text(errors="replace")
        for issue in ("undefined references","undefined citations","Missing character",
                      "Overfull ", "There were undefined", "multiply defined"):
            if issue in log:
                raise RuntimeError(f"Review the LaTeX build for {issue}")
        print("Built",folder / "bilayer.pdf")


if __name__=="__main__":
    main()
