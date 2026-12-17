"""Estimate the two-setting source witness of Sections 10 and 14.

Input is a CSV with columns setting,value,tag. A phase shot needs S=+1 or
-1 and the reported sign tag, fixed before the setting. A count shot needs
the signed integer b and leaves tag blank. Keep all trials. Independent
preparations and calibrated measurements are required. This certifies the
input under an ideal decoder. A Bell experiment is a separate procedure.
"""
import argparse
import csv
import json
import math


def entropy(p):
    if p==0 or p==1:
        return 0.
    return -p*math.log2(p)-(1-p)*math.log2(1-p)


def analyze(rows, alpha=.05):
    if not 0<alpha<1:
        raise ValueError("alpha must lie strictly between 0 and 1")
    total={"phase":0,"count":0}
    n={"phase":0,"count":0}
    for i,record in enumerate(rows,start=2):
        if set(record)!={"setting","value","tag"}:
            raise ValueError("Expected three CSV columns setting,value,tag")
        kind=record["setting"]
        try:
            b=int(record["value"])
            if kind=="phase":
                tag=int(record["tag"])
                if abs(tag)!=1 or abs(b)!=1:
                    raise ValueError
                contribution=tag*b
            elif kind=="count" and record["tag"]=="":
                contribution=(b>0)-(b<0)
            else:
                raise ValueError
        except (TypeError,ValueError) as exc:
            raise ValueError(f"Invalid reading in CSV row {i}") from exc
        n[kind]+=1
        total[kind]+=contribution
    if not all(n.values()):
        raise ValueError("Both phase and count readings are required")
    u=total["phase"]/n["phase"]
    v=total["count"]/n["count"]
    lo=[max(-1.,avg-math.sqrt(2*math.log(2/alpha)/n[setting]))
        for avg,setting in [(u,"phase"),(v,"count")]]
    # When a lower endpoint is negative, use zero as a lower bound on
    # the magnitude in the CHSH prediction and entropy bound.
    pos=[max(0.,a) for a in lo]
    return {"scope":"Trusted source estimates under ideal decoding and IID sampling",
            "n":n,"confidence":1-alpha,"u_mean":u,"v_count_mean":v,
            "u_lower":lo[0],"v_count_lower":lo[1],
            "ideal_fidelity_lower":max(0.,sum(lo)/2),
            "attainable_CHSH_lower":2*math.hypot(*pos),
            "hash_rate_lower_ebits":max(0.,1-sum(entropy((1-t)/2) for t in pos))}


def illustration():
    """Deterministic software test. These are NOT measurements."""
    for i in range(5000):
        yield {"setting":"phase","value":1 if i<4750 else -1,"tag":1}
        yield {"setting":"count","value":1 if i<4850 else -1,"tag":""}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument("--file",help="input CSV with individual trials")
    group.add_argument("--illustration",action="store_true",help="use synthetic frequencies")
    p.add_argument("--alpha",type=float,default=.05)
    args=p.parse_args()
    if args.illustration:
        result=analyze(illustration(),args.alpha)
        result["scope"]="Illustration only. No measurements."
    else:
        with open(args.file,encoding="utf-8-sig",newline="") as f:
            result=analyze(csv.DictReader(f),args.alpha)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
