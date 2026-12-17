"""Testing the sign of the vote using separate experimental image ensembles.

Source: Chiu et al., Harvard Dataverse, doi:10.7910/DVN/1CSVBV version 4.0.
No deserialization of pickle objects is used. A plain bit table is shipped
for offline use. --fetch checks the original files and every retained bit.
The confidence limits cover IID sampling alone. The warmer series shows order
structure. Its results are descriptive. The measured distribution
difference bounds an ideal count probability under the paper's assumptions.
"""
import argparse
import codecs
import csv
import hashlib
import math
from pathlib import Path
from itertools import combinations
import struct
import urllib.request
import numpy as np
from common import ROOT, write

SOURCE = "https://dataverse.harvard.edu/api/access/datafile/"
INPUT = ROOT/"inputs"/"chiu_d0.csv"
SETTINGS = ["singles", "up", "down"]
SAMPLES = {"cold": (3109, 2983, 3032), "hot": (630, 569, 621)}
FILES = {
    "cold_D0.pkl": (3379380, "4a175cc2b5aae794dfdb1ee690041554afa893661f7546e193f4584102f20827"),
    "hot_D0.pkl": (3379337, "642755d0a3af69656a4f57c1b146a7abc4c82580b7e495e58d300852ac6db2a6"),
    "cold_params.pkl": (3379413, "59187749833ee58aa73eeb1e6a292c5ea28965896574cfec7ef8e75bd19f04d7"),
    "hot_params.pkl": (3379408, "260596178acd12b568bb16f62ab7b14095852c1e3b6734ee9f392e57845dc8e3"),
}
TEMPERATURES = {"cold": (0.6555073079713901,0.058954629239599925),
                "hot": (1.6375396296296296,0.15965064957892885)}
# Exact common 80-site disk on the archived 12 by 12 grid, in row-major order.
MASK = sum((2*j-11)**2 for j in np.indices((12,12))) < 100
assert MASK.sum() == 80
ALPHA = .05/(2*3*81)   # six one-sided bands, each at 81 thresholds


def load_file(filename, folder):
    ident, digest = FILES[filename]
    if folder is None:
        req = urllib.request.Request(SOURCE+str(ident), headers={
            "User-Agent":"LayerExchangeReproduction/1.0 (scientific data; Dataverse)"})
        with urllib.request.urlopen(req, timeout=90) as response:
            raw=response.read()
    else:
        raw=(Path(folder)/filename).read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Source checksum mismatch for {filename}")
    return raw


def extract_images(raw, group):
    # The four pinned archive files use the old ASCII protocol. Read only
    # the numeric payloads as byte strings, without evaluating Python objects.
    lists = raw.split(b"aa(lp")
    assert len(lists)==3
    for tag, block, size in zip(SETTINGS,lists,SAMPLES[group]):
        assert block.count(b"L12L\nL12L\n")==size and block.count(b"I00\nS'")==size
        num=0
        for line in block.splitlines():
            if len(line)<1024:
                continue
            assert line.startswith(b"S'") and line.endswith(b"'")
            assert len(line) in (2307,4611)
            buf = codecs.escape_decode(line[2:-1])[0]
            assert len(buf) in (576,1152)
            a=np.frombuffer(buf,dtype="<i%d" % (len(buf)//144)).reshape((12,12))
            assert np.array_equal(a!=0,MASK) and set(np.unique(a))<={-1,0,1}
            num+=1
            yield (group,tag,num,"".join("1" if v==1 else "0" for v in a[MASK]))
        assert num==size


def from_originals(folder=None):
    records=[]
    for group in SAMPLES:
        raw=load_file(group+"_params.pkl",folder)
        mean=float(raw.split(b"'temperature'")[1].split(b"\nF")[1].splitlines()[0])
        encoded=raw.split(b"'temperatureerr'")[1].split(b"S'")[1].split(b"'")[0]
        err=struct.unpack("<d",codecs.escape_decode(encoded)[0])[0]
        assert (mean,err)==TEMPERATURES[group]
        records.extend(extract_images(load_file(group+"_D0.pkl",folder),group))
    return records


def offline():
    with INPUT.open(newline="",encoding="ascii") as f:
        data=csv.reader(f)
        assert next(data)==["group","setting","index","pixels"]
        result=[(g,s,int(i),b) for g,s,i,b in data]
    assert len(result)==sum(map(sum,SAMPLES.values()))
    return result


def group_images(rows,group):
    for name,size in zip(SETTINGS,SAMPLES[group]):
        bits=[(i,line) for g,s,i,line in rows if group==g and s==name]
        assert [i for i,_ in bits]==list(range(1,size+1))
        assert all(len(b)==80 and set(b)<={"0","1"} for _,b in bits)
        yield np.array([[ord(v)-48 for v in line] for _,line in bits],dtype=np.int16)


def pairs(a, singles=False):
    """Histograms over unordered, distinct shots of one measurement setting."""
    n=len(a)
    tot= n*(n-1)//2
    if singles:
        # Convolve counts of non-singles. Remove self pairs at twice the count.
        length=80-a.sum(axis=1)
        h=np.bincount(length,minlength=81)
        data=np.convolve(h,h)
        data[::2]-=h
        assert (data%2==0).all()
        data//=2
        assert np.dot(data,np.arange(161))==(n-1)*length.sum()
    else:
        # Hamming distances from dot products. Accumulate only i < j.
        signs=(2*a-1).astype(float)
        data=np.zeros(161,dtype=np.int64)
        for k in range(0,n,100):
            r=signs[k:k+100]
            dist=np.rint((80-r@signs[k:].T)/2).astype(np.int16)
            for i,line in enumerate(dist):
                data[:81]+=np.bincount(line[i+1:],minlength=81)
        sums=a.sum(axis=0)
        assert np.dot(data,np.arange(161))==np.dot(sums,n-sums)
    assert data.sum()==tot and data.min()>=0
    return data


def upper(freq,n):
    """Invert the lower-tail KL bound for a binary order-two U-statistic."""
    if freq==1:
        return 1.
    if freq==0:
        return -math.expm1(math.log(ALPHA)/(n//2))
    target=-math.log(ALPHA)/(n//2)
    lo,hi=freq,1.
    for _ in range(50):
        p=(lo+hi)/2
        if p>=1:
            break
        kl=freq*math.log(freq/p)+(1-freq)*math.log((1-freq)/(1-p))
        if kl>target:
            hi=p
        else:
            lo=p
    return hi


def local_check():
    # spin tags may be arbitrary on holes and doublons
    states=[(u,d) for u in (0,1) for d in (0,1)]
    for u,d in states:
        for v,e in states:
            for x in ([u] if u!=d else [0,1]):
                for y in ([v] if v!=e else [0,1]):
                    assert -(u-v)*(d-e)>=(x!=y)-(u==d)-(v==e)
    # Verify the two counting routines against literal loops.
    sample=np.random.default_rng(473).integers(0,2,(107,80))
    for singles in (True,False):
        reference=np.zeros(161,dtype=int)
        for i,a in enumerate(sample):
            for b in sample[:i]:
                val=160-a.sum()-b.sum() if singles else np.sum(a!=b)
                reference[val]+=1
        assert np.array_equal(reference,pairs(sample,singles))



def direct_pairs(records,group,setting):
    # Independent histogram computation using Python integer XOR and popcount
    # directly on the supplied bit strings, without array operations.
    bits=[int(b,2) for g,s,_,b in records if g==group and s==setting]
    result=[0]*161
    if setting=="singles":
        defects=[80-z.bit_count() for z in bits]
        for left,right in combinations(defects,2):
            result[left+right]+=1
    else:
        for left,right in combinations(bits,2):
            result[(left^right).bit_count()]+=1
    return result


def check_order(group,images):
    """Archive order is not necessarily acquisition order. No shots excluded."""
    rows=[]
    r=27 if group=="cold" else 30
    for parts in (1,2,4):
        for j in range(parts):
            subset=[np.array_split(a,parts)[j] for a in images]
            occ=subset[0].sum(axis=1)
            lag=np.corrcoef(occ[:-1],occ[1:])[0,1]
            defect=pairs(subset[0],True)
            row=dict(group=group,parts=parts,part=j+1,r=r,n_single=len(occ),
                     mean_single=occ.mean(),lag1_single=lag)
            for name,spin in zip(("up","down"),subset[1:]):
                count=spin.sum(axis=1)
                hist=pairs(spin)
                gap=defect[:r+1].sum()/defect.sum()-hist[:r+1].sum()/hist.sum()
                row.update({"n_"+name:len(count),"mean_"+name:count.mean(),
                            "lag1_"+name:np.corrcoef(count[:-1],count[1:])[0,1],
                            "gap_"+name:gap})
            rows.append(row)
    return rows



def analyze(records):
    local_check()
    print("Model-based bounds presume IID shots. Warmer file has order effects, use descriptively.")
    hists=[]; bounds=[]; results=[]; order=[]
    for group in SAMPLES:
        images=list(group_images(records,group))
        order.extend(check_order(group,images))
        counts={}
        for j,(setting,a) in enumerate(zip(SETTINGS,images)):
            hist=pairs(a,j==0)
            assert list(hist)==direct_pairs(records,group,setting)
            totals=hist.sum()
            counts[setting]=hist
            for k,count in enumerate(hist):
                hists.append(dict(group=group,setting=setting,shots=len(a),
                                  score=k,number_of_pairs=int(count),probability=count/totals))
        tails={}; limits={}
        for j,(setting,hist) in enumerate(counts.items()):
            cdf=hist.cumsum()[:81]/hist.sum()
            vals=1-cdf if j==0 else cdf
            tails[setting]=vals
            limits[setting]=np.array([upper(f,len(images[j])) for f in vals])
        for s in ("up","down"):
            for r in range(81):
                bounds.append(dict(group=group,spin=s,r=r,
                    prob_D_le_r=tails[s][r],prob_R_gt_r=tails["singles"][r],
                    upper_D_le_r=limits[s][r],upper_R_gt_r=limits["singles"][r],
                    empirical_gap=1-tails[s][r]-tails["singles"][r],
                    lower95=1-limits[s][r]-limits["singles"][r]))
            for k in range(0,21):
                lower=1-limits[s][k:]-limits["singles"][:81-k]
                emp=1-tails[s][k:]-tails["singles"][:81-k]
                r=int(np.argmax(lower))
                row=dict(group=group,spin=s,slack=k,threshold=r,empirical_gap=emp[r],
                         lower95_before_systematic_tail=lower[r])
                results.append(row)
                if k in [0,4,8] and group=="cold": print(row)
    write("image_order.csv",order)
    write("image_pairs.csv",hists)
    write("image_thresholds.csv",bounds)
    write("image_robustness.csv",results)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    choices=parser.add_mutually_exclusive_group()
    choices.add_argument("--fetch",action="store_true",help="check the four files at Harvard Dataverse")
    choices.add_argument("--originals",help="check a directory containing the four original files")
    parser.add_argument("--convert",action="store_true",help="write the plain CSV input from verified originals")
    args=parser.parse_args()
    if args.convert and not (args.fetch or args.originals):
        parser.error("--convert requires --fetch or --originals")
    if args.fetch or args.originals:
        data=from_originals(args.originals)
        if args.convert:
            INPUT.parent.mkdir(exist_ok=True)
            with INPUT.open("w",newline="",encoding="ascii") as f:
                out=csv.writer(f)
                out.writerow(["group","setting","index","pixels"])
                out.writerows(data)
        assert data==offline()
        print("Dataverse checksums, temperatures and all 10,944 images agree.")
    analyze(offline())


if __name__=="__main__":
    main()

