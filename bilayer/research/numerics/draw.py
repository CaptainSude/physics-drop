"""Vector figures for the manuscript. Grayscale and fully embedded lettering."""
from pathlib import Path
import os
import math
from math import sin, cos, pi, exp, hypot
import numpy as np
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from common import FIG, read

FONTS=Path(os.environ.get("BELL_FONTS","/usr/share/fonts/truetype/dejavu"))
for tag, suffix in (("R",""),("B","-Bold")):
    pdfmetrics.registerFont(TTFont(tag,str(FONTS/("DejaVuSans"+suffix+".ttf"))))

WIDTH=442
def start(name, h):
    global c, H
    H = h
    c=canvas.Canvas(str(FIG/(name+".pdf")),pagesize=(WIDTH,H),invariant=1,
                    initialFontName="R",initialFontSize=9)
    c.setCreator("ReportLab")
    c.setAuthor("")
    c.setTitle(name.replace("-"," ").title())
    c.setLineCap(1)
    c.setLineJoin(1)

def done():
    c.showPage()
    c.save()

def text(x,y,s,size=8.6,bold=False,align="left",g=0):
    c.setFont("B" if bold else "R",size)
    c.setFillGray(g)
    {"left":c.drawString,"mid":c.drawCentredString,"right":c.drawRightString}[align](x,y,s)

def label(x,y,s):
    text(x,y,s,9.15,True)

def line(x1,y1,x2,y2,w=.72,g=0,dash=None):
    c.setStrokeGray(g)
    c.setLineWidth(w)
    c.setDash([] if dash is None else dash)
    c.line(x1,y1,x2,y2)
    c.setDash([])

def rect(x,y,w,h,fill=1,stroke=0,lw=.7):
    c.setLineWidth(lw)
    c.setFillGray(fill)
    c.setStrokeGray(stroke)
    c.rect(x,y,w,h,stroke=(lw>0),fill=1)

def curve(xy,w=1,g=0,dash=None,shade=None,close=False):
    p=c.beginPath()
    p.moveTo(*xy[0])
    for x,y in xy[1:]:
        p.lineTo(x,y)
    if close:
        p.close()
    if shade is not None:
        c.setFillGray(shade)
    c.setStrokeGray(g)
    c.setLineWidth(w)
    c.setDash(dash or [])
    c.drawPath(p,stroke=(w>0),fill=(shade is not None))
    c.setDash([])

def circ(x,y,r,fill=1,w=.8,g=0):
    c.setLineWidth(w)
    c.setStrokeGray(g)
    c.setFillGray(fill)
    c.circle(x,y,r,stroke=(w>0),fill=1)

def arrow(x,y,u,v,w=1,g=0,head=3.2):
    a,b=u-x,v-y
    n=hypot(a,b)
    a,b=a/n,b/n
    line(x,y,u-.45*a*head,v-.45*b*head,w,g)
    curve([(u,v),(u-head*(a+.49*b),v-head*(b-.49*a)),
           (u-head*(a-.49*b),v-head*(b+.49*a))],0,shade=g,close=True)

def tickaxis(x,y,w,h,xlim,ylim,xt,yt,xf=None,yf=None,grid=True):
    X=lambda v: x+w*(v-xlim[0])/(xlim[1]-xlim[0])
    Y=lambda v: y+h*(v-ylim[0])/(ylim[1]-ylim[0])
    for v in yt:
        b=Y(v)
        if grid and v!=ylim[0]:
            line(x,b,x+w,b,.4,.82)
        line(x-3,b,x,b,.65)
        text(x-6,b-2.7,yf(v) if yf else "%g"%v,8.1,align="right")
    line(x,y,x+w,y)
    line(x,y,x,y+h)
    for v in xt:
        a=X(v)
        line(a,y-3,a,y)
        text(a,y-13,xf(v) if xf else "%g"%v,8.1,align="mid")
    return X,Y

def intro():
    start("signal",123)
    label(1,111,"a   One rung, repulsive interaction")
    label(217,111,"b   The two possible orientations")
    line(203,0,203,119,.5,.66)
    text(1,78,"A",8.2,True)
    text(1,44,"B",8.2,True)
    for j,x in enumerate([45,101,157]):
        line(x,47,x,81,2,.52)
        for y in [47,81]:
            circ(x,y,12.2,.975,.85)
        if j==0:
            arrow(x,73,x,89,1.25,head=5)
            arrow(x,55,x,39,1.25,head=5)
        elif j==1:
            arrow(x-3.8,74,x-3.8,88,1.25,head=5)
            arrow(x+3.8,88,x+3.8,74,1.25,head=5)
        else:
            arrow(x,73,x,89,1.25,head=5)
        text(x,16,["+1","−1","0"][j],10.2,True,align="mid")
        text(x,3,["opposite","together","no vote"][j],8.0,align="mid")
    x0=329
    X=lambda z: x0+25.5*z
    Y=lambda z,x: 22+52*exp(-.5*(z-x)**2)
    grid=np.linspace(-4.1,4.1,241)
    overlap=[(X(z),Y(z,-1.32 if z>0 else 1.32)) for z in grid]
    curve([(X(grid[0]),22)]+overlap+[(X(grid[-1]),22)],0,shade=.77,close=True)
    curve([(X(z),Y(z,-1.32)) for z in grid],1.18,.14,[4,2.7])
    curve([(X(z),Y(z,1.32)) for z in grid],1.4)
    line(X(-4.18),22,X(4.18),22)
    line(x0,19,x0,82,.62,.35)
    text(x0,8,"0",8.3,align="mid")
    text(X(-1.57),87,"swapped",8.6,align="mid")
    text(X(1.57),87,"aligned",8.6,align="mid")
    text(X(4.16),8,"total vote",8.1,align="right")
    done()

def gate(x,y,s,w=32):
    rect(x-w/2,y-9,w,18)
    text(x,y-2.95,s,8.55,align="mid")

def circuit():
    start("decoder",137)
    for y,k,sigma in [(119,91,"up"),(17,45,"down")]:
        text(3,y-2.6,"|+⟩",9.2)
        text(3,k-2.6,sigma+" spin",8.25)
        line(30,y,410,y)
        line(56,k-1.2,151,k-1.2)
        line(56,k+1.2,151,k+1.2)
        line(90,y,90,k,.9)
        circ(90,y,2.6,0,0)
        gate(90,k,"swap",42)
        gate(160,k,"count",47)
        line(184,k,216,k,.8,.25)
        line(216,k,216,68,.8,.25)
        text(440,y-3,"Alice" if sigma=="up" else "Bob",8.2,True,"right")
    arrow(216,68,235,68,.9,.25)
    rect(236,57,81,22,.945)
    text(276.5,65,"total vote",8.8,True,"mid")
    arrow(276.5,57,276.5,27,.9)
    gate(276.5,17,"X if negative",81)
    text(289,38,"coin on ties",7.7,align="left")
    gate(370,119,"Z if s = −1",57)
    arrow(370,85,370,109,.9)
    text(370,73,"source sign",8.25,align="mid")
    done()

def scaling():
    start("scaling",211)
    a=read("gaussian.csv")
    b=read("chains.csv")
    for i,(x,head,key,quantity,lo,ticks) in enumerate([
            (33,"a   Bell fidelity","Phi","F_count",.5,np.arange(5,11)/10.),
            (261,"b   Achievable rate  (ebits)","I_Gauss","I_score",0,np.arange(0,6)/5.)]):
        label(1+227*i,196,head)
        X,Y=tickaxis(x,53,172,127,(0,3),(lo,1.008 if i==0 else 1.016),
                   [0,1,2,3],list(ticks),yf=lambda v:"%.1f"%v)
        def pts(rows,k):
            return [(X(float(d["x"])),Y(float(d[k]))) for d in rows if float(d["x"])<=3.]
        def sel(m):
            return [d for d in b if d["U"]=="4" and int(d["M"])==m]
        curve(pts(a,key),1.23)
        curve(pts(sel(4),quantity),1.1,.22,[3.2,2.25])
        for j,(u,v) in enumerate(pts(sel(64),quantity)):
            if j%2==0 and j:
                circ(u,v,2.45,1,.9)
        for j,(u,v) in enumerate(pts(sel(1024),quantity)):
            if j%2==1:
                circ(u,v,1.67,0,0)
        text(x+86,25,"scaled size  x",8.6,align="mid")
    line(29,6,48,6,1.1,.22,[3.2,2.25])
    text(53,3,"4 rungs",8.4)
    circ(135,6,2.45,1,.88)
    text(143,3,"64 rungs",8.4)
    circ(223,6,1.7,0,0)
    text(231,3,"1,024 rungs",8.4)
    line(318,6,339,6,1.2)
    text(345,3,"Gaussian limit",8.4)
    done()


def forecast():
    start("forecast",184)
    points=read("replica_forecast.csv")
    for i,(x,tag,y0,y1,ts) in enumerate([(36,"a   Measured single occupancy",.56,.80,
                          [.56,.62,.68,.74,.80]),
                        (264,"b   Predicted all-trial bound",1.985,2.15,[2.,2.05,2.1,2.15])]):
        label(2+227*i,170,tag)
        X,Y=tickaxis(x,33,171,120,(0,5.42),(y0,y1),[0,1,2,3,4,5],ts,yf=lambda v:"%.2f"%v)
        if i:
            line(X(0),Y(2.),X(5.42),Y(2.),.88,.15,[3,2.2])
            text(X(.13),Y(2)+6,"classical limit",7.7)
        for d in points:
            u=X(float(d["in_sample_tperp_over_t"]))
            if not i:
                y=float(d["singles"])
                lo,hi=y-.004,y+.004
            else:
                y,lo,hi=[float(d[k]) for k in ["ideal_all_floor","floor_m_minus_SE","floor_m_plus_SE"]]
            line(u,Y(lo),u,Y(hi),.8)
            for v in (lo,hi):
                line(u-2,Y(v),u+2,Y(v),.78)
            if i:
                rect(u-1.7,Y(y)-1.7,3.4,3.4,1,0,.85)
            else:
                circ(u,Y(y),1.8,0,0)
        text(x+85,3,"tunnelling ratio in each copy",8.3,align="mid")
    done()

def charge():
    start("phase",194)
    label(2,181,"a   Resolving an angle")
    label(211,181,"b   Entanglement per array  (ebits)")
    # First-harmonic mean curves. Two axis estimates on disjoint sets of m/2 bonds.
    mid, mx, rad=100,92,47
    v=np.tanh(.4)
    theta=.765
    u=mx+rad*cos(theta)
    w=mid+rad*sin(theta)
    arrow(mx-69,mid,mx+79,mid,.65,.5)
    arrow(mx,mid-69,mx,mid+68,.65,.5)
    text(mx+78,mid-11,"cos",7.9,align="mid")
    text(mx-6,mid+63,"sin",7.9,align="right")
    c.setLineWidth(.81)
    c.setStrokeGray(.33)
    c.setDash([2,2.25])
    c.circle(mx,mid,rad,stroke=1,fill=0)
    c.setDash([])
    for m,shade in [(64,.9),(1024,.65)]:
        su=rad*np.sqrt(2*(1-v*v*cos(theta)**2)/m)/v
        sv=rad*np.sqrt(2*(1-v*v*sin(theta)**2)/m)/v
        curve([(u+su*cos(t),w+sv*sin(t)) for t in np.linspace(0,2*pi,81)],.7,.28,shade=shade,close=True)
    arrow(mx,mid,u,w,1.15,0,4.6)
    curve([(mx+16*cos(t),mid+16*sin(t)) for t in np.linspace(0,theta,18)],.7,0)
    text(mx+20,mid+4.5,"θ",9)
    text(19,153,"64",8.0,True)
    line(34,155,107,143,.63,.35)
    text(19,133,"1,024",8.0,True)
    line(48,135,119,134,.63,.35)
    text(94,5,"mean transverse correlations",8.25,align="mid")
    X,Y=tickaxis(233,35,194,127,(1,12),(0,6.3),[2,4,6,8,10,12],[0,2,4,6],xf=lambda x:f"{2**x:,}")
    rows=[d for d in read("spin_dimers.csv") if d["beta_J"]=="0.8"]
    a=[(X(np.log2(float(d["m"]))),Y(float(d["upper"]))) for d in rows]
    b=[(X(np.log2(float(d["m"]))),Y(float(d["achievable"]))) for d in rows]
    curve(a+b[::-1],0,shade=.93,close=True)
    curve(a,.98,0,[3.2,2.1])
    curve(b,1.08)
    for xy in b:
        circ(*xy,1.75,0,0)
    text(239,136,"upper bound",8.0)
    line(291,134,310,90,.58,.22)
    text(424,63,"attainable",8.1,align="right")
    line(404,70,396,109,.58,.22)
    text(330,5,"exchange bonds  m",8.5,align="mid")
    done()

def witness():
    start("witness",164)
    label(2,151,"a   Two measurements of the source")
    label(229,151,"b   Tolerable sign error probability")
    X,Y=tickaxis(31,32,167,104,(0,1),(0,1),[0,.5,1],[0,.5,1],grid=False)
    # A sufficient Bell-overlap region and a stronger CHSH region.
    curve([(X(0),Y(1)),(X(1),Y(1)),(X(1),Y(0))],0,shade=.92,close=True)
    circ_line=[(X(sin(t)),Y(cos(t))) for t in np.linspace(0,pi/2,121)]
    curve(circ_line+[(X(1),Y(1))],0,shade=.74,close=True)
    line(X(0),Y(1),X(1),Y(0),.95,.19,[3.4,2.5])
    line(X(1),Y(1),X(1),Y(0),.45,.4)
    line(X(0),Y(1),X(1),Y(1),.45,.4)
    curve(circ_line,1.2)
    text(X(.15),Y(.15),"inconclusive",7.9)
    text(X(.63),Y(.89),"CHSH",8.0,True)
    text(X(.536),Y(.564),"F > ½",8.0,True,align="mid")
    circ(X(.94),Y(.90),2.25,0,0)
    text(X(.5),4,"count contrast  v",8.25,align="mid")
    c.saveState()
    c.translate(7.8,Y(.5))
    c.rotate(90)
    text(0,0,"phase contrast  u",8.2,align="mid")
    c.restoreState()
    X,Y=tickaxis(255,32,176,104,(0,3),(0,.5),[0,1,2,3],[0,.1,.2,.3,.4,.5])
    x=np.linspace(0.,3,151)
    v=np.array([math.erf(a/np.sqrt(2)) for a in x])
    r=(1-np.sqrt(1-v*v))*.5
    curve([(X(a),Y(b)) for a,b in zip(x,.5*v)],1,.19,[3.4,2.5])
    curve([(X(a),Y(b)) for a,b in zip(x,r)],1.2)
    text(X(.46),Y(.395),"F > ½",8.0,True)
    line(X(.82),Y(.386),X(1.04),Y(.353),.55)
    text(X(2),Y(.125),"CHSH",8.0,True)
    line(X(2),Y(.16),X(1.82),Y(.294),.55)
    text(X(1.5),4,"scaled size  x",8.25,align="mid")
    done()



def snapshots():
    from images import offline, group_images, MASK
    start("snapshots",199)
    pairs=read("image_pairs.csv")
    tags=list(group_images(offline(),"cold"))
    label(1,187,"a   Four recorded images")
    label(158,187,"b   Two ways to compare shots")
    line(142,6,142,196,.45,.72)
    # First two images from each of two different experimental settings.
    for j,(a,title,desc) in enumerate([(tags[1],"Up spin","D = 28  differences"),
                                      (tags[0],"Single occupancy","R = 19  nonsingles")]):
        y=168-86*j
        text(65,y,title,8.55,True,"mid")
        for h in range(2):
            for (i,k),bit in zip(np.argwhere(MASK),a[h]):
                x0=33+64*h+(k-5.5)*5.26
                y0=y-30-(i-5.5)*5.26
                if bit:
                    circ(x0,y0,1.98,.04,0)
                else:
                    circ(x0,y0,1.85,1,.53,.48)
        text(65,y-65,desc,8.45,align="mid")

    for j,(group,r) in enumerate([("cold",27),("hot",30)]):
        base=110-81*j
        X,Y=tickaxis(188,base,244,64,(0,80),(0,11.45),
                     ([0,20,40,60,80] if j else []),[0,5,10])
        for kind,gray,fill in [("singles",.36,.78),("up",.02,None)]:
            ds=[100*float(v["probability"]) for v in pairs
                if v["group"]==group and v["setting"]==kind]
            points=[(X(0),Y(0))]
            for i in range(81):
                points.extend([(X(max(i-.5,0)),Y(ds[i])),(X(min(i+.5,80)),Y(ds[i]))])
            points.append((X(80),Y(0)))
            curve(points,.86 if fill else 1.,gray,shade=fill)
        line(X(r+.5),Y(0),X(r+.5),Y(10.9),.8,.25,[2.2,2])
        text(X(r+.5)+4.5,Y(9.4),"r = "+str(r),7.5,g=.24)
        text(X(74),Y(8.55),"Colder" if not j else "Warmer",8.25,True,"right")
        text(X(8 if not j else 10),Y(7.45 if not j else 5.85),"R",8.5,True,"mid",.2)
        text(X(48),Y(6.6 if not j else 7.6),"D",8.5,True)
        line(X(0),Y(0),X(0),Y(11.45))
    text(310,2,"count per pair of images",8.45,align="mid")
    c.saveState()
    c.translate(158,102)
    c.rotate(90)
    text(0,0,"fraction of pairs  (%)",8.5,align="mid")
    c.restoreState()
    done()



if __name__=="__main__":
    intro()
    circuit()
    scaling()
    forecast()
    snapshots()
    witness()
    charge()
