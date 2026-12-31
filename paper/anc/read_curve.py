"""Tabulate the visible Fig. 2 line, not raw or SDP data.
Optional: python read_curve.py PATH_TO_2208.07887v2.pdf [--save]
Source: https://arxiv.org/pdf/2208.07887v2 , page 3.
Requires pdfplumber. Only the few comparison marks are written.
"""
from pathlib import Path
import sys, csv, hashlib
import pdfplumber
import numpy as np
source=Path(sys.argv[1])
digest=hashlib.sha256(source.read_bytes()).hexdigest()
print("SHA256",digest)
with pdfplumber.open(source) as paper:
    page=paper.pages[2]
    # Horizontal and vertical major ticks (point lengths 2.14).
    l=[p for p in page.lines if p["x0"]>362 and p["top"]<171]
    y=sorted(set(round(g["top"],6) for g in l if 2.<g["width"]<2.3 and g["x0"]<364))
    x=sorted(set(round(g["x0"],6) for g in l if 2.<g["height"]<2.3 and g["top"]>165))
    assert len(y)==5 and len(x)==6
    absy=np.linspace(.805,.785,len(y))
    absx=np.linspace(0,.01,len(x))
    fy=np.poly1d(np.polyfit(y,absy,1))
    fx=np.poly1d(np.polyfit(x,absx,1))
    print("calibration",fx.coeffs,fy.coeffs)
    print("residual",max(abs(fx(x)-absx)),max(abs(fy(y)-absy)))
    curve,=[p for p in page.curves if p["width"]>100 and len(p["pts"])==35]
    assert all(z[0] in ("m","l") for z in curve["path"])
    u,v=np.array(curve["pts"]).T
    px,py=fx(u),fy(v)
    # Local graphical comparison only, limited to visible points.
    landmarks=[0,.0001,.0005,.001,.002,.003,.005,.0075,.01]
    rows=[]
    for e in landmarks:
        i=np.argmin(abs(px-e))
        assert abs(px[i]-e)<2e-7
        rows.append((e,round(px[i],10),round(py[i],7)))
    print(rows)
    print("stroke",curve.get("linewidth"),"in plot units before transformation")
    print("horizontal dashed lines",[fy(g["top"]) for g in l if g["width"]>225])
    print("ideal crossing by linear interpolation",np.interp(.5+.5/np.sqrt(3),py,px))
    if "--save" in sys.argv:
        with Path(__file__).with_name("comparison_points.csv").open("w",newline="") as out:
            writer=csv.writer(out,lineterminator="\n")
            writer.writerow(["e","pdf_x","pdf_y"])
            writer.writerows(rows)
