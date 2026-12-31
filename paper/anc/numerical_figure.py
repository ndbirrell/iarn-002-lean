"""Render the numerical comparison using stored tabulations. No fitting."""
from pathlib import Path
import csv, math
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
fonts=Path(reportlab.__file__).parent/'fonts'
for f,s in [('Vera','Vera.ttf'),('VeraBold','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(f,str(fonts/s)))
base=Path(__file__).parent
with (base/'cyclic.csv').open() as fp:
    data=list(csv.DictReader(fp))
def get(rule,key):
    return [(float(r['e']),float(r[key])) for r in data if r['model']==rule]
cap=get("cap","score")
mean=get("mean","score")
weights=get("mean","cost_t4")
c=Canvas(str(base/"numerical.pdf"),pagesize=(510,181),invariant=1,initialFontName="Vera")
c.setTitle("Cyclic strategies at penalty 1/5")
ink='#152F41';slate='#344857';teal='#006C6A';ochre='#AC4218';grid='#C8D3D8'
def line(x,y,u,v,col,w=.6,dash=()):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.setDash(dash);c.line(x,y,u,v)
def text(x,y,s,col=ink,pos=0,size=7.8,bold=False):
    c.setFillColor(HexColor(col));c.setFont('VeraBold' if bold else 'Vera',size)
    (c.drawString,c.drawCentredString,c.drawRightString)[pos](x,y,s)
def mark(x,y,col,sz=1.8):
    c.setFillColor(HexColor(col));c.setStrokeColor(HexColor("#FFFFFF"))
    c.setLineWidth(.48);c.setDash([]);c.circle(x,y,sz,stroke=1,fill=1)
star=(2-math.sqrt(3))/4
alpha=21*math.sqrt(2)/76
coeff=.8*alpha/(alpha+.6)
def R(x):return (1+math.sqrt((1+8*x*(1-x))/3))/2
def g(x):return max(0,math.sqrt(2*(1-x))-1-math.sqrt(2*x))**2/15
for j in range(3):
    l=170*j+[29,24,26][j];r=170*j+163
    lo,hi=[(.776,.798),(0,12),(-1.3,.4)][j]
    right=[.007,star,star][j]
    X=lambda x:l+(r-l)*x/right
    Y=lambda y:30+101*(y-lo)/(hi-lo)
    text(j*170+3,168,'('+('abc'[j])+')',ink,0,9.3,True)
    text(j*170+22,168,["Fixed benchmark","Score gap × 10³","Omitted excess × 10³"][j],ink,0,8.5,True)
    for y in [[.777,.782,.787,.792,.797],[0,3,6,9,12],[-1.2,-.8,-.4,0,.4]][j]:
        line(l,Y(y),r,Y(y),grid,.45)
        s=f"{y:.3f}" if not j else f"{y:g}"
        text(l-3,Y(y)-2.5,s,slate,2,7.3)
    line(l,Y(hi),l,30,slate);line(l,30,r,30,slate)
    for v in ([0,.2,.4,.6] if not j else [0,1,2,3,4,5,6]):
        x=X(v/100);line(x,30,x,27,slate)
        text(x,18,f"{v:g}",slate,1)
    text((l+r)/2,4,"Leakage (%)",slate,1,8.1)
    def curve(seq,col,d=(),w=1.32):
        path=c.beginPath()
        for i,(u,v) in enumerate(seq):
            if u>right+1e-14:break
            (path.lineTo if i else path.moveTo)(X(u),Y(v))
        c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.setDash(d);c.drawPath(path)
    def key(x,y,name,col,d=()):
        line(x,y+2.7,x+13,y+2.7,col,1.25,d)
        text(x+16,y,name,col,0,7.5)
    if j==0:
        key(l,154,"Four",ink);key(l+52,154,"Ideal qubit",slate,[3,2])
        key(l,142,"Capped",teal);key(l+52,142,"Fixed code",ochre,[5,2])
        curve([(x,R(x)) for x,_ in cap],ink)
        line(l,Y(R(0)),r,Y(R(0)),slate,.87,[3,2])
        curve(cap,teal)
        # Add the fixed-binary comparison curve.
        c.saveState();clip=c.beginPath();clip.rect(l,30,r-l,101);c.clipPath(clip,stroke=0)
        curve([(x,R(x)-g(x)) for x,_ in cap],ochre,[5,2])
        c.restoreState()
        mark(X(.00548124325),Y(R(0)),ochre,2.1)
        mark(X(.00278096356),Y(R(0)),teal,2.1)
    if j==1:
        key(l-7,154,"Mean",teal);key(l+51,154,"Fixed code",ochre,[5,2])
        key(l-7,142,"Quadratic",ink,[2,2]);mark(l+58,144,ochre,2.0)
        text(l+66,142,"Capped",ochre,0,7.5)
        curve([(x,1000*g(x)) for x,_ in mean],ochre,[5,2])
        curve([(x,1000*coeff*(star-x)**2) for x,_ in mean],ink,[2,2],1.)
        curve([(x,1000*(R(x)-s)) for x,s in mean],teal)
        for x,s in cap:
            if x in [.001,.005,.01,.02,.03,.04,.05,.06]:
                mark(X(x),Y(1000*(R(x)-s)),ochre,1.82)
    if j==2:
        key(l-1,154,"Mean rule",teal)
        key(l-1,142,"Equal allocation",slate,[3,2])
        line(l,Y(0),r,Y(0),slate,.87,[3,2])
        curve([(x,1000*(t-x)) for x,t in weights],teal)
        x=X(.04084819342);y=Y(0)
        line(x,y,x+7,y-14,ochre,.65);mark(x,y,ochre,2.05)
        text(x+7,y-23,"4.08%",ochre,1,7.7,True)
        text(r-5,Y(-1.06),"Less on omitted input",slate,2,7.25)
c.showPage();c.save()
