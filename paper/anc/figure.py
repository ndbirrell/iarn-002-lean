"""Vector figure for the PRA manuscript. Run with Python 3 and ReportLab."""
from pathlib import Path
from math import sqrt
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
fonts=Path(reportlab.__file__).parent/'fonts'
pdfmetrics.registerFont(TTFont('Vera',str(fonts/'Vera.ttf')))
pdfmetrics.registerFont(TTFont('VeraBold',str(fonts/'VeraBd.ttf')))

c=Canvas(str(Path(__file__).with_name("bounds.pdf")),pagesize=(510,149),invariant=1,initialFontName="Vera")
c.setTitle('Optimal binary bias, constrained exclusion loss, and optimized gap coefficient')
ink='#152F41'
slate='#344857'
aqua='#006C6A'
ochre='#AC4218'
grid='#C8D3D8'
def line(x,y,u,v,color=slate,w=.55,dash=None):
    c.setStrokeColor(HexColor(color)); c.setLineWidth(w); c.setDash(dash or [])
    c.line(x,y,u,v)
def label(x,y,txt,sz=8.3,col=slate,pos=0,font='Vera'):
    c.setFont(font,sz); c.setFillColor(HexColor(col))
    (c.drawString,c.drawCentredString,c.drawRightString)[pos](x,y,txt)
def point(x,y,col):
    c.setFillColor(HexColor(col)); c.circle(x,y,2.35,stroke=0,fill=1)

e0=(2-sqrt(3))/4
alpha=21*sqrt(2)/76
for j in range(3):
    x0=170*j+24
    x1=170*j+160
    y0=31
    y1=123
    l,h=((.5,1),(0,.06),(0,1))[j]
    xmax=(.5,.08,.25)[j]
    X=lambda u:x0+(x1-x0)*u/xmax
    Y=lambda v:y0+(y1-y0)*(v-l)/(h-l)
    label(x0-21,136,'('+('abc'[j])+')',9.6,ink,0,'VeraBold')
    label(x0-4,136,('Maximum mean bias','Loss at maximum bias','Quadratic gap coefficient')[j],8.5,ink,0,'VeraBold')
    for i in range((6,4,6)[j]):
        val=l+(h-l)*i/(5,3,5)[j]
        line(x0,Y(val),x1,Y(val),grid,.42)
        label(x0-4,Y(val)-2.6,(f'{val:.2f}' if j==1 else f'{val:.1f}') if val else '0',8.05,slate,2)
    for i in range((6,5,6)[j]):
        val=xmax*i/(5,4,5)[j]
        line(X(val),y0-2.8,X(val),y0)
        label(X(val),y0-12,(f'{val:.1f}' if not j else f'{val:.2f}') if i else '0',8,slate,1)
    line(x0,y0,x0,y1); line(x0,y0,x1,y0)
    label((x0+x1)/2,4.3,'Leakage budget' if j<2 else 'Exclusion penalty',8.8,ink,1)
    if j==1:
        line(X(e0),y0,X(e0),Y(.032),ochre,.8,[2,2])
        label(X(e0)-2,Y(.033)+3,'6.70%',8.4,ochre,1)
    if j==2:
        line(x0,y0,x1,y1,ochre,1.15,[3.2,2.4])
        label(x0+4,Y(.88),'Fixed binary',8.1,ochre)
        label(x0+4,Y(.88)-9,'optimum',8.1,ochre)
        label(x1-3,Y(.125),'Reoptimized',8.2,aqua,2)
    points=c.beginPath()
    for i in range(501):
        u=xmax*(i/500)**(2 if j==1 else 1)
        v=(sqrt((1+8*u*(1-u))/3),max(0,sqrt(2*(1-u))-1-sqrt(2*u))**2/3,4*u*alpha/(alpha+3*u))[j]
        (points.moveTo if not i else points.lineTo)(X(u),Y(v))
    c.setDash([]); c.setStrokeColor(HexColor(aqua)); c.setLineWidth(1.5)
    c.drawPath(points,stroke=1,fill=0)
    if j==1:point(X(e0),Y(0),ochre)
    if j==2:point(X(.2),Y(.8*alpha/(alpha+.6)),ink)
c.showPage()
c.save()
