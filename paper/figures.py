"""Rebuild the two mathematical vector figures. Requires ReportLab."""
from math import sqrt, exp
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor, Color, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab

BASE = Path(__file__).resolve().parent
fonts = Path(reportlab.__file__).resolve().parent/"fonts"
for tag, file in [("Sans", "Vera.ttf"), ("Bold","VeraBd.ttf")]:
    pdfmetrics.registerFont(TTFont(tag, fonts/file))
ink, muted, grid, axis = [HexColor(c) for c in ("#183854","#49687A","#DAE5E8","#8FAAB3")]
colors = [HexColor(c) for c in ("#AF5325","#154B78","#007E73")]
W, HT = 452,194


def make(name,title):
    c = canvas.Canvas(str(BASE/(name+".pdf")),pagesize=(W,HT),invariant=1)
    c.setTitle(title)
    c.setAuthor("Alexander J. D. Russell")
    c.setCreator("Mathematical figures")
    c.setLineCap(1)
    c.setLineJoin(1)
    return c


def text(c,x,y,s,style="Sans",size=7.2,color=ink,anchor="l"):
    c.setFillColor(color)
    c.setFont(style,size)
    {"l":c.drawString,"m":c.drawCentredString,"r":c.drawRightString}[anchor](x,y,s)


def path(c, xy, color=ink, w=1, fill=None, dash=()):
    pts=iter(xy)
    p=c.beginPath()
    p.moveTo(*next(pts))
    for q in pts:
        p.lineTo(*q)
    c.setDash(list(dash))
    c.setStrokeColor(color)
    c.setLineWidth(w)
    if fill:
        p.close()
        c.setFillColor(fill)
    c.drawPath(p,stroke=1,fill=int(fill is not None))
    c.setDash([])


def dot(c,x,y,col,rad=2.45):
    c.setLineWidth(0.8)
    c.setStrokeColor(white)
    c.setFillColor(col)
    c.circle(x,y,rad,stroke=1,fill=1)


def header(c,left,right):
    for x,i,title in [(3,"A",left),(234,"B",right)]:
        text(c,x,181,i,"Bold",9,colors[2])
        text(c,x+15,181,title,"Bold",9,ink)
        path(c,[(x,174),(x+213,174)],axis,0.5)


def legend(c,labs,letter="s"):
    for x,col,lab in zip([100,195,290],colors,labs,strict=True):
        path(c,[(x,7.8),(x+20,7.8)],col,1.6)
        dot(c,x+10,7.8,col,2.2)
        text(c,x+27,5.1,f"{letter} = {lab}","Sans",7.5,ink)


def frame(c,box,domain,xt,yt,xlab,ylab):
    l,b,r,t=box
    xm,ym,xM,yM=domain
    def tr(x,y):
        return l+(r-l)*(x-xm)/(xM-xm), b+(t-b)*(y-ym)/(yM-ym)
    def label(x):
        return f"{x:g}".replace("-","−")
    for x in xt:
        xx=tr(x,ym)[0]
        path(c,[(xx,b),(xx,t)],grid,0.48)
        text(c,xx,b-10,label(x),size=6.7,color=muted,anchor="m")
    for y in yt:
        yy=tr(xm,y)[1]
        path(c,[(l,yy),(r,yy)],grid,0.48)
        text(c,l-6,yy-2.4,label(y),size=6.7,color=muted,anchor="r")
    path(c,[(l,t),(l,b),(r,b)],axis,0.65)
    text(c,r+5,b-3,xlab,"Times-Italic",10)
    text(c,l-23,t+1,ylab,"Times-Italic",10,anchor="r")
    return tr


def grid_values(a,b,n):
    return [a+(b-a)*i/n for i in range(n+1)]


def unit_slice(r,s):
    # Real incidence curve, imaginary second coordinate cancelled.
    u=(1-r-r**3/3-s*r)/(1+r*r)
    return -1+r-r**3/3-s*r+u*(1-r*r), -1+r*r+s+2*r*u


def scale(r,s):
    return 1+2*(1-r-r**3/3)**2/s**2


def fibres():
    c=make("fibres","Three fibres and the scale along each")
    header(c,"Isothermal curves in the xz-plane","Gradient scale along a curve")
    t1=frame(c,(37,37,199,164),(-.58,-.5,.58,.41),[-.4,-.2,0,.2,.4],[-.4,-.2,0,.2,.4],"x","z")
    t2=frame(c,(260,37,427,164),(-.14,1.9,.14,4.8),[-.12,-.06,0,.06,.12],[2,2.5,3,3.5,4,4.5],"","")
    c.setFont("Symbol",10)
    c.drawString(433,34,"τ")
    c.drawString(245,164,"Λ")
    for r in [-.135,-.09,-.045,0,.045,.09,.135]:
        path(c,[t1(*unit_slice(r,s)) for s in [.85,1.15]],axis,.55,dash=(1.1,1.4))
    ps=grid_values(-.135,.135,191)
    for s,col in zip([.85,1,1.15],colors,strict=True):
        path(c,[t1(*unit_slice(r,s)) for r in ps],col,1.7)
        path(c,[t2(r,scale(r,s)) for r in ps],col,1.7)
        dot(c,*t1(*unit_slice(0,s)),col)
        dot(c,*t2(0,scale(0,s)),col)
    legend(c,["0.85","1.00","1.15"])
    c.showPage()
    c.save()


def curve(r,s):
    return r*r-r,r*sqrt(1-(r-1)**2),s-r


def temp(t,s):
    return exp(-s*s/(8*t))/sqrt(t)


def cone():
    c=make("cone","Three curves on the surface H = 1 and their temperatures")
    header(c,"Isothermal curves on H = 1","Temperature over time")
    def view(x,y,z):
        return 96+96*x+64*(y-1),99-26*x+31*(y-1)+90*z
    rs=grid_values(.50,1.48,160)
    for s in [.70,.80,.90,1.00,1.10,1.20,1.30]:
        path(c,[view(*curve(r,s)) for r in rs],grid,.48)
    for r in grid_values(.50,1.48,13):
        path(c,[view(*curve(r,s)) for s in [.70,1.30]],grid,.48)
    # Axis directions under the same affine projection.
    x0,y0=24,53
    for dx,dy,name in [(18,-4.875,"x"),(12,5.81,"y"),(0,17,"z")]:
        path(c,[(x0,y0),(x0+dx,y0+dy)],muted,.72)
        text(c,x0+dx+(0 if dx else -3),y0+dy+(2 if dy>0 else -7),name,
             "Times-Italic",9,muted)
    tx=frame(c,(260,37,427,164),(0,0,.85,1.75),[0,.2,.4,.6,.8],[0,.4,.8,1.2,1.6],"t","u")
    for s,col in zip([.75,1,1.25],colors,strict=True):
        path(c,[view(*curve(r,s)) for r in rs],col,1.8)
        dot(c,*view(*curve(1,s)),col)
        path(c,[tx(t,temp(t,s)) for t in grid_values(.002,.85,301)],col,1.8)
        t=s*s/4
        dot(c,*tx(t,temp(t,s)),col)
    legend(c,["0.75","1.00","1.25"])
    c.showPage()
    c.save()


if __name__ == "__main__":
    fibres()
    cone()
