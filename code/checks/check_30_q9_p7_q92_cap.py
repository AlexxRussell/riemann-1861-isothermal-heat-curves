import json,sys
import sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 d=json.loads(raw); ct=d.get("certificate"); cs=set(d.get("cases",[]))
 if not isinstance(ct,dict) or ct.get("token")!="p7-v6-check": return []
 rc=ct.get("run",[])
 if not isinstance(rc,list): return []
 out=[]; S=sp.simplify
 if "mloc1_mglob2_example" in rc and "mloc1_mglob2_example" in cs:
  X,Y,t,dl=sp.symbols("X Y t dl",real=True)
  d0=sp.sqrt(13)/2; eps=sp.Rational(1,100)
  a=sp.exp(X)*sp.cos(Y); b0=sp.exp(2*X)*sp.sin(Y); b1=sp.exp(d0*X)*sp.sin(Y/2); b=b0+eps*b1
  lap2=lambda f:f.diff(X,2)+f.diff(Y,2)
  req(S(lap2(a))==0 and S(lap2(b)-3*b)==0,"eig")
  u=a+sp.exp(3*t)*b; req(S(u.diff(t)-lap2(u))==0,"heat")
  req(sp.pi<4 and sp.Rational(3,2)*sp.pi>4,"ball")
  for Yv in (0,2*sp.pi): req(a.subs({X:0,Y:Yv})==1 and b.subs({X:0,Y:Yv})==0,"fib")
  gb1=S((b.diff(X)**2+b.diff(Y)**2).subs({X:0,Y:0}))
  gb2=S((b.diff(X)**2+b.diff(Y)**2).subs({X:0,Y:2*sp.pi}))
  req(gb1==sp.Rational(40401,40000) and gb2==sp.Rational(39601,40000) and gb1!=gb2,"jump")
  det0=S(a.diff(X)*b0.diff(Y)-a.diff(Y)*b0.diff(X))
  det1=S(a.diff(X)*b1.diff(Y)-a.diff(Y)*b1.diff(X))
  det_ab=S(a.diff(X)*b.diff(Y)-a.diff(Y)*b.diff(X))
  req(S(det_ab-(det0+eps*det1))==0 and S(det0/sp.exp(3*X)-(1+sp.sin(Y)**2))==0,"det")
  rem=sp.Rational(1,2)*sp.cos(Y)*sp.cos(Y/2)+d0*sp.sin(Y)*sp.sin(Y/2)
  req(S(det1/sp.exp((1+d0)*X)-rem)==0 and d0>sp.Rational(3,2) and d0<2,"rem")
  req(sp.Rational(1,2)+d0<sp.Rational(5,2) and sp.exp(4*(2-d0))<sp.exp(2) and sp.exp(2)<9 and 1-eps*sp.Rational(5,2)*9==sp.Rational(31,40),"bnd")
  s=sp.Symbol("s",real=True)
  req(S(sp.sin(Y)+eps*sp.cos(Y)**(2-d0)*sp.sin(Y/2)-sp.sin(Y/2)*(2*sp.cos(Y/2)+eps*sp.cos(Y)**(2-d0)))==0,"fac0")
  req(S(sp.sin(2*sp.pi+s)+eps*sp.cos(2*sp.pi+s)**(2-d0)*sp.sin(sp.pi+s/2)-sp.sin(s/2)*(2*sp.cos(s/2)-eps*sp.cos(s)**(2-d0)))==0,"fac2")
  req(sp.pi-4>-sp.pi/2 and sp.pi+4<sp.Rational(5,2)*sp.pi and 4-sp.pi<sp.pi/2,"intv")
  req(a.subs({X:0,Y:sp.pi})==-1 and b.subs({X:0,Y:sp.pi})==eps,"negfib")
  b_neg=-sp.sin(dl)/sp.cos(dl)**2+eps*sp.cos(dl/2)/sp.cos(dl)**d0
  req(S(b_neg.diff(dl)-(-(1+sp.sin(dl)**2)/sp.cos(dl)**3+eps*(-sp.Rational(1,2)*sp.sin(dl/2)*sp.cos(dl)+d0*sp.cos(dl/2)*sp.sin(dl))/sp.cos(dl)**(d0+1)))==0,"bneg_d")
  req(1-eps*sp.Rational(5,2)==sp.Rational(39,40),"bneg_bnd")
  out.append("mloc1_mglob2_example")
 if "witnesses_q92" in rc and "witnesses_q92" in cs:
  X,Y,Z,t,a0,u0=sp.symbols("X Y Z t a0 u0",real=True)
  gr=lambda f:sp.Matrix([f.diff(v) for v in (X,Y,Z)])
  lp=lambda f:sum(f.diff(v,2) for v in (X,Y,Z))
  xs,ys=X**2+Y**2+Z**2,(Y-a0)**2+Z**2; us=xs**2+20*t*xs+60*t**2+ys+4*t
  req(S(us.diff(t)-lp(us))==0,"S_heat")
  req(all(S(e)==0 for e in gr(us).cross(gr(us.diff(t)))+20*gr(xs).cross(gr(ys))),"S_jac")
  xd,yd=u0*X**2-Z**2,Y**2-Z**2
  DGd=4*sp.Matrix([[1+u0,1],[1,2]]); req(S(DGd.det()-16*(2*u0+1))==0,"def6_det")
  req(S(gr(xd).dot(gr(xd))-4*(u0*xd+(1+u0)*Z**2))==0 and S(gr(xd).dot(gr(yd))-4*Z**2)==0 and S(gr(yd).dot(gr(yd))-4*(yd+2*Z**2))==0,"def6_G")
  x1,y1=X**2-2*Z**2,Y**2+Z**2
  req(S(gr(x1).dot(gr(x1))-4*(x1+6*Z**2))==0 and S(gr(x1).dot(gr(y1))+8*Z**2)==0 and S(gr(y1).dot(gr(y1))-4*y1)==0,"ind1_G")
  req(sp.Matrix([[24,-8],[-8,0]]).det()==-64,"ind1_det")
  xi,yi=-2*X**2-Z**2,Y**2-Z**2
  ui=xi**2+xi*yi+yi+t*(-28*xi-6*yi)+84*t**2
  req(S(ui.diff(t)-lp(ui))==0,"ind6_heat")
  req(S(gr(xi).dot(gr(xi))-4*(-2*xi-Z**2))==0 and S(gr(xi).dot(gr(yi))-4*Z**2)==0 and S(gr(yi).dot(gr(yi))-4*(yi+2*Z**2))==0,"ind6_G")
  req((4*sp.Matrix([[-1,1],[1,2]])).det()==-48,"ind6_det")
  rho=sp.sqrt(X**2+Y**2); u2b=sp.exp(t)*sp.besseli(0,rho)+sp.atan(Y/Z)
  req(S(u2b.diff(t)-lp(u2b))==0,"c2b_heat")
  h3=sp.cosh(Z)/rho; req(sp.cosh(1)>sp.Rational(3,2) and S(h3.subs({X:sp.cosh(1),Y:0,Z:1})-1)==0,"h3_ball")
  req(S(h3.diff(X).subs({X:sp.cosh(1),Y:0,Z:1})+1/sp.cosh(1))==0,"h3_cross")
  out.append("witnesses_q92")
 return out
print(json.dumps({"closed":close_cases()}))
