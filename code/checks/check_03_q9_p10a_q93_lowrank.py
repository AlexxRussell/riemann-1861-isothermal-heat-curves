import json,sys,sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def cz(e,m):
 req(all(sp.simplify(v)==0 for v in e) if isinstance(e,sp.MatrixBase) else sp.simplify(e)==0,m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 d=json.loads(raw); ct=d.get("certificate"); cs=set(d.get("cases",[]))
 if not isinstance(ct,dict) or ct.get("token")!="p10a-v3-check": return []
 rc=ct.get("run",[])
 if not isinstance(rc,list): return []
 out=[]; x,y,z=sp.symbols("x y z",real=True); X=(x,y,z)
 gr=lambda f:sp.Matrix([sp.diff(f,v) for v in X]); lp=lambda f:sum(sp.diff(f,v,2) for v in X)
 R=sp.Symbol("R",positive=True); PH=sp.Symbol("PH",real=True)
 lpc=lambda f:sp.diff(f,R,2)+sp.diff(f,R)/R+sp.diff(f,PH,2)/R**2+sp.diff(f,z,2)
 if "m4_and_helical" in rc and "m4_and_helical" in cs:
  a=sp.exp(x)+sp.exp(y)+sp.exp(z); b=sp.exp(2*x)+sp.exp(2*y)+sp.exp(sp.sqrt(5)*x)*sp.cos(y)
  cz(lp(a)-a,"m4a"); cz(lp(b)-4*b,"m4b"); ga,gb=gr(a),gr(b); V=ga.cross(gb)
  Va=lambda v:sp.Matrix([sum(V[i]*sp.diff(f,X[i]) for i in range(3)) for f in v])
  G=sp.Matrix([ga.dot(ga),ga.dot(gb),gb.dot(gb)]); VG=Va(G); V2=Va(VG); V3=Va(V2)
  pt={x:sp.Rational(1,2),y:sp.Rational(1,3),z:sp.Rational(1,4)}
  req(abs(sp.Matrix.hstack(VG,V2,V3).subs(pt).evalf(50).det())>1,"m4det")
  req(float(V.dot(V).subs(pt).evalf(30))>1e-2,"m4V")
  for f,lk in [(sp.besselj(0,R),-1),(sp.besselj(1,2*R)*sp.cos(PH-z),-5),(sp.besselj(1,3*R)*sp.sin(PH-z),-10)]:
   cz(lpc(f)-lk*f,f"h{lk}"); cz(sp.diff(f,PH)+sp.diff(f,z),f"hk{lk}")
  r2=x**2+y**2
  cz(sp.series(sp.besselj(0,R)-(1-R**2/4),R,0,4).removeO(),"j0")
  cz(sp.series(sp.besselj(1,2*R)/R-(1-R**2/2),R,0,4).removeO(),"j12")
  cz(sp.series(sp.besselj(1,3*R)/R-(sp.Rational(3,2)-sp.Rational(27,16)*R**2),R,0,4).removeO(),"j13")
  p1=1-r2/4; p2=(1-r2/2)*(x*sp.cos(z)+y*sp.sin(z)); p3=(sp.Rational(3,2)-sp.Rational(27,16)*r2)*(y*sp.cos(z)-x*sp.sin(z))
  req(sp.Matrix([gr(p).subs({x:0,y:0,z:0}).T for p in (p1,p2,p3)]).rank()==2,"hrk")
  out.append("m4_and_helical")
 if "eigen_counts" in rc and "eigen_counts" in cs:
  p=sp.cos(x)+sp.cos(y)
  for lk in (0,1,2,3,4,8): cz(lp(p*sp.exp(sp.sqrt(lk+1)*z))-lk*p*sp.exp(sp.sqrt(lk+1)*z),f"p{lk}")
  for lk in (2,3,5,7):
   for sg in (1,-1):
    for fc in (1,x*y): q=fc*sp.exp(sg*sp.sqrt(lk)*z); cz(lp(q)-lk*q,f"xy{lk}")
  tt=sp.Symbol("tt",positive=True); L=sp.Function("L")(tt)
  Dc=sp.cos(PH/2)/sp.sqrt(R); tc=sp.sqrt((R-1)**2+z**2); fc=Dc*L.subs(tt,tc)
  cz(lpc(fc)-Dc*(sp.diff(L,tt,2)+sp.diff(L,tt)/tt).subs(tt,tc),"cred")
  gc=lambda f:sp.Matrix([sp.diff(f,R),sp.diff(f,PH)/R,sp.diff(f,z)]); gD,gt=gc(Dc),gc(tc)
  cz(gD.dot(gD)-1/(4*R**3),"gD2"); cz(gt.dot(gt)-1,"gt2"); cz(gD.dot(gt)+Dc*(R-1)/(2*R*tc),"gDt")
  cz(gD.cross(gt).dot(gD.cross(gt)).subs({R:1,z:1,PH:sp.pi/2})-sp.Rational(1,4),"gcr")
  L1,L2,P1,P2,Ds,ts=sp.symbols("L1 L2 P1 P2 Ds ts",real=True)
  Lv=sp.Matrix([L1,L2]); Lp=sp.Matrix([P1,P2]); M=Lv*Lp.T+Lp*Lv.T
  G0=Ds**2*(Lp*Lp.T-M/(2*ts)); U1=sp.Rational(1,4)*(Lv*Lv.T); U2=Ds**2/(2*ts)*M
  cz((1/(4*R**3))*(Lv*Lv.T)-(Ds**2*(R-1)/(2*R*ts))*M+Ds**2*(Lp*Lp.T)-(G0+R**(-3)*U1+R**(-1)*U2),"cG")
  vv=sp.Matrix([-L2,L1]); cz(U1*vv,"U1v"); cz(U2*vv-Ds**2*(L1*P2-L2*P1)/(2*ts)*Lv,"U2v")
  u,v,w=sp.symbols("u v w",positive=True); dc=sp.Symbol("dc",real=True)
  au=u+1/u+v+w; bu=u**2+1/u**2+v**2+w**2
  gu=lambda f:sp.Matrix([u*sp.diff(f,u),v*sp.diff(f,v),w*sp.diff(f,w)])
  lpu=lambda f:sum(s*sp.diff(s*sp.diff(f,s),s) for s in (u,v,w))
  ga,gb=gu(au),gu(bu); cz(ga.dot(ga)-(bu-2),"cG11")
  cz(lpu(-dc*(au**2-bu-2))-2*(-dc*(au**2-bu-2)),"cc2")
  V=ga.cross(gb); Tu=lambda f:sum(V[i]*s*sp.diff(f,s) for i,s in enumerate((u,v,w)))/2
  g12,g22=ga.dot(gb)/2,gb.dot(gb)/4; pt={u:2,v:3,w:4}
  r1=[sp.simplify(Tu(f).subs(pt)) for f in (g12,g22)]; r2=[sp.simplify(Tu(Tu(f)).subs(pt)) for f in (g12,g22)]
  req(r1==[sp.Rational(-63,2),sp.Integer(153)] and r2==[sp.Rational(-43515,8),sp.Rational(-177219,4)],"crows")
  req(64*(r1[0]*r2[1]-r1[1]*r2[0])==142580736,"cdet")
  mu=sp.Symbol("mu")
  for d0 in (0,1,2):
   ps=sum((-mu/4)**j*R**(d0+2*j)/(sp.factorial(j)*sp.factorial(d0+j)) for j in range(6))
   cz(sp.series(sp.diff(ps,R,2)+sp.diff(ps,R)/R-d0**2*ps/R**2+mu*ps,R,0,d0+10).removeO(),f"ps{d0}")
  out.append("eigen_counts")
 return out
print(json.dumps({"closed":close_cases()}))
