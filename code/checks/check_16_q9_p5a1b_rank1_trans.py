import json,sys
import sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 data=json.loads(raw)
 cert,cases=data.get("certificate"),set(data.get("cases",[]))
 if not isinstance(cert,dict) or cert.get("token")!="p5a1b-v4-check": return []
 rc=cert.get("run",[])
 if not isinstance(rc,list): return []
 out=[]; S=sp.simplify; E=sp.expand
 if "plane_sphere" in rc and "plane_sphere" in cases:
  r,t,eta,mu,l1,l2=sp.symbols("r t eta mu l1 l2",positive=True)
  hv=sp.Symbol("hv",real=True)
  for nm,g,cm,pr,U0 in [("pl",0,1,-eta*r**2/2,sp.exp(t+r)),("sp",2/r,r**(-2),-eta*sp.log(r),sp.exp(t)*sp.sinh(r)/r)]:
   req(S(pr.diff(r,2)+g*pr.diff(r)+cm*eta)==0,nm+"p")
   req(S(U0.diff(t)-U0.diff(r,2)-g*U0.diff(r))==0,nm+"U")
   u=U0+pr+hv; j=S(u.diff(r)*u.diff(t,hv)-u.diff(hv)*u.diff(t,r))
   req(S(j+U0.diff(t,r))==0,nm+"j")
  a1,a2=sp.sqrt(l1-mu),sp.sqrt(l2)
  up=sp.exp(l2*t+a2*r)+sp.exp(l1*t)*sp.cosh(a1*r)*hv
  req(S(up.diff(r)*up.diff(t,hv)-up.diff(hv)*up.diff(t,r)-a2*(l1-l2)*sp.exp(a2*r+(l1+l2)*t)*sp.cosh(a1*r))==0,"plm")
  k=sp.Symbol("k",positive=True); Us=sp.sinh(k*r)/r
  req(S(Us.diff(r,2)+2*Us.diff(r)/r-k**2*Us)==0,"spU")
  out.append("plane_sphere")
 if "cylinder_2a" in rc and "cylinder_2a" in cases:
  r,th,z,t=sp.symbols("r th z t",positive=True)
  m1,m2,e1,e2,k1,k2,h=sp.symbols("m1 m2 e1 e2 k1 k2 h",real=True)
  lc=lambda q:q.diff(r,2)+q.diff(r)/r+q.diff(th,2)/r**2+q.diff(z,2)
  U,V,hg=sp.Function("U")(r,t),sp.Function("V")(r,t),sp.Function("h")(th,z)
  rs=S((U+V*hg).diff(t)-lc(U+V*hg)).subs({hg.diff(th,2):m1*hg+e1,hg.diff(z,2):m2*hg+e2})
  ex=U.diff(t)-U.diff(r,2)-U.diff(r)/r-(e1/r**2+e2)*V+hg*(V.diff(t)-V.diff(r,2)-V.diff(r)/r-(m1/r**2+m2)*V)
  req(S(rs-ex)==0,"pde")
  req(S((hg.diff(th)**2-m1*hg**2-2*e1*hg).diff(th).subs(hg.diff(th,2),m1*hg+e1))==0,"g1")
  req(S((hg.diff(z)**2-m2*hg**2-2*e2*hg).diff(z).subs(hg.diff(z,2),m2*hg+e2))==0,"g2")
  wp=sp.Poly(E((m1*h+e1)*(m2*h**2+2*e2*h+k2)-(m2*h+e2)*(m1*h**2+2*e1*h+k1)),h)
  req(S(wp.coeff_monomial(h**3))==0 and S(wp.coeff_monomial(h**2)-(m1*e2-m2*e1))==0 and S(wp.coeff_monomial(h)-(m1*k2-m2*k1))==0 and S(wp.coeff_monomial(1)-(e1*k2-e2*k1))==0,"wav")
  h0=e1*th**2/2+e2*z**2/2+th*z; um=h0-e1*sp.log(r)**2/2+e2*t+sp.besseli(0,r)*sp.exp(t)
  hv=sp.Symbol("hv",real=True); ur=hv-e1*sp.log(r)**2/2+e2*t+sp.besseli(0,r)*sp.exp(t)
  req(S(um.diff(t)-lc(um))==0 and S(ur.diff(r)*ur.diff(t,hv)-ur.diff(hv)*ur.diff(t,r)+sp.exp(t)*sp.besseli(1,r))==0,"um0")
  out.append("cylinder_2a")
 if "cylinder_2b" in rc and "cylinder_2b" in cases:
  s,g,r,mu,P0,k,kap,c0,al,th,th0,Z0,qq,T=sp.symbols("s g r mu P0 k kap c0 al th th0 Z0 qq T")
  p,m,F2,t0,t1,K=sp.Function("p")(s),sp.Function("m")(s),sp.Function("F2")(s),sp.Function("t0")(s),sp.Function("t1")(s),sp.Function("K")(r)
  pl=sp.Poly(E(p*((F2+g)*(p.diff(s)*g+t0.diff(s))-F2.diff(s)*(p*g+t0)-(p*g+t0)/p*((2*m-p.diff(s))*g+(2*t1-t0.diff(s))))),g)
  req(S(pl.coeff_monomial(g**2)-2*(-m+p.diff(s))*p)==0,"c2")
  c1=sp.factor(pl.coeff_monomial(g).subs(m,p.diff(s))); c0p=sp.factor(pl.coeff_monomial(1).subs(m,p.diff(s)))
  req(S(t0*c1-p*c0p-(F2*p-t0)*(-p*t0.diff(s)+t0*p.diff(s)))==0,"el")
  t1b=S(sp.solve(c1.subs(t0,F2*p),t1)[0])
  req(S(c0p.subs({t0:F2*p,t1:t1b}))==0 and S((2*p.diff(s)-p.diff(s))*g+2*t1b-(F2*p).diff(s)-(g+F2)*p.diff(s))==0,"1bC")
  H1b=K/(r**2+p); e1b=sp.Poly(E(sp.together(H1b.diff(r,2)+H1b.diff(r)/r-mu*H1b).as_numer_denom()[0]),p)
  p2,p1,p0=[e1b.coeff_monomial(p**d) for d in (2,1,0)]
  req(S(2*r**2*p2-p1-4*r*(r*K.diff(r)+K))==0 and S(r**4*p2-p0-4*r**3*(r*K.diff(r)-K))==0,"1bK")
  fa=s*(k-kap*r**2)*(P0*s**2-r**2)/(r**2*(r**2+P0*s**2))
  Ha=K/(r**2+P0*s**2); ea=sp.Poly(E(sp.together(Ha.diff(r,2)+Ha.diff(r)/r-mu*Ha+(fa*Ha).diff(s)).as_numer_denom()[0]),s)
  q4,q2,q0=[ea.coeff_monomial(s**d) for d in (4,2,0)]
  req(S(q4/P0**2-q0/r**4-4*(r*K.diff(r)-K))==0,"1aK")
  req(S(q4.subs(K,c0*r).doit()+P0**2*c0*r*(k-kap*r**2+mu*r**2-1))==0 and S(q2.subs(K,c0*r).doit()-2*P0*c0*r**3*(3*k-3*kap*r**2-mu*r**2-3))==0,"1ap")
  rp,thp,Zp,tp=sp.symbols("rp thp Zp tp",positive=True)
  ss=(Zp-Z0)/(al*sp.sin(thp-th0)); cs=2*al**2*ss/(rp**2+al**2*ss**2)
  req(S(ss.diff(thp,2)/rp**2+ss.diff(Zp,2)-cs*(ss.diff(thp)**2/rp**2+ss.diff(Zp)**2)-fa.subs({r:rp,P0:al**2,k:1,kap:0,s:ss}))==0,"sPDE")
  q2=sp.atan(sp.sin(thp)/Zp); lap=lambda q:q.diff(rp,2)+q.diff(rp)/rp+q.diff(thp,2)/rp**2+q.diff(Zp,2)
  Hq=sp.atan(rp*sp.tan(qq)); cq=sp.trigsimp(-Hq.diff(qq,2)/Hq.diff(qq)); fq=sp.trigsimp(-(Hq.diff(rp,2)+Hq.diff(rp)/rp)/Hq.diff(qq))
  req(S(cq-(rp**2-1)*sp.sin(2*qq)/(rp**2*sp.sin(qq)**2+sp.cos(qq)**2))==0,"cq")
  req(S(fq-(rp**2*sp.sin(qq)**2-sp.cos(qq)**2)*sp.sin(2*qq)/(2*rp**2*(rp**2*sp.sin(qq)**2+sp.cos(qq)**2)))==0,"fq")
  req(S(sp.trigsimp(lap(q2)-cq.subs(qq,q2)*(q2.diff(thp)**2/rp**2+q2.diff(Zp)**2)-fq.subs(qq,q2)))==0,"q2PDE")
  lf=((1-T**2*Zp**2)/Zp**2/rp**2+T**2/Zp**2)/(1+T**2)**2
  req(S(lf.diff(Zp)+2*(T**2*rp**2+1)/(Zp**3*rp**2*(T**2+1)**2))==0,"lfZ")
  X,Y,Z=sp.symbols("X Y Z",real=True); rho=sp.sqrt(X**2+Y**2); Hyz=sp.atan(Y/Z)
  req(S(sum(Hyz.diff(v,2) for v in (X,Y,Z)))==0,"lapH")
  req(S(sum(rho.diff(v)*Hyz.diff(v) for v in (X,Y,Z))-Y*Z/(rho*(Y**2+Z**2)))==0,"gdot")
  uw=sp.besseli(0,rp)*sp.exp(tp)+Hq
  jw=S(uw.diff(rp)*uw.diff(tp,qq)-uw.diff(qq)*uw.diff(tp,rp))
  req(S(jw+rp*sp.exp(tp)*sp.besseli(1,rp)/(rp**2*sp.sin(qq)**2+sp.cos(qq)**2))==0 and S(lap(sp.besseli(0,rp)*sp.exp(tp)+sp.atan(rp*sp.sin(thp)/Zp))-(sp.besseli(0,rp)*sp.exp(tp)+sp.atan(rp*sp.sin(thp)/Zp)).diff(tp))==0,"wit")
  out.append("cylinder_2b")
 return out
print(json.dumps({"closed":close_cases()}))
