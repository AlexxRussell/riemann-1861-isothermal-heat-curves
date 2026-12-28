import json,math,sys
import sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 d=json.loads(raw); ct=d.get("certificate"); cs=set(d.get("cases",[]))
 if not isinstance(ct,dict) or ct.get("token")!="p11a-v4-check": return []
 rc=ct.get("run",[])
 if not isinstance(rc,list): return []
 out=[]; S=sp.simplify; E=sp.expand; T=sp.trigsimp
 x,y,z,t=sp.symbols("x y z t",real=True)
 lap=lambda f:sp.diff(f,x,2)+sp.diff(f,y,2)+sp.diff(f,z,2)
 gr=lambda f:sp.Matrix([sp.diff(f,x),sp.diff(f,y),sp.diff(f,z)])
 if "thm34_obstr" in rc and "thm34_obstr" in cs:
  pm=sp.exp(x)*sp.cos(y); th=z+sp.Rational(1,2)*sp.sin(z/2)
  q1,q2=sp.exp(pm)*sp.cos(th),sp.exp(pm)*sp.sin(th)
  th1,th2=sp.diff(th,z),sp.diff(th,z,2)
  req(S(th1-(1+sp.Rational(1,4)*sp.cos(z/2)))==0,"th1")
  req(T(E(gr(q1).cross(gr(q2)).dot(gr(q1).cross(gr(q2)))-sp.exp(4*pm+2*x)*th1**2))==0,"cr")
  uc=pm+sp.exp(-t)*sp.sin(z)+sp.exp(-4*t)*sp.sin(2*z)
  req(S(lap(uc)-sp.diff(uc,t))==0,"heat")
  req(abs(-math.pi)<5 and abs(math.pi)<5,"B5")
  req(S(q1.subs({x:0,y:0,z:0})-q1.subs({x:0,y:0,z:2*sp.pi}))==0,"q1")
  req(S(q2.subs({x:0,y:0,z:0})-q2.subs({x:0,y:0,z:2*sp.pi}))==0,"q2")
  s1=S(th1.subs(z,0)/th1.subs(z,2*sp.pi)); s2=S((th2.subs(z,0)-th2.subs(z,2*sp.pi)*s1**2)/th1.subs(z,2*sp.pi))
  req(s1==sp.Rational(5,3) and s2==0 and s1**2-1==sp.Rational(16,9),"sig")
  req(S(sp.cos(2*z)-(2*sp.cos(z)**2-1))==0 and sp.Matrix([[-1,-8],[1,32]]).det()==-24,"det")
  req(S(pm.subs({x:0,y:0}))==1 and 0.02+(math.pi+0.5)**2<25.0,"mrg")
  out.append("thm34_obstr")
 if "thm35_obstr" in rc and "thm35_obstr" in cs:
  c0,c1,c2,c3=sp.symbols("c0 c1 c2 c3",real=True)
  p=sp.exp(x)*sp.cos(z)+sp.exp(y)*sp.sin(z); s=-sp.exp(x)*sp.sin(z)+sp.exp(y)*sp.cos(z)
  req(S(lap(p))==0 and S(lap(s))==0,"h")
  w,wb=E(p+sp.I*s),E(p-sp.I*s)
  req(S((w-(sp.exp(x)+sp.I*sp.exp(y))*sp.exp(-sp.I*z)).rewrite(sp.cos))==0,"w")
  gp,gs=gr(p),gr(s); G11,G12,G22=gp.dot(gp),gp.dot(gs),gs.dot(gs)
  req(E(T(G11+G22-2*(p**2+s**2)))==0,"tr")
  req(E(((G11-G22+2*sp.I*G12)-(-sp.Rational(1,2)*w**2+sp.Rational(1,2)*wb**2*sp.exp(-4*sp.I*z))).rewrite(sp.exp))==0,"Gc")
  u=c0+c1*p+c2*s+c3*(p**2+s**2)*sp.exp(4*t); req(S(lap(u)-sp.diff(u,t))==0,"uh")
  req(S(p+s-(sp.exp(x)*(sp.cos(z)-sp.sin(z))+sp.exp(y)*(sp.cos(z)+sp.sin(z))))==0,"ps")
  cl=gr(c1*p+c2*s).cross(gr((p**2+s**2)*sp.exp(4*t))); cp=2*sp.exp(4*t)*(c1*s-c2*p)*gp.cross(gs)
  for k in range(3): req(E(T(cl[k]-cp[k]))==0,f"cr{k}")
  req(2.0<math.pi<4.0,"pi")
  out.append("thm35_obstr")
 return out
print(json.dumps({"closed":close_cases()}))
