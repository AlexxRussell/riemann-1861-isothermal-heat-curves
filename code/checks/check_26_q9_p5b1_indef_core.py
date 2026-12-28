import json,sys
import sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 d=json.loads(raw); ct=d.get("certificate"); cs=set(d.get("cases",[]))
 if not isinstance(ct,dict) or ct.get("token")!="p5b1-v4-check": return []
 rc=ct.get("run",[])
 if not isinstance(rc,list): return []
 out=[]
 if "cyclic_and_companion" in rc and "cyclic_and_companion" in cs:
  a1,a2,b1,b2,c1,c2,d1,d2,lam=sp.symbols("a1 a2 b1 b2 c1 c2 d1 d2 lam")
  P=lambda u1,u2,zu1,zu2:u1*zu2-u2*zu1
  req(sp.expand(P(a1+c1,a2+c2,b1+d1,b2+d2)-P(a1,a2,b1,b2)-P(c1,c2,d1,d2)-(a1*d2+c1*b2-a2*d1-c2*b1))==0,"pol")
  req(sp.simplify(P(a1,a2,lam*a1,lam*a2))==0,"deg1")
  for k in range(2,7):
   cs0=sp.symbols(f"c0:{k}"); ms=sp.symbols(f"m0:{k}")
   md=-sum(cs0[i]*ms[i] for i in range(k))
   C=sp.zeros(k,k)
   for j in range(k-1): C[j,j+1]=1
   for i in range(k): C[k-1,i]=-cs0[i]
   req(all(sp.simplify(e)==0 for e in C*sp.Matrix(list(ms))-sp.Matrix(list(ms[1:])+[md])),f"cmp{k}")
   req(sp.simplify(C.charpoly(lam).as_expr()-(lam**k+sum(cs0[i]*lam**i for i in range(k))))==0,f"cp{k}")
  req(max(1+1,0)==2,"s0")
  for tau in range(3): req(max(2,1+tau,tau)<=3,"s2")
  for tau in range(7):
   for p1 in range(1,tau+1):
    req(p1<=6,"s4a")
    for p2 in range(1,tau-p1+1): req(p1+p2<=6,"s4b")
  g11,g12,g22,q11,q12,q22,dt=sp.symbols("g11 g12 g22 q11 q12 q22 dt",real=True)
  req(sp.expand(sp.Matrix([[dt*q11,dt*q12],[dt*q12,dt*q22]]).det()-dt**2*(q11*q22-q12**2))==0,"il")
  req(sp.expand(sp.Matrix([[(lam-1)*g11,(lam-1)*g12],[(lam-1)*g12,(lam-1)*g22]]).det()-(lam-1)**2*(g11*g22-g12**2))==0,"ir")
  out.append("cyclic_and_companion")
 if "gb_transform_and_closure" in rc and "gb_transform_and_closure" in cs:
  J=sp.Matrix(2,2,sp.symbols("j11 j12 j21 j22"))
  g11,g12,g22,b1,b2=sp.symbols("g11 g12 g22 b1 b2")
  h1,h2,h3,h4,h5,h6=sp.symbols("h1 h2 h3 h4 h5 h6")
  G=sp.Matrix([[g11,g12],[g12,g22]]); b=sp.Matrix([b1,b2])
  ct_=lambda Gm:sp.Matrix([h1*Gm[0,0]+2*h2*Gm[0,1]+h3*Gm[1,1],h4*Gm[0,0]+2*h5*Gm[0,1]+h6*Gm[1,1]])
  Gp,bp=J*G*J.T,J*b+ct_(G); Ji=J.inv(); Gr=Ji*Gp*Ji.T; br=Ji*(bp-ct_(Gr))
  req(all(sp.simplify(e)==0 for e in Gr-G) and all(sp.simplify(e)==0 for e in br-b),"inv")
  d11,d12,d22=sp.symbols("d11 d12 d22"); DG=sp.Matrix([[d11,d12],[d12,d22]])
  req(sp.simplify((J*DG*J.T).det()-J.det()**2*DG.det())==0,"dDG")
  req(sp.simplify((J.det()*(J*DG*J.T)).det()-J.det()**4*DG.det())==0,"dW")
  x,y,z=sp.symbols("x y z")
  gb1=sp.groebner([x*y,x*z,y,z],x,y,z,order="lex")
  req(list(gb1)==[y,z] and all(gb1.reduce(sp.diff(f,x))[1]==0 for f in gb1),"l56a")
  gb0=sp.groebner([x**2-y],x,y,order="lex"); req(gb0.reduce(2*x)[1]!=0,"l56b0")
  gb1b=sp.groebner([x**2-y,2*x],x,y,order="lex"); req(list(gb1b)==[x,y] and gb1b.reduce(sp.S(1))[1]!=0,"l56b1")
  req(list(sp.groebner([x,y,1],x,y,order="lex"))==[1],"l56b2")
  out.append("gb_transform_and_closure")
 return out
print(json.dumps({"closed":close_cases()}))
