import json,sys
import sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 data=json.loads(raw)
 cert,cases=data.get("certificate"),set(data.get("cases",[]))
 if not isinstance(cert,dict) or cert.get("token")!="p5a1a-check": return []
 rc=cert.get("run",[])
 if not isinstance(rc,list): return []
 out=[]; S=sp.simplify; E=sp.expand
 if "thm51_structure" in rc and "thm51_structure" in cases:
  H,sz,al,bt,gm,h,fr,hs,Vs,Ys,F0=sp.symbols("H sz al bt gm h fr hs Vs Ys F0")
  Dal,Dbt,Dgm,Tal,Tbt,Tgm,Ral,Rbt,Rgm=sp.symbols("Dal Dbt Dgm Tal Tbt Tgm Ral Rbt Rgm")
  RF0,DVs,RVs,DYs,RYs,TF0,TYs=sp.symbols("RF0 DVs RVs DYs RYs TF0 TYs")
  Gn=sp.Matrix([[0,h*sz,0],[-h*sz,0,bt/H],[0,-bt/H,0]])
  Ge=sp.Matrix([[0,-al/H,-bt/H],[al/H,0,-Vs*sz],[bt/H,Vs*sz,0]])
  Gt=sp.Matrix([[0,-bt/H,-gm/H],[bt/H,0,-(F0-Ys)*sz],[gm/H,(F0-Ys)*sz,0]])
  ne=Gn*sp.Matrix([0,1,0])-Ge*sp.Matrix([1,0,0])
  nt=Gn*sp.Matrix([0,0,1])-Gt*sp.Matrix([1,0,0])
  et=Ge*sp.Matrix([0,0,1])-Gt*sp.Matrix([0,1,0])
  dn=lambda q:q.diff(H)*fr+q.diff(sz)*(-al*sz/H)+q.diff(al)*Ral/H+q.diff(bt)*Rbt/H+q.diff(gm)*Rgm/H+q.diff(F0)*RF0/H+q.diff(Vs)*RVs/H+q.diff(Ys)*RYs/H
  de=lambda q:q.diff(H)*(h*sz*H)+q.diff(h)*(hs*sz)+q.diff(sz)*(Ys*sz**2)+q.diff(al)*Dal*sz+q.diff(bt)*Dbt*sz+q.diff(gm)*Dgm*sz+q.diff(Vs)*DVs*sz+q.diff(Ys)*DYs*sz
  dt=lambda q:q.diff(sz)*(Vs*sz**2)+q.diff(al)*Tal*sz+q.diff(bt)*Tbt*sz+q.diff(gm)*Tgm*sz+q.diff(F0)*TF0*sz+q.diff(Ys)*TYs*sz
  cv=lambda G1,d1,G2,d2,br:G2.applyfunc(d1)-G1.applyfunc(d2)+G1*G2-G2*G1-(br[0]*Gn+br[1]*Ge+br[2]*Gt)
  Ket,Kne,Knt=cv(Ge,de,Gt,dt,et),cv(Gn,dn,Ge,de,ne),cv(Gn,dn,Gt,dt,nt)
  req(S(Ket[1,0]*H/sz-(Dbt-Tal-h*bt+(al-gm)*Vs+2*bt*(F0-Ys)))==0,"Ket10")
  req(S(Ket[2,0]*H/sz-(Dgm-Tbt-h*gm-(al-gm)*(F0-Ys)+2*bt*Vs))==0,"Ket20")
  req(S(Kne[1,0]*H**2-(Ral+H**2*(hs+h**2)*sz**2+H**2*h*Ys*sz**2+al**2-al*fr+3*bt**2))==0,"Kne10")
  req(S(Kne[2,0]*H**2-(Rbt-bt*(fr-2*gm)+H**2*h*Vs*sz**2))==0,"Kne20")
  req(S(Knt[2,0]*H**2-(Rgm+H**2*h*(F0-Ys)*sz**2-bt**2-fr*gm+gm**2))==0,"Knt20")
  req(S(Kne[2,1]*H/sz-(Dbt+RVs-(h-2*F0+2*Ys)*bt))==0,"Kne21")
  req(S((Knt[2,1]*H/sz-Ket[2,0]*H/sz).subs(-RYs,Dal+2*bt*Vs)-(Dal-Dgm+RF0+2*Tbt))==0,"Jac")
  out.append("thm51_structure")
 if "thm51_elimination" in rc and "thm51_elimination" in cases:
  A0,b,z,x,bt,fr,h,B,P,Q,A0r,A0s,br,bs,Pr,Qr,L,M,Lr,Mr,Ls,Ms,HHss,Ys,Ws=sp.symbols("A0 b z x bt fr h B P Q A0r A0s br bs Pr Qr L M Lr Mr Ls Ms HHss Ys Ws")
  al,gm,Xs,F0=A0/2+2*b*z+x,A0/2-x,x+b*z,P/z+Q
  U=(fr*A0-A0**2/2-A0r-B*P)/2+(fr*b-br-(B*Q+HHss)/2)*z+2*b**2*z**2
  Ral=-B*z*Ys-HHss*z-al**2+al*fr-3*bt**2; Rgm=-B*z*F0+B*z*Ys+bt**2+fr*gm-gm**2
  Le=(fr*A0-A0**2/2-A0r-B*P)/2; Rx=x**2-bt**2+(fr-A0)*x-Le+B*P/2+B*z*(Q-Ys)
  req(S(Ral+Rgm-(A0r+2*br*z-4*b*al*z)+2*(x**2+bt**2-U))==0,"U")
  req(S(A0r/2-Rgm-Rx)==0,"Rx")
  r1=-(Pr+P*A0)/(4*z)+(-Qr-A0s+h*A0)/4+(b*Q-bs/2)*z+(P/(2*z)+Q-h/2)*x
  Us,Ur,Uz=Ls+Ms*z+4*b*bs*z**2,Lr+Mr*z+4*b*br*z**2,U.diff(z)
  r2=(2*(fr-A0)*U-Ur+(A0+4*b*z)*z*Uz)/(2*B*z)+(Q+P/(2*z)+(2*(fr*b-br-(B*Q+HHss)/2)+6*b**2*z)/B)*x
  jac=Pr/z+Qr+2*al*P/z+(A0s+2*bs*z+4*b*z*Ys)-2*h*gm-4*Xs*(F0-Ys)+4*Ws
  req(S(jac/4-((x+2*b*z)*Ys+Ws-r1))==0,"eqA")
  rU=2*x*Rx+2*((fr-A0+2*x)*bt**2-B*z*Ws)-Ur+(A0+4*b*z+2*x)*z*Uz
  req(S(rU.subs(bt**2,U-x**2)/(-2*B*z)-(x*Ys+Ws-r2))==0,"eqB")
  Yss=S((r1-r2)/(2*b*z)); Wss=S(r2-x*Yss)
  Y1=S(sp.Poly(Yss,x).coeff_monomial(x)); W2=S(sp.Poly(Wss,x).coeff_monomial(x**2))
  req(sp.Poly(Yss,x).degree()==1 and sp.Poly(Wss,x).degree()==2 and S(W2+Y1)==0,"degW2")
  p=sp.Symbol("p"); yl=S(sp.limit(Yss.subs(x,b*z*p)/(b**2/B*z),z,sp.oo))
  vl=S(sp.limit(Wss.subs(x,b*z*p)/(b**3/B*z**2),z,sp.oo))
  J=S((2*p**2-2-yl)-p*(-2*(p+2))); RY=E(-(4+2*p)*yl+yl.diff(p)*J)
  m=E(-RY-4*yl-2*vl); RW=E(-2*(4+2*p)*vl+vl.diff(p)*J); Zl=2-p**2
  Ep=E(Zl*(4*yl-p*m+RW-2*p*vl-2*yl*Zl)+vl**2)
  req(S(yl-(-3*p-4))==0 and S(vl+(p+2)*yl)==0 and S(J-(4*p**2+7*p+2))==0 and S(m-(-7*p-10))==0 and S(Ep-(12*p**4+96*p**3+186*p**2+88*p-24))==0,"E")
  JE=E(J*Ep.diff(p)); r1p=sp.rem(Ep,J,p,domain="QQ"); r2p=sp.rem(J,r1p,p,domain="QQ")
  req(r1p==-sp.Rational(387,8)-sp.Rational(557,16)*p and r2p==-sp.Rational(1024,310249),"Eucl")
  req(sp.gcd(sp.Poly(Ep,p,domain="QQ"),sp.Poly(JE,p,domain="QQ")).degree()==0,"gcd")
  req(sp.Poly(Ep,p).LC()==12 and sp.Poly(JE,p).LC()==192 and sp.resultant(sp.Poly(Ep,p,domain="QQ"),sp.Poly(JE,p,domain="QQ"))==-853423423488,"res")
  out.append("thm51_elimination")
 if "thm52_general" in rc and "thm52_general" in cases:
  s,r,r0,ap,b0,bp=sp.symbols("s r r0 ap b0 bp")
  # General analytic remainders a(s), b(s), c_rem(r,s) via local series at (r0, 0)
  a2,a3,b2,c00,c10,c01,c20,c11,c02=sp.symbols("a2 a3 b2 c00 c10 c01 c20 c11 c02")
  k1=-1/r0+ap*s+a2*s**2+a3*s**3; k2=b0+bp*s+b2*s**2
  P1,P2=1+r*k1,1+r*k2; gr=k1/P1+k2/P2
  dr,ds=r-r0,s
  crem=c00+c10*dr+c01*ds+c20*dr**2+c11*dr*ds+c02*ds**2
  # Case 1: U1 varies => c = -P1_s/P1 + crem (arbitrary analytic crem(r,s)!)
  c1=-P1.diff(s)/P1+crem
  E1=(gr.diff(s,2)+c1*gr.diff(s)).subs(r,r0)
  g1s=gr.diff(s).subs(r,r0); c1r=c1.diff(r).subs(r,r0)
  req(S(sp.series(E1*s**3,s,0,1).removeO().subs(s,0)+3/(ap*r0**2))==0,"E1")
  req(S(sp.series((g1s-c1r)*s**2,s,0,1).removeO().subs(s,0)-2/(ap*r0**2))==0,"gc1")
  # Compute R01 = -2*((g1s-c1r)*s^2)/(E1*s^3) * s as series through s^1:
  num_r=sp.series(-2*(g1s-c1r)*s**2,s,0,2).removeO()
  den_r=sp.series(E1*s**3,s,0,2).removeO()
  R01_s=sp.series(s*num_r/den_r,s,0,2).removeO()
  req(S(R01_s.diff(s).subs(s,0)-sp.Rational(4,3))==0,"4/3")
  c1_0=sp.series(s*c1.subs(r,r0),s,0,2).removeO().subs(s,0)
  req(S(1+c1_0*R01_s.coeff(s,1)+sp.Rational(1,3))==0,"1+cR0")
  # Case 2: U1 basic, k2=b0 const => c = h1(s) + P1_s/P1 (arbitrary analytic h1(s)!)
  h10,h11,h12=sp.symbols("h10 h11 h12"); h1=h10+h11*s+h12*s**2
  gr2=gr.subs({bp:0,b2:0}); c2=h1+P1.diff(s)/P1
  E2=(gr2.diff(s,2)+c2*gr2.diff(s)).subs(r,r0)
  req(S(gr2.diff(s).subs(r,r0)-c2.diff(r).subs(r,r0))==0 and S(sp.series(E2*s**3,s,0,1).removeO().subs(s,0)+1/(ap*r0**2))==0,"c2")
  out.append("thm52_general")
 return out
print(json.dumps({"closed":close_cases()}))
