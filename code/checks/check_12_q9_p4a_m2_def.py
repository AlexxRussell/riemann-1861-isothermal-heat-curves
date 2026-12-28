import json,sys
import sympy as sp
def req(c,m):
 if not c: raise AssertionError(m)
def close_cases():
 raw=sys.stdin.read()
 if not raw.strip(): return []
 data=json.loads(raw)
 cert,cases=data.get("certificate"),set(data.get("cases",[]))
 if not isinstance(cert,dict) or cert.get("token")!="p4a-check": return []
 rc=cert.get("run",[])
 if not isinstance(rc,list): return []
 out=[]; S0,Z0,E=sp.simplify,sp.zeros,sp.expand
 if "fibre_lemma" in rc and "fibre_lemma" in cases:
  B,C,L,Awv,S,J,c,Bv,Cv=sp.symbols("B C L Awv S J c Bv Cv")
  P=E((L*Awv-(B+C*L)**2-L*(Bv+Cv*L))/(C*L))
  req(S0(P.coeff(L,-1)+B**2/C)==0,"d")
  Z,sg,sb=S**2,(S+J)/2,(S-J)/2
  T,Tb=(sg+J)*sb,(sb-J)*sg
  L0,R0=E(T+Tb),E(T-Tb)
  req(S0(2*L0-(Z-3*J**2))==0 and S0(R0-S*J)==0 and S0(Z**2-2*L0*Z-3*R0**2)==0 and S0(sg**2+sb**2-(4*Z-2*L0)/6)==0,"SJ")
  ld=S0(-sp.Rational(1,2)*(-3*c)+(4*c-2)/6)
  req(S0(6*ld-(13*c-2))==0 and ld.subs(c,0)!=0 and ld.subs(c,2)!=0,"13c-2")
  out.append("fibre_lemma")
 if "commutator_eq2" in rc and "commutator_eq2" in cases:
  w,v=sp.symbols("w v"); f=sp.Function("f")(w,v)
  A,H,B,Bb,cf,cb=[sp.Function(n)(w,v) for n in ("A","H","B","Bb","c","cb")]
  Dp=lambda g: g.diff(w,v)+cf*g.diff(w)+cb*g.diff(v)
  Lp=lambda g: A*g.diff(w,2)+H*g.diff(v,2)+B*g.diff(w)+Bb*g.diff(v)
  cm,fwv=E(Dp(Lp(f))-Lp(Dp(f))),-(cf*f.diff(w)+cb*f.diff(v))
  sb={f.diff(w,2,v,2):sp.diff(fwv,w,v),f.diff(w,3,v):sp.diff(fwv,w,2),f.diff(w,v,3):sp.diff(fwv,v,2),f.diff(w,2,v):sp.diff(fwv,w),f.diff(w,v,2):sp.diff(fwv,v),f.diff(w,v):fwv}
  for _ in range(3): cm=E(cm.subs(sb).doit())
  req(S0(cm.coeff(f.diff(w,3))-A.diff(v))==0,"Av")
  cs=cm.subs({A.diff(v):0,H.diff(w):0,A.diff(v,2):0,H.diff(w,2):0,A.diff(w,v):0,H.diff(w,v):0})
  req(S0(cs.coeff(f.diff(w,2))-(B.diff(v)-2*A*cf.diff(w)))==0,"Bv")
  c2=S0(cs.coeff(f.diff(w)).subs({B.diff(v):2*A*cf.diff(w),Bb.diff(w):2*H*cb.diff(v),B.diff(v,2):2*A*cf.diff(w,v),B.diff(w,v):2*A.diff(w)*cf.diff(w)+2*A*cf.diff(w,2)}))
  eq2=A*cf.diff(w,2)-H*cf.diff(v,2)+(A.diff(w)-B+2*A*cb)*cf.diff(w)-(Bb+H.diff(v)-2*H*cf)*cf.diff(v)-(Bb.diff(v)-2*A*cb.diff(w)-A.diff(w)*cb-H.diff(v)*cf)*cf
  req(S0(c2-eq2)==0,"eq2")
  out.append("commutator_eq2")
 if "zero_fibres" in rc and "zero_fibres" in cases:
  A,H,L,u0,l,r0,ts=sp.symbols("A H L u0 l r0 ts")
  G,U=sp.Matrix([[A,L,0],[L,H,0],[0,0,1]]),sp.Matrix([[u0*A,u0*L,0],[u0*L,l,r0],[0,r0,ts]])
  M=G.inv()*U; Fe=2*u0+ts-A*(l-u0*H)/(L**2-A*H)
  req(S0(M.trace()-Fe)==0 and S0((M*M).trace()-(2*u0**2+(Fe-2*u0)**2+2*A/(L**2-A*H)*((l-u0*H)*(ts-u0)-r0**2)))==0,"trU")
  p,C0,db=sp.symbols("p C0 db"); d=-(p-2)*(p-3)/C0; ms=-d*(p-3)*(p-4)/2
  req(S0(-4*db*(p-3)/C0-2*d*db-2*db*(p-3)*(p-4)/C0)==0 and S0(((p-4)*d-2*ms)/ms+2*(p-2)/(p-3))==0 and S0(((p-2)-(p-2)**2)+(p-2)*(p-3))==0,"rat")
  i,j,e,eb,b,bb,w,v,ra=sp.symbols("i j e eb b bb w v ra"); cc=w**i*v**j
  tm=e*w**2*cc.diff(w,2)-eb*v**2*cc.diff(v,2)+(2*e*w-b*w)*cc.diff(w)-(bb*v+2*eb*v)*cc.diff(v)-bb*cc
  req(S0(tm/cc-(i*(i+1)*e-j*(j+1)*eb-i*b-(j+1)*bb))==0,"eq9")
  x,y=sp.symbols("x y",real=True); ev,bv=x+sp.I*y,2*x+6*sp.I*y; rh=E(bv**2+bv*ev-4*ev**2)
  req(S0(6*ev-2*bv-sp.conjugate(bv))==0 and S0(sp.re(rh)-(2*x**2-38*y**2))==0 and S0(sp.im(rh)-24*x*y)==0,"C2")
  req(S0(-(b-e)**2-e*(-4*(2*e-b)-4*ra-b+3*e)-(4*e*ra-(b**2+b*e-4*e**2)))==0,"kd")
  out.append("zero_fibres")
 if "potentials_sym" in rc and "potentials_sym" in cases:
  X,Y,Z,t,Ap,dr,di,gr,gi,gpr,gpi=sp.symbols("X Y Z t Ap dr di gr gi gpr gpi",real=True)
  sc,tt=sp.symbols("s",complex=True),sp.Symbol("tt")
  jr=lambda f:(lambda u:S0(u.diff(X)*u.diff(t,Y)-u.diff(Y)*u.diff(t,X)))(sp.re(f.subs(sc,X+sp.I*Y)))
  for nm,f,op,ej in [
   ("1a",sp.I*Ap*sc**2+4*sp.I*Ap*t+sc**4+16*t*sc**2+32*t**2,lambda g:g.diff(sc,2)+g.diff(sc)/sc,64*(Ap+4*X*Y)*(X**2+Y**2)),
   ("1b",sp.I*Ap*sc+sc**3+6*t*sc,lambda g:g.diff(sc,2),6*(Ap+6*X*Y)),
   ("1c",sp.I*Ap*sc**2+6*sp.I*Ap*t+sc**4+20*t*sc**2+60*t**2,lambda g:g.diff(sc,2)+2*g.diff(sc)/sc,80*(Ap+4*X*Y)*(X**2+Y**2)),
   ("2w",sp.I*Ap*sc+4*sp.I*Ap*t+sc**2+16*t*sc+32*t**2,lambda g:4*sc*g.diff(sc,2)+4*g.diff(sc),16*(Ap+2*Y))]:
   req(S0(f.diff(t)-op(f))==0 and S0(jr(f)-ej)==0,nm)
  W=(sp.sqrt(2)*X-sp.I*Z+1)**2+(Y+sp.I)**2; gW=[W.diff(q) for q in (X,Y,Z)]
  req(S0(sum(q**2 for q in gW)-4*W)==0 and S0(sum(W.diff(q,2) for q in (X,Y,Z))-4)==0 and S0(W.subs({X:0,Y:Z}))==0 and S0(sum(q*sp.conjugate(q) for q in gW).subs({X:0,Y:Z})-(16*Z**2+16))==0,"W")
  d=dr+sp.I*di; Wx=sp.exp(d*Z)*sp.Function("gf")(X+sp.I*Y); gWx=[Wx.diff(q) for q in (X,Y,Z)]
  gWr=[sp.exp(d*Z)*(gpr+sp.I*gpi),sp.I*sp.exp(d*Z)*(gpr+sp.I*gpi),d*sp.exp(d*Z)*(gr+sp.I*gi)]
  req(S0(sum(q**2 for q in gWx)-d**2*Wx**2)==0 and S0(sum(Wx.diff(q,2) for q in (X,Y,Z))-d**2*Wx)==0 and S0(sum(q*sp.conjugate(q) for q in gWr)-sp.exp(2*dr*Z)*(2*(gpr**2+gpi**2)+(dr**2+di**2)*(gr**2+gi**2)))==0,"exp")
  Lv,ev=sp.Matrix([1-tt**2,sp.I*(1+tt**2),2*tt]),sp.Matrix([tt,-sp.I*tt,-1])
  req(S0(Lv.dot(Lv))==0 and S0(Lv.dot(ev))==0 and S0(ev.dot(ev)-1)==0 and S0(Lv.diff(tt)+2*ev)==Z0(3,1) and S0(ev.diff(tt).dot(Lv)-2)==0,"1cf")
  out.append("potentials_sym")
 return out
print(json.dumps({"closed":close_cases()}))
