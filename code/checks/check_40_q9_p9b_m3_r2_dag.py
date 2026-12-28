import json,sys,sympy as sp
S,M,R,Q,E,I,H,B=sp.simplify,sp.Matrix,sp.Rational,sp.sqrt,sp.exp,sp.I,sp.hessian,sp.besseli
def cz(e,m):
 if S(e)!=0: raise AssertionError(m)
def nz30(e,m):
 if abs(complex(sp.N(e,30)))<1e-3: raise AssertionError(m)
def cmat(P,deg):
 s,t=sp.symbols("s t"); q=[sp.Poly(P,s,t).coeff_monomial(s**(2-k)*t**k) for k in range(3)]
 return M([[q[j-i] if 0<=j-i<=2 else 0 for j in range(deg+1)] for i in range(deg-1)])
def run(c):
 x,y,z=sp.symbols("x y z",real=True); X=(x,y,z); gr=lambda f:M([f.diff(v) for v in X]); lp=lambda f:sum(f.diff(v,2) for v in X)
 def m2_id(a,b,pt,nm):
  ga,gb=gr(a),gr(b); V=ga.cross(gb); Va=lambda vec:M([V.dot(gr(f)) for f in vec])
  G=M([ga.dot(ga),ga.dot(gb),gb.dot(gb)]); VG=Va(G).applyfunc(S)
  if all(S(e)==0 for e in VG.subs(pt)): raise AssertionError(nm+":VG=0")
  if sum(1 for e in VG if e!=0)>1:
   for e in VG.cross(Va(VG)): cz(e,nm+":cr")
 if c=="dag_algebra":
  s,t,c11,c12,d11,d12=sp.symbols("s t c11 c12 d11 d12")
  cz(sp.resultant(c11*s**2+2*c12*s*t,d11*s**2+2*d12*s*t+t**2,s)-t**4*(c11**2-4*c11*c12*d12+4*c12**2*d11),"res")
  j11,j12,j21,j22=sp.symbols("j11 j12 j21 j22"); J=M([[j11,j12],[j21,j22]]); sv=M([s,t])
  cz(sp.resultant((sv.T*J*sp.diag(1,0)*J.T*sv)[0,0],(sv.T*J*sp.diag(0,1)*J.T*sv)[0,0],s)-t**4*(j11*j22-j12*j21)**4,"resJ")
  cz(sp.resultant((sv.T*J*sp.eye(2)*J.T*sv)[0,0],(sv.T*J*M([[0,1],[1,0]])*J.T*sv)[0,0],s)-4*t**4*(j11*j22-j12*j21)**4,"res89")
  for C,D,Hm in [(s**2,t**2,s*t),(s**2+t**2,s**2+2*t**2,s**2-t**2/2),(s**2+t**2,t**2,s**2)]:
   hc=[sp.Poly(Hm,s,t).coeff_monomial(s**(2-k)*t**k) for k in range(3)]; h11,h12=hc[0],hc[1]/2
   MC,MD,Z5,I5,Z55=cmat(C,4),cmat(D,4),sp.zeros(3,5),sp.eye(5),sp.zeros(5,5)
   M20=M.vstack(M.hstack(MC,Z5,Z5,Z5),M.hstack(Z5,MC,Z5,Z5),M.hstack(Z5,Z5,MD,Z5),M.hstack(Z5,Z5,Z5,MD),
    M.hstack(MD,Z5,MC,Z5),M.hstack(Z5,MD,Z5,MC),M.hstack(h11*I5,2*h12*I5,Z55,Z55),M.hstack(Z55,Z55,h11*I5,2*h12*I5))
   if M20.rank()!=19: raise AssertionError("r4")
   MC5,MD5,Z46=cmat(C,5),cmat(D,5),sp.zeros(4,6)
   if M.vstack(M.hstack(MC5,Z46),M.hstack(Z46,MD5),M.hstack(MD5,MC5)).rank()!=12: raise AssertionError("r5")
   if M([[sp.expand(P*s**(1-j)*t**j).coeff(s,3-k).coeff(t,k) for k in range(4)] for P in (C,D) for j in range(2)]).T.rank()!=4: raise AssertionError("d3")
   if M.vstack(cmat(C,3),cmat(D,3)).rank()!=4 or M.vstack(MC5,MD5).rank()!=6: raise AssertionError("jk")
  u11,v11=M([0,0,0,1,0]),M([0,-1,0,0,0])
  if cmat(s**2,4)*u11!=sp.zeros(3,1) or cmat(t**2,4)*v11!=sp.zeros(3,1) or cmat(t**2,4)*u11+cmat(s**2,4)*v11!=sp.zeros(3,1): raise AssertionError("ker")
  tv,vt,v2t=sp.symbols("tv vt v2t"); cz(M([[1,tv,tv**2],[0,vt,2*tv*vt],[0,v2t,2*vt**2+2*tv*v2t]]).det()-2*vt**3,"vdm")
  n1,n2,n3,m1,m2,m3,dn1,dn2,dn3,dm1,dm2,dm3,ep=sp.symbols("n1:4 m1:4 dn1:4 dm1:4 ep")
  Nv,Mv,dN,dM=M([n1,n2,n3]),M([m1,m2,m3]),M([dn1,dn2,dn3]),M([dm1,dm2,dm3])
  for e in (Nv+ep*dN).cross(Mv+ep*dM).diff(ep).subs(ep,0)-(dN.cross(Mv)+Nv.cross(dM)): cz(e,"dV")
  q1,q2=sp.symbols("q1 q2",real=True); th,rh=sp.Function("th")(q1,q2),sp.Function("rh")(q1,q2)
  cz(((-2*d12*th-th**2)*rh.diff(q1)+2*d12*rh.diff(q2)+(rh*th).diff(q2)).subs({rh.diff(q2):th*rh.diff(q1)+rh*th.diff(q1)})-rh*((2*d12+th)*th.diff(q1)+th.diff(q2)),"cr_rho")
  s11,s12,s13,s22,s23,s33=sp.symbols("s11 s12 s13 s22 s23 s33",real=True)
  Sm,Pm,lv=M([[s11,s12,s13],[s12,s22,s23],[s13,s23,s33]]),sp.diag(1,1,0),M([1,I,0])
  Sc=Pm*Sm*Pm-(Pm*Sm*Pm).trace()/2*Pm; Sll=(lv.T*Sm*lv)[0,0]; cz(sp.re(Sll)**2+sp.im(Sll)**2-2*(Sc*Sc).trace(),"proj")
  l1,l2,nc1,nc2=sp.symbols("l1 l2 nc1 nc2"); nc3=-nc1*l1-nc2*l2
  cz(sp.Poly(4*(nc1*l2-nc2*l1)**2+4*(nc1**2+nc2**2+nc3**2),l1,l2).rem(sp.Poly(l1**2+l2**2+1,l1,l2)).as_expr(),"jac")
  rf=(x**2+y**2+z**2)/(2*z); y2=z+z**2/2; pt={x:1,y:1,z:2}; q1e,q2e=2*rf+3*y2,rf-y2
  g1,g2,H2=gr(q1e),gr(q2e),H(q2e,X); ncq=g1+3*g2; cz(gr(rf).dot(gr(rf))-(rf/z)**2,"As")
  sig=z/rf; kcq=-1/(z*(1+z)); D0kcq=-(1+2*z)/(z**2*(1+z)**3); ww=z-rf
  lt=M([-(y**2+ww**2),x*y+I*rf*ww,x*ww-I*rf*y]); cz(lt.dot(lt),"ltn"); cz(lt.dot(ncq),"lto")
  t1d=(kcq*(lt.T*H2*lt)[0,0]).subs(pt); t2d=((D0kcq+kcq**2)*(lt.dot(g2))**2).subs(pt)
  if S(t1d)==0: raise AssertionError("dtr")
  cz(t1d+t2d-((lt.T*H(sig,X)*lt)[0,0]/sig).subs(pt),"dsig"); cz(t1d+t2d,"dag0")
 elif c=="m2_examples":
  w=x+I*y; rho=Q(x**2+y**2); r0=Q(x**2+y**2+z**2); phi=sp.atan2(y,x); pt1={x:1,y:1,z:1}
  hpl=sp.cos(x)+sp.cos(y)
  for lk,rt in ((0,1),(3,2),(8,3)): cz(lp(hpl*E(rt*z))-lk*hpl*E(rt*z),f"p1_{lk}")
  m2_id(hpl*E(z),hpl*E(2*z),{x:1,y:2,z:0},"p1m")
  hpl2=x**2/2+E(x)*sp.cos(y); cz(lp(hpl2)-1,"h2")
  for f,lk in ((hpl2-z**2/2,0),((hpl2-z/2)*E(z),1),((hpl2-z/4)*E(2*z),4)): cz(lp(f)-lk*f,f"p2_{lk}")
  m2_id(hpl2-z**2/2,(hpl2-z/2)*E(z),pt1,"p2m")
  Y2=(x**2-y**2)/r0**2; cz(r0**2*lp(Y2)+6*Y2,"Y2"); m2_id(r0,Y2,{x:1,y:2,z:3},"spY")
  rv,sv=sp.symbols("rv sv",positive=True); i2=lambda u:(1/u+3/u**3)*sp.sinh(u)-3/u**2*sp.cosh(u)
  for f,lk in ((rv**2,0),(i2(rv),1),(i2(2*rv),4)): cz(f.diff(rv,2)+2*f.diff(rv)/rv-(lk+6/rv**2)*f,f"i2_{lk}")
  nz30(gr(x**2-y**2).cross(gr(i2(r0)*Y2)).subs({x:1,y:2,z:3}).norm(),"sp2")
  s0=z+w**2/2
  for f,lk in ((sp.re(I*s0**2/2),0),(sp.re(E(s0)),1),(sp.re(E(2*s0)),4)): cz(lp(f)-lk*f,f"c0_{lk}")
  m2_id(sp.re(I*s0**2/2),sp.re(E(s0)),{x:1,y:2,z:0},"c0m")
  slu,slv=z+sp.log(x**2+y**2)/2,phi; cz(gr(slu).cross(gr(slv)).dot(gr(gr(slu).dot(gr(slu))+gr(slv).dot(gr(slv)))).subs({x:1,y:0,z:0})-4,"lw")
  for f,lk in ((slu,0),(E(z)*x,1),(E(2*z)*(x**2-y**2),4)): cz(lp(f)-lk*f,f"lw_{lk}")
  m2_id(slu,E(z)*x,{x:1,y:1,z:0},"lwm")
  hc=w+w**2/2; am2,bm2,cm2=E(z)*sp.re(hc),E(2*z)*sp.re(hc**2),E(3*z)*sp.re(hc**3)
  for f,lk in ((am2,1),(bm2,4),(cm2,9)): cz(lp(f)-lk*f,f"rh_{lk}")
  cz(cm2-(3*am2*bm2-2*am2**3),"rhk"); m2_id(am2,bm2,{x:1,y:2,z:0},"rhkm")
  for f,lk in ((sp.log(sv),0),(B(0,sv),1),(B(0,2*sv),4)): cz(f.diff(sv,2)+f.diff(sv)/sv-lk*f,f"n1_{lk}")
  for f,lk in ((I/sv,0),(E(sv)/sv,1),(E(2*sv)/sv,4)): cz(f.diff(sv,2)+2*f.diff(sv)/sv-lk*f,f"n2_{lk}")
  dv=M([R(5,4),I*R(3,4),0]); Xv=M([x,y,z]); s1sq=sp.expand((Xv.T*(sp.eye(3)-dv*dv.T)*Xv)[0,0])
  gP,gQ=gr(sp.re(s1sq)),gr(sp.im(s1sq)); cz(lp(s1sq)-4,"n1l"); cz(gr(s1sq).dot(gr(s1sq))-4*s1sq,"n1g")
  cz(gP.cross(gQ).dot(gr(gP.dot(gP)+gQ.dot(gQ))).subs({x:1,y:2,z:1})+R(10125,64),"n1v")
  s1p=Q(s1sq.subs({x:1,y:2,z:1})); nz30(sp.im(sp.conjugate(1/s1p)*B(1,s1p)),"n1r"); nz30(gP.cross(gQ).subs({x:1,y:2,z:1}).norm(),"n1c")
  uu=sp.Symbol("uu"); Lu=M([1-uu**2,I*(1+uu**2),2*uu]); au=M([uu-uu**3/3,I*(uu+uu**3/3),uu**2])
  cz(Lu.dot(Lu),"n2L"); cz(au.diff(uu).dot(Lu),"n2aL"); X0=M([5,0,R(-1,3)]); vv=X0-au.subs(uu,1); vb=vv.conjugate(); Tv=vv.cross(vb)
  cz(vv.dot(Lu.subs(uu,1)),"n2q"); cz(vv.dot(vv)-R(169,9),"n2s"); gs2=vv/R(13,3); cz(gs2.dot(gs2)-1,"n2e")
  nz30(M([sp.re(e) for e in gs2]).cross(M([sp.im(e) for e in gs2])).norm(),"n2c")
  s2v=R(13,3); nz30(sp.im(sp.conjugate(-I/s2v**2)*(E(s2v)*(s2v-1)/s2v**2)),"n2r")
  den=(Xv-au).dot(Lu.diff(uu)).subs({uu:1,x:X0[0],y:X0[1],z:X0[2]})
  duT=-Lu.subs(uu,1).dot(Tv)/den; dubT=-Lu.subs(uu,1).conjugate().dot(Tv)/den.conjugate()
  cz((Tv-au.diff(uu).subs(uu,1)*duT).dot(vb)+vv.dot(Tv-au.diff(uu).subs(uu,1).conjugate()*dubT)-I*R(256,9),"n2v")
  h2=phi*z; cz(lp(h2),"h2")
  for lk in (1,4): cz(lp(B(0,Q(lk)*rho)*h2)-lk*B(0,Q(lk)*rho)*h2,f"84_{lk}")
  cz(gr(rho).dot(gr(h2)),"84B"); m2_id(rho,h2,pt1,"84m")
  cz(gr(rho).cross(gr(h2)).dot(gr(gr(h2).dot(gr(h2)))).subs(pt1)-Q(2)*(8-sp.pi**2)/16,"84V")
  J84=(B(0,rv).diff(rv)*h2*B(0,2*rv)-B(0,2*rv).diff(rv)*h2*B(0,rv)).subs({rv:Q(2),phi:sp.pi/4,z:1}); nz30(J84,"84J"); nz30(B(0,2*Q(2))**2,"84D")
  x1_84=B(0,2*Q(2))*B(0,rho)*h2-B(0,Q(2))*B(0,2*rho)*h2
  for sgn in (1,-1):
   l1=M([-1,1,sgn*Q(2)*I]); cz(l1.dot(l1),"l1n"); cz(gr(rho).subs(pt1).dot(l1),"l1o")
   cz((l1.T*H(rho,X).subs(pt1)*l1)[0,0]-Q(2),"84r"); cz((l1.T*H(x1_84,X).subs(pt1)*l1)[0,0]-J84*Q(2),"84X")
   cz((l1.T*H(B(0,rho),X).subs(pt1)*l1)[0,0]-Q(2)*B(1,Q(2)),"85X")
  cz(lp(B(0,rho))-B(0,rho),"85a"); cz(lp(B(0,2*rho))-4*B(0,2*rho),"85b"); cz(lp(B(0,3*rho)*h2)-9*B(0,3*rho)*h2,"85c")
  nz30((B(0,2*rv).diff(rv,2)*B(0,rv).diff(rv)-B(0,rv).diff(rv,2)*B(0,2*rv).diff(rv)).subs(rv,Q(2)),"85f")
  nz30((B(1,rv)*B(0,3*rv)).subs(rv,Q(2)),"85J"); nz30(Q(2)*B(1,Q(2)),"85Xn")
  rhot=Q(x**2+(R(4,5)*y+R(3,5)*z)**2); cz(lp(rhot)-1/rhot,"rtl"); cz(gr(rhot).dot(gr(rhot))-1,"rtg"); cz(gr(z).dot(gr(z))-1,"zg")
  for kk in (1,2,3): fk=sp.cosh(Q(kk)*z)+B(0,Q(kk)*rhot); cz(lp(fk)-kk*fk,f"89_{kk}")
  m2_id(z,rhot,pt1,"89m"); cz(gr(z).cross(gr(rhot)).dot(gr(gr(z).dot(gr(rhot)))).subs(pt1)-R(6,37),"89V")
  u1,u2=sp.symbols("u1 u2",positive=True); f89=lambda kk:sp.cosh(Q(kk)*u1)+B(0,Q(kk)*u2); p89={u1:1,u2:Q(74)/5}
  for i,j in ((1,2),(1,3),(2,3)): nz30((f89(i).diff(u1)*f89(j).diff(u2)-f89(i).diff(u2)*f89(j).diff(u1)).subs(p89),f"89J{i}{j}")
  nz30(2*f89(2).diff(u1).subs(p89)*f89(2).diff(u2).subs(p89),"89D"); cz(H(z,X).norm(),"89a")
  J89=M([[f89(k).diff(v) for v in (u1,u2)] for k in (1,2)]).subs(p89)
  fab=J89.T.LUsolve(M([f89(3).diff(u1),f89(3).diff(u2)]).subs(p89)); nz30(fab[0],"89fa"); nz30(fab[1],"89fb")
  Hu=lambda k:sp.diag(f89(k).diff(u1,2),f89(k).diff(u2,2)).subs(p89)
  nz30(sum(e**2 for e in J89.T.inv()*(Hu(3)-fab[0]*Hu(1)-fab[1]*Hu(2))*J89.inv()),"89H")
  for sgn in (1,-1):
   lr=M([-7/Q(74),4/Q(74)-sgn*I*R(3,5),3/Q(74)+sgn*I*R(4,5)]); cz(lr.dot(lr),"89n"); cz(gr(rhot).subs(pt1).dot(lr),"89o"); cz((lr.T*H(rhot,X).subs(pt1)*lr)[0,0]-5/Q(74),"89b")
  rp,r2,r3=Q((x-1)**2+y**2+z**2),Q((x-1)**2+z**2),Q(y**2+z**2)
  for a,b,pt,nm,ev in [(z,rhot,pt1,"dp1",R(12,37)),(rho,rp,{x:2,y:1,z:1},"dp2",R(-2,15)),(rho,r2,{x:2,y:1,z:1},"dp3",R(3,5)),(rho,r3,{x:1,y:2,z:3},"dp4",R(-24,65))]:
   m2_id(a,b,pt,nm); ga,gbn=gr(a),gr(a+b); cz(ga.cross(gbn).dot(gr(gbn.dot(gbn))).subs(pt)-ev,nm+"V")
  for a,b,nm in [(z,rp,"ps"),(r0,rp,"ss")]:
   ga,gb=gr(a),gr(b); V=ga.cross(gb)
   for e in (ga.dot(ga),ga.dot(gb),gb.dot(gb)): cz(V.dot(gr(e)),nm)
 else: raise ValueError(c)
 return True
d=json.loads(sys.stdin.read() or "{}"); ct,cs=d.get("certificate"),d.get("cases",[])
out=[i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct,dict) and ct.get("kind")=="run_cases" and isinstance(ct.get("cases"),list) else []
print(json.dumps({"closed":out}))
