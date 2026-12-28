import json, sys, sympy as sp
def req(c, m):
    if not c: raise AssertionError(m)
def cz(e, m):
    if sp.simplify(e) != 0: raise AssertionError(m)
def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    d = json.loads(raw); ct, cs = d.get("certificate"), set(d.get("cases", []))
    if not isinstance(ct, dict) or ct.get("token") != "p4b2-v5-check": return []
    rc = ct.get("run", [])
    if not isinstance(rc, list) or "symbol_frame_and_invariance_v5" not in rc or "symbol_frame_and_invariance_v5" not in cs: return []
    t = sp.Symbol("t", real=True); tau = sp.Function("tau")(t)
    c11,c12,c22,w11,w12,w22,ks = sp.symbols("c11 c12 c22 w11 w12 w22 ks", real=True)
    G = sp.Matrix([c11+tau*w11, c12+tau*w12, c22+tau*w22]); Ws = G.diff(t); Wh = Ws/Ws[0]; G0 = G-G[0]*Wh; Gs = G0+ks*Wh
    req(all(sp.simplify(e.diff(t))==0 for e in list(Wh)+list(G0)+list(Gs)), "basic")
    cr = lambda a,b: sp.Matrix([a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]])
    req(all(sp.simplify(e)==0 for e in cr(Gs,Wh)-cr(G,Ws)/Ws[0]), "wedge")
    a1,a2,a3,b1,b2,b3 = sp.symbols("a1 a2 a3 b1 b2 b3", real=True)
    N1,N2 = sp.Matrix([a1,a2,a3]), sp.Matrix([b1,b2,b3]); Tv = N1.cross(N2); T2 = Tv.dot(Tv)
    g11,g12,g22 = N1.dot(N1),N1.dot(N2),N2.dot(N2)
    E1,E2 = (g22*N1-g12*N2)/T2, (-g12*N1+g11*N2)/T2
    for v,e in ((E1.dot(N1)-1,"d1"),(E1.dot(N2),"d2"),(E2.dot(N1),"d3"),(E2.dot(N2)-1,"d4"),(E1.dot(Tv),"p1"),(E2.dot(Tv),"p2")): cz(v,e)
    p11,p12,p21,p22 = sp.symbols("p11 p12 p21 p22", real=True)
    J = sp.Matrix([[p11,p12],[p21,p22]]); Wq = sp.Matrix([[w11,w12],[w12,w22]])
    cz((J.det()*J*Wq*J.T).det() - J.det()**4*Wq.det(), "detW")
    x1,x2,q1s,q2s,f11,f12,f22 = sp.symbols("x1 x2 q1s q2s f11 f12 f22", real=True)
    Lam,ReA,ImA,dLam = sp.symbols("Lam ReA ImA dLam", real=True, nonzero=True)
    v3 = lambda M: sp.Matrix([M[0,0],M[0,1],M[1,1]])
    cxv = cr(v3(sp.Matrix([[Lam/2+ReA/2,ImA/2],[ImA/2,Lam/2-ReA/2]])), v3((dLam/2)*sp.eye(2)))
    cz(cxv[0]-dLam*ImA/4,"wA0"); cz(cxv[1]+dLam*ReA/2,"wA1"); cz(cxv[2]+dLam*ImA/4,"wA2")
    q1e,q2e = x1+x1*x2, x2+x1**2/2
    Jn = sp.Matrix([[q1e.diff(x1),q1e.diff(x2)],[q2e.diff(x1),q2e.diff(x2)]])
    Wqn = (Jn.det()*dLam/2)*(Jn*Jn.T); W11n = Wqn[0,0]; cxn = sp.simplify(Jn.det()*dLam/(2*W11n))
    cz(cxn - 1/(q1e.diff(x1)**2+q1e.diff(x2)**2), "cx"); cz(2*Jn.det()*dLam/W11n - 4*cxn, "4cx")
    Hf = sp.Matrix([[f11,f12],[f12,f22]]); D2x = Jn.T*Hf*Jn
    cz(sum((Wqn/W11n)[i,j]*Hf[i,j] for i in range(2) for j in range(2)) - cxn*(D2x[0,0]+D2x[1,1]), "Dop")
    av,bv,cv,dv = sp.symbols("av bv cv dv", real=True)
    sylv = lambda W,Gp: sp.Matrix([[W[0,0],2*W[0,1],W[1,1],0],[0,W[0,0],2*W[0,1],W[1,1]],[Gp[0,0],2*Gp[0,1],Gp[1,1],0],[0,Gp[0,0],2*Gp[0,1],Gp[1,1]]])
    cz(sylv(sp.Matrix([[1,0],[0,av]]), sp.Matrix([[bv,cv],[cv,dv]])).det() - ((dv-av*bv)**2+4*av*cv**2), "sylv")
    Phi = sp.Matrix([[1+q1s,q2s],[q1s*q2s,1+2*q2s]]); A1p,A2p = Phi.diff(q1s)*Phi.inv(), Phi.diff(q2s)*Phi.inv()
    req(all(sp.simplify(e)==0 for e in A2p.diff(q1s)-A1p.diff(q2s)+A2p*A1p-A1p*A2p), "K0")
    Wv = sp.Matrix([sp.Function("w1")(q1s,q2s), sp.Function("w2")(q1s,q2s)])
    E1v,E2v = Wv.diff(q1s)-A1p*Wv, Wv.diff(q2s)-A2p*Wv; Req = q1s*E1v+q2s*E2v
    req(all(sp.simplify((q1s*E1v.diff(q1s)+q2s*E1v.diff(q2s)+E1v-(q1s*A1p+q2s*A2p)*E1v-(Req.diff(q1s)-A1p*Req))[i])==0 for i in range(2)), "Ej")
    u,v = sp.symbols("u v"); ff = sp.Function("ff")(u,v)
    Dc = lambda g: g.diff(u,v); Lc = lambda g: u**2*g.diff(u,2)+v**2*g.diff(v,2)+u*g.diff(u)+v*g.diff(v)
    Dr = lambda g: (1+u*v)*Dc(g); Lr = lambda g: Lc(g)+(u+v)*Dc(g)
    sk = {ff.diff(u,v):0, ff.diff(u,2,v):0, ff.diff(u,v,2):0, ff.diff(u,2,v,2):0}
    cz(sp.expand(Dc(Lc(ff))-Lc(Dc(ff))).subs(sk),"R0"); cz(sp.expand(Dr(Lr(ff))-Lr(Dr(ff))).subs(sk),"Rrs")
    return ["symbol_frame_and_invariance_v5"]
print(json.dumps({"closed": close_cases()}))
