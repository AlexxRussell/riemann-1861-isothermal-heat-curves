import json, sys
import sympy as sp

def req(c, m):
    if not c: raise AssertionError(m)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    d = json.loads(raw); cert = d.get("certificate"); cases = set(d.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p6b-v4-check": return []
    rc = cert.get("run", [])
    if not isinstance(rc, list): return []
    closed = []
    X, Y, Z, t, t0 = sp.symbols("X Y Z t t0", real=True)
    tau = t - t0
    S = sp.simplify
    G = lambda f: [f.diff(v) for v in (X,Y,Z)]
    D = lambda u, v: sum(a*b for a,b in zip(u,v))
    CR = lambda u, v: [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
    L = lambda f: sum(f.diff(v,2) for v in (X,Y,Z))
    def zm(e, rel=None, var=None):
        if rel is None: return S(e) == 0
        _, r = sp.div(sp.expand(e), rel, var)
        return S(sp.expand(r)) == 0
    def cf(u, f, g, fac, nm, rel=None, var=None):
        req(zm(u.diff(t)-L(u), rel, var), nm+" h")
        cr = CR(G(u), [z.diff(t) for z in G(u)]); cfg = CR(G(f), G(g))
        req(any(z != 0 for z in cfg), nm+" d")
        for i in range(3): req(zm(cr[i]-fac*cfg[i], rel, var), nm+" f")

    if "d_q_sec10" in rc and "d_q_sec10" in cases:
        p,q,a,b,N=sp.symbols("p q a b N",real=True,nonzero=True); xx,yy=sp.symbols("xx yy"); F=sp.Function("F")(xx,yy)
        ED=lambda f:p*(p+1)*f.diff(xx,2)+2*p*q*f.diff(xx,yy)+q*(q+1)*f.diff(yy,2)
        PD=lambda f:4*xx*f.diff(xx,2)+4*yy*f.diff(yy,2)+2*(1-p)*f.diff(xx)+2*(1-q)*f.diff(yy)
        MD=lambda f:p*(p+1)*f.diff(xx,3)+p*q*(f.diff(xx,2,yy)+f.diff(xx,yy,2))+q*(q+1)*f.diff(yy,3)
        req(S(ED(PD(F))-PD(ED(F))-8*MD(F))==0,"Dc")
        xd,yd=X**2-p*Z**2,Y**2-q*Z**2; Ad,Bd,Cd=p*(p+1),p*q,q*(q+1)
        for f2 in (Cd*xx**2-Ad*yy**2,2*Cd*xx*yy-2*Bd*yy**2):
            Pf2=PD(f2); c1,c2=Pf2.diff(xx),Pf2.diff(yy); ell=-c2*xx+c1*yy; Pell,P2=PD(ell),PD(Pf2)
            req(S(ED(f2))==0 and all(S(e)==0 for e in (P2.diff(xx),P2.diff(yy),Pell.diff(xx),Pell.diff(yy))),"Dg1")
            Fd=f2+N*ell+tau*(Pf2+N*Pell)+tau**2*P2/2; d0=f2.diff(xx)*c2-f2.diff(yy)*c1
            req(S(ED(Fd))==0 and S(Fd.diff(t)-PD(Fd))==0 and S(Fd.diff(xx)*Fd.diff(yy,t)-Fd.diff(yy)*Fd.diff(xx,t)-d0+N*(c1**2+c2**2))==0,"Dg2")
        req(S((xd+yd).subs(q,-p)-Y**2-X**2)==0 and S(-xd/p-Z**2+X**2/p)==0 and PD(2*Cd*xx*yy-2*Bd*yy**2).subs({p:3,q:3})==-96*(xx+yy),"Drd")
        r=X**2+Z**2; h=(q+1)*r+2*(Y**2-q*Z**2)
        req(S(L(h)-8)==0 and S(L(h**2)-8*(q**2-1)*r-32*h)==0 and S(L(h-2*r))==0,"D1")
        cf(r**2+16*t*r+32*t**2+h+8*t,r,h,-16,"D1w")
        r1=X**2+Y**2+Z**2; h1=(X**2-p*Z**2)-(1-p)*r1/3
        req(S(L(h1))==0 and S(D(G(r1),G(h1))-4*h1)==0,"Dr")
        cf(r1**2+20*t*r1+60*t**2+h1,r1,h1,-20,"Drw")
        xq,yq=X**2+2*a*Z,Y**2+2*b*Z
        EQ=lambda f:a*f.diff(xx,2)+b*f.diff(yy,2)
        PQ=lambda f:4*xx*f.diff(xx,2)+4*yy*f.diff(yy,2)+2*f.diff(xx)+2*f.diff(yy)+4*(a**2*f.diff(xx,2)+2*a*b*f.diff(xx,yy)+b**2*f.diff(yy,2))
        MQ=lambda f:a*f.diff(xx,3)+b*f.diff(yy,3)
        req(S(EQ(PQ(F))-PQ(EQ(F))-8*MQ(F))==0,"Qc")
        Fq=xx*yy+N*(xx-2*yy)+tau*(2*(xx+yy)+8*a*b-2*N)+4*tau**2
        req(S(EQ(Fq))==0 and S(Fq.diff(t)-PQ(Fq))==0 and S(Fq.diff(xx)*Fq.diff(yy,t)-Fq.diff(yy)*Fq.diff(xx,t)-2*(yy-xx)-6*N)==0,"Qg")
        rq,hq=X**2+Y**2,(X**2+2*a*Z)-(Y**2-2*a*Z)
        req(S(L(hq**2-rq**2/2-8*a**2*rq))==0,"Qo")
        cf(rq**2+16*t*rq+32*t**2+hq,rq,hq,-16,"Qow")
        s=sp.Symbol("s"); Av,Bv,lv=sp.Matrix(sp.symbols("a1:4")),sp.Matrix(sp.symbols("b1:4")),sp.Matrix(sp.symbols("l1:4"))
        m11,m12,m13,m22,m23,m33=sp.symbols("m11 m12 m13 m22 m23 m33"); cc=sp.Symbol("cc")
        M=sp.Matrix([[m11,m12,m13],[m12,m22,m23],[m13,m23,m33]])
        Qf=lambda v:(v.T*M*v+lv.T*v)[0]+cc
        req(sp.expand(Qf((1-s)*Av+s*Bv)-Qf(Av)-s*(Qf(Bv)-Qf(Av))+s*(1-s)*((Bv-Av).T*M*(Bv-Av))[0])==0,"s10")
        closed.append("d_q_sec10")

    if "p_j_c_h_witnesses" in rc and "p_j_c_h_witnesses" in cases:
        k,d,a,c,s,d1,d2,uu,vv,d1r,d1i=sp.symbols("k d a c s d1 d2 uu vv d1r d1i",real=True)
        Ap,kp=sp.Symbol("Ap",positive=True),sp.Symbol("kp",positive=True)
        h1=Y**2+k*Z**2
        req(L(X)==0 and D(G(X),G(X))==1 and D(G(X),G(h1))==0 and S(L(h1)-2*(1+k))==0 and S(D(G(h1),G(h1))-4*k*h1-4*(1-k)*Y**2)==0,"P1o")
        cf(h1+2*(1+k)*t+sp.exp(X+t),X,h1,-sp.exp(X+t),"P1w")
        h2=Y**2+2*d*Z
        req(D(G(X),G(h2))==0 and S(L(h2)-2)==0 and S(D(G(h2),G(h2))-4*h2-4*d**2+8*d*Z)==0,"P2o")
        cf(h2+2*t+sp.exp(X+t),X,h2,-sp.exp(X+t),"P2w")
        rcs=c**2+s**2-1; h3=(c*X+s*Y+d)**2+Z**2
        req(zm(D(G(h3),G(h3))-4*h3,rcs,c) and zm(L(h3)-4,rcs,c) and S(D(G(X),G(h3))-2*c*(c*X+s*Y+d))==0,"P3o")
        cf(X**3+6*t*X+h3+4*t,X,h3,-6,"P3w",rcs,c)
        rj,hj=X**2+Z**2,X*Y+a*Z
        req(S(D(G(rj),G(rj))-4*rj)==0 and S(L(rj)-4)==0 and S(L(hj))==0 and S(D(G(rj),G(hj))-2*hj)==0 and S(D(G(hj),G(hj))-rj-a**2-Y**2+Z**2)==0,"Jo")
        rv=sp.Symbol("rv",positive=True); U,V=sp.Function("U")(rv),sp.Function("V")(rv)
        req(S(L(U.subs(rv,rj)+hj*V.subs(rv,rj))-(4*rv*U.diff(rv,2)+4*U.diff(rv)).subs(rv,rj)-hj*(4*rv*V.diff(rv,2)+8*V.diff(rv)).subs(rv,rj))==0,"JL")
        cf(rj**2+16*t*rj+32*t**2+hj,rj,hj,-16,"Jw")
        xc,yc=X**2+(Z-d1)**2,(c*X+s*Y)**2+(Z-d2)**2
        req(S(D(G(xc),G(xc))-4*xc)==0 and zm(D(G(yc),G(yc))-4*yc,rcs,c) and S(L(xc)-4)==0 and zm(L(yc)-4,rcs,c) and S(D(G(xc),G(yc))-4*(c*X*(c*X+s*Y)+(Z-d1)*(Z-d2)))==0,"Cro")
        cf(xc**2+16*t*xc+32*t**2+yc+4*t,xc,yc,-16,"Crw",rcs,c)
        ruv=uu**2-vv**2-1; wc=(uu*X+sp.I*vv*Y)**2+(Z-(d1r+sp.I*d1i))**2
        req(zm(D(G(wc),G(wc))-4*wc,ruv,uu) and zm(L(wc)-4,ruv,uu) and zm(sum(g*sp.conjugate(g) for g in G(wc))-4*sp.re(wc)-8*(uu**2*vv**2*(X**2+Y**2)+d1i**2),ruv,uu),"Cco")
        fw=sp.I*Ap*wc+4*sp.I*Ap*t+wc**2+16*t*wc+32*t**2
        req(zm(fw.diff(t)-L(fw),ruv,uu),"CcL")
        cf(sp.re(fw),sp.re(wc),sp.im(wc),16*(Ap+2*sp.im(wc)),"Ccw",ruv,uu)
        wh=Z+kp*(X+sp.I*Y)**2
        req(S(D(G(wh),G(wh))-1)==0 and S(L(wh))==0 and S(sum(abs(g)**2 for g in G(wh))-1-8*kp**2*(X**2+Y**2))==0,"Ho")
        fh=sp.I*Ap*wh+wh**3+6*t*wh
        req(S(fh.diff(t)-L(fh))==0,"HL")
        cf(sp.re(fh),sp.re(wh),sp.im(wh),6*(Ap+6*sp.re(wh)*sp.im(wh)),"Hw")
        closed.append("p_j_c_h_witnesses")
    return closed

print(json.dumps({"closed": close_cases()}))
