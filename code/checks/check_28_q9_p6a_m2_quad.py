import json, sys
import sympy as sp

def req(c, m):
    if not c: raise AssertionError(m)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    d = json.loads(raw); cert = d.get("certificate"); cases = set(d.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p6a-v3-check": return []
    rc = cert.get("run", [])
    if not isinstance(rc, list): return []
    closed = []
    X, Y, Z, t = sp.symbols("X Y Z t", real=True)
    S = sp.simplify
    G = lambda f: [f.diff(v) for v in (X,Y,Z)]
    D = lambda u, v: sum(p*q for p,q in zip(u,v))
    CR = lambda u, v: [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
    L = lambda f: sum(f.diff(v,2) for v in (X,Y,Z))
    GR = lambda f, g: sp.Matrix([[D(G(f),G(f)),D(G(f),G(g))],[D(G(f),G(g)),D(G(g),G(g))]])
    def zm(e, rel, var):
        _, r = sp.div(sp.expand(e), rel, var)
        return S(sp.expand(r)) == 0

    if "d_c_s_j_q_h_gram" in rc and "d_c_s_j_q_h_gram" in cases:
        p, q, a, b, c, s, k = sp.symbols("p q a b c s k", real=True, nonzero=True)
        a0, b0, c0, d1, d2 = sp.symbols("a0 b0 c0 d1 d2", real=True)
        # D Gram & shifts
        x = X**2-p*Z**2; y = Y**2-q*Z**2
        req(S(GR(x,y)-4*(sp.diag(x,y)+Z**2*sp.Matrix([[p*(p+1),p*q],[p*q,q*(q+1)]])))==sp.zeros(2,2), "DG")
        xs = X**2-p*Z**2+a0*Y+b0*Z; ys = Y**2-q*Z**2+c0*X
        rem = GR(xs,ys).subs({X**2:p*Z**2-a0*Y-b0*Z, Y**2:q*Z**2-c0*X})
        vec = [sp.expand(rem[0,0]), sp.expand(rem[0,1]), sp.expand(rem[1,1])]
        for m, ev in [(Z**2,[4*p*(p+1),4*p*q,4*q*(q+1)]),(X,[0,2*c0,-4*c0]),(Y,[-4*a0,2*a0,0]),(Z,[-4*(p+1)*b0,-2*q*b0,0])]:
            req(all(S(e.coeff(m)-v)==0 for e,v in zip(vec,ev)), f"Ds {m}")
        # C real & complex
        rcs = c**2+s**2-1
        xc = X**2+(Z-d1)**2; yc = (c*X+s*Y)**2+(Z-d2)**2
        req(S(D(G(xc),G(xc))-4*xc)==0 and zm(D(G(yc),G(yc))-4*yc,rcs,c) and S(D(G(xc),G(yc))-4*(c*X*(c*X+s*Y)+(Z-d1)*(Z-d2)))==0, "Cr")
        uu, vv, d1r, d1i = sp.symbols("uu vv d1r d1i", real=True)
        ruv = uu**2-vv**2-1
        wc = (uu*X+sp.I*vv*Y)**2+(Z-(d1r+sp.I*d1i))**2
        req(zm(D(G(wc),G(wc))-4*wc,ruv,uu) and zm(L(wc)-4,ruv,uu) and zm(sum(e*sp.conjugate(e) for e in G(wc))-4*sp.re(wc)-8*(uu**2*vv**2*(X**2+Y**2)+d1i**2),ruv,uu), "Cc")
        # J shifts & j=3 poles
        rj = X**2+Z**2; hj = X*Y+a0*Z
        req(S(D(G(rj),G(hj))-2*hj)==0 and S(D(G(hj),G(rj+b0*X+c0*Y))-(2*hj+b0*Y+c0*X))==0, "Js")
        us, fs, gs = sp.symbols("us fs gs"); vs = gs/(2*us); ws = (fs-vs**2)/(2*us)
        req(sp.expand(4*ws**2).coeff(us,-6)==gs**4/16 and sp.expand(4*ws*vs).coeff(us,-4)==-gs**3/4, "j3")
        # Q Gram & sec 6 (+H^2 and A=C exact identity!)
        xq = X**2+2*a*Z; yq = Y**2+2*b*Z
        req(S(GR(xq,yq)-4*(sp.diag(xq,yq)+sp.Matrix([[a**2,a*b],[a*b,b**2]])-2*Z*sp.diag(a,b)))==sp.zeros(2,2), "QG")
        aa,B,C,Dm,E_,F_,G_,H_,As = sp.symbols("aa B C Dm E_ F_ G_ H_ As", real=True)
        xs6 = X**2+2*aa*Y; ys6 = C*Z**2+2*(B*Y+E_*X+H_)*Z+(As*Y**2+2*Dm*X*Y+2*F_*X+2*G_*Y)
        req(sp.expand(D(G(xs6),G(ys6))/4-((E_*X+aa*B)*Z+Dm*X*Y+F_*X+aa*(As*Y+Dm*X+G_)))==0, "s6N")
        ys6b = ys6.subs({B:0,E_:0,Dm:0,F_:0})
        req(sp.expand(D(G(ys6b),G(ys6b))/4-(C*ys6b+As*(As-C)*Y**2+2*G_*(As-C)*Y+G_**2+H_**2))==0, "s6y")
        Cnz = sp.Symbol("Cnz", real=True, nonzero=True)
        ys6c = Cnz*(Y**2+Z**2)+2*G_*Y+2*H_*Z
        req(S(xs6+ys6c/Cnz-(X**2+(Y+G_/Cnz+aa)**2+(Z+H_/Cnz)**2-(G_/Cnz+aa)**2-(H_/Cnz)**2))==0, "s6AC")
        # Family S (Gram in (x,y) and (x',y'), rank, heat L6/L4, witness)
        xS = X**2+2*a*Y; yS = Y**2+Z**2
        req(S(GR(xS,yS)-4*(sp.Matrix([[xS+a**2,0],[0,yS]])+Y*sp.Matrix([[-2*a,a],[a,0]])))==sp.zeros(2,2), "SG")
        req(all(S(e-v)==0 for e,v in zip(CR(G(xS),G(yS)),[4*a*Z,-4*X*Z,4*X*Y])), "SCr")
        xp = X**2+Y**2+Z**2; yp = (Y-a)**2+Z**2
        req(S(D(G(xp),G(xp))-4*xp)==0 and S(D(G(yp),G(yp))-4*yp)==0 and S(L(xp)-6)==0 and S(L(yp)-4)==0 and S(D(G(xp),G(yp))-4*(yp+a*(Y-a)))==0, "Sop")
        req(all(S(e-v)==0 for e,v in zip(CR(G(xp),G(yp)),[4*a*Z,-4*X*Z,4*X*(Y-a)])), "SCp")
        uS = xp**2+20*t*xp+60*t**2+yp+4*t
        req(S(uS.diff(t)-L(uS))==0, "Sh")
        crS = CR(G(uS), [z.diff(t) for z in G(uS)]); cfgS = CR(G(xp), G(yp))
        req(all(S(crS[i]+20*cfgS[i])==0 for i in range(3)), "Sw")
        # P3 matrix, H, moving kernel
        jp, kp, Cp = sp.symbols("jp kp Cp", real=True, nonzero=True)
        lam = jp+Cp**2/jp
        req(S(sp.diag(jp,kp)**2+sp.Matrix([[Cp**2,0],[0,0]])-lam*sp.diag(jp,kp)-sp.diag(0,kp*(kp-lam)))==sp.zeros(2,2), "P3")
        wh = Z+k*(X+sp.I*Y)**2; gwh = G(wh)
        req(S(D(gwh,gwh)-1)==0 and S(sum(e*sp.conjugate(e) for e in gwh)-(1+8*k**2*(X**2+Y**2)))==0, "H")
        req(S(GR(X*Y,X*Z)-(sp.Matrix([[Y**2,Y*Z],[Y*Z,Z**2]])+X**2*sp.eye(2)))==sp.zeros(2,2), "mk")
        closed.append("d_c_s_j_q_h_gram")
    return closed

print(json.dumps({"closed": close_cases()}))
