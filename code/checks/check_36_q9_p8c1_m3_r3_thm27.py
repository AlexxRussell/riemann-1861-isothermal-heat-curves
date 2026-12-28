import json, sys, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def run(c):
    x, y, z, s = sp.symbols("x y z s", real=True)
    X = (x, y, z)
    grad = lambda f: sp.Matrix([sp.diff(f, v) for v in X])
    lap = lambda f: sum(sp.diff(f, v, 2) for v in X)
    def rk3(a, b, pt):
        ga, gb = grad(a), grad(b); V = ga.cross(gb)
        Va = lambda vec: sp.Matrix([sum(V[i]*sp.diff(f, X[i]) for i in range(3)) for f in vec])
        G = sp.Matrix([ga.dot(ga), ga.dot(gb), gb.dot(gb)])
        VG, V2G, V3G = Va(G).subs(pt), Va(Va(G)).subs(pt), Va(Va(Va(G))).subs(pt)
        wd = [sp.simplify(e) for e in VG.cross(V2G)]
        req(any(e != 0 for e in wd), "wedge==0")
        cz(sp.Matrix.hstack(VG, V2G, V3G).det(), "det!=0")
        return wd
    if c == "thm27_all":
        g1, g2, g3, l1, l2, l3 = sp.symbols("g1 g2 g3 l1 l2 l3")
        A = sp.Function("A")(z); B = sp.Function("B")(z); hf = sp.Symbol("hf")
        aa, bb = A*hf/2, B*hf/2
        fq = (g1*aa**2 + 2*g2*aa*bb + g3*bb**2)/2
        lhs_h2 = (2*g1*sp.diff(aa,z)**2 + 4*g2*sp.diff(aa,z)*sp.diff(bb,z) + 2*g3*sp.diff(bb,z)**2
                  + 2*g1*l1*aa**2 + 2*g2*(l1+l2)*aa*bb + 2*g3*l2*bb**2 - 2*l3*fq)
        H2 = (2*g1*sp.diff(A,z)**2 + 4*g2*sp.diff(A,z)*sp.diff(B,z) + 2*g3*sp.diff(B,z)**2
              + (2*l1-l3)*g1*A**2 + 2*(l1+l2-l3)*g2*A*B + (2*l2-l3)*g3*B**2)
        cz(4*lhs_h2/hf**2 - H2, "H2_id")
        # Step 4 cubic R-polynomial and general solutions of R^0, R^3, R^1
        al, be, c1, c2, d1, d2, RR, E = sp.symbols("al be c1 c2 d1 d2 RR E", real=True, nonzero=True)
        A1, A2, P1, P2 = sp.symbols("A1 A2 P1 P2", real=True)
        x1, x2 = sp.symbols("x1 x2", real=True)
        sigR = al*x2 - be*x1; tauR = 2*(x1 - x2) + sp.log(RR)
        Af = A1*sigR + A2*sigR**2/2; Pf = sp.log(E) + P1*sigR + P2*sigR**2/2
        LR = lambda f: sp.diff(f, x1, 2) - sp.diff(f, x1) + sp.exp(tauR)*(sp.diff(f, x2, 2) - sp.diff(f, x2))
        numR = sp.expand(sp.fraction(sp.together(LR(-2*x1 + Af + sp.log(1 + sp.exp(Pf + tauR))).subs({x1:0, x2:0})))[0])
        polyR = sp.Poly(numR, RR)
        req(polyR.degree() == 3, "deg3")
        cz(polyR.coeff_monomial(RR**0) - (be**2*A2 + be*A1 + 2), "R0")
        cz(polyR.coeff_monomial(RR**3) - E**2*(al**2*(A2+P2) - al*(A1+P1) + 2), "R3")
        pAs = -2*s/be + c1*sp.exp(-s/be) + c2
        pBs = 2*s/al + d1*sp.exp(s/al) + d2
        a1s, a2s = sp.diff(pAs, s), sp.diff(pAs, s, 2)
        b1s, b2s = sp.diff(pBs, s), sp.diff(pBs, s, 2)
        cz(be**2*a2s + be*a1s + 2, "R0_sol")
        cz(al**2*b2s - al*b1s + 2, "R3_sol")
        r1 = sp.simplify(polyR.coeff_monomial(RR**1).subs({A1:a1s, A2:a2s, P1:b1s-a1s, P2:b2s-a2s}))
        F0_exp = (al/be)*(2 + c1*(1 + al/be)*sp.exp(-s/be))
        cz(r1.subs(E, 0) - F0_exp, "R1_F0")
        cz(sp.diff(r1, E, 2), "R1_linE")
        cz(sp.diff(r1, E).subs({c1:0, d1:0}) - 2*be*(al + 2*be)/al**2, "R1_F1_const")
        # Converse (X,Y,Z) system checking explicit u_r, v_r formulas (D1 fix)
        al_v, be_v, cE = sp.symbols("al_v be_v cE", real=True, positive=True)
        U = sp.Function("U")(y, z); VV = sp.Function("VV")(y, z)
        Est = cE*sp.exp((be_v - al_v)*x)
        ax = sp.exp(al_v*x)*U; bx = cE*sp.exp(be_v*x)*VV
        ur = sp.exp(al_v*x)*sp.diff(U, y)
        vr = cE*sp.exp(be_v*x)*sp.diff(VV, y)
        cz(vr - Est*sp.exp(al_v*x)*sp.diff(VV, y), "vr_Est_id")
        cz(sp.diff(ax, y) - ur, "Ya_ur")
        cz(sp.diff(bx, y) - vr, "Yb_vr")
        cz(sp.diff(Est, y), "YEst")
        cz(sp.diff(ax, x) - al_v*ax, "Xa")
        cz(sp.diff(bx, x) - be_v*bx, "Xb")
        cz(sp.diff(Est, x) - (be_v - al_v)*Est, "XEst")
        cz(sp.diff(ax, z).subs(sp.diff(U, z), -sp.diff(VV, y)) + vr/Est, "Za_vr")
        cz(sp.diff(bx, z).subs(sp.diff(VV, z), sp.diff(U, y)) - Est*ur, "Zb_ur")
        cz(sp.diff(Est, z), "ZEst")
        w = x + sp.I*y; hc = w + w**2/2
        a1, b1 = sp.exp(z)*sp.re(hc), sp.exp(2*z)*sp.im(hc)
        for f, lk in ((a1,1),(b1,4),(a1*b1,9)): cz(lap(f) - lk*f, f"conv_{lk}")
        rk3(a1, b1, {x:1, y:2, z:0})
    elif c == "prop29_cubic":
        w = x + sp.I*y; c0 = sp.Symbol("c0", real=True, nonzero=True)
        h0, h1, h2, h3, k0, k1, k2, k3 = sp.symbols("h0 h1 h2 h3 k0 k1 k2 k3", real=True)
        hg = (h0 + sp.I*k0) + (h1 + sp.I*k1)*w + (h2 + sp.I*k2)*w**2 + (h3 + sp.I*k3)*w**3
        ag = sp.exp(z)*sp.re(hg); bg = sp.exp(2*z)*(sp.re(hg**2) + c0)
        cg = sp.exp(3*z)*(sp.Rational(2,3)*sp.re(hg**3) + 2*c0*sp.re(hg))
        cz(cg - (2*ag*bg - sp.Rational(4,3)*ag**3), "cub_rel")
        for f, lk in ((ag,1),(bg,4),(cg,9)): cz(lap(f) - lk*f, f"deg3_{lk}")
        # Verify global tr(HG) = 8ab - 8a^3 on general degree-3 h (D2)
        gag, gbg = grad(ag), grad(bg)
        cz(-8*ag*gag.dot(gag) + 4*gag.dot(gbg) - (8*ag*bg - 8*ag**3), "trHG_id")
        a0 = x*sp.exp(z); b0 = (x**2 - y**2 + c0)*sp.exp(2*z)
        wd0 = rk3(a0, b0, {x:1, y:2, z:0})
        req(wd0 == [-8192*c0, 4096*c0, 0], f"wd0={wd0}")
        E_op = lambda f: sp.diff(f, x) + sp.I*sp.diff(f, y)
        Eb_op = lambda f: sp.diff(f, x) - sp.I*sp.diff(f, y)
        W0 = (2*b0 - 4*a0**2, 2*a0)
        H0 = sp.Matrix([[-8*a0, 2], [2, 0]])
        req(H0.det() == -4, "detH")
        cz((sp.Matrix([E_op(a0), E_op(b0)]).T*H0*sp.Matrix([Eb_op(a0), Eb_op(b0)]))[0,0], "herm")
        cz(grad(a0).cross(grad(b0)).dot(sp.Matrix([1, sp.I, 0])) - 2*sp.I*sp.exp(3*z)*(y**2 - c0 - sp.I*x*y), "Vell")
        EW0 = [E_op(W0[0]), E_op(W0[1])]
        cz(EW0[0]/EW0[1] + 2*w*sp.exp(z), "EW_ratio")
        for j in range(2, 7):
            dj = list(W0)
            for _ in range(j): dj = [E_op(f) for f in dj]
            cz(EW0[0]*dj[1] - EW0[1]*dj[0], f"rankdrop_{j}")
        u, v = sp.symbols("u v")
        eu = (u**2 - v**2, sp.I*(u**2 + v**2), 2*u*v)
        Du = lambda f: sum(eu[k]*sp.diff(f, X[k]) for k in range(3))
        a_h = a0.subs(c0, sp.Rational(1,2)); b_h = b0.subs(c0, sp.Rational(1,2))
        Wh = (2*b_h - 4*a_h**2, 2*a_h)
        pf_expr = Du(Wh[0])*Du(Du(Wh[1])) - Du(Wh[1])*Du(Du(Wh[0]))
        pf_pt = sp.factor(pf_expr.subs({x:1, y:2, z:0}))
        Dpf_pt = sp.simplify(Du(pf_expr).subs({x:1, y:2, z:0}))
        q4 = u**4*(2 - sp.I) + u**3*v*(6 - 2*sp.I) - 5*sp.I*u**2*v**2 + u*v**3*(6 + 2*sp.I) + v**4*(-2 - sp.I)
        cz(pf_pt - 32*sp.I*u*v*q4, "pf_fact")
        req(sp.gcd(sp.Poly(q4, u), sp.Poly(Dpf_pt, u)).degree() == 0, "unique_pair")
        hn = w + w**2/2
        an = sp.exp(z)*sp.re(hn); bn = sp.exp(2*z)*(sp.re(hn**2) + sp.Rational(1,2))
        wdn = rk3(an, bn, {x:1, y:2, z:0})
        req(wdn == [204668928, 204668928, 0], f"wdn={wdn}")
        as_, bs_ = sp.symbols("as_ bs_")
        cs_ = 2*as_*bs_ - sp.Rational(4, 3)*as_**3
        mons = [1, as_, bs_, cs_, as_**2, as_*bs_, bs_**2, as_*cs_, bs_*cs_, cs_**2]
        keys = sorted({mk for m in mons for mk in sp.Poly(sp.expand(m), as_, bs_).monoms()})
        Mrel = sp.Matrix([[sp.Poly(sp.expand(m), as_, bs_).coeff_monomial(mk) for m in mons] for mk in keys])
        req(len(Mrel.nullspace()) == 0, "no_quadric")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p8c1-v4-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
