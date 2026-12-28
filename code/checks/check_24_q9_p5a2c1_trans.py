import json, sys
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    data = json.loads(raw)
    cert = data.get("certificate"); cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2c1-check": return []
    rc = cert.get("run", [])
    if not isinstance(rc, list): return []
    closed = []
    if "trans_classification" in rc and "trans_classification" in cases:
        s, c = sp.symbols("s c", real=True)
        B = sp.Function("B")(s); K = sp.Function("K")(s); P_ = sp.Function("P")(s)
        L = sp.Symbol("L", real=True)
        d1 = lambda e: sp.simplify(e.diff(s).subs({B.diff(s): L + K, K.diff(s): -K**2/B, P_.diff(s): (L - K)*P_/B}))
        d2 = lambda e: d1(d1(e))
        Kpp = sp.factor(d2(K)); sK2Bpp = sp.factor(d2(s*K + 2*B))
        req(sp.simplify(Kpp - (L + 3*K)*K**2/B**2) == 0, "Kpp")
        req(sp.simplify(d1(sK2Bpp/Kpp) + (3*L**2 + 10*L*K + 15*K**2)/(L + 3*K)**2) == 0, "ratio deriv")
        req(10**2 - 4*3*15 == -80, "disc")
        X, Y, Z, a0, t = sp.symbols("X Y Z a0 t", real=True)
        g = sp.Function("g")(Y); sq = sp.sqrt(1 + a0**2)
        Xp = (Z + a0*X)/sq; Yp = (X - a0*Z)/sq; Zp = Y
        req(sp.simplify((Z + a0*X) - sq*Xp) == 0, "plane r")
        req(sp.simplify((X + g) - a0*(Z + a0*X)/(1 + a0**2) - (Yp/sq + g.subs(Y, Zp))) == 0, "plane s")
        g0 = sp.Function("g0")(s); f0 = sp.Function("f0")(s)
        u_ = f0 + sp.exp(-2*s)*g0
        v_ = u_.diff(s) - c; w_ = u_*v_.diff(s) + v_**2; t0_ = sp.expand(w_ - u_*(2*v_ + c))
        E2 = sp.Symbol("E2")
        T_g = sp.expand(t0_.subs(sp.exp(-2*s), E2)).coeff(E2, 2)
        T_claim = sp.expand(((g0**2).diff(s) - 6*g0**2).diff(s)/2 - 2*((g0**2).diff(s) - 6*g0**2))
        req(sp.simplify(T_g - T_claim) == 0, "T_g")
        c6 = sp.expand(sp.expand((u_*t0_).diff(s) - 2*c*t0_).subs(sp.exp(-2*s), E2)).coeff(E2, 3)
        req(sp.simplify(c6 - sp.expand((g0*T_claim).diff(s) - 6*g0*T_claim)) == 0, "c6")
        a2, a1, a0_ = sp.symbols("a2 a1 a0_", real=True)
        uq = a2*s**2 + a1*s + a0_; vq = uq.diff(s) - c; wq = uq*vq.diff(s) + vq**2
        tq = sp.expand(wq - uq*(2*vq + c))
        req(sp.simplify(sp.Poly(tq, s).coeff_monomial(s**3) + 4*a2**2) == 0, "quad t0")
        req(sp.simplify(sp.Poly((uq*tq).diff(s) - 2*c*tq, s).coeff_monomial(s**4) + 20*a2**3) == 0, "quad last")
        ua = a1*s + a0_; va = a1 - c; wa = va**2; ta = wa - ua*(2*va + c)
        req(sp.simplify((ua*ta).diff(s) - 2*c*ta - va*((va - c)*va - 2*(2*va + c)*ua)) == 0, "affine")
        h, hs, A, Dr, Di = sp.symbols("h hs A Dr Di", real=True)
        S_ = Dr*sp.exp(c*h)*sp.cos(c*hs) - Di*sp.exp(c*h)*sp.sin(c*hs)
        dot3 = lambda f1, f2: A**2*sp.exp(2*S_)*(f1.diff(h)*f2.diff(h) + f1.diff(hs)*f2.diff(hs)) + f1.diff(Z)*f2.diff(Z)
        lap3 = lambda f1: A**2*sp.exp(2*S_)*(f1.diff(h, 2) + f1.diff(hs, 2)) + f1.diff(Z, 2)
        r_ = Z + h; ft3 = S_*sp.exp(-2*c*r_); ut3 = r_ + sp.exp(4*c**2*t)*ft3
        req(sp.simplify(dot3(r_, r_) - (1 + A**2*sp.exp(2*S_))) == 0, "T3 g11")
        req(sp.simplify(dot3(r_, S_) - c*A**2*S_*sp.exp(2*S_)) == 0, "T3 g12")
        req(sp.simplify(dot3(S_, S_) - A**2*c**2*(Dr**2 + Di**2)*sp.exp(2*S_ + 2*c*h)) == 0, "T3 g22")
        req(sp.simplify(lap3(r_)) == 0 and sp.simplify(lap3(S_)) == 0, "T3 harm")
        req(sp.simplify(lap3(ft3) - 4*c**2*ft3) == 0 and sp.simplify(ut3.diff(t) - lap3(ut3)) == 0, "T3 heat")
        rs_, Ss_ = sp.symbols("rs_ Ss_", real=True); u3p = rs_ + sp.exp(4*c**2*t)*Ss_*sp.exp(-2*c*rs_)
        req(sp.simplify(u3p.diff(rs_)*u3p.diff(t).diff(Ss_) - u3p.diff(Ss_)*u3p.diff(t).diff(rs_) - 4*c**2*sp.exp(-2*c*rs_ + 4*c**2*t)) == 0, "T3 jac")
        a = sp.Symbol("a", real=True, nonzero=True)
        rho = sp.sqrt(X**2 + Y**2); th = sp.atan2(Y, X); pv = sp.log(rho) + a*Z; qv = th*sp.exp(-a*Z)
        lap = lambda f1: sum(f1.diff(co, 2) for co in (X, Y, Z))
        dot = lambda f1, f2: sum(f1.diff(co)*f2.diff(co) for co in (X, Y, Z))
        req(sp.simplify(dot(pv, pv) - (1/(X**2 + Y**2) + a**2)) == 0, "T4 g11")
        req(sp.simplify(dot(pv, qv) + a**2*qv) == 0, "T4 g12")
        req(sp.simplify(dot(qv, qv) - (sp.exp(-2*pv) + a**2*qv**2)) == 0, "T4 g22")
        req(sp.simplify(lap(pv)) == 0 and sp.simplify(lap(qv) - a**2*qv) == 0, "T4 p,q")
        req(sp.simplify(lap(pv*qv) - a**2*(pv - 2)*qv) == 0, "T4 pq")
        ut4 = pv + sp.exp(a**2*t)*qv; req(sp.simplify(ut4.diff(t) - lap(ut4)) == 0, "T4 heat")
        ps_, qs_ = sp.symbols("ps_ qs_", real=True); u4p = ps_ + sp.exp(a**2*t)*qs_
        req(sp.simplify(u4p.diff(ps_)*u4p.diff(t).diff(qs_) - u4p.diff(qs_)*u4p.diff(t).diff(ps_) - a**2*sp.exp(a**2*t)) == 0, "T4 jac")
        closed.append("trans_classification")
    return closed

print(json.dumps({"closed": close_cases()}))
