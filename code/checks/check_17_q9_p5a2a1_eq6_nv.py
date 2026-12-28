import json, sys
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip():
        return []
    data = json.loads(raw)
    cert = data.get("certificate")
    cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2a1-check":
        return []
    rc = cert.get("run", [])
    if not isinstance(rc, list):
        return []
    closed = []
    if "nv_and_wedge" in rc and "nv_and_wedge" in cases:
        r, s = sp.symbols("r s", real=True)
        a = sp.Function("a")(r, s); E = sp.Function("E")(r, s)
        K = sp.diff(E, r)/(a*E)
        D2a = sp.diff(a, s, 2)/E**2 - sp.diff(a, s)*sp.diff(E, s)/E**3
        flat = sp.diff(sp.diff(a, s)/E, s) + sp.diff(sp.diff(E, r)/a, r)
        req(sp.simplify(sp.diff(K, r) + a*K**2 + D2a - flat/E) == 0, "K'")
        req(sp.simplify(sp.diff(E/a, r)/(a*E) - (K/a - sp.diff(a, r)/a**3)) == 0, "lap_r")
        H, Hs, Hss, Q = sp.symbols("H Hs Hss Q", positive=True)
        h = Hs/H; B = H*Hs; M = (-B*Q - H*Hss)/2
        req(sp.simplify(sp.cancel(h/2 + 2*M/B)*(-4*Hs) - (4*(Hss + Hs*Q) - 2*Hs**2/H)) == 0, "eq3 equiv")
        g0 = sp.Function("g0")(r, s)
        a_g = g0**2
        eq3_g = 4*(sp.diff(a_g, s, 2) + sp.diff(a_g, s)*Q) - 2*sp.diff(a_g, s)**2/a_g
        req(sp.simplify(eq3_g - 8*g0*(sp.diff(g0, s, 2) + Q*sp.diff(g0, s))) == 0, "eq3 g0")
        x0 = 1/g0; c_val = Q + 2*sp.diff(g0, s)/g0
        req(sp.simplify((sp.diff(x0, s, 2) + c_val*sp.diff(x0, s)).subs(sp.diff(g0, s, 2), -Q*sp.diff(g0, s))) == 0, "x0 ode")
        g, v, vg, vgg, P, t_ = sp.symbols("g v vg vgg P t_", positive=True)
        k_e = P/g + (vg - v/g)/(2*g**2)
        kg = -P/g**2 + (vgg - vg/g + v/g**2)/(2*g**2) - (vg - v/g)/g**3
        G_e = -2*t_**2/g**2; Gr = 2*G_e*(vg - v/g); Qr = -vgg*t_
        req(sp.simplify(Gr + 2*g**2*k_e*G_e - (2*g*t_*Qr/g**2 + 4*g*t_*kg*t_)) == 0, "eq8")
        # Check wedge integral algebraic step (4)
        Aw, Bw, Cw, Dw, Ew, Fw, Pk, x = sp.symbols("Aw Bw Cw Dw Ew Fw Pk x", positive=True)
        h0 = sp.Function("h0")(x)
        Rr = 2*Pk*x**3 + x**4*(h0.diff(x) + h0/x)
        rhs_w = x**4*(Cw + Dw*x) + 2*x**4*Bw*h0 + Rr*(Aw + Bw*x)
        lhs_4 = sp.diff(x*(Aw + Bw*x)**2*h0, x)
        rhs_4 = -2*Pk*(Aw + Bw*x)**2 - x*(Aw + Bw*x)*(Cw + Dw*x) + (Ew + Fw*x)*(Aw + Bw*x)/x**3
        req(sp.simplify((Ew + Fw*x - rhs_w)*(Aw + Bw*x)/x**3 - (rhs_4 - lhs_4)) == 0, "eq4 wedge")
        closed.append("nv_and_wedge")
    return closed

print(json.dumps({"closed": close_cases()}))
