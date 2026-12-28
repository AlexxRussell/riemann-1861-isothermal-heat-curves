import json, sys
from fractions import Fraction as F
from itertools import product
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    data = json.loads(raw)
    cert = data.get("certificate"); cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2b3-check": return []
    rc = cert.get("run", [])
    if not isinstance(rc, list): return []
    closed = []
    if "repeated_and_lap" in rc and "repeated_and_lap" in cases:
        # 1. Exact rotation checks (all combinations)
        cnt = 0
        for a, b, q, y in product(map(F, [-2, 1, 4, 9]), map(F, [1, 4, 9]),
                                  map(F, [0, 1, 3, 4]), map(F, [1, 2, 3])):
            H, h, P0, Q, A, c, u = map(F, [2, -3, 2, 7, -4, 3, -2])
            t = b/(1 + y*y)
            if t == a or t == q: continue
            M = u*u*a*a*b; B = H*H*h; m = M/B; x = -u*(a + b/2); X = x + u*t
            L = u*u*(b*b/4 - a*b); beta = u*(t - a)*y; V = c*u*t*(t - q)*y
            req(beta**2 == L + M/t - X**2, "beta2")
            Y = lambda z: Q - m + (P0/2 - (q + b/2)*c*u)*z + c*u*z*z
            dpsi = (Y(t) - Y(b))/y; rpsi = u*(b - t)/y; tpsi = V/y
            req(dpsi == -t*y*(P0/2 + c*u*(t - q + b/2)), "dpsi")
            req(rpsi - beta == u*a*y, "rpsi-beta")
            req(((1 - y*y)*X + 2*y*beta)/(1 + y*y) == u*(b/2 - a), "K1K2")
            req(((1 - y*y)*beta - 2*y*X)/(1 + y*y) == u*a*y, "J1")
            req(V + dpsi + y*(P0*t + Q - Y(t) + tpsi) == m*y, "d1")
            req(-y*(V + dpsi) + P0*t + Q - Y(t) + tpsi == m + b*(P0/2 + c*u*b/2), "c1")
            req((1 + y*y)*(dpsi + y*tpsi) == -b*(P0/2 + c*u*b/2)*y, "Ev log y")
            req((1 + y*y)*(-y*dpsi + tpsi) == c*u*b*(b - q) + b*(P0/2 + c*u*b/2 - c*u*q)*y*y, "N1 y")
            cnt += 1
        req(cnt > 100, "rotation count")
        # 2. Check (2) inverse metric and Laplacian formula for basic b0(u0, v)
        u0, v, tau = sp.symbols("u0 v tau", real=True)
        a0 = sp.Function("a0")(u0); S = sp.Function("S")(u0); L0 = sp.Function("L0")(u0)
        P0 = sp.Function("P0")(u0); Y0 = sp.Function("Y0")(tau); t_ = sp.Symbol("t_", real=True)
        R0 = a0 - v; l1 = L0 + P0*v; b0 = sp.Function("b0")(u0, v)
        # g in (u0, v, tau): ds^2 = R0^2 (du0 + Y0 S dtau)^2 + (dv + Y0 t_ dtau)^2 + l1^2 dtau^2
        g = sp.Matrix([
            [R0**2, 0, Y0*S*R0**2],
            [0, 1, Y0*t_],
            [Y0*S*R0**2, Y0*t_, Y0**2*(S**2*R0**2 + t_**2) + l1**2],
        ])
        req(sp.simplify(g.det() - (R0*l1)**2) == 0, "det g")
        ginv = g.inv()
        req(sp.simplify(ginv[0, 0] - (R0**(-2) + Y0**2*S**2/l1**2)) == 0, "ginv00")
        req(sp.simplify(ginv[0, 1] - Y0**2*S*t_/l1**2) == 0, "ginv01")
        req(sp.simplify(ginv[1, 1] - (1 + Y0**2*t_**2/l1**2)) == 0, "ginv11")
        # 3. Verify (5) B_* and G_* directly from straight-line coords (u0, v)
        kap0 = sp.Function("kap0")(u0); D0, C0 = sp.symbols("D0 C0", real=True)
        J0 = L0 + a0*P0
        r_rules = {
            a0.diff(u0): (kap0*J0 + t_)/S,
            S.diff(u0): -P0*kap0,
            L0.diff(u0): -a0*P0.diff(u0),
            kap0.diff(u0): (-D0*kap0 + P0*kap0**2)/S,
        }
        def du(ex): return sp.simplify(ex.diff(u0).subs(r_rules))
        # Use T_s = v - r_*, eta = S*(a0 - v), z0 = log(eta)
        # grad r_* = (-t_/eta) B1 + 1 K0; grad z0 = (kap0*l1/eta + t_*S/eta^2) B1 + (-S/eta) K0
        eta = S*R0; g_s = 1 + t_**2/eta**2
        B1r = -t_/eta; K0r = 1
        B1z = kap0*l1/eta + t_*S/eta**2; K0z = -S/eta
        Bs = sp.simplify(B1r*B1z + K0r*K0z)
        req(sp.simplify(Bs - (-t_*kap0*l1/eta**2 - g_s*S/eta)) == 0, "B_*")
        # Plane divergence: div(f B1 + h K0) = (du(f) + (h*R0).diff(v))/R0
        div_gr = sp.simplify((du(B1r) + (K0r*R0).diff(v))/R0)
        # Nabla log l1 . grad r_* = ((-P0')*B1r + P0*K0r)/l1 (B1 l1 = (J0' - P0' R0 - P0 a0')/R0 = -P0')
        req(sp.simplify((du(l1) - 0)/R0 - (-P0.diff(u0))) == 0, "B1 l1")
        gradl_r = (-P0.diff(u0)*B1r + P0*K0r)/l1
        Gs = sp.simplify(div_gr + gradl_r)
        Gs_exp = t_*kap0*l1/(R0*eta**2) + (g_s - 2)*S/eta + (P0 + t_*P0.diff(u0)/eta)/l1
        req(sp.simplify(Gs - Gs_exp) == 0, "G_*")
        # Triple pole at eta = 0 (v = a0 - ep/S) for a0' != 0:
        ep = sp.Symbol("ep", positive=True)
        Gs_ep = sp.simplify(Gs_exp.subs(v, a0 - ep/S))
        req(sp.simplify((Gs_ep*ep**3).subs(ep, 0) - t_*S*(kap0*J0 + t_)) == 0, "triple pole")
        req(sp.simplify(sp.cancel(g_s.subs(v, a0 - ep/S)*ep**2).subs(ep, 0) - t_**2) == 0, "double pole")
        # Case a0' == 0 (kap0 = -t_/J0, P0 const): exact Laurent form and -S*e0_0
        J0c, P0c, e00, e01, e20, e21, e30, Sv = sp.symbols("J0c P0c e00 e01 e20 e21 e30 Sv", real=True)
        Gs_a0 = t_*(-t_/J0c)*(J0c - P0c*ep/Sv)/((ep/Sv)*ep**2) + (t_**2/ep**2 - 1)*Sv/ep + P0c/(J0c - P0c*ep/Sv)
        req(sp.simplify(Gs_a0 - (t_**2*P0c/(J0c*ep**2) - Sv/ep + P0c/(J0c - P0c*ep/Sv))) == 0, "Gs a0'=0")
        rel = sp.series((e00 - e01*ep/Sv)*Gs_a0 + (e20 - e21*ep/Sv)*(1 + t_**2/ep**2) - e30, ep, 0, 0).removeO()
        req(sp.simplify(rel.coeff(ep, -2) - t_**2*(e00*P0c/J0c + e20)) == 0, "a0'=0 c-2")
        req(sp.simplify(rel.coeff(ep, -1).subs(e21, -e01*P0c/J0c) + Sv*e00) == 0, "a0'=0 c-1")
        # Check W1 z0 = l1*kap0/R0 and W1(log(kap0/R0)) = -D0 - W1 z0
        W1_eta = sp.simplify(S*du(eta) + t_*eta.diff(v))
        req(sp.simplify(W1_eta - S*l1*kap0) == 0, "W1 eta")
        W1_logk = sp.simplify((S*du(kap0/R0) + t_*(kap0/R0).diff(v))/(kap0/R0))
        req(sp.simplify(W1_logk + D0 + l1*kap0/R0) == 0, "W1 log kap")
        closed.append("repeated_and_lap")
    return closed

print(json.dumps({"closed": close_cases()}))
