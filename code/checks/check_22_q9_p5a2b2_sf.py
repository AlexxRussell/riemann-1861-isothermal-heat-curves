import json, sys
from collections import defaultdict
from fractions import Fraction as F
from math import factorial
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

class P:
    def __init__(self, v=0):
        if isinstance(v, str): self.d = {(v,): F(1)}
        elif isinstance(v, P): self.d = v.d.copy()
        else: self.d = {(): F(v)} if v else {}
    def add(self, t, c):
        if not c: return
        t = tuple(sorted(t)); self.d[t] = self.d.get(t, 0) + c
        if not self.d[t]: del self.d[t]
    def __add__(self, o):
        x = P(self)
        for t, c in P(o).d.items(): x.add(t, c)
        return x
    __radd__ = __add__
    def __neg__(self): return -1*self
    def __sub__(self, o): return self + (-P(o))
    def __rsub__(self, o): return -self + o
    def __mul__(self, o):
        x = P()
        for t, c in self.d.items():
            for u, d in P(o).d.items(): x.add(t + u, c*d)
        return x
    __rmul__ = __mul__
    def __truediv__(self, o): return self*(F(1)/o)
    def __pow__(self, n):
        p = P(1)
        for _ in range(n): p = p*self
        return p
    def der(self, i):
        x = P()
        for t, c in self.d.items():
            for j, v in enumerate(t):
                if v == "F": continue
                u = t[:j] + t[j+1:]
                if v == "j":
                    if i == "z":
                        x.add(u + ("F", "j"), 2*c); x.add(u + ("j", "j"), -2*c)
                    continue
                x.add(u + (v[0] + "".join(sorted(v[1:] + i)),), c)
        return x
    def group(self):
        d = defaultdict(P)
        for t, c in self.d.items(): d[t.count("j")].add(tuple(q for q in t if q != "j"), c)
        return d

def same(x, y=0):
    req(not (P(x) - P(y)).d, f"nonzero diff: {(P(x)-P(y)).d}")

def assign(poly, fn):
    ans = P()
    for term, coeff in poly.d.items():
        item = P(coeff)
        for v in term: item *= fn(v)
        ans += item
    return ans

def replace(poly, sub):
    return assign(poly, lambda v: sub.get(v, P(v)))

def power(poly, var, n):
    res = P()
    for term, coeff in poly.d.items():
        if term.count(var) == n: res.add(tuple(x for x in term if x != var), coeff)
    return res

def build_sys(mode):
    j, f = P("j"), P("F"); w = f - j
    l = P("a") + P("b")*j if mode == "gen" else P("a")
    dr = lambda x: x.der("r") + l*x.der("z")
    der = lambda x: x.der("z")
    x = (der(l) + w*(1 + l))/2; A = 2*x + 2*j*l
    L = (((w - 2*j)*l - w)*x - dr(x))/2
    G = L - x*x - f*j*l*l - j*dr(l); Theta = G + w*x
    U = dr(L) - 2*(w*l - A - w)*L
    return dict(
        B=der(L) - 2*(w - 2*j)*L + 6*j*Theta - x*(der(A) - w*A),
        A=24*j*G*L - U*(der(A) - w*A - 4*j*w),
        C=6*j*(dr(Theta) + (w + (4*j - w)*l)*Theta + 2*w*L) + (w - 2*j)*U,
        x=x, L=L, U=U,
    )

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    data = json.loads(raw)
    cert = data.get("certificate"); cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2b2-v4-check": return []
    rc = cert.get("run", [])
    if not isinstance(rc, list): return []
    closed = []
    if "canonical_and_balances_v4" in rc and "canonical_and_balances_v4" in cases:
        # D1-D3: verify scaling, w_{r,z_r}=-2 j_r w_r, and FULL tau_s extraction of B_eq, C_eq, A_eq
        H_, Fc, jr, wr, lr, lz, dl, Lsym, tau = sp.symbols("H_ Fc jr wr lr lz dl Lsym tau", nonzero=True)
        hr, fr, Ps, Qs, xs, us, uss, c0, A0, A0s, L_s, M_s, Th, Th_r, hrr = sp.symbols(
            "hr fr Ps Qs xs us uss c0 A0 A0s L_s M_s Th Th_r hrr", nonzero=True)
        mr = jr*hr/wr; cr = 1/mr; Br = jr*hr; Mr = Br*mr
        # Verify w_{r,z_r} = -2 j_r w_r from dz_r/dH = 1/(H w_r), j_r = H^2, w_r = Fc - H^2
        req(sp.simplify((Fc - H_**2).diff(H_)*H_*(Fc - H_**2) - (-2*H_**2*(Fc - H_**2))) == 0, "w_zr")
        # Full tau_s-coefficient extraction from Lemma 5.24 (incl. D_op X_s and R_op tau_s = 2 alpha_s tau_s)
        ms = M_s/Br; Xs = xs + us*tau; Zs = L_s + M_s/tau - Xs**2; Ws = c0*tau*Zs
        Ys = Qs - ms + (Ps/2 + c0*Xs)*tau; alpha_s = A0/2 + Xs
        # Relations: B_r = j_r h_r, c_0 m_s = 1, m_s/h_r = j_r/w_r, c_0 = w_r/B_r
        sub_can = {c0: wr/Br, ms: jr*hr/wr, M_s: Br*jr*hr/wr, fr: wr*lr}
        # 1. tau^1 of D_op X_s
        DX_lhs_1 = uss - 2*us*(Qs - ms)
        DX_rhs_1 = (hr - 2*ms)*us - Ps*xs + 2*c0*L_s
        uss_sol = sp.solve(DX_lhs_1 - DX_rhs_1, uss)[0]
        # 2. tau^1 of R_op Y_s + D_op alpha_s + 2 W_s = 0
        c0r = c0*(Br*c0 - fr - 2*xs)
        xsr = (fr - A0 - Br*c0 + 2*xs)*xs - 2*L_s
        Psr = sp.Symbol("Psr")
        RY_1 = Psr/2 + c0r*xs + c0*xsr + (A0 + 2*xs)*(Ps/2 + c0*xs)
        Da_1 = uss - 2*us*(Qs - ms)
        W2_1 = 2*c0*(L_s - xs**2)
        C_raw = sp.simplify((RY_1 + Da_1 + W2_1).subs(uss, uss_sol))
        req(sp.simplify(C_raw - (Psr/2 + A0*Ps/2 + (hr - 2*ms)*us + 2*c0*L_s)) == 0, "C_raw")
        # Multiply by 6 j_r B_r with Ps = 2 Th / Br, Psr = 2(Th_r - (2 fr + hrr/hr) Th)/Br, 6 M_s u_s = U_s
        Us_s = sp.Symbol("Us_s")
        hrr_sub = -wr - fr - A0 + 4*xs
        C_exp = 6*jr*(Th_r + (wr + (4*jr - wr)*lr)*Th + 2*wr*L_s) + (wr - 2*jr)*Us_s
        C_sub = (6*jr*Br*C_raw).subs({
            Psr: 2*(Th_r - (2*fr + hrr_sub)*Th)/Br,
            Ps: 2*Th/Br,
            us: Us_s/(6*M_s),
        }).subs(sub_can).subs(A0, 2*xs + 2*jr*lr)
        req(sp.simplify(C_sub - C_exp) == 0, "C_eq_extract")
        # 3. tau^0 and tau^1 of D_op(X_s^2 + beta_s^2)
        Ls_s, A0z = sp.symbols("Ls_s A0z")
        D_rhs = (hr - 2*ms - Ps*tau - 2*c0*us*tau**2)*(2*L_s + 2*M_s/tau) + 4*c0*tau*L_s*Xs + 2*c0*M_s*Xs + (A0s - hr*A0)*Xs
        D_lhs_0 = Ls_s - 2*M_s*(-Ps/2 - c0*xs)
        B_raw_0 = sp.simplify(D_lhs_0 - sp.expand(D_rhs).coeff(tau, 0))
        req(sp.simplify(B_raw_0 - (Ls_s - 2*(hr - 2*ms)*L_s + 3*Ps*M_s - xs*(A0s - hr*A0))) == 0, "B_raw_0")
        B_exp = Ls_s*wr/hr - 2*(wr - 2*jr)*L_s + 6*jr*Th - xs*(A0z - wr*A0)
        req(sp.simplify((wr/hr*B_raw_0).subs({Ps: 2*Th/Br, A0s: A0z*hr/wr}).subs(sub_can) - B_exp) == 0, "B_eq_extract")
        D_lhs_1 = 2*M_s*(c0*us)
        A_raw_1 = sp.simplify(D_lhs_1 - sp.expand(D_rhs).coeff(tau, 1))
        req(sp.simplify(A_raw_1 - (2*Ps*L_s + 4*c0*us*M_s - 4*c0*xs*L_s - us*(A0s - hr*A0))) == 0, "A_raw_1")
        Gm_s = sp.Symbol("Gm_s")
        A_exp = 24*jr*Gm_s*L_s - Us_s*(A0z - wr*A0 - 4*jr*wr)
        A_sub = (6*jr*Br*A_raw_1).subs({Ps: 2*(Gm_s + wr*xs)/Br, us: Us_s/(6*M_s), A0s: A0z*hr/wr}).subs(sub_can)
        req(sp.simplify(A_sub - A_exp) == 0, "A_eq_extract")
        # Check (1) identities
        fr_ = wr*lr; xr = (lz + wr*(1 + lr))/2; Ar = 2*xr + 2*jr*lr
        req(sp.simplify((-wr - fr_ - Ar + 4*xr) - (lz - 2*jr*lr)) == 0, "fs/h")
        req(sp.simplify((Ar - fr_)/jr - (lz/jr + 2*lr + (jr + wr)/jr - 1)) == 0, "lap_r")
        dxr = (fr_ - Ar - wr + 2*xr)*xr - 2*Lsym
        req(sp.simplify(2*Lsym - (((wr - 2*jr)*lr - wr)*xr - dxr)) == 0, "2L")
        dAr = 2*dxr + 4*jr*wr*lr**2 + 2*jr*dl
        req(sp.simplify((fr_*Ar - Ar**2/2 - dAr - 2*Lsym)/2 - (Lsym - xr**2 + wr*xr - (jr + wr)*jr*lr**2 - jr*dl)) == 0, "Theta")
        # D5: Pole sign in [j_r^0] B_eq: +1/4 n(n+1)(4n+2) a_lead^2
        u_p, n_p, al_p = sp.symbols("u_p n_p al_p", positive=True)
        ap = al_p*u_p**(-n_p)
        pole_B0 = sp.simplify((-sp.Rational(1,4)*(ap*ap.diff(u_p,3) + 3*ap.diff(u_p)*ap.diff(u_p,2)))*u_p**(2*n_p+3))
        req(sp.simplify(pole_B0 - sp.Rational(1,4)*n_p*(n_p+1)*(4*n_p+2)*al_p**2) == 0, "pole_sign")
        # Nonzero F_c polynomial system
        a, b, Fv, az, bz, ar, br, jv = [P(v) for v in ["a", "b", "F", "az", "bz", "ar", "br", "j"]]
        S = build_sys("gen"); Bg = S["B"].group()
        same(set(Bg) == {0, 1, 2}, 1)
        same(Bg[0], Fv**3*(1 + a) + Fv**2*(a + 1)*az + Fv**2*ar/2 + Fv*(P("arz") - 3*P("azz"))/4 - (a*P("azzz") + P("arzz") + 3*az*P("azz"))/4)
        z = P("Z")
        affine = lambda v: P(0) if v.count("z") >= 2 else (P(v) + z*P(v + "z") if v[0] in "ab" and "z" not in v else P(v))
        Cg = [assign(Bg[i], affine) for i in range(3)]
        same(power(Cg[2], "Z", 2), -6*Fv*(az + Fv*bz)**2)
        same(power(Cg[0], "Z", 1), Fv**3*az + Fv**2*az**2 + Fv**2*P("arz")/2)
        same(replace(replace(power(Cg[1], "Z", 1), {"arz": -2*az*(Fv + az)}), {"az": -Fv*bz}), -4*Fv**3*bz*(1 - bz))
        for eps in (0, 1):
            vals = {"F": Fv, "a": a, "b": b, "az": -eps*Fv, "bz": eps, "ar": ar, "br": br}
            ev = lambda p_: assign(p_, lambda v: vals.get(v, 0))
            same(ev(Bg[0]), Fv**2*(ar/2 + (1 - eps)*Fv*(1 + a)))
            vals["ar"] = -2*(1 - eps)*Fv*(1 + a)
            if eps == 0:
                same(ev(Bg[1]), 4*Fv**2*(1 + a)); vals["a"] = -1; vals["ar"] = 0
                same(ev(Bg[2]), -6*Fv*((Fv*b - 1)**2 + br))
                vals["br"] = -(Fv*b - 1)**2; vals["brr"] = 2*Fv*(Fv*b - 1)**3
                same(ev(S["C"].group()[1]), -3*Fv**3*(Fv*b - 1)**2*(Fv*b - 2)/2)
            else:
                same(ev(Bg[1]), 2*Fv**2*(a + Fv*b)); vals["a"] = -Fv*b; vals["br"] = 0
                same(ev(Bg[2]))
        invF = P("i"); w_ = Fv - jv; y_ = P("y")
        def red(poly):
            ans = P()
            for term, co in poly.d.items():
                mm = min(term.count("F"), term.count("i")); rem = list(term)
                for _ in range(mm): rem.remove("F"); rem.remove("i")
                ans.add(tuple(rem), co)
            return ans
        for eps in (0, 1):
            vals = {"F": Fv, "j": jv, "a": -1 if not eps else -Fv*b, "b": invF if not eps else b, "az": -eps*Fv, "bz": eps}
            ev = lambda p_: red(assign(p_, lambda v: vals.get(v, 0)))
            xv, Lv, Uv = [ev(S[k]) for k in ("x", "L", "U")]
            cub = Uv/6 + (Lv - xv*xv)*y_ - 2*xv*y_*y_ - y_**3
            if eps: same(cub, -(y_ - jv*(-b*w_))**2*(y_ + w_*(-b*w_)))
            else: same(red(cub + (y_ + jv*w_*invF)**3))
        # Zero F_c pole coefficient at 0 and infinity (+ D5 deg bound k=2,3,4)
        zs, bs, ns = sp.symbols("zs bs ns", positive=True)
        j0 = 1/(2*zs); w0 = -j0; l0 = bs*zs**(-ns)
        x0 = (l0.diff(zs) + w0*l0)/2; A0_ = 2*x0 + 2*j0*l0
        L0_ = ((w0 - 2*j0)*l0*x0 - l0*x0.diff(zs))/2
        Th0 = L0_ - x0**2 - j0*l0*l0.diff(zs) + w0*x0
        B0_quad = sp.expand(4*(L0_.diff(zs) - 2*(w0 - 2*j0)*L0_ + 6*j0*Th0 - x0*(A0_.diff(zs) - w0*A0_)))
        req(sp.simplify(B0_quad.subs(bs, 0)) == 0, "B0 quad")
        req(sp.simplify(sp.expand(B0_quad).coeff(bs, 2)*zs**(2*ns + 3) - 2*ns*(2*ns - 1)*(ns - 1)) == 0, "F0 pole0")
        req(sp.simplify(sp.expand(B0_quad.subs({ns: -2, bs: 1})).coeff(zs, 1) + 60) == 0, "k2_lead_4B")
        # Zero F_c Laurent elimination
        def sub0(v):
            if v == "F": return {0: P(0)}
            if v == "j": return {1: P(1)}
            cnt = v.count("z"); rr = "r"*v.count("r")
            out = {cnt + 1: (-2)**cnt*factorial(cnt)*P("d" + rr)}
            if cnt == 0: out[-1] = P("a" + rr)/2; out[0] = P("b" + rr)
            if cnt == 1: out[0] = P("a" + rr)
            return out
        def eval0(poly):
            r = defaultdict(P)
            for term, co in poly.d.items():
                terms = {0: P(co)}
                for v in term:
                    nw = defaultdict(P)
                    for j1, p1 in sub0(v).items():
                        for k1, q1 in terms.items():
                            if p1.d and q1.d: nw[j1 + k1] += p1*q1
                    terms = nw
                for j1, p1 in terms.items(): r[j1] += p1
            return {j1: p1 for j1, p1 in r.items() if p1.d}
        X0 = {k: eval0(v) for k, v in build_sys("only").items()}
        a0, b0, d0, e0, dr0, drr0 = [P(v) for v in ["a", "b", "d", "e", "dr", "drr"]]
        same(X0["B"][1], -6*a0*a0 - 9*P("ar")/2)
        same(X0["B"][2], 3*a0 - 6*a0*b0 - 7*P("br")/2)
        rates = {"a": -4*a0*a0/3, "b": 6*a0*(1 - 2*b0)/7, "d": dr0, "dr": drr0, "drr": P("drrr")}
        def der0(r_):
            cur = P(0)
            for term, co in r_.d.items():
                for i, v in enumerate(term):
                    val = rates[v]*co
                    for ww in term[:i] + term[i+1:]: val *= P(ww)
                    cur += val
            return cur
        def subr(v):
            val = P(v[0])
            for _ in range(1, len(v)): val = der0(val)
            return val
        cf0 = lambda k, n: assign(X0[k][n], subr)
        same(cf0("A", 2), 320*a0**3*(1 - 2*b0)/441)
        Kp = 4*a0*a0*d0 - 3*a0*dr0
        same(replace(cf0("C", 3), {"b": F(1, 2)}), Kp - 15*drr0/4)
        same(replace(cf0("A", 3), {"b": F(1, 2)}), -a0*Kp/6 - 9*a0*drr0/8)
        same(replace(cf0("C", 3), {"a": 0}), -15*drr0/4)
        Gp = -2 + 4*b0 + 2*b0*b0 - 4*b0**3 - 2*b0*b0*e0 - 10*b0*e0 + 10*e0 - 9*e0*e0/2
        same(replace(cf0("A", 5), {"a": 0, "dr": e0, "drr": 0}), Gp)
        xs_v, Ls_v = sp.symbols("xs_v Ls_v")
        req(sp.simplify(4*(Ls_v + xs_v**2/3)**3 - 27*(-2*xs_v*Ls_v/3 + 2*xs_v**3/27)**2 - 4*Ls_v*(xs_v**2 - Ls_v)**2) == 0, "u0 disc")
        J_, s_, b_, d_, e_ = sp.symbols("J_ s_ b_ d_ e_")
        def run_exp(mode):
            av = s_*J_ if mode else 0; bv = sp.Rational(1, 2) if mode else b_; ev = 4*av*d_/3 if mode else e_
            dJ = -av*J_ - 2*J_**2*bv - 2*d_*J_**3; ds = s_*(-4*av/3 + av + 2*J_*bv + 2*d_*J_**2)
            dl_ = lambda ex: sp.diff(ex, J_)*dJ + sp.diff(ex, s_)*ds + sp.diff(ex, d_)*ev
            lv = (s_/2 if mode else 0) + bv + d_*J_; xv = av/4 - (1 + bv)*J_/2 - 3*d_*J_**2/2
            Av = 2*xv + 2*J_*lv; Lv = ((J_ - 3*J_*lv)*xv - dl_(xv))/2
            Uv = (dl_(Lv) + 2*(J_*lv + Av - J_)*Lv)/6
            return sp.simplify(xv), sp.simplify(Lv), sp.simplify(Uv)
        x1, L1, _ = run_exp(1)
        req(sp.simplify(L1 + x1**2/3) == 0, "F0 a!=0")
        x0_, L0_, M0_ = run_exp(0)
        Qs = sp.simplify(L0_ + x0_**2/3); Ks = sp.simplify(M0_ - 2*x0_*L0_/3 + 2*x0_**3/27)
        Gp_s = -2 + 4*b_ + 2*b_**2 - 4*b_**3 - 2*b_**2*e_ - 10*b_*e_ + 10*e_ - sp.Rational(9, 2)*e_**2
        req(sp.simplify(4*Qs**3 - 27*Ks**2 + J_**4*Qs*Gp_s/2) == 0, "F0 a=0 disc")
        closed.append("canonical_and_balances_v4")
    return closed

print(json.dumps({"closed": close_cases()}))
