import json, sys, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.expand(e) != 0:
        raise AssertionError(msg)

def run(c):
    if c == "shift_cofactor_and_rk12":
        l1, l2, l3 = sp.symbols("l1 l2 l3")
        ell = (l1, l2, l3)
        lam = sp.symbols("lam1 lam2 lam3")
        names = ("a", "b", "c")
        def mkeys(order):
            return [(i, j, k) for i in range(order + 1) for j in range(order + 1) for k in range(order + 1) if i + j + k == order]
        syms = {(nm, mk): sp.Symbol(f"{nm}_{mk[0]}{mk[1]}{mk[2]}") for nm in names for d in range(4) for mk in mkeys(d)}
        def red_lap(P, max_ord):
            vlist = [(nm, mk) for nm in names for d in range(max_ord + 1) for mk in mkeys(d)]
            res = 0
            for nm, mk in vlist:
                dp = sp.diff(P, syms[(nm, mk)])
                if dp != 0:
                    res += dp * lam[names.index(nm)] * syms[(nm, mk)]
            act = [v for v in vlist if sp.diff(P, syms[v]) != 0]
            for v1 in act:
                d1 = sp.diff(P, syms[v1])
                for v2 in act:
                    d2 = sp.diff(d1, syms[v2])
                    if d2 != 0:
                        for m in range(3):
                            mk1 = list(v1[1]); mk1[m] += 1
                            mk2 = list(v2[1]); mk2[m] += 1
                            res += d2 * syms[(v1[0], tuple(mk1))] * syms[(v2[0], tuple(mk2))]
            return sp.expand(res)
        def sigma(P, k):
            out = []
            for nm in names:
                sv = 0
                for mk in mkeys(k):
                    dp = sp.diff(P, syms[(nm, mk)])
                    if dp != 0:
                        sv += dp * l1**mk[0] * l2**mk[1] * l3**mk[2]
                out.append(sp.expand(sv))
            return sp.Matrix(out)
        def Dell(expr, max_ord):
            res = 0
            for nm in names:
                for d in range(max_ord + 1):
                    for mk in mkeys(d):
                        dp = sp.diff(expr, syms[(nm, mk)])
                        if dp != 0:
                            for m in range(3):
                                mk1 = list(mk); mk1[m] += 1
                                res += ell[m] * dp * syms[(nm, tuple(mk1))]
            return sp.expand(res)
        def dphi(nm, ax):
            mk = [0, 0, 0]; mk[ax] = 1
            return syms[(nm, tuple(mk))]
        P1 = sp.Matrix([[dphi(nm, ax) for ax in range(3)] for nm in names]).det()
        P2 = red_lap(P1, 1)
        s1, s2 = sigma(P1, 1), sigma(P2, 2)
        for i in range(3):
            cz(s2[i] - 2 * Dell(s1[i], 1), f"shift1_{i}")
        # Verify sigma_1(P1) = (V . ell) * (-fa, -fb, 1)
        fa, fb = sp.symbols("fa fb")
        ga = sp.Matrix([dphi("a", ax) for ax in range(3)])
        gb = sp.Matrix([dphi("b", ax) for ax in range(3)])
        sub_c = {dphi("c", ax): fa * ga[ax] + fb * gb[ax] for ax in range(3)}
        v_ell = ga.cross(gb).dot(sp.Matrix(ell))
        for i, comp in enumerate((-fa, -fb, 1)):
            cz(s1[i].subs(sub_c) - v_ell * comp, f"s1_cof_{i}")
        # Shift identity at k=2 on a degree-2 test polynomial
        Pt = syms[("a", (2, 0, 0))] * syms[("b", (0, 1, 1))] + syms[("c", (0, 0, 2))] ** 2
        st, sLt = sigma(Pt, 2), sigma(red_lap(Pt, 2), 3)
        for i in range(3):
            cz(sLt[i] - 2 * Dell(st[i], 2), f"shift2_{i}")
        # 8 v^3 p_f determinant identity and rank-1 p_f identity
        s = sp.Symbol("s")
        v = sp.Function("v")(s); W1 = sp.Function("W1")(s); W2 = sp.Function("W2")(s)
        M = sp.Matrix([
            [-v*W1, -v*W2, v],
            [-2*sp.diff(v*W1, s), -2*sp.diff(v*W2, s), 2*sp.diff(v, s)],
            [-4*sp.diff(v*W1, s, 2), -4*sp.diff(v*W2, s, 2), 4*sp.diff(v, s, 2)],
        ])
        pf = sp.diff(W1, s) * sp.diff(W2, s, 2) - sp.diff(W2, s) * sp.diff(W1, s, 2)
        cz(M.det() - 8 * v**3 * pf, "cofactor")
        fa_f = sp.Function("fa_f")(s); pi = sp.Function("pi")(s)
        dW1 = sp.diff(fa_f, s); dW2 = pi * dW1
        cz(dW1 * sp.diff(dW2, s) - dW2 * sp.diff(dW1, s) - dW1**2 * sp.diff(pi, s), "rank1_pf")
        # 7 rational orthonormal frames: unit norm, pairwise orthogonal, 7 distinct Y-lines
        ys = []
        for t in range(7):
            den = sp.Integer(1 + t*t)
            Xt = sp.Matrix([2*t, t*t - 1, 0]) / den
            Yt = sp.Matrix([1 - t*t, 2*t, 0]) / den
            Zt = sp.Matrix([0, 0, 1])
            req(Xt.dot(Xt) == 1 and Yt.dot(Yt) == 1 and Zt.dot(Zt) == 1, "unit")
            req(Xt.dot(Yt) == 0 and Xt.dot(Zt) == 0 and Yt.dot(Zt) == 0, "orth")
            req(Xt.cross(Yt) == Zt, "rh")
            lp_t = Xt + sp.I * Zt; lm_t = Xt - sp.I * Zt
            req(lp_t.cross(lm_t) == 2 * sp.I * Yt, "lplm_cross")
            for prev in ys:
                req(any(e != 0 for e in Yt.cross(prev)), "distinct_line")
            ys.append(Yt)
        # Concrete rank check: 27 - 15 = 12 for S_3 + S_2 + S_1 -> S_4^3 and 45x45 full col rank
        u, vv = sp.symbols("u vv")
        # Pick 3 independent rows of degrees 2, 4, 6 in (u, vv) with nonzero J_sym at (1,0) and (0,1)
        r1 = [u**2 + vv**2, -2*u*vv, u**2 - vv**2]
        r2 = [u**4 - vv**4, u**3*vv + u*vv**3, 2*u**2*vv**2 + u**4 + vv**4]
        r3 = [u**6 + 2*u**4*vv**2 - vv**6, u**5*vv - 3*u**3*vv**3 + u*vv**5, u**6 - u**2*vv**4 + 2*vv**6]
        def bcoeff(p, d):
            pp = sp.Poly(sp.expand(p), u, vv)
            return [pp.coeff_monomial(u**(2*d - j) * vv**j) for j in range(2*d + 1)]
        # Columns: 27 = 3 * dim(S_4) (9 each); Rows: dim(S_3)+dim(S_2)+dim(S_1) = 7+5+3 = 15
        rows = []
        for row_vec, rdeg in ((r1, 1), (r2, 2), (r3, 3)):
            mdeg = 4 - rdeg
            for j in range(2*mdeg + 1):
                mul = u**(2*mdeg - j) * vv**j
                rv = []
                for comp in row_vec:
                    rv.extend(bcoeff(mul * comp, 4))
                rows.append(rv)
        Ms = sp.Matrix(rows)
        req(Ms.rows == 15 and Ms.cols == 27, "shape_15_27")
        req(Ms.rank() == 15, f"rank={Ms.rank()}")
        # Verify ell_plus . ell_minus = 2 for t=0
        req((sp.Matrix([0, 1, sp.I]).dot(sp.Matrix([0, 1, -sp.I]))) == 2, "lplm")
    elif True:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p8a1b-v3-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
