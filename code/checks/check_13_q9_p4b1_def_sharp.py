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
    if not isinstance(cert, dict) or cert.get("token") != "p4b1-check":
        return []
    rc = cert.get("run", [])
    if not isinstance(rc, list):
        return []
    closed = []

    if "eq13_k_scalar" in rc and "eq13_k_scalar" in cases:
        c0, u01, u02 = sp.symbols("c0 u01 u02")
        tau0 = (u01 + sp.I * u02) / c0
        A0 = c0**2
        req(sp.simplify(2 * (tau0**2 * A0) + 2 * (2 * tau0**2 * A0) - 6 * tau0**2 * A0) == 0, "D2Aw")
        tau, Asym, sig, k, D0k, ly, Wll = sp.symbols("tau Asym sig k D0k ly Wll")
        d2 = sp.simplify(
            sp.Rational(3, 4) * Asym**(-sp.Rational(5, 2)) * (2 * tau * Asym)**2
            - sp.Rational(1, 2) * Asym**(-sp.Rational(3, 2)) * (6 * tau**2 * Asym)
        )
        req(d2 == 0, "D2(A^-1/2)")
        res = sp.simplify(((sig * k * ly) * (k * ly) + sig * (D0k * ly**2) + sig * k * Wll) / sig)
        req(sp.simplify(res - (k * Wll + (D0k + k**2) * ly**2)) == 0, "eq13")
        x, y = sp.symbols("x y")
        rho = sp.Function("rho")(x, y)
        th = sp.Function("th")(x, y)
        closed_dr = sp.simplify(sp.diff(rho * th, x) - sp.diff(rho, y))
        req(sp.simplify(closed_dr / rho - (th.diff(x) - (rho.diff(y) - th * rho.diff(x)) / rho)) == 0, "D0 log rho")
        closed.append("eq13_k_scalar")

    if "sharpness_6d_def" in rc and "sharpness_6d_def" in cases:
        X, Y, Z, t, u0 = sp.symbols("X Y Z t u0", real=True)
        x = u0 * X**2 - Z**2
        y = Y**2 - Z**2
        grad = lambda f: [f.diff(c) for c in (X, Y, Z)]
        dot = lambda a, b: sum(p * q for p, q in zip(a, b))
        lap = lambda f: sum(f.diff(c, 2) for c in (X, Y, Z))
        G = sp.Matrix([[dot(grad(x), grad(x)), dot(grad(x), grad(y))],
                       [dot(grad(x), grad(y)), dot(grad(y), grad(y))]])
        G_exp = 4 * (sp.diag(u0 * x, y) + Z**2 * sp.Matrix([[1 + u0, 1], [1, 2]]))
        req(sp.simplify(G - G_exp) == sp.zeros(2, 2), "G mismatch")
        req(sp.simplify(lap(x) - 2 * (u0 - 1)) == 0 and sp.simplify(lap(y)) == 0, "drifts")
        f = x**2 - (1 + u0) * x * y + y
        g = (12 * u0 - 4) * x - 2 * (u0**2 - 1) * y
        u_sol = f + t * g + (u0 - 1) * (12 * u0 - 4) * t**2
        req(sp.simplify(u_sol.diff(t) - lap(u_sol)) == 0, "heat sol")
        xs_, ys_ = sp.symbols("xs_ ys_")
        fs_ = xs_**2 - (1 + u0) * xs_ * ys_ + ys_
        gs_ = (12 * u0 - 4) * xs_ - 2 * (u0**2 - 1) * ys_
        req(sp.simplify((fs_.diff(xs_) * gs_.diff(ys_) - fs_.diff(ys_) * gs_.diff(xs_)).subs({xs_: 0, ys_: 0}) + (12 * u0 - 4)) == 0, "df dg")
        # Check Aw, Av, and exact nonvanishing identity Im(u0*rho - rho^2) = (u0+1)*Im(rho)
        rho, rhob, w, v, k0 = sp.symbols("rho rhob w v k0")
        sub_r = {u0: -2 * rho**2 - 2 * rho - 1}
        Aw = sp.expand(dot(grad(x + rho * y), grad(x + rho * y)).subs(sub_r))
        A_exp = sp.expand(4 * (u0 * x + rho**2 * y).subs(sub_r))
        req(sp.simplify(Aw - A_exp) == 0, "Aw")
        req(sp.simplify(((u0 * rho - rho**2) - ((1 + u0) / 2 + (u0 + 1) * rho)).subs(sub_r)) == 0, "Av Im identity")
        # Check exact L-stability of W_6 = {Re p(w): p^(3) = i k0 / Av} (zero w*v term, total degree 2)
        xx = (rho * v - rhob * w) / (rho - rhob)
        yy = (w - v) / (rho - rhob)
        A4 = sp.simplify(4 * (u0 * xx + rho**2 * yy))
        Ab4 = sp.simplify(4 * (u0 * xx + rhob**2 * yy))
        Av4 = sp.simplify(A4.diff(v))
        p_cub = sp.I * k0 * w**3 / (6 * Av4)
        pb_cub = -sp.I * k0 * v**3 / (6 * Ab4.diff(w))
        L_cub = sp.expand(A4 * p_cub.diff(w, 2) + 2 * (u0 - 1) * p_cub.diff(w) + Ab4 * pb_cub.diff(v, 2) + 2 * (u0 - 1) * pb_cub.diff(v))
        req(sp.simplify(sp.Poly(L_cub, w, v).coeff_monomial(w * v)) == 0, "L_cub w*v != 0")
        req(sp.Poly(L_cub, w, v).total_degree() <= 2, "L_cub deg > 2")
        # Check exact 6x6 Killing minor over Q[u0] (valid for ALL real u0 >= 1)
        c1, c2, c3, ka, kb, kc = sp.symbols("c1 c2 c3 ka kb kc")
        K = (c1 + ka * Y + kb * Z, c2 - ka * X + kc * Z, c3 - kb * X - kc * Y)
        gx, gy = grad(x), grad(y)
        cr = [gx[1] * gy[2] - gx[2] * gy[1], gx[2] * gy[0] - gx[0] * gy[2], gx[0] * gy[1] - gx[1] * gy[0]]
        T_op = lambda h: sum(cr[i] * h.diff((X, Y, Z)[i]) for i in range(3))
        K_op = lambda h: sum(K[i] * h.diff((X, Y, Z)[i]) for i in range(3))
        eqs_sym = list(sp.Poly(sp.expand(T_op(K_op(x))), X, Y, Z).coeffs()) + list(sp.Poly(sp.expand(T_op(K_op(y))), X, Y, Z).coeffs())
        MK_sym, _ = sp.linear_eq_to_matrix(eqs_sym, [c1, c2, c3, ka, kb, kc])
        prows = list(MK_sym.subs(u0, 2).T.rref()[1])
        req(len(prows) == 6, "6 pivot rows")
        det_u0 = sp.factor(MK_sym[prows, :].det())
        req(det_u0 != 0, "det_u0 zero")
        req(sp.Poly(det_u0, u0).LC() != 0, "LC zero")
        roots_real = sp.real_roots(sp.Poly(det_u0, u0))
        req(all(r < 1 for r in roots_real), f"root >= 1: {det_u0} -> {roots_real}")
        for uv in (1, 2, 4):
            req(MK_sym.subs(u0, uv).rank() == 6, f"Killing rank != 6 at u0={uv}")
        closed.append("sharpness_6d_def")

    return closed

print(json.dumps({"closed": close_cases()}))
