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
    if not isinstance(cert, dict) or cert.get("token") != "p5b2-check":
        return []
    rc = cert.get("run", [])
    if not isinstance(rc, list):
        return []
    closed = []

    if "indef_inf_example" in rc and "indef_inf_example" in cases:
        X, Y, Z, t = sp.symbols("X Y Z t", real=True)
        grad = lambda f: [f.diff(c) for c in (X, Y, Z)]
        dot = lambda u, v: sum(p * q for p, q in zip(u, v))
        lap = lambda f: sum(f.diff(c, 2) for c in (X, Y, Z))
        xi = X**2 - 2 * Z**2
        yi = Y**2 + Z**2
        ui = yi
        vi = 2 * xi + 3 * yi
        req(sp.simplify(dot(grad(ui), grad(ui)) - 4 * ui) == 0, "ui")
        req(sp.simplify(dot(grad(ui), grad(vi)) - (12 * ui - 16 * Z**2)) == 0, "uivi")
        req(sp.simplify(dot(grad(vi), grad(vi)) - (8 * vi + 12 * ui)) == 0, "vi")
        req(sp.simplify(lap(ui) - 4) == 0 and sp.simplify(lap(vi) - 8) == 0, "laps")
        u = vi**2 + t * (32 * vi + 24 * ui) + 176 * t**2 + 100 * ui + 400 * t
        req(sp.simplify(u.diff(t) - lap(u)) == 0, "indef heat")
        u1s, v1s = sp.symbols("u1s v1s", real=True)
        us = v1s**2 + t * (32 * v1s + 24 * u1s) + 176 * t**2 + 100 * u1s + 400 * t
        req(sp.simplify(us.diff(u1s) * us.diff(t).diff(v1s) - us.diff(v1s) * us.diff(t).diff(u1s) - 16 * (200 - 3 * v1s)) == 0, "indef jac")
        # Spatial cross product vanishes precisely on coordinate axes
        gu, gv = grad(ui), grad(vi)
        cr = [gu[1]*gv[2]-gu[2]*gv[1], gu[2]*gv[0]-gu[0]*gv[2], gu[0]*gv[1]-gu[1]*gv[0]]
        req(all(sp.simplify(cr[i] - v) == 0 for i, v in enumerate([-16*Y*Z, 8*X*Z, -8*X*Y])), "cross")
        # Verify infinite-dimensional radial heat family: all polynomial modes P_k(u1, t) solve heat eq!
        for kdeg in (1, 2, 3, 4):
            # L(u1^m) = 4 m^2 u1^{m-1}
            f_mode = sum(sp.factorial(kdeg)**2 * (4 * t)**(kdeg - m) * ui**m / (sp.factorial(m)**2 * sp.factorial(kdeg - m)) for m in range(kdeg + 1))
            req(sp.simplify(f_mode.diff(t) - lap(f_mode)) == 0, f"poly mode {kdeg}")
        # Check Killing rank 6
        c1, c2, c3, ka, kb, kc = sp.symbols("c1 c2 c3 ka kb kc")
        K = (c1 + ka * Y + kb * Z, c2 - ka * X + kc * Z, c3 - kb * X - kc * Y)
        Top = lambda f: 8 * Y * Z * f.diff(X) - 4 * X * Z * f.diff(Y) + 4 * X * Y * f.diff(Z)
        Kop = lambda f: sum(K[i] * f.diff((X, Y, Z)[i]) for i in range(3))
        eqs = list(sp.Poly(sp.expand(Top(Kop(xi))), X, Y, Z).coeffs()) + list(sp.Poly(sp.expand(Top(Kop(yi))), X, Y, Z).coeffs())
        MK, _ = sp.linear_eq_to_matrix(eqs, [c1, c2, c3, ka, kb, kc])
        req(MK.rank() == 6, "Killing != 6")
        closed.append("indef_inf_example")

    if "indef_6d_true" in rc and "indef_6d_true" in cases:
        X, Y, Z, t = sp.symbols("X Y Z t", real=True)
        grad = lambda f: [f.diff(c) for c in (X, Y, Z)]
        dot = lambda u, v: sum(p * q for p, q in zip(u, v))
        lap = lambda f: sum(f.diff(c, 2) for c in (X, Y, Z))
        x = -2 * X**2 - Z**2
        y = Y**2 - Z**2
        G_exp = 4 * (sp.diag(-2 * x, y) + Z**2 * sp.Matrix([[-1, 1], [1, 2]]))
        G = sp.Matrix([[dot(grad(x), grad(x)), dot(grad(x), grad(y))],
                       [dot(grad(x), grad(y)), dot(grad(y), grad(y))]])
        req(sp.simplify(G - G_exp) == sp.zeros(2, 2), "G u0=-2")
        req(sp.simplify(lap(x) + 6) == 0 and sp.simplify(lap(y)) == 0, "laps u0=-2")
        f = x**2 + x * y + y
        g = -28 * x - 6 * y
        u = f + t * g + 84 * t**2
        req(sp.simplify(u.diff(t) - lap(u)) == 0, "heat u0=-2")
        xs, ys = sp.symbols("xs ys")
        fs = xs**2 + xs * ys + ys
        gs = -28 * xs - 6 * ys
        req(sp.simplify(fs.diff(xs) * gs.diff(ys) - fs.diff(ys) * gs.diff(xs) - (16 * xs - 6 * ys + 28)) == 0, "jac u0=-2")
        # Spatial cross product
        gx, gy = grad(x), grad(y)
        cr = [gx[1]*gy[2]-gx[2]*gy[1], gx[2]*gy[0]-gx[0]*gy[2], gx[0]*gy[1]-gx[1]*gy[0]]
        req(all(sp.simplify(cr[i] - v) == 0 for i, v in enumerate([4*Y*Z, -8*X*Z, -8*X*Y])), "cross u0=-2")
        # Real null coords w1, w2 and exact L-stability of W_6
        r1 = (-1 + sp.sqrt(3)) / 2
        r2 = (-1 - sp.sqrt(3)) / 2
        ww1, ww2 = sp.symbols("ww1 ww2")
        yy = (ww1 - ww2) / (r1 - r2)
        xx = (r1 * ww2 - r2 * ww1) / (r1 - r2)
        A1 = sp.simplify(4 * (-2 * xx + r1**2 * yy))
        A2 = sp.simplify(4 * (-2 * xx + r2**2 * yy))
        req(sp.simplify(A1 - (-6 * ww1 - 2 * ww2)) == 0 and sp.simplify(A2 - (-2 * ww1 - 6 * ww2)) == 0, "A1, A2")
        req(sp.simplify(dot(grad(x + r1 * y), grad(x + r1 * y)) - (-6 * (x + r1 * y) - 2 * (x + r2 * y))) == 0, "grad w1^2")
        req(sp.simplify(dot(grad(x + r2 * y), grad(x + r2 * y)) - (-2 * (x + r1 * y) - 6 * (x + r2 * y))) == 0, "grad w2^2")
        req(sp.simplify(dot(grad(x + r1 * y), grad(x + r2 * y)) - (-8 * x - 2 * y - 12 * Z**2)) == 0, "grad w1.w2")
        L_op = lambda h: sp.expand(A1 * h.diff(ww1, 2) + A2 * h.diff(ww2, 2) - 6 * (h.diff(ww1) + h.diff(ww2)))
        req(sp.simplify(L_op(ww1**2) - (-24 * ww1 - 4 * ww2)) == 0, "L w1^2")
        req(sp.simplify(L_op(ww2**2) - (-4 * ww1 - 24 * ww2)) == 0, "L w2^2")
        req(sp.simplify(L_op(ww1**3 - ww2**3) - (-54 * (ww1**2 - ww2**2))) == 0, "L w1^3-w2^3")
        # Killing rank 6
        c1, c2, c3, ka, kb, kc = sp.symbols("c1 c2 c3 ka kb kc")
        K = (c1 + ka * Y + kb * Z, c2 - ka * X + kc * Z, c3 - kb * X - kc * Y)
        Top = lambda h: sum(cr[i] * h.diff((X, Y, Z)[i]) for i in range(3))
        Kop = lambda h: sum(K[i] * h.diff((X, Y, Z)[i]) for i in range(3))
        eqs = list(sp.Poly(sp.expand(Top(Kop(x))), X, Y, Z).coeffs()) + list(sp.Poly(sp.expand(Top(Kop(y))), X, Y, Z).coeffs())
        MK, _ = sp.linear_eq_to_matrix(eqs, [c1, c2, c3, ka, kb, kc])
        req(MK.rank() == 6, "Killing u0=-2 != 6")
        closed.append("indef_6d_true")

    if "cosh_dim4_exact" in rc and "cosh_dim4_exact" in cases:
        X, Y, Z, t = sp.symbols("X Y Z t", real=True)
        k = sp.Symbol("k", positive=True)
        R = sp.sqrt(X**2 + Y**2)
        th = sp.atan2(Y, X)
        h = sp.cosh(k * Z) / (k * R)
        grad = lambda f: [f.diff(c) for c in (X, Y, Z)]
        dot = lambda u, v: sum(p * q for p, q in zip(u, v))
        lap = lambda f: sum(f.diff(c, 2) for c in (X, Y, Z))
        req(sp.simplify(dot(grad(th), grad(th)) - R**(-2)) == 0 and sp.simplify(dot(grad(th), grad(h))) == 0, "cosh g11/12")
        req(sp.simplify(dot(grad(h), grad(h)) - (k**2 * h**2 + (h**2 - 1) * R**(-2))) == 0, "cosh g22")
        req(sp.simplify(lap(th)) == 0 and sp.simplify(lap(h) - (k**2 * h + h * R**(-2))) == 0, "cosh lap")
        u = th + sp.exp(k**2 * t) * h * sp.cos(th)
        us = th + sp.exp(k**2 * t) * h * sp.sin(th)
        req(sp.simplify(u.diff(t) - lap(u)) == 0 and sp.simplify(us.diff(t) - lap(us)) == 0, "cosh heat")
        ek = sp.exp(k**2 * t)
        req(sp.simplify((1 - ek * h * sp.sin(th)) * (k**2 * ek * sp.cos(th)) - (ek * sp.cos(th)) * (-k**2 * ek * h * sp.sin(th)) - k**2 * ek * sp.cos(th)) == 0, "jac cos")
        req(sp.simplify((1 + ek * h * sp.cos(th)) * (k**2 * ek * sp.sin(th)) - (ek * sp.sin(th)) * (k**2 * ek * h * sp.cos(th)) - k**2 * ek * sp.sin(th)) == 0, "jac sin")
        # Verify exact commutator [D, L_1] f = -4*d_h(h*f_hh)
        th_s, h_s = sp.symbols("th_s h_s", positive=True)
        ff = sp.Function("ff")(th_s, h_s)
        Df = ff.diff(th_s, 2) + (h_s**2 - 1) * ff.diff(h_s, 2) + h_s * ff.diff(h_s)
        L1f = h_s**2 * ff.diff(h_s, 2) + h_s * ff.diff(h_s)
        comm = sp.expand((L1f.diff(th_s, 2) + (h_s**2 - 1) * L1f.diff(h_s, 2) + h_s * L1f.diff(h_s))
                         - (h_s**2 * Df.diff(h_s, 2) + h_s * Df.diff(h_s)))
        req(sp.simplify(comm + 4 * (h_s * ff.diff(h_s, 2)).diff(h_s)) == 0, "commutator")
        closed.append("cosh_dim4_exact")

    return closed

print(json.dumps({"closed": close_cases()}))
