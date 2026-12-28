import json, sys, sympy as sp

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def run(c):
    if c == "thm31_laurent":
        t, w, wb = sp.symbols("t w wb")
        B = sp.Function("B")(w, wb); C = sp.Function("C")(w, wb)
        Bb = sp.Function("Bb")(w, wb); Cb = sp.Function("Cb")(w, wb)
        p = -((B + C*t)**2 + t*(sp.diff(B, wb) + t*sp.diff(C, wb)))/(t*C)
        pb = -((Bb + Cb*t)**2 + t*(sp.diff(Bb, w) + t*sp.diff(Cb, w)))/(t*Cb)
        Q = (B + C*t)/t
        E = sp.series(2*(sp.diff(p, t) - Q - p/t), t, 0, 1).removeO()
        T = sp.series(sp.diff(pb, wb) + p*(sp.diff(pb, t) - pb/t), t, 0, 0).removeO()
        Tb = sp.series(sp.diff(p, w) + pb*(sp.diff(p, t) - p/t), t, 0, 0).removeO()
        L, R = T + Tb, T - Tb
        d, db = -B**2/C, -Bb**2/Cb
        cz(sp.series(E*t**2, t, 0, 1).removeO().subs(t, 0) + 4*d, "E_lead")
        cz(sp.series(L*t**3, t, 0, 1).removeO().subs(t, 0) + 4*d*db, "L_lead")
        cz(sp.series(R*t**3, t, 0, 1).removeO().subs(t, 0), "R_ord")
        XL = sp.diff(L, wb) + p*sp.diff(L, t)
        cz(sp.series((E*L - XL)*t**5, t, 0, 1).removeO().subs(t, 0) - 4*d**2*db, "EL_XL")
        XR = sp.diff(R, wb) + p*sp.diff(R, t)
        r2 = sp.series(R*t**2, t, 0, 1).removeO().subs(t, 0)
        cz(sp.series((E*R - XR)*t**4, t, 0, 1).removeO().subs(t, 0) + 2*d*r2, "ER_XR")
    elif c == "n0_variation":
        a, b, c0, d0 = sp.symbols("a b c0 d0", real=True)
        gR = sp.Matrix([a, b, 1]); gI = sp.Matrix([-b, a, 0]); V = gR.cross(gI)
        VLam = 2*(2*V[0]*(a*c0 + b*d0) + 2*V[1]*(a*d0 - b*c0))
        gp = a - sp.I*b; gpp = c0 - sp.I*d0
        cz(VLam + 4*sp.re(sp.expand(sp.conjugate(gp)**2*gpp)), "n0_VLam")
        x, y, z = sp.symbols("x y z", real=True)
        grad = lambda f: sp.Matrix([sp.diff(f, v) for v in (x, y, z)])
        su, sv = z + sp.log(x**2 + y**2)/2, sp.atan2(y, x)
        Lam = grad(su).dot(grad(su)) + grad(sv).dot(grad(sv))
        TL = sp.simplify((grad(su).cross(grad(sv))).dot(grad(Lam)).subs({x:1,y:0,z:0}))
        if TL != 4:
            raise AssertionError(f"log(w) V(Lam)={TL}")
        sui, svi = z - sp.atan2(y, x), sp.log(x**2 + y**2)/2
        Lami = grad(sui).dot(grad(sui)) + grad(svi).dot(grad(svi))
        cz((grad(sui).cross(grad(svi))).dot(grad(Lami)), "ilog_m1")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
