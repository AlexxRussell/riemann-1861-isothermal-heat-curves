import json, sys
import sympy as sp

def req(c, m):
    if not c:
        raise AssertionError(m)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip():
        return []
    d = json.loads(raw)
    ct, cs = d.get("certificate"), set(d.get("cases", []))
    if not isinstance(ct, dict) or ct.get("token") != "p11b-v4-check":
        return []
    rc = ct.get("run", [])
    if not isinstance(rc, list):
        return []
    out = []
    if "screw_bessel" in rc and "screw_bessel" in cs:
        r, h, m, th, z = sp.symbols("r h m th z", positive=True)
        f = r / sp.sqrt(r**2 + h**2)
        kappa = sp.simplify(-sp.diff(f, r, 2) / f)
        req(sp.simplify(kappa - 3 * h**2 / (r**2 + h**2)**2) == 0, "kappa")
        req(sp.simplify(sp.diff(kappa, r) + 12 * h**2 * r / (r**2 + h**2)**3) == 0, "dkappa")
        J = sp.Function("J")(r)
        psi = J * sp.exp(sp.I * m * (th - z / h))
        # Direct K-invariance under K = d_theta + h*d_z
        req(sp.simplify(psi.diff(th) + h * psi.diff(z)) == 0, "K-inv")
        lap_cyl = sp.diff(psi, r, 2) + sp.diff(psi, r) / r + sp.diff(psi, th, 2) / r**2 + sp.diff(psi, z, 2)
        red = sp.simplify(lap_cyl / sp.exp(sp.I * m * (th - z / h)))
        rhs = sp.diff(J, r, 2) + sp.diff(J, r) / r - (m**2 / r**2 + m**2 / h**2) * J
        req(sp.simplify(red - rhs) == 0, "bessel lap")
        # Cartesian gradient span at r=0 including phase exp(-i*z0/h)
        x, y, z0, eta = sp.symbols("x y z0 eta", real=True)
        R = sp.Symbol("R", positive=True)
        req(sp.series(sp.besselj(1, eta * R) / R - eta / 2, R, 0, 2).removeO() == 0, "J1/R")
        lin = eta * (x + sp.I * y) * sp.exp(-sp.I * z0 / h) / 2
        re_l, im_l = sp.re(lin), sp.im(lin)
        g_re = [sp.diff(re_l, v) for v in (x, y, z0)]
        g_im = [sp.diff(im_l, v) for v in (x, y, z0)]
        req(sp.simplify(g_re[0]*g_im[1] - g_re[1]*g_im[0] - eta**2 / 4) == 0, "origin det")
        out.append("screw_bessel")
    return out

print(json.dumps({"closed": close_cases()}))
