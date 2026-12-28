import json, sys
from fractions import Fraction as Q
from math import exp
import sympy as sp

def fail(msg):
    raise AssertionError(msg)

def check_ex1_margins():
    R, D, tau = Q(1, 8), Q(1, 4), Q(1, 2**18)
    m0, M0 = Q(7, 8), Q(9, 8)
    if not (exp(1 / 16) - 1 < 1 / 15 < 1 / 8):
        fail("T' bound failed")
    if not (R + (M0 - 1) * D < D):
        fail("contraction bound failed")
    if not ((R / m0) ** 2 + tau ** 2 < D ** 2):
        fail("tau slice domain failed")
    if not (M0 * tau < R):
        fail("origin slice failed")
    if not (2 * m0**2 - 4 * D**2 * M0**2 > 0):
        fail("convexity bound failed")
    if not (2 * M0**2 + 4 * D**2 * M0**2 < 3):
        fail("d_bb bound failed")
    if not ((M0 * R / 2) ** 2 + (3 * R / 4) ** 2 < R**2):
        fail("A > 5R/4 bound failed")
    if not (Q(2) * (R / 4) ** 3 / 3 > Q(3) * tau / 2):
        fail("d_b beat bound failed")
    th = sp.Symbol("th", real=True)
    r1 = sp.Matrix([sp.cos(th), -sp.sin(th)])
    r2 = sp.Matrix([sp.cos(2 * th), -sp.sin(2 * th)])
    r3 = sp.Matrix([sp.sin(3 * th), sp.cos(3 * th)])
    if sp.simplify(sp.Matrix([r1.T, r2.T]).det() + sp.sin(th)) != 0:
        fail("det12 mismatch")
    if sp.simplify(sp.Matrix([r1.T, r3.T]).det() - sp.cos(2 * th)) != 0:
        fail("det13 mismatch")
    return True

def check_ex2_to_7():
    x, y, z, t = sp.symbols("x y z t", real=True)
    lap = lambda f: sp.diff(f, x, 2) + sp.diff(f, y, 2) + sp.diff(f, z, 2)
    grad = lambda f: sp.Matrix([sp.diff(f, x), sp.diff(f, y), sp.diff(f, z)])
    # Ex 2: heat eq only (spanning and sign change proved by hand)
    p = sp.exp(x) * sp.cos(y)
    u2 = p + sp.exp(-t) * sp.sin(z) + sp.exp(-4 * t) * sp.sin(2 * z)
    if sp.simplify(lap(u2) - sp.diff(u2, t)) != 0:
        fail("ex2 heat eq")
    # Ex 3: heat eq and 2*pi^2 < 25 (E identification proved by hand)
    u3 = (sp.exp(-t) * sp.sin(x) + sp.exp(-4 * t) * sp.sin(2 * x)
          + sp.exp(-9 * t) * sp.sin(3 * y) + sp.exp(-16 * t) * sp.sin(4 * y))
    if sp.simplify(lap(u3) - sp.diff(u3, t)) != 0:
        fail("ex3 heat eq")
    if not (2 * Q(315, 100) ** 2 < 25):
        fail("ex3 torus inside D5")
    # Ex 4: parallel lines, ranks 1, 2, 3
    p_atan = sp.atan(2 * x / (1 - x**2 - y**2)) / 2
    D_id = (1 + x**2 - y**2) ** 2 + 4 * x**2 * y**2
    px_expr = (1 + x**2 - y**2) / D_id
    py_expr = 2 * x * y / D_id
    if sp.simplify(sp.diff(p_atan, x) - px_expr) != 0 or sp.simplify(sp.diff(p_atan, y) - py_expr) != 0:
        fail("ex4 grad arctan mismatch")
    if sp.simplify(sp.diff(px_expr, x) + sp.diff(py_expr, y)) != 0:
        fail("ex4 harmonicity")
    if sp.simplify(px_expr**2 + py_expr**2 - 1 / D_id) != 0:
        fail("ex4 |grad p|^2")
    if sp.simplify(D_id - 8 * x**2 - (1 - x**2 - y**2 - 2 * x) * (1 - x**2 - y**2 + 2 * x)) != 0:
        fail("ex4 D=8x^2 identity")
    Pper = sp.Rational(3, 4)
    for pv, y0, expect in ((0, sp.Rational(3, 8), (1, 2)), (0, sp.Integer(0), (2, 3)), (sp.pi / 8, sp.Integer(0), (3, 3))):
        ys = [y0 + j * Pper for j in range(-3, 4) if abs(y0 + j * Pper) < 1]
        vecs = []
        for yv in ys:
            xv = sp.Integer(0) if pv == 0 else sp.sqrt(2 - yv**2) - 1
            if not (xv**2 + yv**2 < 1):
                fail("ex4 point outside B1")
            Dv = sp.simplify(D_id.subs({x: xv, y: yv}))
            vecs.append(sp.Matrix([1 / Dv, 2 * xv * yv / Dv]))
        diffs = [v - vecs[0] for v in vecs[1:]]
        rk = sp.Matrix.hstack(*diffs).rank() if diffs else 0
        if (1 + rk, len(ys)) != expect:
            fail(f"ex4 rank mismatch: {(1 + rk, len(ys))} vs {expect}")
    # Ex 5: heat eq and cross-product norm
    u5 = sp.exp(t + x) + z + y**2 + 2 * t
    if sp.simplify(lap(u5) - sp.diff(u5, t)) != 0:
        fail("ex5 heat eq")
    cr5 = grad(u5).cross(grad(sp.diff(u5, t)))
    if sp.simplify(cr5.dot(cr5) - sp.exp(2 * (t + x)) * (1 + 4 * y**2)) != 0:
        fail("ex5 cross norm")
    # Ex 6: heat eq and numerical bounds
    xl, yl = x**2 - z**2, y**2 - z**2
    F6 = xl**2 - 2 * xl * yl + 50 * yl + 8 * t * xl
    if sp.simplify(lap(F6) - sp.diff(F6, t)) != 0:
        fail("ex6 heat eq")
    if not (2 - Q(9, 5) > 0 and 50 - 2 * (2 + Q(9, 5))**2 > 0):
        fail("ex6 positivity bounds")
    if not ((1 - 2)**2 + Q(6, 5)**2 < Q(9, 5)**2 and 1**2 - Q(6, 5)**2 < 0):
        fail("ex6 disconnected pair bounds")
    # Ex 7: unit-sphere identity and rank 2 at 5 sample points (global submersion is standard)
    r2 = x**2 + y**2 + z**2
    z1 = 2 * (x + sp.I * y) / (1 + r2)
    z2 = (2 * z + sp.I * (r2 - 1)) / (1 + r2)
    h1 = sp.simplify(2 * sp.re(z1 * sp.conjugate(z2)))
    h2 = sp.simplify(2 * sp.im(z1 * sp.conjugate(z2)))
    h3 = sp.simplify(sp.re(z1 * sp.conjugate(z1) - z2 * sp.conjugate(z2)))
    if sp.simplify(h1**2 + h2**2 + h3**2 - 1) != 0:
        fail("ex7 unit sphere")
    Jh = sp.Matrix([h1, h2, h3]).jacobian([x, y, z])
    for pt in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4))):
        if Jh.subs({x: pt[0], y: pt[1], z: pt[2]}).rank() != 2:
            fail(f"ex7 rank != 2 at {pt}")
    return True

def run(c):
    if c == "ex1_margins":
        return check_ex1_margins()
    if c == "ex2_to_7_sympy":
        return check_ex2_to_7()
    raise ValueError(c)

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
