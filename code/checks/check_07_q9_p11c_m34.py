import json, sys
import sympy as sp

def fail(msg):
    raise AssertionError(msg)

def check_m3_examples():
    x, y, z, t = sp.symbols("x y z t", real=True)
    lap = lambda f: sp.diff(f, x, 2) + sp.diff(f, y, 2) + sp.diff(f, z, 2)
    grad = lambda f: sp.Matrix([sp.diff(f, x), sp.diff(f, y), sp.diff(f, z)])
    # Cone family in cylindrical coords (r > 0, 0 < th < pi)
    rr, thc, zc = sp.symbols("rr thc zc", positive=True)
    tp = sp.Symbol("tp", positive=True)
    lap_cyl = lambda f: sp.diff(f, rr, 2) + sp.diff(f, rr) / rr + sp.diff(f, thc, 2) / rr**2 + sp.diff(f, zc, 2)
    grad_cyl = lambda f: sp.Matrix([sp.diff(f, rr), sp.diff(f, thc) / rr, sp.diff(f, zc)])
    grad_cyl_dot = lambda f, g: grad_cyl(f).dot(grad_cyl(g))
    Hc = sp.sqrt(2 / rr) * sp.cos(thc / 2)
    sc = rr + zc
    if sp.simplify((rr + rr * sp.cos(thc)) / rr**2 - Hc**2) != 0:
        fail("cone H^2 identity")
    if sp.simplify(lap_cyl(Hc)) != 0 or sp.simplify(lap_cyl(Hc * sc)) != 0:
        fail("cone harmonicity")
    if sp.simplify(grad_cyl_dot(Hc, Hc) - 1 / (2 * rr**3)) != 0:
        fail("cone |grad H|^2")
    if sp.simplify(grad_cyl_dot(Hc, sc) + Hc / (2 * rr)) != 0:
        fail("cone grad H . grad s")
    if sp.simplify(grad_cyl_dot(sc, sc) - 2) != 0 or sp.simplify(lap_cyl(sc) - 1 / rr) != 0:
        fail("cone s metric/lap")
    gH, gHs = grad_cyl(Hc), grad_cyl(Hc * sc)
    Gc = [sp.simplify(gH.dot(gH)), sp.simplify(gH.dot(gHs)), sp.simplify(gHs.dot(gHs))]
    if sp.simplify(Gc[1] - (sc / (2 * rr**3) - Hc**2 / (2 * rr))) != 0:
        fail("cone G12")
    if sp.simplify(Gc[2] - (sc**2 / (2 * rr**3) - sc * Hc**2 / rr + 2 * Hc**2)) != 0:
        fail("cone G22")
    Zc = gH.cross(gHs)
    act_c = lambda f: Zc[0] * sp.diff(f, rr) + Zc[1] * sp.diff(f, thc) / rr + Zc[2] * sp.diff(f, zc)
    dc1 = [act_c(e) for e in Gc]
    dc2 = [act_c(e) for e in dc1]
    pt_c = {rr: 1, thc: sp.pi / 2, zc: 0}
    if sp.simplify(Zc.dot(Zc).subs(pt_c)) != sp.Rational(3, 4):
        fail("cone |Z|^2")
    if sp.Matrix([dc1, dc2]).subs(pt_c).rank() != 2:
        fail("cone variation rank < 2")
    u_cone = Hc * tp ** (-sp.Rational(1, 2)) * sp.exp(-sc**2 / (8 * tp))
    if sp.simplify(lap_cyl(u_cone) - sp.diff(u_cone, tp)) != 0:
        fail("cone heat solution")
    # Parallel-envelope infinite family (tested at lm=1, (0,0,0))
    lm = sp.Symbol("lm", positive=True)
    kk = sp.sqrt(lm + 1)
    a3 = (sp.exp(kk * x) + sp.exp(kk * y)) * sp.cos(z) + (sp.exp(kk * x) - sp.exp(kk * y)) * sp.sin(z)
    b3 = z
    if sp.simplify(lap(a3) - lm * a3) != 0 or sp.simplify(lap(b3)) != 0:
        fail("parallel envelope lap")
    Z3 = grad(a3).cross(grad(b3))
    g3 = [grad(a3).dot(grad(a3)), grad(a3).dot(grad(b3)), grad(b3).dot(grad(b3))]
    d1 = [Z3.dot(grad(e)) for e in g3]
    d2 = [Z3.dot(grad(e)) for e in d1]
    if sp.Matrix([d1, d2]).subs({lm: 1, x: 0, y: 0, z: 0}).rank() != 2:
        fail("parallel envelope rank != 2")
    if not (sp.simplify(Z3.dot(Z3).subs({lm: 1, x: 0, y: 0, z: 0})) > 0):
        fail("parallel envelope Z3=0")
    return True

def check_m4_and_m2_supp():
    x, y, z, t = sp.symbols("x y z t", real=True)
    lap = lambda f: sp.diff(f, x, 2) + sp.diff(f, y, 2) + sp.diff(f, z, 2)
    grad = lambda f: sp.Matrix([sp.diff(f, x), sp.diff(f, y), sp.diff(f, z)])
    # m=4 explicit example (rank 3 checked at (0,0,0))
    a4 = sp.exp(x) + sp.exp(y)
    b4 = sp.exp(sp.sqrt(2) * x) + sp.exp(sp.sqrt(2) * z)
    if sp.simplify(lap(a4) - a4) != 0 or sp.simplify(lap(b4) - 2 * b4) != 0:
        fail("m4 lap")
    Z4 = grad(a4).cross(grad(b4))
    g4 = [grad(a4).dot(grad(a4)), grad(a4).dot(grad(b4)), grad(b4).dot(grad(b4))]
    dg1 = [Z4.dot(grad(e)) for e in g4]
    dg2 = [Z4.dot(grad(e)) for e in dg1]
    dg3 = [Z4.dot(grad(e)) for e in dg2]
    if sp.Matrix([dg1, dg2, dg3]).subs({x: 0, y: 0, z: 0}).rank() != 3:
        fail("m4 variation rank != 3")
    u4 = sp.exp(t) * a4 + sp.exp(2 * t) * b4
    if sp.simplify(lap(u4) - sp.diff(u4, t)) != 0:
        fail("m4 heat eq")
    # m=2 resonance family
    k, l = sp.symbols("k l", positive=True)
    pr = sp.exp(z) * sp.cosh(k * x) / k
    qr = sp.exp(z) * sp.cosh(l * y) / l
    lam, mu = 1 + k**2, 1 + l**2
    if sp.simplify(lap(pr) - lam * pr) != 0 or sp.simplify(lap(qr) - mu * qr) != 0:
        fail("res lap")
    if sp.simplify(grad(pr).dot(grad(pr)) - (lam * pr**2 - sp.exp(2 * z))) != 0:
        fail("res G11")
    if sp.simplify(grad(pr).dot(grad(qr)) - pr * qr) != 0:
        fail("res G12")
    if sp.simplify(grad(qr).dot(grad(qr)) - (mu * qr**2 - sp.exp(2 * z))) != 0:
        fail("res G22")
    p12, q12 = pr.subs(k, 1), qr.subs(l, sp.sqrt(2))
    if sp.simplify(lap(p12**3 - 3 * p12 * q12**2) - 18 * (p12**3 - 3 * p12 * q12**2)) != 0:
        fail("res K=1,H=2")
    p11, q11 = pr.subs(k, 1), qr.subs(l, 1)
    if sp.simplify(lap(p11**2 - q11**2) - 8 * (p11**2 - q11**2)) != 0:
        fail("res K=H deg2")
    if sp.simplify(lap(p11**3 * q11 - p11 * q11**3) - 26 * (p11**3 * q11 - p11 * q11**3)) != 0:
        fail("res K=H deg4")
    # m=2 mixed free-time + polynomial family
    pm = x**2 + y**2
    qm = x**2 + 2 * y**2 + 3 * z**2
    if sp.simplify(lap(pm) - 4) != 0 or sp.simplify(lap(qm) - 12) != 0:
        fail("mixed lap")
    f_poly = qm**2 + (48 * qm - 16 * pm) * t + 256 * t**2
    if sp.simplify(lap(f_poly) - sp.diff(f_poly, t)) != 0:
        fail("mixed poly heat eq")
    return True

def run(c):
    if c == "m3_examples":
        return check_m3_examples()
    if c == "m4_and_m2_supp":
        return check_m4_and_m2_supp()
    raise ValueError(c)

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
