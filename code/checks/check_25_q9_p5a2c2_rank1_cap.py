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
    if not isinstance(ct, dict) or ct.get("token") != "p5a2c2-v4-check":
        return []
    rc = ct.get("run", [])
    if not isinstance(rc, list):
        return []
    out = []
    if "disjointness_and_covectors" in rc and "disjointness_and_covectors" in cs:
        # 1. Derive T3 Delta-matrix directly from T3 metric/Laplacian
        h, hs, Z, ct_, A, Dr, Di = sp.symbols("h hs Z ct_ A Dr Di", real=True, nonzero=True)
        S = Dr*sp.exp(ct_*h)*sp.cos(ct_*hs) - Di*sp.exp(ct_*h)*sp.sin(ct_*hs)
        r_t3 = Z + h
        lap3 = lambda f: A**2*sp.exp(2*S)*(f.diff(h, 2) + f.diff(hs, 2)) + f.diff(Z, 2)
        b3 = [sp.Integer(1), r_t3, S, S*sp.exp(-2*ct_*r_t3)]
        imgs3 = [sp.simplify(lap3(f)) for f in b3]
        req(imgs3[0] == 0 and imgs3[1] == 0 and imgs3[2] == 0, "T3 harm")
        req(sp.simplify(imgs3[3] - 4*ct_**2*b3[3]) == 0, "T3 eig")
        M3 = sp.diag(0, 0, 0, 4*ct_**2)
        req(len(M3.nullspace()) == 3 and M3.is_diagonalizable(), "T3 spec")
        # Verify S_h and |grad S|^2 identities in (h, hs) coords
        req(sp.simplify(S.diff(h) - ct_*S) == 0, "Sh")
        req(sp.simplify(S.diff(h)**2 + S.diff(hs)**2 - ct_**2*(Dr**2 + Di**2)*sp.exp(2*ct_*h)) == 0, "gradS2")

        # 2. Derive T4 Delta-matrix AND null-covector identities directly from (p, q)
        X, Y, a = sp.symbols("X Y a", real=True, nonzero=True)
        rho = sp.sqrt(X**2 + Y**2)
        th = sp.atan2(Y, X)
        p = sp.log(rho) + a*Z
        q = th*sp.exp(-a*Z)
        lap = lambda f: f.diff(X, 2) + f.diff(Y, 2) + f.diff(Z, 2)
        grad = lambda f: sp.Matrix([f.diff(X), f.diff(Y), f.diff(Z)])
        gp, gq = grad(p), grad(q)
        req(sp.simplify(lap(p)) == 0, "T4 lp")
        req(sp.simplify(lap(q) - a**2*q) == 0, "T4 lq")
        req(sp.simplify(lap(p*q) - (a**2*p*q - 2*a**2*q)) == 0, "T4 lpq")
        M4 = sp.Matrix([[0,0,0,0],[0,0,0,0],[0,0,a**2,-2*a**2],[0,0,0,a**2]])
        req(len(M4.nullspace()) == 2 and not M4.is_diagonalizable(), "T4 spec")
        req(M3.charpoly() != M4.charpoly(), "charpoly")
        req(sp.simplify(gp.dot(gp) - (sp.exp(2*a*Z - 2*p) + a**2)) == 0, "T4 gpp")
        req(sp.simplify(gp.dot(gq) + a**2*q) == 0, "T4 gpq")
        req(sp.simplify(gq.dot(gq) - (sp.exp(-2*p) + a**2*q**2)) == 0, "T4 gqq")
        norm_gq = sp.sqrt(gq.dot(gq))
        v = gq / norm_gq
        req(sp.simplify(X*v[0] + Y*v[1]) == 0, "T4 XvX+YvY")
        Wang = sp.simplify(X*v[1] - Y*v[0])
        req(sp.simplify(-v[2]/(a*Wang) - th) == 0, "T4 h0=th")
        req(sp.simplify(Wang**2*(1/(X**2 + Y**2) + a**2*th**2) - 1) == 0, "T4 norm eq")
        cr = gp.cross(gq)
        req(sp.simplify(cr.dot(cr) - sp.exp(-2*a*Z)*(1/(X**2 + Y**2)**2 + a**2*(1 + th**2)/(X**2 + Y**2))) == 0, "T4 cross")

        # 3. Derive c_tilde directly from Delta(phi(s)) and |grad phi(s)|^2
        r, s = sp.symbols("r s", real=True)
        c, f = sp.Function("c")(r, s), sp.Function("f")(r, s)
        phi = sp.Function("phi")(s)
        lam = sp.Symbol("lam", positive=True)
        dphi = phi.diff(s)*(f + c*lam) + phi.diff(s, 2)*lam
        nphi2 = phi.diff(s)**2*lam
        c_tilde = sp.expand(dphi/nphi2).coeff(lam, 0)
        req(sp.simplify(c_tilde - (c + phi.diff(s, 2)/phi.diff(s))/phi.diff(s)) == 0, "ctilde")
        req(sp.simplify(c_tilde.diff(r) - c.diff(r)/phi.diff(s)) == 0, "ctilde_r")

        # 4. Kernel covector a2 da1 - a1 da2 and basicness of G*r_alpha
        a1, a2, r1, r2, c11, c12, c22, tau = sp.symbols("a1 a2 r1 r2 c11 c12 c22 tau", real=True)
        A = sp.Matrix([[a1**2, a1*a2], [a1*a2, a2**2]])
        req(A*sp.Matrix([a2, -a1]) == sp.zeros(2, 1), "ker covec")
        C0 = sp.Matrix([[c11, c12], [c12, c22]])
        ral = sp.Matrix([a2, -a1])
        req(((C0 + tau*A)*ral).diff(tau) == sp.zeros(2, 1), "Gr basic")

        # 5. Cylinder 2b ratio u_th / u_Z = -(Z - Z0)*cot(th - th0)
        Z0, th0, ths = sp.symbols("Z0 th0 ths", real=True)
        rr = sp.Symbol("rr", positive=True)
        q2b = sp.atan2(rr*sp.sin(ths - th0), Z - Z0)
        req(sp.simplify(q2b.diff(ths)/q2b.diff(Z) + (Z - Z0)*sp.cos(ths - th0)/sp.sin(ths - th0)) == 0, "2b ratio")
        out.append("disjointness_and_covectors")
    return out

print(json.dumps({"closed": close_cases()}))
