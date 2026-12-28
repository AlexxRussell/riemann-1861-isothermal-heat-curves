import json, sys, sympy as sp

def cz(e, msg):
    if sp.expand(e) != 0:
        raise AssertionError(msg)

def run(c):
    if c == "const_mode_symbols":
        s = sp.Symbol("s")
        v = sp.Function("v")(s); z1 = sp.Function("z1")(s); z2 = sp.Function("z2")(s)
        M2 = sp.Matrix([[2*v**3*z1, 2*v**3*z2], [4*sp.diff(v**3*z1, s), 4*sp.diff(v**3*z2, s)]])
        cz(M2.det() - 8*v**6*(z1*sp.diff(z2, s) - z2*sp.diff(z1, s)), "const_mode_det")
        u, ub = sp.symbols("u ub")
        a5, a4, a1, a0 = sp.symbols("a5 a4 a1 a0")
        p = a5*u**5 + a4*u**4*ub + a1*u*ub**4 + a0*ub**5
        cz(sp.diff(p, u, 2, ub, 2), "biharm_quintic")
        eq = sp.expand(sp.diff(p, u) + sp.diff(p, ub))
        sol = sp.solve([eq.coeff(u, 4-j).coeff(ub, j) for j in range(5)], [a5, a4, a1, a0])
        if sol != {a5: 0, a4: 0, a1: 0, a0: 0}:
            raise AssertionError(f"unexpected sol {sol}")
        # Verify 4 S_sc : dD4r symbol on C_ww M.M = 4 C_ww (UN).(UN)
        n1, n2, n3, m1, m2, m3 = sp.symbols("n1 n2 n3 m1 m2 m3")
        U = sp.Matrix([[sp.Symbol(f"u{min(i,j)}{max(i,j)}") for j in range(3)] for i in range(3)])
        N = sp.Matrix([n1, n2, n3]); Mv = sp.Matrix([m1, m2, m3])
        MM = 4*(U*N).dot(U*N)
        for i in range(3):
            for j in range(i, 3):
                fac = 1 if i == j else 2
                lhs = sp.diff(MM, U[i, j]).subs({(U*N)[k]: Mv[k]/2 for k in range(3)})
                rhs = 4*fac*(N[i]*Mv[j] + Mv[i]*N[j])/2
                cz(lhs - rhs, f"MM_{i}{j}")
        # Check nonscalar S_sc -> S_2 rank 5 on S_4 (dim 9) using dual pairing S_2 x S_2 -> S_4
        q_ns = u**4 + ub**4
        rows5 = []
        for j in range(5):
            poly = sp.expand(q_ns * u**(4 - j) * ub**j)
            rows5.append([poly.coeff(u, 8 - k).coeff(ub, k) for k in range(9)])
        if sp.Matrix(rows5).rank() != 5:
            raise AssertionError("nonscalar S_sc rank != 5")
        for p1, p2 in [(-(u**4 + 6*u**2*ub**2 + ub**4), 2*sp.I*u*ub*(u**2 + ub**2)),
                       (2*(u**4 + ub**4), sp.I*(u**4 - ub**4))]:
            rows = []
            for q in (p1, p2):
                for j in range(5):
                    poly = sp.expand(q * u**(4 - j) * ub**j)
                    rows.append([poly.coeff(u, 8 - k).coeff(ub, k) for k in range(9)])
            if sp.Matrix(rows).rank() != 9:
                raise AssertionError("scalar S_sc rank < 9")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
