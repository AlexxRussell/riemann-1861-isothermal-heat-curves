import json, sys
from fractions import Fraction as Q
from itertools import product
import sympy as sp

def fail(msg):
    raise AssertionError(msg)

def check_rank_m2():
    idx = lambda n: [a for a in product(range(n + 1), repeat=3) if sum(a) == n]
    E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    sc2 = lambda e: (2 * e[0], 2 * e[1], 2 * e[2])
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    cross = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    # Single test state: a = x*y, b = exp(z) at (1, 2, 0) with Y = (1, 0, 0)
    N, M = (Q(2), Q(1), Q(0)), (Q(0), Q(0), Q(1))
    T, W, Y = (Q(1), Q(-2), Q(0)), (Q(-6), Q(0), Q(0)), (Q(1), Q(0), Q(0))
    for n, expect_rk, expect_cols, expect_rows in ((3, 18, 20, 21), (4, 30, 30, 41)):
        keys = idx(n)
        cols = []
        for which in (0, 1):
            for basis in keys:
                f = (lambda a, b=basis: Q(1) if a == b else Q(0)) if which == 0 else (lambda a: Q(0))
                g = (lambda a, b=basis: Q(1) if a == b else Q(0)) if which == 1 else (lambda a: Q(0))
                tr_f = [sum(f(add(a, sc2(e))) for e in E) for a in idx(n - 2)]
                tr_g = [sum(g(add(a, sc2(e))) for e in E) for a in idx(n - 2)]
                line = []
                for a in idx(n - 3):
                    U = tuple(sum(T[j] * T[k] * f(add(a, add(e, add(E[j], E[k]))))
                                  for j in range(3) for k in range(3)) for e in E)
                    V = tuple(sum(T[j] * T[k] * g(add(a, add(e, add(E[j], E[k]))))
                                  for j in range(3) for k in range(3)) for e in E)
                    dG = (2 * dot(N, U), dot(M, U) + dot(N, V), 2 * dot(M, V))
                    line.extend(cross(W, dG))
                cf = [dot(Y, tuple(f(add(a, e)) for e in E)) for a in idx(n - 1)]
                cg = [dot(Y, tuple(g(add(a, e)) for e in E)) for a in idx(n - 1)]
                cols.append(tr_f + tr_g + line + cf + cg)
        nrows, ncols = len(cols[0]), len(cols)
        if ncols != expect_cols or nrows != expect_rows:
            fail(f"shape mismatch n={n}: {nrows}x{ncols}")
        mat_q = [[cols[c][r] for c in range(ncols)] for r in range(nrows)]
        rk = 0
        for col in range(ncols):
            piv = next((r for r in range(rk, nrows) if mat_q[r][col] != 0), None)
            if piv is None:
                continue
            mat_q[rk], mat_q[piv] = mat_q[piv], mat_q[rk]
            inv = Q(1) / mat_q[rk][col]
            mat_q[rk] = [v * inv for v in mat_q[rk]]
            for r in range(rk + 1, nrows):
                fac = mat_q[r][col]
                if fac != 0:
                    mat_q[r] = [a - fac * b for a, b in zip(mat_q[r], mat_q[rk])]
            rk += 1
        if rk != expect_rk:
            fail(f"rank mismatch n={n}: got {rk}, expected {expect_rk}")
    return True

def check_adjw():
    w11, w12, w22, u1, u2, c1, c2 = sp.symbols("w11 w12 w22 u1 u2 c1 c2")
    Wmat = sp.Matrix([[w11, w12], [w12, w22]])
    adjW = sp.Matrix([[w22, -w12], [-w12, w11]])
    uvec = sp.Matrix([u1, u2])
    vvec = sp.Matrix([-u2, u1])
    cvec = sp.Matrix([c1, c2])
    if sp.expand((vvec.T * (cvec * uvec.T + uvec * cvec.T) * vvec)[0]) != 0:
        fail("v^T (c u^T + u c^T) v != 0")
    if sp.expand((vvec.T * Wmat * vvec)[0] - (uvec.T * adjW * uvec)[0]) != 0:
        fail("v^T W v != u^T adj(W) u")
    return True

def run(c):
    if c == "m2_order34_q":
        return check_rank_m2()
    if c == "adjw_identity":
        return check_adjw()
    raise ValueError(c)

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
