"""Generate all isothermal homogeneous sextics by exact linear algebra.

The proof is over the reals. This implementation uses SymPy over the rationals.
All variables are exported, so use the module's x, y, z to write input forms.
"""
from functools import lru_cache
import sympy as sp

x, y, z = XYZ = sp.symbols("x y z")


def form(f, n):
    """Validate a rational form and reject inexact inputs, including floats."""
    f = sp.sympify(f)
    if f.has(sp.Float):
        raise TypeError("Use exact rational coefficients.")
    p = sp.Poly(f, *XYZ, domain="QQ")
    if not p.is_zero and any(sum(e) != n for e in p.monoms()):
        raise ValueError(f"Expected a homogeneous form of degree {n}.")
    return p.as_expr()


@lru_cache(None)
def exps(n):
    return tuple((i, j, n-i-j) for i in range(n+1) for j in range(n+1-i))


@lru_cache(None)
def basis(n):
    return tuple(x**i * y**j * z**k for i, j, k in exps(n))


def vector(f, n):
    table = sp.Poly(f, *XYZ, domain="QQ").as_dict()
    return sp.Matrix([table.get(e, 0) for e in exps(n)])


def lift(col, n):
    return sum(c*m for c, m in zip(col, basis(n), strict=True))


def lap(f):
    return sp.expand(sum(sp.diff(f, u, 2) for u in XYZ))


def jac(v, p, q):
    return sp.expand(sp.Matrix([v, p, q]).jacobian(XYZ).det())


def stays(v):
    v = form(v, 6)
    p = lap(v)
    return jac(v, p, lap(p)) == 0


def coefficients(forms, n):
    return sp.Matrix.hstack(*(vector(f, n) for f in forms))


def pencil(p):
    """The 70 by 29 matrix in the linear parametrization."""
    p = form(p, 4)
    q = lap(p)
    cofactor = sp.Matrix([p]).jacobian(XYZ).cross(sp.Matrix([q]).jacobian(XYZ))
    residuals = [sum(sp.diff(m, t)*u for t, u in zip(XYZ, cofactor, strict=True))
                 for m in basis(6)]
    return coefficients([lap(m) for m in basis(6)] + [-p], 4).col_join(
        coefficients(residuals + [0], 9))


def sweep(M):
    """Return an idempotent retraction onto ker M by column elimination."""
    P = sp.eye(M.cols)
    # Any order and any nonzero pivot within a column work.
    for j in reversed(range(M.cols)):
        v = P[:, j]
        col = M * v
        i = next((k for k, a in enumerate(col) if a), None)
        if i is not None:
            P -= v * (M[i, :] * P) / col[i]
    return P


def generate(p, seed, c=1):
    """Every choice works. To recover a solution v take (lap(v),v,1)."""
    seed = form(seed, 6)
    c = form(c, 0)
    out = sweep(pencil(p)) * vector(seed, 6).col_join(sp.Matrix([c]))
    return lift(out[:-1, :], 6)


def fourth(Q, H):
    """A basis of rule 4 for fixed independent quadratics."""
    Q, H = form(Q, 2), form(H, 2)
    if coefficients([Q, H], 2).rank() != 2:
        raise ValueError("Quadratics must be independent.")
    s = [Q**3, Q**2*H, Q*H**2, H**3]
    # Unknowns are four coefficients, three quartic coefficients, one scalar.
    top = coefficients([lap(f) for f in s]+[-Q**2, -Q*H, -H**2, 0], 4)
    bot = coefficients([lap(lap(f)) for f in s]+[0, 0, 0, -Q], 2)
    return [sp.expand(sum(w[i]*s[i] for i in range(4)))
            for w in top.col_join(bot).nullspace()]


def fifth(Q, a):
    """A basis of rule 5 for fixed nonzero quadratic and real scalar."""
    Q, a = form(Q, 2), form(a, 0)
    if Q == 0:
        raise ValueError("Expected a nonzero quadratic.")
    top = coefficients([f-a*Q*lap(f) for f in basis(6)]+[-Q**3, 0], 6)
    bot = coefficients([lap(lap(f)) for f in basis(6)]+[0, -Q], 2)
    return [lift(w[:28, :], 6) for w in top.col_join(bot).nullspace()]


if __name__ == "__main__":
    r = x*x + y*y + z*z
    d = x**4 - 6*x*x*y*y + y**4
    v = r**3 + r*d
    print("Fixed by the generator:", sp.expand(generate(lap(v), v) - v) == 0)
    print("Rule 4 dimension:", len(fourth(r, z*z)))
    print("Rule 5 dimension:", len(fifth(r, sp.Rational(1, 22))))
