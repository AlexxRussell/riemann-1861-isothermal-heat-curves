"""Exact local classification for the heat evolution of a rational polynomial.

This is a separate, terminating specialization of Question 9.1-2.
It computes all spatial iterates, a local pair, the equation count on the
marked fibre and its generic value. The input can have any degree.
"""
from dataclasses import dataclass
from itertools import combinations
from math import factorial
import sympy as sp

if __package__:
    from .sextic import XYZ, lap
else:
    from sextic import XYZ, lap

x, y, z = XYZ
t = sp.Symbol("t")


def polynomial(v):
    f = sp.sympify(v)
    if f.has(sp.Float) or not f.free_symbols.issubset(XYZ):
        raise TypeError("Use a rational polynomial in the exported x, y, z.")
    return sp.Poly(f, *XYZ, domain=sp.QQ)


def rational_point(point):
    q = tuple(map(sp.sympify, point))
    if len(q) != 3 or not all(a.is_Rational for a in q):
        raise TypeError("Use three rational coordinates.")
    return q


def gradient(v):
    return sp.Matrix([sp.diff(v, a) for a in XYZ])


def along(V, f):
    return sp.expand(V.dot(gradient(f)))


def flow(v):
    p = polynomial(v)
    f = p.as_expr()
    ans = []
    for _ in range(int(p.total_degree())//2+1):
        if not f and ans:
            break
        ans.append(f)
        f = lap(f)
    if f:
        raise ArithmeticError("Laplacian did not lower total degree")
    return tuple(ans)


def generic_directions(V, G):
    """Rank over the rational function field, by minors, stopping at closure."""
    first = sp.Matrix([along(V, f) for f in G])
    if all(f == 0 for f in first):
        return 0
    second = sp.Matrix([along(V, f) for f in first])
    normal = first.cross(second).applyfunc(sp.expand)
    if all(f == 0 for f in normal):
        return 1
    third = sp.Matrix([along(V, f) for f in second])
    return 2 if sp.expand(normal.dot(third)) == 0 else 3


def arc_orders(V, G, point, rank, bound, *, step_limit=None):
    """Taylor orders at which the Gram curve gains an affine direction.

    Integrate X'=V(X) in Q[[s]], computing only the coefficients needed for
    the given monomial supports. Common constant terms never count.
    """
    if not rank:
        return ()
    polynomials = [polynomial(f).as_dict() for f in (*V, *G)]
    zero = (0, 0, 0)
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    axes = set(unit + [zero])
    required = set().union(*polynomials, axes)
    # Build a multiplication circuit with one edge per nontrivial power.
    for m in tuple(required):
        a = list(m)
        for i in range(3):
            for _ in range(a[i]):
                a[i] -= 1
                required.add(tuple(a))
    edges = []
    for m in sorted(required-axes, key=lambda a: (sum(a), a)):
        i = next(i for i in range(3) if m[i])
        left = unit[i]
        right = tuple(v-u for v,u in zip(m, left, strict=True))
        edges.append((m, left, right))
    data = {m: [] for m in required}
    for e,a in zip(unit, point, strict=True):
        data[e].append(a)
    rows, orders = [], []
    for n in range(bound+1):
        if step_limit is not None and n > step_limit:
            raise RuntimeError("Jet budget exhausted. No rank decision was made.")
        data[zero].append(sp.Integer(n == 0))
        for m, left, right in edges:
            a, b = data[left], data[right]
            data[m].append(sum((a[j]*b[n-j] for j in range(n+1)), sp.S.Zero))
        c = [sum((q*data[m][n] for m,q in p.items()), sp.S.Zero) for p in polynomials]
        if n and sp.Matrix([*rows,c[3:]]).rank() > len(rows):
            rows.append(c[3:])
            orders.append(n)
            if len(rows) == rank:
                break
        if n < bound:
            for e,slope in zip(unit, c[:3], strict=True):
                data[e].append(slope/(n+1))
    return tuple(orders)


@dataclass(frozen=True)
class Result:
    iterates: tuple
    rank_at_mark: int
    pair: tuple | None
    m_at_mark: int | None
    generic_m: int | None
    orders: tuple
    rejection: str | None

    @property
    def temperature(self):
        return sum(t**i*f/factorial(i) for i,f in enumerate(self.iterates))

    @property
    def strict_two(self):
        return self.m_at_mark == self.generic_m == 2

    @property
    def labels(self):
        return None if self.pair is None else tuple(self.iterates[i] for i in self.pair)


def classify(v, point, *, step_limit=None):
    """Classify a pointed polynomial temperature in exact rational arithmetic.

    An optional step_limit caps the Taylor recurrence and raises on exhaustion.
    With no cap the bound is the product of three polynomial degrees.
    """
    point = rational_point(point)
    sub = dict(zip(XYZ, point, strict=True))
    orbit = flow(v)
    grads = [gradient(f) for f in orbit]
    values = sp.Matrix.vstack(*(g.T for g in grads)).subs(sub)
    rank = values.rank()
    if rank != 2:
        return Result(orbit, rank, None, None, None, (), "Gradient span at the mark is not two.")
    i, j = next((a,b) for a,b in combinations(range(len(grads)),2)
                if any(c != 0 for c in grads[a].cross(grads[b]).subs(sub)))
    V = grads[i].cross(grads[j]).applyfunc(sp.expand)
    if any(sp.expand(V.dot(d)) != 0 for d in grads):
        return Result(orbit, rank, None, None, None, (), "Gradient span reaches three nearby.")
    G = [sp.expand(grads[a].dot(grads[b])) for a,b in [(i,i),(i,j),(j,j)]]
    generic = generic_directions(V,G)
    bound = int(polynomial(orbit[i]).total_degree()*polynomial(orbit[j]).total_degree()
                *max(polynomial(h).total_degree() for h in G))
    orders = arc_orders(V, G, point, generic, bound, step_limit=step_limit)
    return Result(orbit, rank, (i,j), 1+len(orders), 1+generic, orders, None)


if __name__ == "__main__":
    for f,p in [(x*y+z**3/6,(1,1,0)), (x+z**3/6,(0,0,0)), (x**6+y**6+z**6,(1,2,3))]:
        result = classify(f,p)
        print(f, p, "rank", result.rank_at_mark, "m", result.m_at_mark, result.rejection or "")
