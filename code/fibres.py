"""All homogeneous degree-six solutions above one prescribed quartic over QQ.

The nondegenerate branch reconstructs the Taylor coefficients with three
scalar inputs. Nullspace computations in that branch have three columns.
There is no floating point sampling or rank tolerance.
"""
from dataclasses import dataclass
from itertools import product
from math import comb, factorial, prod
from sextic import XYZ, x, y, z, sp, form, exps, basis, lap, jac, vector

unit = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))
origin = (0,0,0)


def add(left, right):
    return tuple(i+j for i,j in zip(left,right))


def sub(left, right):
    return tuple(i-j for i,j in zip(left,right))


def gradient(f):
    return sp.Matrix([f.diff(u) for u in XYZ])


@dataclass(frozen=True)
class Fibre:
    """A solution is particular + a linear combination of directions.

    If particular is None there are no solutions, even if the homogeneous
    system has nonzero solutions.
    """
    particular: object
    directions: tuple
    mark: tuple | None
    residual_rank: int | None


def harmonic_six():
    """Extend monomial Cauchy data at z=0 to the 13 harmonic sextics."""
    for start in (0,1):
        for i in range(7-start):
            coefficient = x**i*y**(6-start-i)
            h = sp.S.Zero
            for j in range(start,7,2):
                h += coefficient*z**j
                coefficient = -lap(coefficient) / ((j+1)*(j+2))
            yield sp.expand(h)


def inverse_laplacian(p):
    p = form(p, 4)
    r = x*x+y*y+z*z
    return sp.expand(r*p/22-r*r*lap(p)/(22*36)+r**3*lap(lap(p))/(22*36*42))


def mark_for(tangent):
    normal = sp.Matrix(XYZ).cross(tangent).applyfunc(sp.expand)
    if normal.is_zero_matrix:
        return None
    # Each component has total degree five. A nonzero component cannot
    # vanish on the full product of six distinct rationals in each axis.
    for a in product((0,1,-1,2,-2,3),repeat=3):
        if normal.xreplace(dict(zip(XYZ,a))) != sp.zeros(3,1):
            return a
    raise ArithmeticError("Degree-five interpolation failed.")


def derivatives(poly, a, depth):
    """Exact partial derivatives at a, without factorial normalization."""
    table = sp.Poly(sp.expand(poly.xreplace({u:u+b for u,b in zip(XYZ,a)})),
                    *XYZ, domain="QQ").as_dict()
    return {alpha:table.get(alpha,sp.S.Zero)*prod(factorial(j) for j in alpha)
            for n in range(depth+1) for alpha in exps(n)}


def columns(p, tangent, mark):
    """Return v for each of the three coordinate inputs (c, value, slope)."""
    point = sp.Matrix(mark)
    values = dict(zip(XYZ,mark))
    t = tangent.xreplace(values)
    normal = point.cross(t)
    frame = sp.Matrix.hstack(point,t,normal)
    inverse = frame.inv()
    metric_inv = inverse * inverse.T
    pjets = derivatives(p,mark,4)
    tjets = [derivatives(f,mark,4) for f in tangent]
    inputs = sp.eye(3)
    c, value, slope = (inputs.row(i) for i in range(3))
    # Every stored jet is a row of length three.
    jets = {origin:value}
    first = inverse.T * sp.Matrix.vstack(6*value,sp.zeros(1,3),slope)
    for i in range(3):
        jets[unit[i]] = first.row(i)

    def grad_jet(alpha):
        return sp.Matrix.vstack(*(jets[add(alpha,e)] for e in unit))

    def tangent_rule(alpha):
        # Differentiate T.grad(v)=0, retaining only the lower jet terms.
        out = sp.zeros(1,3)
        for beta in product(*(range(i+1) for i in alpha)):
            if beta == origin or sum(beta)>4:
                continue
            multiplier = prod(comb(j,k) for j,k in zip(alpha,beta))
            for i in range(3):
                out -= multiplier*tjets[i][beta]*jets[add(sub(alpha,beta),unit[i])]
        return out

    seen = set()
    for order in range(2,7):
        for alpha in exps(order-2):
            radial = (7-order)*grad_jet(alpha)
            flow = sp.Matrix.vstack(*(tangent_rule(add(alpha,e)) for e in unit))
            H1, H2 = frame.T*radial, frame.T*flow
            for j in range(3):
                # The contraction on (point,tangent) is taken from H1.
                block = sp.Matrix.hstack(H1.col(j),H2.col(j),sp.zeros(3,1))
                block[0,1] = block[1,0]
                block[0,2], block[1,2] = block[2,0], block[2,1]
                rest = (metric_inv*block).trace()
                block[2,2] = (c[j]*pjets[alpha]-rest)/metric_inv[2,2]
                H = inverse.T * block * inverse
                for i in range(3):
                    for k in range(i,3):
                        idx = add(add(alpha,unit[i]),unit[k])
                        if idx not in jets:
                            jets[idx] = sp.zeros(1,3)
                # An arbitrary trial need not be consistent. The first
                # choice for each entry is fixed by the rule below.
                for i in range(3):
                    for k in range(i,3):
                        idx = add(add(alpha,unit[i]),unit[k])
                        if idx not in seen:
                            jets[idx][j] = H[i,k]
            for i in range(3):
                for k in range(i,3):
                    seen.add(add(add(alpha,unit[i]),unit[k]))

    return tuple(sp.expand(sum(
        jets[e][j]*m/prod(factorial(i) for i in e)
        for e,m in zip(exps(6),basis(6)))) for j in range(3))


def solve(p):
    """Compute the complete affine fibre, marking an empty fibre explicitly."""
    p = form(p,4)
    q = lap(p)
    tangent = gradient(p).cross(gradient(q)).applyfunc(sp.expand)
    mark = mark_for(tangent)
    if mark is None:
        return Fibre(inverse_laplacian(p), tuple(harmonic_six()), None, None)
    trials = columns(p,tangent,mark)
    values = dict(zip(XYZ,mark))
    normal = sp.Matrix(mark).cross(tangent.xreplace(values))
    def column(j, v):
        trace = sp.Matrix([v.xreplace(values)-int(j==1),
                          normal.dot(gradient(v).xreplace(values))-int(j==2)])
        return vector(lap(v)-int(j==0)*p,4).col_join(vector(jac(v,p,q),9)).col_join(trace)
    defects = sp.Matrix.hstack(*(column(j,v) for j,v in enumerate(trials)))
    # A rational Gram matrix gives exactly the same real nullspace.
    gram = defects.T*defects
    def combine(d):
        return sp.expand(sum(coef*v for coef,v in zip(d,trials)))
    directions = tuple(combine([0,*d]) for d in gram[:,1:].nullspace())
    anchor = next((d/d[0] for d in gram.nullspace() if d[0]!=0),None)
    return Fibre(None if anchor is None else combine(anchor), directions,mark,gram.rank())


if __name__ == "__main__":
    for p in (x*x*y*y,(x*x+y*y+z*z)**2,x**4+2*y**4+3*z**4+x*y*z*z):
        ans = solve(p)
        print("p =",p)
        print("v₀ =",ans.particular)
        print("free parameters =",len(ans.directions) if ans.particular is not None else "empty")
        print("mark =",ans.mark)
