"""Geometric classification of the prescribed Laplacian, over QQ.

This test works on the quartic alone. It neither searches for a sextic
nor takes a nullspace in the degree-six polynomial space. Only the generic
case still needs an existence test, for example fibres.solve.
"""
from enum import Enum
from sextic import XYZ, x, y, z, sp, coefficients, form, lap


class Kind(Enum):
    """Dimension of the direction space, existence, and geometric type."""
    ZERO_TANGENT = (13, True, "degenerate")
    BINARY = (2, True, "binary")
    AXIAL = (1, True, "axial")
    EXCEPTIONAL = (1, False, "exceptional")
    RIGID = (0, None, "rigid")


def exceptional(p, q):
    """Test p=Re(c X^2) in some orthonormal frame, without finding that frame."""
    if lap(q) != 0 or q == 0:
        return False
    A = sp.hessian(q, XYZ)/2
    m = sp.Matrix(XYZ)
    radius = m.dot(m)
    powers = [sp.eye(3)]
    for j in range(5):
        powers.append(powers[-1]*A)
    gram = sp.Matrix(3, 3, lambda i,j: powers[i+j].trace())
    if gram.det():
        moments = sp.Matrix(3, 3, lambda i,j: powers[i+j+1].trace())
        values = sp.Matrix([m.dot(P*m) for P in powers[:3]])
        v = gram.inv()*values
        return sp.expand(8*p - 3*v.dot(moments*v) + 2*radius*q) == 0
    # Two equal eigenvalues lam and one eigenvalue -2*lam.
    lam = -powers[3].trace()/powers[2].trace()
    Z = (radius-q/lam)/3
    rho = radius-Z
    g = sp.expand(4*(8*p/lam - rho**2/4 + 2*Z**2 - 2*Z*rho)/3)
    grad = sp.Matrix([sp.diff(g,u) for u in XYZ])
    grad_Z = sp.Matrix([sp.diff(Z,u) for u in XYZ])
    return (lap(g) == 0 and sp.expand(grad.dot(grad_Z)) == 0 and
            sp.expand(grad.dot(grad)-16*rho**3) == 0)


def classify(p):
    """Return a Kind in the order of the inverse-image theorem."""
    p = form(p,4)
    q = lap(p)
    if q == 0 or coefficients([p,q*q],4).rank() == 1:
        return Kind.ZERO_TANGENT
    grad = sp.Matrix([p.diff(u) for u in XYZ])
    if coefficients(grad,3).rank() < 3:
        return Kind.BINARY
    if coefficients(sp.Matrix(XYZ).cross(grad),4).rank() < 3:
        return Kind.AXIAL
    return Kind.EXCEPTIONAL if exceptional(p,q) else Kind.RIGID


if __name__ == "__main__":
    for p in ((x*x+y*y+z*z)**2, x*x*y*y, (x*x+y*y)*z*z,
              2*x**4-y**4-z**4-2*x*x*(y*y+z*z)+4*y*y*z*z,
              x**4+2*y**4+3*z**4+x*y*z*z):
        print(p, classify(p).name)
