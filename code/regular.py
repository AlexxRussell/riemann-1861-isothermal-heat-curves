"""Decide the regular two-equation problem for rational labels and rational marks.

The fields are exact. No sample-point approximations, analytic continuations or
guesses of local rank enter the decision. The output is local, using connected
fibre pieces. See the manuscript's nonproportional-symbol and dimension theorems.
"""
from dataclasses import dataclass
from itertools import combinations, permutations
from functools import reduce
import sympy as sp
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring
if __package__:
    from .heat import x,y,z,arc_orders,rational_point
else:
    from heat import x,y,z,arc_orders,rational_point


# Cartesian rational functions. U,V are coordinates on a transverse plane.
K3, *coordinates = field("x,y,z",QQ)
R3 = K3.ring
K, U, V = field("U,V",QQ)
R, Z = ring("Z",K)
S, Z0 = ring("Z",QQ)
ZERO, ONE = K.zero, K.one


class NotRegular(ValueError):
    """The input falls outside the nonproportional m=2 test."""


def _dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def _products(a,b):
    return [a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1))]


def _degree(p):
    return max((sum(n) for n in p),default=0)


def _clear(seq):
    den = reduce(lambda a,b:a.lcm(b.denom),seq,R3.one)
    return [a.numer*den.exquo(a.denom) for a in seq],den


def _sign(p):
    return -1 if sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))%2 else 1


def _det(rows):
    k = len(rows)
    result = rows[0][0].ring.zero
    for p in permutations(range(k)):
        t = rows[0][p[0]]
        for i in range(1,k):
            t = t*rows[i][p[i]]
        result += t*_sign(p)
    return result


def _at(p,pt):
    return p.evaluate(list(zip(p.ring.gens,pt,strict=True)))


def _value(f,pt):
    return _at(f.numer,pt)/_at(f.denom,pt)


def _input(f):
    if isinstance(f,str):
        raise TypeError("Use a symbolic rational function in x, y, z.")
    f=sp.sympify(f)
    if f.has(sp.Float) or not f.free_symbols <= {x,y,z}:
        raise TypeError("Use a rational function with exact rational coefficients.")
    try:
        return K3.from_expr(f)
    except (ValueError,TypeError,sp.PolynomialError) as exc:
        raise TypeError("Expected a rational function over QQ.") from exc


def _section(f,index,height):
    source = R3.gens[index]
    def restrict(p):
        return K.ring.from_dict(dict(p.evaluate(source,height)))
    return K(restrict(f.numer))/K(restrict(f.denom))


def _geometry(first,second,mark,height,step_limit):
    """Return the two section operators in the label derivative basis."""
    q = [_input(first),_input(second)]
    mark = rational_point(mark)
    pt = tuple(QQ.convert(a) for a in mark)
    if any(not _at(s.denom,pt) for s in q):
        raise ValueError("Label denominator vanishes at the mark.")
    a,b = [[f.diff(t) for t in coordinates] for f in q]
    tangent,_ = _clear(_products(a,b))
    components = [_at(f,pt) for f in tangent]
    if not any(components):
        raise NotRegular("Labels are dependent at the mark.")
    if height is None:
        height = next(i for i in range(3) if components[i])
    if height not in (0,1,2) or not components[height]:
        raise ValueError("The chosen height does not complete the two labels.")
    def lap(grad):
        return sum(g.diff(t) for g,t in zip(grad,coordinates))
    # Coefficients multiply the entries aa, ab, bb, a, b respectively.
    coeff = [_dot(a,a),2*_dot(a,b),_dot(b,b),lap(a),lap(b)]
    num,den = _clear(coeff)
    def T(poly):
        return _dot(tangent,[poly.diff(t) for t in R3.gens])
    d = T(den)
    velocity = [den*T(n)-n*d for n in num]
    if not any(velocity):
        raise NotRegular("The full equation is basic, so m=1.")
    accel = [T(p) for p in velocity]
    first_nonzero = next(i for i,f in enumerate(velocity) if f)
    if any(velocity[first_nonzero]*g!=f*accel[first_nonzero]
           for f,g in zip(velocity,accel)):
        raise NotRegular("The affine dimension exceeds one on nearby fibres.")
    # Multiply J-J(mark) by a common denominator for the order check.
    h = [n*_at(den,pt)-den*_at(n,pt) for n in num]
    degrees = [_degree(f.numer-f.denom.mul_ground(_value(f,pt))) for f in q]
    bound = degrees[0]*degrees[1]*max(map(_degree,h))
    orders = arc_orders([e.as_expr() for e in tangent],[e.as_expr() for e in h],
                        mark,1,bound,step_limit=step_limit)
    if not orders:
        raise NotRegular("The equation is constant on the marked fibre.")
    # Differentiate before restriction. At each section point the reference
    # value J is held constant along its own starting fibre.
    d,n = den,num
    for _ in range(orders[0]):
        d,n = T(d),[T(e) for e in n]
    law = [K3(t)-K3(d)*f for t,f in zip(n,coeff)]
    u = [_value(f,pt) for f in coeff]
    v = [_value(f,pt) for f in law]
    if not any(v[:3]):
        raise NotRegular("Only drift varies. Spanning is impossible.")
    if not any(_products(u[:3],v[:3])):
        raise NotRegular("Proportional marked symbols. Use the exceptional-fibre theorem.")
    def restrict(f):
        return _section(f,height,pt[height])
    axes = [i for i in range(3) if i != height]
    aq,bq = ([restrict(row[i]) for i in axes] for row in (a,b))
    det = aq[0]*bq[1]-aq[1]*bq[0]
    # Rows of the derivative table for d/da and d/db at fixed height.
    table = ((bq[1]/det,-bq[0]/det),(-aq[1]/det,aq[0]/det))
    return ([list(map(restrict,row)) for row in (coeff,law)],table,
            tuple(pt[i] for i in axes),height,orders[0])


def _dotrows(a,rows):
    return [_dot(a,col) for col in zip(*rows)]


def _solve(matrix,rows,point):
    """Simultaneous RHS in K[Z]. Choose pivots regular at the marked point."""
    n = len(matrix)
    m,h = [list(row) for row in matrix],[list(row) for row in rows]
    for j in range(n):
        i = next((i for i in range(j,n) if _value(m[i][j],point)),None)
        if i is None:
            raise ArithmeticError("Singular local solve.")
        m[j],m[i] = m[i],m[j]
        h[j],h[i] = h[i],h[j]
        pivot = m[j][j]
        m[j] = [f/pivot for f in m[j]]
        h[j] = [f.quo_ground(pivot) for f in h[j]]
        for i in range(n):
            if j==i or not m[i][j]:
                continue
            v = m[i][j]
            m[i] = [x-v*y for x,y in zip(m[i],m[j])]
            h[i] = [x-y*v for x,y in zip(h[i],h[j])]
    return h


def _diff(f,d):
    return f.diff(U)*d[0]+f.diff(V)*d[1]


def _partial(f,d):
    return R.from_dict({e:_diff(a,d) for e,a in f.items()})


def _identity(i):
    return [R.one if j==i else R.zero for j in range(4)]


def _system(ops,table,point):
    # Hessian entries are indexed by the number of b-derivatives.
    p,q = ops
    choice = next((i,j) for i,j in combinations(range(3),2)
                  if _value(p[i]*q[j]-p[j]*q[i],point))
    free = 3-sum(choice)
    H = [None]*3
    H[free] = _identity(3)
    H[choice[0]],H[choice[1]] = _solve(
        [[row[j] for j in choice] for row in ops],
        [[Z if i==0 else R.zero,R(-row[3]),R(-row[4]),R(-row[free])]
         for i,row in enumerate(ops)],point)
    # For each operator take derivatives along both label coordinates.
    top,rhs = [],[]
    for i,row in enumerate(ops):
        for j,d in enumerate(table):
            top.append([ZERO]*j+row[:3]+[ZERO]*(1-j))
            coeff = [_diff(f,d) for f in row]
            lower = _dotrows(coeff,H+[_identity(1),_identity(2)])
            rhs.append([(Z if i==0 and k==j+1 else R.zero)
                        -lower[k]-H[j][k]*row[3]-H[j+1][k]*row[4]
                        for k in range(4)])
    third = _solve(top,rhs,point)
    A = [[_identity(j+1),H[j],H[j+1],third[free+j]] for j in range(2)]
    return A,free


def _der(row,j,A,table):
    return [v+_partial(p,table[j]) for p,v in zip(row,_dotrows(row,A[j]))]


def _curvature(A,table):
    rho = []
    for a,b in zip(A[0],A[1]):
        m = _der(b,0,A,table)
        n = _der(a,1,A,table)
        rho.append([x-y for x,y in zip(m,n)])
    if any(any(row) for row in rho[:3]):
        raise ArithmeticError("The Hessian or third derivative solve is inconsistent.")
    return rho[-1]


class _Module:
    """Triangular polynomial row basis over a field. Row pivots are monic."""
    def __init__(self,poly):
        self.poly = poly
        self.rows = {}

    def insert(self,row):
        """Return whether the row increased the submodule."""
        r = list(row)
        changed = False
        for i in range(4):
            while r[i]:
                if i not in self.rows:
                    self.rows[i] = tuple(v.quo_ground(r[i].LC) for v in r)
                    return True
                b = self.rows[i]
                p = r[i]//b[i]
                if p:
                    r = [u-p*v for u,v in zip(r,b)]
                if r[i]:
                    self.rows[i] = tuple(v.quo_ground(r[i].LC) for v in r)
                    changed = True
                    r = list(b)
        return changed

    def invariants(self):
        """Rank of relations and degree of the torsion in the quotient."""
        r = len(self.rows)
        if not r:
            return 0,0
        if r==4:
            return 4,sum(row[i].degree() for i,row in self.rows.items())
        g = self.poly.zero
        for idx in combinations(range(4),r):
            a = _det([[row[j] for j in idx] for row in self.rows.values()])
            if a:
                g = g.gcd(a)
                if g.degree()==0:
                    break
        if not g:
            raise ArithmeticError("Basis lost rank.")
        return r,g.degree()

    def normal(self,row):
        r = list(row)
        for i,b in sorted(self.rows.items()):
            p = r[i]//b[i]
            if p:
                r = [u-p*v for u,v in zip(r,b)]
        return tuple(r)


def _generic(rho,A,D):
    module = _Module(R)
    if not module.insert(rho):
        return (0,0),0
    # The dimension bound gives stabilization by length eight. One further
    # level is used to exhibit equality, without assuming an earlier stop.
    for depth in range(1,10):
        changed = False
        for row in list(module.rows.values()):
            for j in range(2):
                changed |= module.insert(_der(row,j,A,D))
        if not changed:
            ans = module.invariants()
            r,t = ans
            if r not in (0,2,4) or t>{0:0,2:2,4:6}[r]:
                raise ArithmeticError(("Impossible symbol invariants",ans))
            return ans,depth-1
    raise ArithmeticError("Reduced rows did not reach the proved closure bound.")


def _specialize(row,pt):
    return tuple(S.from_dict({e:_value(c,pt) for e,c in f.items()}) for f in row)


def _mark(rho,A,D,pt,goal,step_limit):
    module = _Module(S)
    level, depth = [rho],0
    # Swapping adjacent row derivatives only introduces multiples of the
    # curvature, so one ordered word of each bidegree suffices.
    while True:
        for row in level:
            if module.insert(_specialize(row,pt)) and module.invariants()==goal:
                return module,depth
        if not goal[0]:
            return module,depth
        if step_limit is not None and depth>=step_limit:
            raise RuntimeError("Row budget exhausted. No decision was made.")
        depth += 1
        level = [_der(r,0,A,D) for r in level]+[_der(level[-1],1,A,D)]


def _unit(i):
    return tuple(S.one if j==i else S.zero for j in range(4))


def _shift(row):
    return tuple(Z0*a for a in row)


def _finite_model(module):
    """Keep the four gradient classes independent whenever originally so."""
    forms = [_unit(i) for i in (1,2)]
    forms += [_shift(row) for row in forms]
    reduced = [module.normal(row) for row in forms]
    finite = _Module(S)
    finite.rows = dict(module.rows)
    for j in range(4):
        if j not in module.rows:
            deg = 1+max([0]+[row[j].degree() for row in reduced if row[j]])
            finite.insert(tuple((Z0**deg)*a for a in _unit(j)))
    if [finite.normal(row) for row in forms]!=reduced:
        raise ArithmeticError("Finite quotient modified a gradient class.")
    basis = [(j,k) for j in range(4) for k in range(finite.rows[j][j].degree())]
    def vector(row):
        r = finite.normal(row)
        return sp.ImmutableMatrix([QQ.to_sympy(r[j].get((k,),QQ.zero))
                                   for j,k in basis])
    slots = sp.ImmutableMatrix.hstack(*(vector(_unit(j)) for j in range(4)))
    shift = sp.ImmutableMatrix.hstack(*(vector(tuple(Z0**(k+1)*a for a in _unit(j)))
                                        for j,k in basis))
    for row in finite.rows.values():
        v = sp.zeros(len(basis),1)
        for j,a in enumerate(row):
            for (k,),c in a.items():
                v += QQ.to_sympy(c)*(shift**k)*slots[:,j]
        if any(v):
            raise ArithmeticError("A polynomial relation acts nontrivially.")
    return slots,shift,vector


def _witness(slots,shift):
    """The required determinant is quadratic in the readout functional."""
    grad = slots[:,1:3]
    flow = shift*grad
    d = slots.rows
    for size in (1,2):
        for support in combinations(range(d),size):
            test = sp.ImmutableMatrix(1,d,lambda i,j:int(j in support))
            det = (test*grad).col_join(test*flow).det()
            if det:
                return test,det
    return None,sp.S.Zero


@dataclass(frozen=True)
class Analysis:
    """A local classification with an exact, finite lifting model.

    Order is the first nonconstant order along the marked fibre.
    The entry 'free' is the b-count in the free second derivative.
    The columns of 'initial' are the four slots at the marked label.
    The model gives time evolution exp(t*matrix). A scalar heat germ
    is obtained by applying 'readout' to the solution after the lift.
    A missing readout proves inadmissibility for these two labels.
    The optional jets contain actual derivatives, without factorials.
    """
    height: int
    order: int
    free: int
    generic_depth: int
    marked_depth: int
    free_rank: int
    torsion: int
    initial: sp.ImmutableMatrix
    matrix: sp.ImmutableMatrix
    readout: sp.ImmutableMatrix | None
    determinant: sp.Rational
    jets: dict

    @property
    def dimension(self):
        return sp.oo if self.free_rank else self.torsion

    @property
    def admissible(self):
        return self.readout is not None

    def derivative(self,a=0,b=0,t=0):
        """Evaluate the scalar witness derivative at the marked label, time 0."""
        if self.readout is None:
            raise ValueError("No spanning witness exists.")
        if not all(isinstance(i,int) and i>=0 for i in (a,b,t)):
            raise ValueError("Derivative indices must be nonnegative integers.")
        if (a,b) not in self.jets:
            raise ValueError("Specify jet_order at least a+b in analyze().")
        return (self.readout*(self.matrix**t)*self.jets[a,b])[0]


def analyze(first,second,mark,*,height=None,step_limit=None,jet_order=0):
    """Test an independent rational pair at a rational mark.

    A NotRegular exception reports the boundary of this algorithm. An optional
    step_limit caps each of the arc and marked-relation depth searches. A cap
    reached before certification is an error, never a negative decision.
    """
    if not isinstance(jet_order,int) or jet_order<0:
        raise ValueError("jet_order must be a nonnegative integer.")
    if step_limit is not None and (not isinstance(step_limit,int) or step_limit<0):
        raise ValueError("step_limit must be a nonnegative integer or None.")
    ops,D,pt,height,order = _geometry(first,second,mark,height,step_limit)
    A,free = _system(ops,D,pt)
    rho = _curvature(A,D)
    (r,t),generic_depth = _generic(rho,A,D)
    module,depth = _mark(rho,A,D,pt,(r,t),step_limit)
    slots,shift,vector = _finite_model(module)
    readout,det = _witness(slots,shift)
    jets = {}
    level = [_identity(0)]
    for n in range(jet_order+1):
        for b,row in enumerate(level):
            jets[n-b,b] = vector(_specialize(row,pt))
        if n<jet_order:
            level = [_der(row,0,A,D) for row in level]+[_der(level[-1],1,A,D)]
    return Analysis(height,order,free,generic_depth,depth,4-r,t,slots,shift,
                    readout,det,jets)
