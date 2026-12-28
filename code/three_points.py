"""Three-point recovery of the next spatial and coefficient jets over Q.

Input jets use ordinary Taylor coefficients, not factorial-weighted derivatives.
All label values must be centred at zero. Each spatial sheet has its own
orthonormal Cartesian frame. The two Gram entries other than the chosen
parameter are specified as intercept plus slope times that parameter.

This implements the trace, first-gradient and differentiated Laplacian
systems. When the resulting matrix is singular it reports the nullity.
It makes no acceptance decision for that branch or for higher compatibility.
"""
from dataclasses import dataclass
from fractions import Fraction as QQ
from itertools import combinations_with_replacement
from math import prod


def monomials(dimension, order):
    for seq in combinations_with_replacement(range(dimension),order):
        yield tuple(seq.count(i) for i in range(dimension))


def exact(v):
    if isinstance(v,float):
        raise TypeError("Use rational coefficients")
    return QQ(v)


class Poly:
    """A truncated polynomial of degree at most six in two or three variables."""
    __slots__=("d","c")

    def __init__(self,d,c=None):
        self.d=d
        self.c={}
        for m,a in (c or {}).items():
            if len(m)!=d or any(not isinstance(x,int) or x<0 for x in m) or sum(m)>6:
                raise ValueError("Bad Taylor multi-index")
            if a:
                self.c[m]=exact(a)

    @staticmethod
    def constant(d,x):
        return Poly(d,{(0,)*d:x})

    @staticmethod
    def variable(d,i):
        if not 0<=i<d:
            raise IndexError(i)
        return Poly(d,{tuple(int(j==i) for j in range(d)):1})

    def __getitem__(self,m):
        return self.c.get(m,0)

    def __bool__(self):
        return bool(self.c)

    def __eq__(self,g):
        return isinstance(g,Poly) and self.d==g.d and self.c==g.c

    def value(self):
        return self[(0,)*self.d]

    def part(self,n):
        return Poly(self.d,{m:a for m,a in self.c.items() if sum(m)==n})

    def through(self,n):
        return Poly(self.d,{m:a for m,a in self.c.items() if sum(m)<=n})

    def _coerce(self,g):
        if not isinstance(g,Poly):
            return Poly.constant(self.d,g)
        if g.d!=self.d:
            raise ValueError("Incompatible numbers of variables")
        return g

    def __neg__(self):
        return Poly(self.d,{m:-a for m,a in self.c.items()})

    def __add__(self,g):
        g=self._coerce(g)
        h=dict(self.c)
        for m,b in g.c.items():
            h[m]=h.get(m,0)+b
        return Poly(self.d,h)

    __radd__=__add__

    def __sub__(self,g):
        return self+(-g)

    def __rsub__(self,g):
        return (-self)+g

    def __mul__(self,g):
        g=self._coerce(g)
        h={}
        for m,a in self.c.items():
            n=6-sum(m)
            for p,b in g.c.items():
                if sum(p)>n:
                    continue
                k=tuple(i+j for i,j in zip(m,p,strict=True))
                h[k]=h.get(k,0)+a*b
        return Poly(self.d,h)

    __rmul__=__mul__

    def __truediv__(self,q):
        return self*(QQ(1)/exact(q))

    def __pow__(self,n):
        if not isinstance(n,int) or n<0 or n>12:
            raise ValueError("Power outside the jet calculation")
        return prod([self]*n,start=Poly.constant(self.d,1))

    def diff(self,i):
        c={}
        for m,a in self.c.items():
            if m[i]:
                k=m[:i]+(m[i]-1,)+m[i+1:]
                c[k]=a*m[i]
        return Poly(self.d,c)

    def grad(self):
        return tuple(self.diff(i) for i in range(self.d))

    def lap(self):
        return sum(self.diff(i).diff(i) for i in range(self.d))

    def directional(self,v):
        return sum(a*b for a,b in zip(self.grad(),v,strict=True))

    def compose(self,args):
        if len(args)!=self.d or any(f.value()!=0 for f in args):
            raise ValueError("Composition requires centred jets")
        return sum((a*prod(f**i for f,i in zip(args,m,strict=True))
                    for m,a in self.c.items()),Poly(args[0].d))


pairs=((0,0),(0,1),(1,1))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-b[(i+1)%3]*a[(i+2)%3] for i in range(3))


def compose_monomial(m,q):
    return q[0]**m[0]*q[1]**m[1]


@dataclass(frozen=True)
class Data:
    sheets: tuple
    line: dict
    parameter: tuple
    linear: tuple
    offset: tuple


@dataclass(frozen=True)
class Recovery:
    rank: int
    unknowns: int
    equations: int
    spatial: tuple | None
    coefficients: dict | None

    @property
    def nullity(self):
        return self.unknowns-self.rank


class Equations:
    """Sparse coefficient rows and exact, bounded row elimination."""
    def __init__(self):
        self.rows={}
        self.columns={}

    def add(self,slot,f,tag=None):
        col=-1 if tag is None else self.columns.setdefault(tag,len(self.columns))
        for m,a in f.c.items():
            row=self.rows.setdefault((slot,m),{})
            row[col]=row.get(col,0)+a

    def solve(self):
        basis={}
        for row in self.rows.values():
            c={k:v for k,v in row.items() if v}
            b=-c.pop(-1,0)
            for _ in range(len(self.columns)+1):
                if not c:
                    if b:
                        raise ValueError("Inconsistent three-point equations")
                    break
                k=min(c)
                if k not in basis:
                    a=c.pop(k)
                    basis[k]=({i:t/a for i,t in c.items()},b/a)
                    break
                other,rhs=basis[k]
                a=c.pop(k)
                for i,t in other.items():
                    c[i]=c.get(i,0)-a*t
                    if not c[i]:
                        del c[i]
                b-=rhs*a
            else:
                raise ArithmeticError("Elimination did not terminate")
        n=len(self.columns)
        stats=len(basis),n,len(self.rows)
        if n!=len(basis):
            return stats,None
        v=[0]*n
        for k in reversed(range(n)):
            row,rhs=basis[k]
            v[k]=rhs-sum(a*v[j] for j,a in row.items())
        return stats,{k:v[j] for k,j in self.columns.items()}


def sheet_equations(eq,inputs,n,q):
    param=inputs.parameter
    gp=tuple(f.grad() for f in q)
    G={p:dot(gp[p[0]],gp[p[1]]) for p in pairs}
    lam=G[param]
    N=tuple(tuple(x.value() for x in g) for g in gp)
    T=cross(*N)
    if not any(T):
        raise ValueError("Dependent spatial labels")
    slopes={p:inputs.line[p][1].value() for p in inputs.line}
    err=tuple(dot(row,q)+v-f.lap() for row,v,f in zip(inputs.linear,inputs.offset,q,strict=True))
    if any(f.through(3) for f in err):
        raise ValueError("Input violates a Laplacian identity")
    for i,f in enumerate(err):
        eq.add((n,"lap",i),-f.part(4))

    # Use the reduced Laplacian with Delta q replaced everywhere by C q+d.
    # The corrections here work directly on jet coefficients. They remove the
    # trace terms that would require seventh order spatial derivatives.
    correction={(i,j):dot(err[i].grad(),gp[j])+dot(err[j].grad(),gp[i]) for i,j in pairs}
    for pair,(inter,slope) in inputs.line.items():
        base=inter.compose(q)
        scale=slope.compose(q)
        res=G[pair]-base-lam*scale
        if res.through(4):
            raise ValueError("Input violates a line identity")
        eq.add((n,"line",pair),res.part(5))
        corrected=res.lap()+correction[pair]-scale*correction[param]
        for i in range(2):
            corrected-=(inter.diff(i).compose(q)+lam*slope.diff(i).compose(q))*err[i]
        if corrected.through(2) or corrected.part(3).directional(T):
            raise ValueError("Input violates a differentiated line identity")
        eq.add((n,"bochner",pair),corrected.part(4).directional(T))

    # Two plane forms of degree five per line entry. Only the quadratic
    # spatial terms of q are needed in these columns.
    qq=tuple(f.through(2) for f in q)
    for m in monomials(2,5):
        h=compose_monomial(m,qq)
        for pair in inputs.line:
            for side,term in enumerate((-h,-h*lam.through(1))):
                tag=("base",pair,side,m)
                eq.add((n,"line",pair),term.part(5),tag)
                eq.add((n,"bochner",pair),term.lap().part(4).directional(T),tag)

    # Ambient terms of order six. Differentiate the quadratic symbols at
    # fixed first and second jets. Delta G uses two Hessian factors.
    Hess=tuple(tuple(f.diff(i).diff(j).value() for i,j in product3()) for f in q)
    grad_scale={p:inputs.line[p][1].compose(q).grad() for p in inputs.line}
    for k in range(2):
        for m in monomials(3,6):
            f=Poly(3,{m:1})
            tag=("space",n,k,m)
            eq.add((n,"lap",k),f.lap(),tag)
            hess=tuple(f.diff(i).diff(j) for i,j in product3())
            first=[f.directional(col) for col in N]
            second=[2*dot(row,hess) for row in Hess]
            def delta(data,p):
                i,j=p
                return (data[j] if i==k else Poly(3))+(data[i] if j==k else Poly(3))
            dlam=delta(first,param)
            dlap=delta(second,param)
            for pair,val in slopes.items():
                eq.add((n,"line",pair),delta(first,pair)-val*dlam,tag)
                c=delta(second,pair)-val*dlap
                c-=2*dlam.directional([g.value() for g in grad_scale[pair]])
                eq.add((n,"bochner",pair),c.directional(T),tag)
    return lam.value()


def product3():
    return ((i,j) for i in range(3) for j in range(3))


def recover(inputs):
    """Return the unique next jets, or report a rank-deficient matrix.

    All three sheets have two three-variable jets through order five.
    The common line coefficients have two-variable jets through order four.
    The highest orders to be recovered are rejected if supplied as inputs.
    """
    if inputs.parameter not in pairs or set(inputs.line)!=set(pairs)-{inputs.parameter}:
        raise ValueError("Need exactly the two other Gram entries")
    if len(inputs.sheets)!=3 or any(len(q)!=2 for q in inputs.sheets):
        raise ValueError("Need three two-label sheets")
    if any(f.d!=3 or f.value() or f.through(5)!=f for q in inputs.sheets for f in q):
        raise ValueError("Expected centred spatial data through degree five")
    if any(f.d!=2 or f.through(4)!=f for line in inputs.line.values() for f in line):
        raise ValueError("Expected line data through degree four")
    if any(isinstance(t,float) for row in (*inputs.linear,inputs.offset) for t in row):
        raise TypeError("Inexact drift")
    eq=Equations()
    vals=[sheet_equations(eq,inputs,n,q) for n,q in enumerate(inputs.sheets)]
    if len(set(vals))!=3:
        raise ValueError("Three different Gram values required")
    stats,res=eq.solve()
    if res is None:
        return Recovery(*stats,None,None)
    spatial=tuple(tuple(Poly(3,{m:res["space",n,k,m] for m in monomials(3,6)})
                        for k in range(2)) for n in range(3))
    base={p:tuple(Poly(2,{m:res["base",p,side,m] for m in monomials(2,5)})
                  for side in (0,1)) for p in inputs.line}
    return Recovery(*stats,spatial,base)
