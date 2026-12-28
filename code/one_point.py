"""One-centre Taylor recovery for the two-equation heat problem.

Keep just one sheet and prolong the trace and line identities by two extra
orders. Eliminate the auxiliary entries before reading off the next orders.
All coefficients are rational. This direct test uses the unsupplemented
equations and reports any deficiency on the target coefficients. A real
umbilic supplement is available in a flat initial characteristic frame.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from flint import fmpq, fmpq_mat
from three_points import Data, Poly, pairs, monomials, cross, dot, exact

ZERO = (0,0,0)
ONE = {ZERO:Q(1)}


# Independent sparse arithmetic. Degree 8 is needed in the spatial columns.
def add(*terms):
    h={}
    for c,p in terms:
        for m,b in p.items():
            h[m]=h.get(m,0)+c*b
    return {m:b for m,b in h.items() if b}


def mul(a,b,limit=7):
    h={}
    for m,c in a.items():
        n=limit-sum(m)
        for p,v in b.items():
            if sum(p)<=n:
                key=(m[0]+p[0],m[1]+p[1],m[2]+p[2])
                h[key]=h.get(key,0)+c*v
    return {m:b for m,b in h.items() if b}


def deriv(a,j):
    return {m[:j]+(m[j]-1,)+m[j+1:]:m[j]*v for m,v in a.items() if m[j]}


def lap(a):
    return add(*((1,deriv(deriv(a,j),j)) for j in range(3)))


def gram(a,b):
    return add(*((1,mul(deriv(a,j),deriv(b,j))) for j in range(3)))


def truncate(a,n):
    return {m:c for m,c in a.items() if sum(m)<=n}


def substitute(p,powers):
    return add(*((v,powers[m]) for m,v in p.items()))


def build_powers(q):
    table={(0,0):ONE}
    for k in range(1,8):
        for a,b in monomials(2,k):
            j=int(a==0)
            table[a,b]=mul(q[j],table[(a-1,b) if a else (0,b-1)])
    return table


def to_flint(v):
    v=exact(v)
    return fmpq(v.numerator,v.denominator)


def from_flint(v):
    return Q(int(v.p),int(v.q))


@dataclass(frozen=True)
class Recovered:
    rows:int
    columns:int
    rank:int
    target:int
    determined:int
    spatial:tuple | None
    coefficients:dict | None


def _matrix(inputs,depth=2,hide_fourth=False,umbilic=None):
    if depth not in (0,1,2):
        raise ValueError("At most two extra orders")
    if len(inputs.sheets)!=1 or len(inputs.sheets[0])!=2:
        raise ValueError("Use exactly one pair at a single point")
    if inputs.parameter not in pairs or set(inputs.line)!=set(pairs)-{inputs.parameter}:
        raise ValueError("Expected two lines and one parameter")
    if any(f.d!=3 or f.value() or f.through(5)!=f for f in inputs.sheets[0]):
        raise ValueError("Supply only centred spatial jets through order five")
    known=3 if hide_fourth else 4
    if any(len(line)!=2 or any(f.d!=2 or f.through(known)!=f for f in line)
           for line in inputs.line.values()):
        raise ValueError("Incorrect truncation of coefficient jets")
    if len(inputs.linear)!=2 or any(len(row)!=2 for row in inputs.linear) or len(inputs.offset)!=2:
        raise ValueError("Malformed affine drift")
    C=tuple(tuple(exact(c) for c in row) for row in inputs.linear)
    d=tuple(exact(c) for c in inputs.offset)
    q=tuple(f.c for f in inputs.sheets[0])
    powers=build_powers(q)
    G={p:gram(q[p[0]],q[p[1]]) for p in pairs}
    N,M=tuple(tuple(deriv(f,j).get(ZERO,0) for j in range(3)) for f in q)
    T=cross(N,M)
    lam=G[inputs.parameter]
    if not any(T) or not dot(T,tuple(deriv(lam,j).get(ZERO,0) for j in range(3))):
        raise ValueError("Need independent gradients and a varying parameter at the mark")
    scale={}
    weight={}
    residual={}
    for i in range(2):
        r=add((1,lap(q[i])),(-d[i],ONE))
        r=add((1,r),*((-C[i][j],q[j]) for j in range(2)))
        if truncate(r,3):
            raise ValueError("Input violates the drift")
        residual[i]=r
    for p,(inter,slope) in inputs.line.items():
        scale[p]=substitute(slope.c,powers)
        r=add((1,G[p]),(-1,substitute(inter.c,powers)),(-1,mul(lam,scale[p])))
        if truncate(r,known):
            raise ValueError("Input violates a line identity")
        residual[p]=r
        for j in range(2):
            weight[p,j]=add((1,substitute(deriv(inter.c,j),powers)),
                            (1,mul(lam,substitute(deriv(slope.c,j),powers))))
    orders=list(reversed(range(6,7+depth)))
    columns=[]
    rows=[]
    for n in orders:
        for j in range(2):
            columns.extend((n,j,m) for m in monomials(3,n))
            rows.extend((j,m) for m in monomials(3,n-2))
        for p in inputs.line:
            for s in (0,1):
                columns.extend((n,p,s,m) for m in monomials(2,n-1))
            rows.extend((p,m) for m in monomials(3,n-1))
    if hide_fourth:
        for p in inputs.line:
            for s in (0,1):
                columns.extend((5,p,s,m) for m in monomials(2,4))
            rows.extend((p,m) for m in monomials(3,4))
    A=fmpq_mat(len(rows),len(columns)+1)
    locations={r:i for i,r in enumerate(rows)}

    def fill(col,slot,values):
        for m,v in values.items():
            row=locations.get((slot,m))
            if row is not None:
                A[row,col]=to_flint(v)

    for slot,r in residual.items():
        fill(len(columns),slot,{m:-v for m,v in r.items()})
    # Gradients of two unknown terms first meet in degree ten.
    # Thus the first variation below is the full affine linear system.
    for col,tag in enumerate(columns):
        if len(tag)==4:
            _,p,s,m=tag
            h=powers[m] if not s else mul(lam,powers[m])
            fill(col,p,{m:-v for m,v in h.items()})
            continue
        _,i,m=tag
        h={m:Q(1)}
        for k in range(2):
            fill(col,k,add((int(i==k),lap(h)),(-C[k][i],h)))
        effects=[gram(f,h) for f in q]
        variation={(a,b):add((int(a==i),effects[b]),(int(b==i),effects[a])) for a,b in pairs}
        for p in inputs.line:
            fill(col,p,add((1,variation[p]),(-1,mul(scale[p],variation[inputs.parameter])),
                           (-1,mul(weight[p,i],h))))
    if umbilic is not None:
        if depth!=2:
            raise ValueError("Use depth two with the geometric supplement")
        from supplementary import append_umbilic
        A=append_umbilic(A,columns,inputs,powers,umbilic)
    return A,columns


def recover(inputs,depth=2,hide_fourth=False,umbilic=None):
    """Return the exact target jets or the deficit of the projected system."""
    A,columns=_matrix(inputs,depth,hide_fourth,umbilic)
    n=len(columns)
    J,rank=A.rref()
    pivots={}
    for row in range(rank):
        k=next(i for i in range(n+1) if J[row,i])
        if k==n:
            raise ValueError("Inconsistent prolonged one-point equations")
        pivots[k]=row
    first=next(k for k,t in enumerate(columns) if t[0]==6)
    solved=sum(k>=first for k in pivots)
    stats=A.nrows(),n,rank,n-first,solved
    if solved!=n-first:
        return Recovered(*stats,None,None)
    vals={columns[k]:from_flint(J[pivots[k],n]) for k in range(first,n)}
    spatial=tuple(Poly(3,{m:vals[6,i,m] for m in monomials(3,6)}) for i in range(2))
    levels=(4,5) if hide_fourth else (5,)
    base={p:tuple(Poly(2,{m:vals[j+1,p,s,m] for j in levels for m in monomials(2,j)})
                  for s in (0,1)) for p in inputs.line}
    return Recovered(*stats,spatial,base)


def from_spatial(q,parameter=None):
    """Recover all lower data from two centred spatial five-jets."""
    if len(q)!=2 or any(f.d!=3 or f.value() or f.through(5)!=f for f in q):
        raise ValueError("Expected two centred Cartesian five-jets")
    g=tuple(f.grad() for f in q)
    N,M=tuple(tuple(h.value() for h in a) for a in g)
    T=cross(N,M)
    den=dot(T,T)
    if not den:
        raise ValueError("Dependent spatial gradients")
    # Columns dual to the two gradient rows at the point.
    a,b=tuple(tuple(Q(x)/den for x in z) for z in (cross(M,T),cross(T,N)))
    r,s=Poly.variable(2,0),Poly.variable(2,1)
    h=tuple(v*r+w*s for v,w in zip(a,b,strict=True))

    def descend(f,order):
        z=Poly(2)
        for j in range(order+1):
            z+=(f-z.compose(q)).part(j).compose(h)
        if (f-z.compose(q)).through(order):
            raise ValueError("Coefficient does not descend to the label plane")
        return z

    laplacians=tuple(descend(f.lap(),1) for f in q)
    linear=tuple((f[1,0],f[0,1]) for f in laplacians)
    offset=tuple(f.value() for f in laplacians)
    G={p:dot(g[p[0]],g[p[1]]) for p in pairs}
    vertical=cross(*g)
    slope_terms={p:t.directional(vertical).through(3) for p,t in G.items()}
    if parameter is None:
        parameter=next((p for p in pairs if slope_terms[p].value()),None)
    if parameter not in pairs or not slope_terms[parameter].value():
        raise ValueError("No regular line parameter at the mark")
    div=slope_terms[parameter]
    inv=sum((1-div/div.value())**j for j in range(4)).through(3)/div.value()
    line={}
    for p in pairs:
        if p!=parameter:
            slope=(slope_terms[p]*inv).through(3)
            inter=(G[p]-slope*G[parameter]).through(3)
            line[p]=(descend(inter,3),descend(slope,3))
    return Data((q,),line,parameter,linear,offset)


def recover_spatial(q,parameter=None,depth=2,umbilic=None):
    """Use only the spatial labels. An optional index selects the Gram coordinate."""
    return recover(from_spatial(q,parameter),depth,hide_fourth=True,umbilic=umbilic)
