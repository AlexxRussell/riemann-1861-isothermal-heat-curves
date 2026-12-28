"""Recovery from a pair of spatial four-jets by two polynomial eliminations.

All calculations use rational input and exact linear algebra. This test is
sufficient for uniqueness on charts where its ranks and ideal check pass.
It does not assert existence from a finite truncation.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod
from flint import fmpq_mat
import sympy as sp
from three_points import pairs, cross, dot, Poly, monomials
from one_point import ONE, ZERO, add, mul, deriv, to_flint, from_flint, substitute
from prolong import State, RankLoss, Incompatible, _jacobian


def initial(q,parameter=None):
    if len(q)!=2 or any(f.d!=3 or f.value() or f.through(4)!=f for f in q):
        raise ValueError("Expected two centred spatial jets through degree four")
    N,M=(tuple(t.value() for t in f.grad()) for f in q)
    T=cross(N,M)
    if not dot(T,T):
        raise ValueError("Gradients must be independent")
    x,y=(Poly.variable(2,i) for i in (0,1))
    h=tuple((a*x+b*y)/dot(T,T) for a,b in zip(cross(M,T),cross(T,N),strict=True))

    def base(f,n):
        ans=Poly(2)
        for k in range(n+1):
            ans+=(f-ans.compose(q)).part(k).compose(h)
        if (f-ans.compose(q)).through(n):
            raise Incompatible("A required jet does not descend")
        return ans

    G={p:dot(q[p[0]].grad(),q[p[1]].grad()) for p in pairs}
    vertical=cross(q[0].grad(),q[1].grad())
    rate={p:g.directional(vertical).through(2) for p,g in G.items()}
    if parameter is None:
        parameter=next((p for p in pairs if rate[p].value()),None)
    if parameter not in pairs or not rate[parameter].value():
        raise ValueError("No varying parameter at the mark")
    den=rate[parameter]
    z=1-den/den.value()
    inv=(1+z+z*z).through(2)/den.value()
    line={}
    for p in pairs:
        if p!=parameter:
            b=(rate[p]*inv).through(2)
            line[p]=(base(G[p]-b*G[parameter],2).c,base(b,2).c)
    drifts=tuple(base(f.lap(),1) for f in q)
    C=tuple((g[1,0],g[0,1]) for g in drifts)
    return State(4,tuple(f.c for f in q),line,parameter,C,tuple(g.value() for g in drifts))


@dataclass(frozen=True)
class Hull:
    origin:dict
    directions:tuple
    report:tuple


def project(A,tags,first):
    J,rank=A.rref()
    n=len(tags)
    j=0
    pivot={}
    for i in range(rank):
        while j<n and not J[i,j]:
            j+=1
        if j==n:
            raise Incompatible("No solution of the lifted linear equations")
        if j>=first:
            pivot[j]=i
        j+=1
    free=[j for j in range(first,n) if j not in pivot]
    if len(free)>5:
        raise RankLoss("Too many undetermined directions for the small polynomial elimination")
    x0={tags[j]:from_flint(J[i,n]) for j,i in pivot.items() if J[i,n]}
    vectors=[]
    for k in free:
        v={tags[j]:-from_flint(J[i,k]) for j,i in pivot.items() if J[i,k]}
        v[tags[k]]=Q(1)
        vectors.append(v)
    return Hull(x0,tuple(vectors),
                (A.nrows(),n,rank,n-first,len(free)))


def attach(state,coeffs):
    q=tuple(f.copy() for f in state.spatial)
    line={p:tuple(f.copy() for f in pair) for p,pair in state.line.items()}
    for t,c in coeffs.items():
        if len(t)==3:
            q[t[1]][t[2]]=c
        else:
            line[t[1]][t[2]][t[3]]=c
    return State(5,q,line,state.parameter,state.linear,state.offset)


def nonlin(z,x,d):
    """Quadratic Taylor remainder of the line identities through d=7 or 8."""
    q=z.spatial
    h=({},{})
    coeff={p:({},{}) for p in z.line}
    for t,c in x.items():
        if len(t)==3:
            if t[0]<=6:
                h[t[1]][t[2]]=c
        elif t[0]<=5:
            coeff[t[1]][t[2]][t[3]]=c

    def inner(f,g):
        return add(*((1,mul(deriv(f,i),deriv(g,i),d)) for i in range(3)))
    i,j=z.parameter
    lam=inner(q[i],q[j])
    dl=add((1,inner(h[i],q[j])),(1,inner(q[i],h[j])))
    ddl=inner(h[i],h[j])
    powers={(0,0):ONE}
    for t in range(1,5):
        for a,b in monomials(2,t):
            # Coefficients are paired with increments of orders at least four.
            powers[a,b]=mul(q[0],powers[a-1,b],4) if a else mul(q[1],powers[a,b-1],4)
    def sub(f):
        return substitute(f,powers)
    out={}
    for p,(A,B) in coeff.items():
        r=add((1,inner(h[p[0]],h[p[1]])),
              (-z.line[p][1].get((0,0),0),ddl),(-1,mul(sub(B),dl,d)))
        for k in (0,1):
            weight=add((1,sub(deriv(A,k))),(1,mul(lam,sub(deriv(B,k)),3)))
            r=add((1,r),(-1,mul(weight,h[k],d)))
        for m,b in r.items():
            if not 7<=sum(m)<=d:
                raise ArithmeticError("Unexpected order of nonlinear term")
            out[p,m]=b
    return out


def mono(e,x):
    return prod(a**b for a,b in zip(x,e,strict=True))


def at(polys,x):
    return {t:sum(c*mono(e,x) for e,c in p.items()) for t,p in polys.items()}


def lift(z,hull,d,fixed):
    m=len(hull.directions)
    deg=d-5
    if m>5 or d not in (7,8):
        raise RankLoss("The low-order ambiguity exceeds the small elimination budget")
    M,tags,loc=_jacobian(z,d-4,True)
    positions={tag:i for i,tag in enumerate(tags)}
    cols=[j for j,t in enumerate(tags) if t[0]>5 and t not in fixed]
    mons=[e for i in range(deg+1) for e in monomials(m,i)]
    # Polynomial interpolation at the integer simplex. The first system is
    # quadratic in the low-order parameters, and the second at most cubic.
    V=fmpq_mat([[mono(e,x) for e in mons] for x in mons])
    R=fmpq_mat(M.nrows(),len(mons))
    for j,x in enumerate(mons):
        values=add((1,hull.origin),*((a,y) for a,y in zip(x,hull.directions,strict=True)),
                   (1,at(fixed,x)))
        for key,b in nonlin(z,values,d).items():
            R[loc[key],j]=to_flint(b)
    R=R*V.inv().transpose()
    # Insert the exact linear variation and residual.
    for i in range(M.nrows()):
        R[i,0]-=M[i,len(tags)]
    def add_linear(t,e,c):
        j=positions[t]
        a=to_flint(c)
        k=mons.index(e)
        for i in range(M.nrows()):
            if M[i,j]:
                R[i,k]+=a*M[i,j]
    for t,b in hull.origin.items():
        add_linear(t,mons[0],b)
    for j,v in enumerate(hull.directions):
        for t,b in v.items():
            add_linear(t,mons[1+j],b)
    for t,p in fixed.items():
        for e,c in p.items():
            add_linear(t,e,c)

    n=len(cols)
    A=fmpq_mat(M.nrows(),n+len(mons))
    for i in range(M.nrows()):
        for k,j in enumerate(cols):
            if M[i,j]:
                A[i,k]=M[i,j]
        for k in range(len(mons)):
            A[i,n+k]=R[i,k]
    J,rank=A.rref()
    pivots={}
    j=0
    for i in range(rank):
        while j<n and not J[i,j]:
            j+=1
        if j==n:
            break
        pivots[j]=i
        j+=1
    def tail(i):
        return {e:from_flint(J[i,n+k]) for k,e in enumerate(mons) if J[i,n+k]}
    eqs=[tail(i) for i in range(len(pivots),rank)]
    result={}
    if d==7:
        for j,col in enumerate(cols):
            tag=tags[col]
            if tag[0]==6 and len(tag)==3:
                i=pivots.get(j)
                if i is None or any(J[i,k] for k in range(j+1,n)):
                    raise RankLoss("The sixth spatial order is undetermined")
                result[tag]={e:-c for e,c in tail(i).items()}
    return result,eqs,(A.nrows(),n,len(mons),len(pivots),len(eqs))


def constraints(q,parameter=None):
    z=initial(q,parameter)
    M,tags,_=_jacobian(z,2,True)
    h=project(M,tags,next(j for j,t in enumerate(tags) if t[0]==5))
    sixth,e7,r7=lift(z,h,7,{})
    _,e8,r8=lift(z,h,8,sixth)
    x=sp.symbols("t:"+str(len(h.directions)))
    eqs=[sum(c*mono(e,x) for e,c in p.items()) for p in e7+e8]
    return z,h,(h.report,r7,r8),x,eqs


def recover_exact(q,parameter=None):
    """Certify a unique rational extension when the reduced ideal is linear."""
    z,h,reports,x,eqs=constraints(q,parameter)
    if not x:
        if any(eqs):
            raise Incompatible("Nonzero compatibility defect")
        return attach(z,h.origin),reports
    G=sp.groebner(eqs,*x,domain=sp.QQ,order="grevlex")
    if G.contains(sp.Integer(1)):
        raise Incompatible("Unit compatibility ideal")
    values=[]
    for var in x:
        y=G.reduce(var)[1]
        if not y.is_Rational:
            raise RankLoss("Compatibility does not give a unique rational extension")
        values.append(Q(int(y.p),int(y.q)))
    if any(sp.sympify(f).subs(dict(zip(x,values,strict=True))) for f in eqs):
        raise ArithmeticError("Polynomial residual after recovery")
    coeffs=add((1,h.origin),*((a,y) for a,y in zip(values,h.directions,strict=True)))
    return attach(z,coeffs),reports
