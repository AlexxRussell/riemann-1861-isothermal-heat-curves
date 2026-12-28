"""Iterate the ordinary unsupplemented construction on a single Cartesian jet.

The inputs and outputs use Taylor coefficients, not derivatives. The first
step needs two centred ternary jets of degree five in the Poly format. The
remaining steps keep ordinary dictionaries to avoid the degree-six cut-off.
Every elimination is over the rationals, with an explicit bound on the order.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from flint import fmpq_mat
from three_points import monomials, pairs
from one_point import (ONE, add, deriv, lap, truncate, mul, substitute, to_flint,
                       from_flint, from_spatial, recover)


class Incompatible(ValueError):
    """A finite set of required identities is inconsistent."""


class RankLoss(ValueError):
    """Some target derivatives are free at this truncation."""


@dataclass(frozen=True)
class State:
    degree:int
    spatial:tuple
    line:dict
    parameter:tuple
    linear:tuple
    offset:tuple

    def cut(self,n):
        if not 4<=n<=self.degree:
            raise ValueError("Cut needs an available degree of at least four")
        return State(n,tuple(truncate(f,n) for f in self.spatial),
                     {p:tuple(truncate(g,n-1) for g in line) for p,line in self.line.items()},
                     self.parameter,self.linear,self.offset)


@dataclass(frozen=True)
class Report:
    degree:int
    depth:int
    rows:int
    columns:int
    rank:int
    target:int
    missing:int


def start(q,parameter=None,umbilic=None):
    """Return the degree-six state, including both recovered base orders."""
    initial=from_spatial(q,parameter)
    ans=recover(initial,hide_fourth=True,umbilic=umbilic)
    if ans.spatial is None:
        raise RankLoss(f"Degree six lacks {ans.target-ans.determined} directions")
    return State(6,tuple((f+g).c for f,g in zip(q,ans.spatial,strict=True)),
                 {p:tuple((f+g).c for f,g in zip(line,ans.coefficients[p],strict=True))
                  for p,line in initial.line.items()},initial.parameter,initial.linear,initial.offset)


def _jacobian(state,depth=2,extra=False):
    """Linearization at the given Taylor data, ignoring quadratic terms."""
    k=state.degree+1
    top=k+depth-1
    if not 5<=k<=15 or not 0<=depth<=6:
        raise ValueError("Unsupported degree")
    q=state.spatial
    if len(q)!=2 or state.parameter not in pairs or set(state.line)!=set(pairs)-{state.parameter}:
        raise ValueError("Wrong chart")
    if any(f!=truncate(f,k-1) or f.get((0,0,0)) for f in q):
        raise ValueError("Use centred spatial jets through the stated order")
    if any(len(line)!=2 or any(truncate(f,k-2-int(extra))!=f for f in line) for line in state.line.values()):
        raise ValueError("Inconsistent coefficient truncation")
    def product(f,g):
        return mul(f,g,top)
    def inner(f,g):
        return add(*((1,product(deriv(f,i),deriv(g,i))) for i in range(3)))
    powers={(0,0):ONE}
    for n in range(1,top+1):
        for a,b in monomials(2,n):
            j=int(a==0)
            powers[a,b]=product(q[j],powers[(a-1,b) if a else (0,b-1)])
    G={p:inner(q[p[0]],q[p[1]]) for p in pairs}
    lam=G[state.parameter]
    scale={}
    weight={}
    residual={}
    for i in range(2):
        r=add((1,lap(q[i])),(-state.offset[i],ONE),*((-state.linear[i][j],q[j]) for j in (0,1)))
        if truncate(r,k-3):
            raise Incompatible("Earlier drift equation fails")
        residual[i]=r
    for p,(A,B) in state.line.items():
        scale[p]=substitute(B,powers)
        r=add((1,G[p]),(-1,substitute(A,powers)),(-1,product(scale[p],lam)))
        if truncate(r,k-2-int(extra)):
            raise Incompatible("Earlier line equation fails")
        residual[p]=r
        for i in (0,1):
            weight[p,i]=add((1,substitute(deriv(A,i),powers)),
                            (1,product(lam,substitute(deriv(B,i),powers))))
    rows=[]
    columns=[]
    for n in range(k+depth,k-1,-1):
        for i in (0,1):
            rows.extend((i,m) for m in monomials(3,n-2))
            columns.extend((n,i,m) for m in monomials(3,n))
        for p in state.line:
            rows.extend((p,m) for m in monomials(3,n-1))
            columns.extend((n,p,s,m) for s in (0,1) for m in monomials(2,n-1))
    if extra:
        for p in state.line:
            rows.extend((p,m) for m in monomials(3,k-2))
            columns.extend((k-1,p,s,m) for s in (0,1) for m in monomials(2,k-2))
    locations={r:i for i,r in enumerate(rows)}
    A=fmpq_mat(len(rows),len(columns)+1)

    def fill(slot,col,values):
        for m,v in values.items():
            row=locations.get((slot,m))
            if row is not None and v:
                A[row,col]=to_flint(v)
    for slot,f in residual.items():
        fill(slot,len(columns),{m:-v for m,v in f.items()})
    for col,t in enumerate(columns):
        if len(t)==4:
            _,p,s,m=t
            h=product(lam,powers[m]) if s else powers[m]
            fill(p,col,{m:-v for m,v in h.items()})
        else:
            _,i,m=t
            h={m:Q(1)}
            for j in (0,1):
                fill(j,col,add((int(i==j),lap(h)),(-state.linear[j][i],h)))
            effects=[inner(g,h) for g in q]
            DG={(a,b):add((int(a==i),effects[b]),(int(b==i),effects[a])) for a,b in pairs}
            for p in state.line:
                fill(p,col,add((1,DG[p]),(-1,product(scale[p],DG[state.parameter])),
                               (-1,product(weight[p,i],h))))
    return A,columns,locations


def matrix(state,depth=2):
    if depth>=state.degree:
        raise ValueError("First quadratic unknown term in range")
    A,tags,_=_jacobian(state,depth)
    return A,tags


def step(state,depth=2):
    """Return (new state or None, exact rank report). A deficit is inconclusive."""
    A,columns=matrix(state,depth)
    J,rank=A.rref()
    n=len(columns)
    k=state.degree+1
    # Slack columns are first. A pivot in the remaining block counts a
    # dimension in the projected equations, even when full rank fails.
    first=next(i for i,col in enumerate(columns) if col[0]==k)
    rows={}
    j=0
    for i in range(rank):
        while j<n and not J[i,j]:
            j+=1
        if j==n:
            raise Incompatible(f"Inconsistent degree-{k} equations with depth {depth}")
        if j>=first:
            rows[j]=i
        j+=1
    report=Report(k,depth,A.nrows(),n,rank,n-first,n-first-len(rows))
    if report.missing:
        return None,report
    q=tuple(g.copy() for g in state.spatial)
    coefficients={p:tuple(g.copy() for g in v) for p,v in state.line.items()}
    for j,i in rows.items():
        v=from_flint(J[i,n])
        if not v:
            continue
        t=columns[j]
        if len(t)==3:
            q[t[1]][t[2]]=v
        else:
            coefficients[t[1]][t[2]][t[3]]=v
    return State(k,q,coefficients,state.parameter,state.linear,state.offset),report


def advance(q,order,parameter=None):
    """Extend on a full projected rank chart. Finite success is not an existence test."""
    if not 6<=order<=15:
        raise ValueError("Use a target from six to fifteen")
    result=start(q,parameter)
    for k in range(7,order+1):
        result,report=step(result)
        if result is None:
            raise RankLoss(f"Degree {k} lacks {report.missing} directions")
    return result
