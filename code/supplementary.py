"""Exact umbilicity rows for a real null characteristic in an adapted frame.

The two diagonal symbols have slopes zero through order three. At the mark
the characteristic is dq_i. The code allows the unknown slopes to vary.
It evaluates the tensor on two perpendicular real vectors, avoiding square
roots. Like the other recovery checks this is a branch test, not a test
that an identity persists on an open set.
"""
from fractions import Fraction as Q
from flint import fmpq_mat
from three_points import monomials, cross
from one_point import ONE, add, mul, deriv, truncate, to_flint

AXES=range(3)


def plus(*p):
    return add(*((1,g) for g in p))


def diff(a,b):
    return add((1,a),(-1,b))


def mult(a,b):
    return mul(a,b,5)


def times(vec,p):
    return [mult(a,p) for a in vec]


def vector_add(a,b):
    return [plus(x,y) for x,y in zip(a,b,strict=True)]


def product(a,b):
    return plus(*(mult(x,y) for x,y in zip(a,b,strict=True)))


def outer(a,b):
    return [[mult(x,y) for y in b] for x in a]


def scale(H,p):
    return [times(r,p) for r in H]


def gradient(q):
    return [deriv(q,j) for j in AXES]


def hessian(q):
    return [gradient(a) for a in gradient(q)]


def perp(a,b):
    return [diff(mult(a[(i+1)%3],b[(i+2)%3]),mult(a[(i+2)%3],b[(i+1)%3])) for i in AXES]


def form(H,e,h):
    return product(e,[product(row,h) for row in H])


def both(H,e,h,s):
    return form(H,e,h),diff(mult(s,form(H,e,e)),form(H,h,h))


def append_umbilic(matrix,tags,inputs,powers,index):
    if index not in (0,1) or inputs.parameter!=(0,1):
        raise ValueError("Expected real diagonal characteristic axes")
    if any(line[1] for line in inputs.line.values()):
        raise ValueError("Supplement needs zero initial slope jets")
    i=index
    j=1-i
    q=inputs.sheets[0]
    x=q[i].c
    y=q[j].c
    N=gradient(x)
    M=gradient(y)
    X=hessian(x)
    Y=hessian(y)
    M2=outer(M,M)
    n=[a.get((0,0,0),0) for a in N]
    k=next(k for k in AXES if any(cross(n,[int(t==k) for t in AXES])))
    v=[ONE if t==k else {} for t in AXES]
    e=perp(N,v)
    h=perp(N,e)
    s=product(N,N)
    base=both(X,e,h,s)
    if any(truncate(g,2) for g in base):
        raise ValueError("Characteristic fails the umbilic test")
    extra=[(r,w) for r in range(2) for n0 in range(3,6) for w in monomials(3,n0)]
    room=matrix.nrows()
    out=fmpq_mat(room+len(extra),matrix.ncols())
    for row in range(room):
        for col in range(matrix.ncols()):
            out[row,col]=matrix[row,col]
    for k,(r,w) in enumerate(extra):
        out[room+k,len(tags)]=to_flint(-base[r].get(w,0))
    for col,tag in enumerate(tags):
        if len(tag)==3:
            order,t,w=tag
            if t!=i or order>7:
                continue
            f={w:Q(1)}
            dN=gradient(f)
            dX=hessian(f)
        else:
            _,pair,side,w=tag
            if pair!=(i,i) or not side or sum(w)>6:
                continue
            # theta=-slope/2 up to degree six. Every product of the unseen
            # terms has degree above the five derivatives requested here.
            dt=add((Q(-1,2),powers[w]))
            idx=(w[0]-int(j==0),w[1]-int(j==1))
            dy=add((Q(-w[j],2),powers[idx])) if w[j] else {}
            dN=times(M,dt)
            dX=[vector_add(a,b) for a,b in zip(scale(Y,dt),scale(M2,dy),strict=True)]
        de=perp(dN,v)
        dh=vector_add(perp(dN,e),perp(N,de))
        ds=add((2,product(N,dN)))
        em=plus(form(dX,e,h),form(X,de,h),form(X,e,dh))
        ee=add((1,form(dX,e,e)),(2,form(X,e,de)))
        hh=add((1,form(dX,h,h)),(2,form(X,h,dh)))
        dd=diff(plus(mult(s,ee),mult(ds,form(X,e,e))),hh)
        for k,(r,w) in enumerate(extra):
            out[room+k,col]=to_flint((em,dd)[r].get(w,0))
    return out
