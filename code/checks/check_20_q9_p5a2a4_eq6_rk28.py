import json, sys
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def rank_eq7_mod_p(prime, x0=3, q0=5):
    D = 8
    def mk(v): return {(0,0): v%prime} if v%prime else {}
    def sa(A, B, c=1):
        o = A.copy()
        for k, v in B.items():
            nv = (o.get(k,0)+c*v)%prime
            if nv: o[k]=nv
            else: o.pop(k, None)
        return o
    def sm(A, B):
        o = {}
        for (i1,j1), v1 in A.items():
            for (i2,j2), v2 in B.items():
                if i1+i2+j1+j2<=D:
                    k=(i1+i2,j1+j2); o[k]=(o.get(k,0)+v1*v2)%prime
        return {k:v for k,v in o.items() if v}
    def si(A):
        ia0 = pow(A[(0,0)], -1, prime)
        R = {k:(-v*ia0)%prime for k,v in A.items() if k!=(0,0)}
        res = mk(ia0); cur = mk(ia0)
        for _ in range(D):
            cur = sm(cur, R)
            if not cur: break
            res = sa(res, cur)
        return res
    def sd(A, B): return sm(A, si(B))
    def sdx(A): return {(i-1,j):(i*v)%prime for (i,j),v in A.items() if i}
    def sdq(A): return {(i,j-1):(j*v)%prime for (i,j),v in A.items() if j}
    i2, i4 = pow(2,-1,prime), pow(4,-1,prime)
    X={(0,0):x0%prime,(1,0):1}; Q={(0,0):q0%prime,(0,1):1}
    X2=sm(X,X); Q2=sm(Q,Q); iX=si(X); iX2=si(X2); iQ=si(Q)
    P=sa(mk(1),X,-1); k=sa(sm(mk(-3*i2),iX),mk(1)); kx=sdx(k)
    L=sm(mk(-i2),iX); Lx=sdx(L)
    F=sd(sa(sm(mk(-3*i4),P),Q2,-1),X2); Fx=sdx(F); Fq=sdq(F); iF=si(F)
    j=sa(sa(mk(i4),sm(sa(mk(-1),k,2),P),-1),sm(mk(2),sd(Q2,X)))
    def pa(A,B,c=1):
        o=A.copy()
        for m,s in B.items():
            ns=sa(o.get(m,{}),s,c)
            if ns: o[m]=ns
            else: o.pop(m,None)
        return o
    def pm(A,B,wc=9):
        o={}
        for (a1,c1),s1 in A.items():
            for (a2,c2),s2 in B.items():
                if a1+a2+2*(c1+c2)<=wc:
                    m=(a1+a2,c1+c2); o[m]=sa(o.get(m,{}),sm(s1,s2))
        return {m:s for m,s in o.items() if s}
    def ps(s): return {(0,0):s} if s else {}
    def pdx(A): return {m:sdx(s) for m,s in A.items() if sdx(s)}
    def pdq(A): return {m:sdq(s) for m,s in A.items() if sdq(s)}
    def pda(A): return {(ia-1,ic):sm(mk(ia),s) for (ia,ic),s in A.items() if ia}
    def pdc(A): return {(ia,ic-1):sm(mk(ic),s) for (ia,ic),s in A.items() if ic}
    Pa,Qa,Xa,iXa,iX2a,Qa2,iQa = map(ps,(P,Q,X,iX,iX2,Q2,iQ))
    ka,kxa,La,Lxa,Fa,Fxa,Fqa,iFa,ja = map(ps,(k,kx,L,Lx,F,Fx,Fq,iF,j))
    A_={(1,0):mk(1)}; C_={(0,1):mk(1)}; G=pa(Fa,pm(A_,A_),-1)
    na=pa(pa(pa(pm(ps(sm(mk(-2),k)),A_),pm(ps(sm(mk(2),iX)),C_)),ps(sm(mk(-3),sm(Q2,iX2)))),G,-2)
    def pN0(f): return pa(pm(Pa,pdx(f)),pm(pm(Qa,pa(La,A_,-1)),pdq(f)))
    R=pa(pa(pm(ps(sm(mk(i4),X)),pN0(Fa)),pm(pm(Xa,ka),Fa)),pm(ps(sm(mk(3*i2),sm(Q2,iX))),A_))
    w=pa(R,pm(A_,C_),-1); J_=pa(ps(sm(mk(i2),j)),C_,-1)
    W=pa(pa(pm(ps(mk(i2)),pa(pm(Fxa,Qa),pm(Fqa,pa(ps(sm(mk(i2),j)),C_)))),pm(pm(A_,kxa),Qa),-1),pm(ps(sm(mk(2),iQ)),pm(J_,Fa)))
    V=pa(pa(pm(kxa,Qa),pm(ps(sm(mk(2),iQ)),w)),pm(pm(ps(sm(mk(-2),iQ)),J_),A_))
    Fqwh=pm(ps(mk(i2)),pm(Fqa,w))
    ea=pa(V,pm(iFa,pa(pm(ps(mk(-1)),pm(A_,W)),Fqwh)),-1)
    bta=pm(iFa,pa(pm(G,W),pm(A_,Fqwh))); nq=pm(Qa,pa(La,A_,-1))
    nc=pa(pa(pa(pa(pm(pa(ps(sm(mk(i2),j)),C_),pa(La,pa(ka,pm(ps(mk(2)),A_)),-1)),pm(Qa,pa(pm(Qa,Lxa),ea,-1))),pm(ps(sm(mk(2),iX)),pm(Qa,nq)),-1),pm(ps(mk(2)),w),-1),pm(ps(mk(i2)),pN0(ja)),-1)
    def pN(f): return pa(pa(pN0(f),pm(na,pda(f))),pm(nc,pdc(f)))
    D2=pm(ps(sm(mk(i2),X)),pa(pa(pN(w),pm(pa(La,pa(pm(ps(mk(-3)),ka),pm(ps(mk(2)),A_))),w),-1),pm(Qa,bta)))
    H=pa(pm(G,D2),pm(w,w),-1); Ns=[H]
    for _ in range(3): Ns.append(pN(Ns[-1]))
    cols=[(ia,ic) for ic in range(5) for ia in range(10-2*ic) if ia+ic<=8]
    req(len(cols)==29, "29 cols")
    delta0=(Q2[(0,0)]*iX[(0,0)]*iF[(0,0)])%prime
    hvec=[pow(delta0,ic,prime) if ia+2*ic==9 else 0 for (ia,ic) in cols]
    req(hvec[cols.index((0,0))]==0 and any(hvec), "hyp ok")
    rows=[]
    for i in range(4):
        for (ia,ic) in cols:
            if ia+2*ic<=5-i:
                pol=pm(Ns[i],{(ia,ic):mk(1)})
                row=[pol.get(m,{}).get((0,0),0) for m in cols]
                req(sum(a*b for a,b in zip(row,hvec))%prime==0, "row not in H")
                rows.append(row)
    rk=0
    for jc in range(len(cols)):
        piv=next((ri for ri in range(rk,len(rows)) if rows[ri][jc]), None)
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        ip=pow(rows[rk][jc],-1,prime)
        rows[rk]=[(v*ip)%prime for v in rows[rk]]
        for ri in range(rk+1,len(rows)):
            if rows[ri][jc]:
                fc=rows[ri][jc]
                rows[ri]=[(a_-fc*b_)%prime for a_,b_ in zip(rows[ri],rows[rk])]
        rk+=1
    return rk

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip():
        return []
    data = json.loads(raw)
    cert = data.get("certificate")
    cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2a4-check":
        return []
    rc = cert.get("run", [])
    if not isinstance(rc, list):
        return []
    closed = []
    if "frame_and_rank28" in rc and "frame_and_rank28" in cases:
        x, q, a, b, c, d = sp.symbols("x q a b c d")
        P = 1 - x; k = -sp.Rational(3,2)/x + 1; kx = k.diff(x)
        L = -sp.Rational(1,2)/x; Lx = L.diff(x)
        F = (-sp.Rational(3,4)*P - q**2)/x**2; Fx = F.diff(x); Fq = F.diff(q)
        j = sp.Rational(1,4) - (-1 + 2*k)*P + 2*q**2/x
        req(sp.simplify(-1 - k - 2*P/x - L) == 0, "L_def")
        delta = q**2/(x*F)
        N0 = lambda f: P*f.diff(x) + q*(L - a)*f.diff(q)
        G = F - a**2; na = -2*k*a + 2*c/x - 3*q**2/x**2 - 2*G
        nb_ = -2*k*b + 2*d/x + 2*a*b
        na_b = -2*k*a + 2*c/x - 3*q**2/x**2 - 2*b**2
        R = sp.Rational(1,4)*x*N0(F) + x*k*F + sp.Rational(3,2)*q**2/x*a
        lhs_norm = sp.expand(2*a*na_b + 2*b*nb_) - N0(F)
        req(sp.simplify(lhs_norm.subs(b**2, F - a**2) - (4/x)*(a*c + b*d - R)) == 0, "R_def")
        w = R - a*c; J_ = j/2 - c
        W = sp.Rational(1,2)*(Fx*q + Fq*(j/2 + c)) - a*kx*q + 2/q*J_*F
        V = kx*q + 2/q*w - 2/q*J_*a
        ea = V - (-a*W + sp.Rational(1,2)*Fq*w)/F
        bta = (G*W + sp.Rational(1,2)*Fq*a*w)/F
        nq = q*(L - a)
        nc = (j/2 + c)*(L - k - 2*a) + q*(q*Lx - ea) - 2/x*q*nq - 2*w - sp.Rational(1,2)*N0(j)
        def tp(e): return {m: sp.cancel(v) for m, v in sp.Poly(e, a, c).terms()}
        def pa(A, B, s=1):
            o = dict(A)
            for m, v in B.items():
                nv = sp.cancel(o.get(m, 0) + s*v)
                if nv != 0: o[m] = nv
                else: o.pop(m, None)
            return o
        def pm(A, B):
            o = {}
            for (a1,c1), v1 in A.items():
                for (a2,c2), v2 in B.items():
                    m = (a1+a2, c1+c2); o[m] = sp.cancel(o.get(m, 0) + v1*v2)
            return {m: v for m, v in o.items() if v != 0}
        def pd(A, var): return {m: sp.cancel(v.diff(var)) for m, v in A.items() if v.diff(var) != 0}
        def pda(A): return {(ia-1,ic): sp.cancel(ia*v) for (ia,ic), v in A.items() if ia}
        def pdc(A): return {(ia,ic-1): sp.cancel(ic*v) for (ia,ic), v in A.items() if ic}
        Gp, nap, wp, ncp, btap = map(tp, (G, na, w, nc, bta))
        req(max(ia+2*ic for ia,ic in nap) == 2 and max(ia+ic for ia,ic in nap) == 2, "na deg")
        req(max(ia+2*ic for ia,ic in ncp) == 3 and max(ia+ic for ia,ic in ncp) == 2, "nc deg")
        Nw = pa(pa(pa(pm({(0,0):P},pd(wp,x)),pm({(0,0):q*L,(1,0):-q},pd(wp,q))),pm(nap,pda(wp))),pm(ncp,pdc(wp)))
        D2p = pm({(0,0):sp.Rational(1,2)*x}, pa(pa(Nw, pm({(0,0):-(L-3*k),(1,0):-2}, wp)), pm({(0,0):q}, btap)))
        Hp = pa(pm(Gp, D2p), pm(wp, wp), -1)
        req(max(ia+2*ic for ia,ic in Hp) == 4 and max(ia+ic for ia,ic in Hp) == 3, "H0 wt/deg")
        w4 = {m: v for m, v in Hp.items() if m[0]+2*m[1] == 4}
        req(sp.cancel(sum(v*delta**ic for (ia,ic),v in w4.items())) == 0, "H0_wt4")
        nat = {m: v for m, v in nap.items() if m[0]+2*m[1] == 2}
        nct = {m: v for m, v in ncp.items() if m[0]+2*m[1] == 3}
        req(sp.cancel(nat[(2,0)] - 2) == 0 and sp.cancel(nat[(0,1)] - 2/x) == 0, "na_top")
        req(sp.cancel(nct[(1,1)] - 3*(x-1)/(2*x**2*F)) == 0, "nc_top")
        fid = {(0,1): sp.Integer(1), (2,0): -delta}
        ntf = pa(pa(pm({(1,0):-q},pd(fid,q)),pm(nat,pda(fid))),pm(nct,pdc(fid)))
        req(sp.cancel(sum(v*delta**ic for (ia,ic),v in ntf.items())) == 0, "N_top ideal")
        for pr in (1009, 1013, 2003):
            req(rank_eq7_mod_p(pr) == 28, f"rank != 28 mod {pr}")
        closed.append("frame_and_rank28")
    return closed

print(json.dumps({"closed": close_cases()}))
