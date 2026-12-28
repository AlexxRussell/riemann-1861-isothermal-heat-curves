import json, sys, sympy as sp
x, y, z = X = sp.symbols("x y z", real=True)
R, rho, vec = x*x+y*y+z*z, x*x+y*y, sp.Matrix(X)
lap = lambda f: sp.expand(sum(sp.diff(f, u, 2) for u in X))
lap2 = lambda f: sp.expand(sp.diff(f, x, 2) + sp.diff(f, y, 2))
jac = lambda v, p, q: sp.expand(sp.Matrix([v, p, q]).jacobian(X).det())
def cz(e, msg):
    if sp.cancel(e) != 0: raise AssertionError(msg)
def ok(f, msg):
    p = lap(f); cz(jac(f, p, lap(p)), msg)
def run(c):
    if c == "harm":
        a, b, d = sp.symbols("a b d")
        f4, f3 = a*x**4+b*x**2*y**2+d*x*y**3, a*x**3+b*x*y**2
        K4 = f4-z**2*lap2(f4)/2+z**4*lap2(lap2(f4))/24+z*f3-z**3*lap2(f3)/6
        cz(lap(K4), "K4"); cz(lap(R*K4)-22*K4, "RK4")
    elif c == "f234":
        u, v = sp.Matrix([1,2,3]), sp.Matrix([2,-2,1])
        P, Q = u*u.T/14, sp.eye(3)-v*v.T/9
        qf = lambda M: sp.expand(vec.dot(M*vec))
        ok(qf(P)**3+5*qf(Q)**3, "f2r")
        d = sp.Matrix([2,sp.I,0]); Mc = d*d.T/3
        cz((Mc*Mc-Mc).applyfunc(sp.expand).norm(), "idem")
        cz(lap(lap(qf(Mc)**3)) - 24*(Mc.trace()+4)*(Mc.trace()+2)*qf(Mc), "idem_l2")
        cz(lap(lap(R**3)) - 840*R, "R3_l2")
        ok(sp.expand(((2+3*sp.I)*qf(Mc)**3+(2-3*sp.I)*qf(Mc.conjugate())**3)/2), "f2c")
        for N in (P, P*Q*(sp.eye(3)-P)+(sp.eye(3)-P)*Q*P, (sp.eye(3)-P)*Q*(sp.eye(3)-P)):
            ok(qf(P)**2*(2*qf(P)+qf(N)), "f3")
        for na, nb, nc in [(1,1,1),(1,-2,4),(2,3,6),(1,1,-1)]:
            sl = sp.symbols("sl"); ez = -(na+nb*sl)/sp.Integer(nc)
            L = [sp.Matrix([1,s,ez.subs(sl,s)]) for s in sp.solve(na+nb*sl**2+nc*ez**2,sl)]
            if nb+nc==0: L.append(sp.Matrix([0,1,-sp.Rational(nb,nc)]))
            M, N = L; mt = M.row_join(N)
            _, b0 = mt[:2,:].inv()*M[:2,:].applyfunc(lambda t: t*t)
            c0, _ = mt[:2,:].inv()*N[:2,:].applyfunc(lambda t: t*t)
            w0 = sp.expand(c0*sum(M[i]*X[i]**2 for i in range(3))**3-b0*sum(N[i]*X[i]**2 for i in range(3))**3)
            ok(w0, "f4")
            if (na, nb, nc) == (1, 1, 1):
                ok(sp.expand(sp.re(w0)), "f4re"); ok(sp.expand(sp.im(w0)), "f4im")
    elif c == "f56":
        t, k = sp.symbols("t k")
        H3 = x**3-3*x*y*y+2*(3*x*x*y-y**3)
        H4 = x**4-6*x*x*y*y+y**4+4*x*y*(x*x-y*y)
        K4 = H4+z**4-3*z**2*rho+3*rho**2/8; cz(lap(K4), "K4c")
        cz(lap(z**3*H3) - 6*z*H3, "z3H3")
        Q5 = rho+2*z**2; v5 = Q5*(k*(3*rho**2+2*Q5**2)+H4); p5 = lap(v5)
        for f in (R*(k*R**2+K4), z**2*(k*z**4+H4), z**3*(k*z**3+H3), rho*(k*rho**2+z*H3), v5):
            ok(f, "f5")
        cz(lap(p5)-4608*k*Q5, "f55q"); cz(v5-Q5*p5/24+4*k*Q5**3, "f55r")
        for j in (1, 2):
            Q = (1+t)*x*x+(1-t)*y*y+j*z*z
            f = Q*(Q*Q+12*(1-t*t)*x*x*y*y+2*int(j==1)*z**4); p = lap(f)
            ok(f, "f6"); cz(lap(p)-12*(6+j)*(20+2*j)*Q, "f6q"); cz(f-Q*p/(20+2*j)+2*Q**3, "f6r")
    elif c == "r5alg":
        a, b, e, s, r = sp.symbols("a b e s r")
        eig = [a, b, e]; Q = sum(l*u*u for l, u in zip(eig, X))
        Q2 = sum(l*l*u*u for l, u in zip(eig, X)); T = a+b+e; D = 1+6*r*(T+s)
        L = lambda g: sum(l*u*sp.diff(g, u) for l, u in zip(eig, X))
        pv = x**4+y**3*z+3*z**4+x*y*z**2; h = pv+sp.Rational(3,2)*r*Q**2; v = Q*(h-r*Q**2/2)
        cz(lap(lap(Q**3))-sum(l*u*u*(24*T**2+48*(a*a+b*b+e*e)+96*T*l+192*l*l) for l, u in zip(eig, X)), "ct")
        cz(lap(v)-(4*s+2*T)*pv+4*(s*h-L(h)-D*Q**2/4)-Q*(lap(pv)-Q), "w1")
        cz(lap(h)-(1+6*r*T)*Q-12*r*Q2-(lap(pv)-Q), "w2")
        Di = lambda i, j, k: 3*i/(s-4*i)+j/(s-2*i-2*j)+k/(s-2*i-2*k)
        w, A, B, C = sp.symbols("w A B C")
        da = Di((w-A)/2,(w-B)/2,(w-C)/2).subs(s,2*w); db = da.xreplace({A:B,B:A})
        cz(da+sp.Rational(5,2)-(w+A)/2*(3/(2*A)+1/(A+B)+1/(A+C)), "Di")
        cz(2*((da-1)/(w+A)-(db-1)/(w+B))/(A-B)-7/((w+A)*(w+B))+3/(2*A*B)+1/((A+C)*(B+C)), "dd")
        U, V, P = sp.symbols("U V P"); cz((7*(U*V-P)-U*(1+U+V+P)).subs(V,(5+2*U)*P/(3*U))-(1+U)*(3*P-U), "se")
        Z = sp.symbols("Z"); cz(sp.diff(Z*(9*Z**2+5)/(9*Z**2-2*Z+3),Z)*(9*Z**2-2*Z+3)**2-((9*Z**2-2*Z)**2+32*Z**2+15), "mo")
        d1, d2 = Di(a,a,b).subs(s,3*a+b), Di(b,a,a).subs(s,3*a+b)
        cz((1-d1)*(3*a-b)-(1-d2)*(a+b)-4*(4*a**2-2*a*b+b**2)/(a-b), "2b")
        uu, ww, rr, ss = sp.symbols("uu ww rr ss"); K = uu*x**3+ww*x**2*y+rr*x*y**2+ss*y**3
        TK = 3*(sp.diff(K,x)**2+sp.diff(K,y)**2)+2*K*lap2(K)
        cz(3*(TK.subs({x:1,y:0})+TK.subs({x:0,y:1}))-(113*(uu**2+ss**2)+(2*uu+3*rr)**2+(2*ss+3*ww)**2), "d3")
    else: raise ValueError(c)
    return True
d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
