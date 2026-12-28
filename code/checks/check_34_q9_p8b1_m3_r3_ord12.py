import json, sys, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def run(c):
    if c == "hor_moving_and_row013":
        x, y, z, s = sp.symbols("x y z s")
        axx, axy, axz, ayy, ayz, azz = sp.symbols("axx axy axz ayy ayz azz")
        bxx, bxy, bxz, byy, byz, bzz = sp.symbols("bxx bxy bxz byy byz bzz")
        a = x + (axx*x**2 + 2*axy*x*y + 2*axz*x*z + ayy*y**2 + 2*ayz*y*z + azz*z**2)/2
        b = y + (bxx*x**2 + 2*bxy*x*y + 2*bxz*x*z + byy*y**2 + 2*byz*y*z + bzz*z**2)/2
        ga = sp.Matrix([sp.diff(a, v) for v in (x, y, z)])
        gb = sp.Matrix([sp.diff(b, v) for v in (x, y, z)])
        V = ga.cross(gb)
        G = sp.Matrix([[ga.dot(ga), ga.dot(gb)], [ga.dot(gb), gb.dot(gb)]])
        VG0 = sp.Matrix([[sum(V[i]*sp.diff(G[r, cc], (x, y, z)[i]) for i in range(3)) for cc in range(2)] for r in range(2)]).subs({x:0,y:0,z:0})
        l1, l2 = sp.symbols("l1 l2")
        Dlv0 = sum((l1, l2, 0)[i]*sp.diff(V.dot(sp.Matrix([l1, l2, 0])), (x, y, z)[i]) for i in range(3)).subs({x:0,y:0,z:0})
        lh = sp.Matrix([l1, l2])
        cz(Dlv0 + sp.Rational(1, 2)*(lh.T*VG0*lh)[0, 0], "hor_dv")
        v0, v1, v2, v3, v4, s0, s2, s3, s4, p1, p2, p3, p4 = sp.symbols("v0 v1 v2 v3 v4 s0 s2 s3 s4 p1 p2 p3 p4")
        vs = v0 + v1*s + v2*s**2/2 + v3*s**3/6 + v4*s**4/24
        sigs = s0 + s2*s**2/2 + s3*s**3/6 + s4*s**4/24
        ds = sigs - s0
        W2 = p1*ds + p2*ds**2/2 + p3*ds**3/6 + p4*ds**4/24
        row = lambda j: sp.Matrix([-sp.diff(vs*sigs, s, j), -sp.diff(vs*W2, s, j), sp.diff(vs, s, j)]).subs(s, 0)
        det = sp.simplify(sp.Matrix([row(0).T, row(2).T, row(4).T]).det())
        req(sp.simplify(det + 3*v0**3*p2*s2**3) == 0 or sp.simplify(det - 3*v0**3*p2*s2**3) == 0, f"moving_r1 det={det}")
        al, be, w1 = sp.symbols("al be w1")
        vs2 = v1*s + v2*s**2 + v3*s**3 + v4*s**4
        W1s = w1*s + s2*s**2 + s3*s**3 + s4*s**4 + sp.Symbol("w5")*s**5
        for m in range(4):
            W2s = al*W1s + be*s**(m + 2)/sp.factorial(m + 2)
            rw = lambda j: sp.Matrix([-sp.diff(vs2*W1s, s, j), -sp.diff(vs2*W2s, s, j), sp.diff(vs2, s, j)]).subs(s, 0)
            dm = sp.simplify(sp.Matrix([rw(1).T, rw(2).T, rw(m+3).T]).det())
            ea = 2*(m+3)*v1**3*w1*be
            req(sp.simplify(dm - ea) == 0 or sp.simplify(dm + ea) == 0, f"hor_mult m={m}")
        # General rows 0, 1, 3 determinant identity (D2)
        w10, w11, w12, w13, w20, w21, w22, w23 = sp.symbols("w10 w11 w12 w13 w20 w21 w22 w23")
        Wa = w10 + w11*s + w12*s**2/2 + w13*s**3/6
        Wb = w20 + w21*s + w22*s**2/2 + w23*s**3/6
        r013 = lambda j: sp.Matrix([-(2**j)*sp.diff(vs*Wa, s, j), -(2**j)*sp.diff(vs*Wb, s, j), (2**j)*sp.diff(vs, s, j)]).subs(s, 0)
        det013 = sp.simplify(sp.Matrix([r013(0).T, r013(1).T, r013(3).T]).det())
        cz(det013 - 16*v0**2*(v0*(w11*w23 - w21*w13) + 3*v1*(w11*w22 - w21*w12)), "det013")
    elif c == "vertical_and_minor":
        x, y, z, A, B, da, db, kx, ky, kz, ww = sp.symbols("x y z A B da db kx ky kz ww")
        X = (x, y, z)
        # General algebraic identity det(H u, H v) = det(H) det(u, v)
        h11, h12, h22, u1, u2, dq1, dq2 = sp.symbols("h11 h12 h22 u1 u2 dq1 dq2")
        Hg = sp.Matrix([[h11, h12], [h12, h22]])
        ug, dqg = sp.Matrix([u1, u2]), sp.Matrix([dq1, dq2])
        cz(sp.Matrix.hstack(Hg*ug, Hg*dqg).det() - Hg.det()*sp.Matrix.hstack(ug, dqg).det(), "det_H_id")
        # Nonlinear test configurations for d=2 and d=3
        V_vec = sp.Matrix([5, -2, 1]); ell = sp.Matrix([0, 1, sp.I])
        ellw = sp.Matrix([2*ww, 1 - ww**2, sp.I*(1 + ww**2)])
        u0 = sp.Matrix([-5*sp.I, 1 + 2*sp.I]); k = sp.Matrix([-8, 10*sp.I, 6])
        H0 = sp.Matrix([[0, 1], [1, 1]]); f_nl = A*B + B**2/2 + (A**3 + 2*B**3)/6
        def fuuu(uv):
            return sp.Matrix([sum(sp.diff(f_nl, v1, v2, v3).subs({A:0,B:0})*uv[i]*uv[j] for i, v1 in enumerate((A,B)) for j, v2 in enumerate((A,B))) for v3 in (A,B)])
        rq = -H0.inv()*fuuu(u0); cax = sp.Symbol("cax")
        ab = x - 5*z + rq[0]*(y**2 - z**2)/4 + cax*x*y; bb = y + 2*z + rq[1]*(y**2 - z**2)/4
        Dw = lambda g, dv: sum(dv[i]*sp.diff(g, X[i]) for i in range(3))
        uw = sp.Matrix([Dw(ab, ellw), Dw(bb, ellw)]).subs({x:0,y:0,z:0})
        d2qw = sp.Matrix([Dw(Dw(ab, ellw), ellw), Dw(Dw(bb, ellw), ellw)]).subs({x:0,y:0,z:0})
        pfw = (H0*uw)[0]*(H0*d2qw + fuuu(uw))[1] - (H0*uw)[1]*(H0*d2qw + fuuu(uw))[0]
        cz(pfw.subs(ww, 0), "pfw0")
        cs = sp.solve(sp.diff(pfw, ww).subs(ww, 0), cax)[0]
        ap = ab.subs(cax, cs) + da*(k.dot(sp.Matrix(X)))**3/6; bp = bb + db*(k.dot(sp.Matrix(X)))**3/6
        up = sp.Matrix([Dw(ap, ell), Dw(bp, ell)]); d2qp = sp.Matrix([Dw(Dw(ap, ell), ell), Dw(Dw(bp, ell), ell)])
        pfp = (H0*up)[0]*(H0*d2qp + fuuu(up))[1] - (H0*up)[1]*(H0*d2qp + fuuu(up))[0]
        VR = sp.simplify(sum(V_vec[i]*sp.diff(pfp, X[i]) for i in range(3)).subs({x:0,y:0,z:0}))
        cz(VR - VR.subs({da:0,db:0}) - V_vec.dot(k)*(ell.dot(k))**2*H0.det()*(u0[0]*db - u0[1]*da), "vert_d2_nl")
        a3 = x + z**2/2 + da*(kx*x + ky*y + kz*z)**4/24; b3 = y + db*(kx*x + ky*y + kz*z)**4/24
        elw = (1 - ww**2, 2*ww, sp.I*(1 + ww**2)); Dw3 = lambda g: sum(elw[i]*sp.diff(g, X[i]) for i in range(3))
        uw3 = sp.Matrix([Dw3(a3), Dw3(b3)])
        pf3 = -(uw3[0]*Dw3(Dw3(b3)) - uw3[1]*Dw3(Dw3(a3)))
        Dpf3 = -(uw3[0]*Dw3(Dw3(Dw3(b3))) - uw3[1]*Dw3(Dw3(Dw3(a3))))
        Vw = -sp.diff(pf3, z).subs({x:0,y:0,z:0,ww:0})/sp.diff(pf3, ww).subs({x:0,y:0,z:0,ww:0})
        VR3 = sp.diff(Dpf3, z).subs({x:0,y:0,z:0,ww:0}) + sp.diff(Dpf3, ww).subs({x:0,y:0,z:0,ww:0})*Vw
        cz(VR3 - kz*(kx + sp.I*kz)**3*(-1)*db, "vert_d3")
        n1, n2, z1, z2, phi, cc, d1, d2 = sp.symbols("n1 n2 z1 z2 phi cc d1 d2")
        cz(sp.Matrix([[-n1,-n2,1],[z1,z2,0],[cc*d1-phi*n1,cc*d2-phi*n2,phi]]).det() - cc*(z1*d2 - z2*d1), "minor_cancel")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p8b1-v4-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
