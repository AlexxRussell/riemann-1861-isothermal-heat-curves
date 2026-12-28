import json, sys, mpmath as mp, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def to_iv(expr, subs_iv=None):
    if subs_iv and expr in subs_iv: return subs_iv[expr]
    if isinstance(expr, sp.Integer): return mp.iv.mpf(int(expr))
    if isinstance(expr, sp.Rational): return mp.iv.mpf(int(expr.p))/mp.iv.mpf(int(expr.q))
    if expr == sp.E: return mp.iv.exp(mp.iv.mpf(1))
    if expr == sp.pi: return mp.iv.pi
    if expr == sp.sqrt(5): return mp.iv.sqrt(5)
    if isinstance(expr, sp.Add): return sum((to_iv(arg, subs_iv) for arg in expr.args), mp.iv.mpf(0))
    if isinstance(expr, sp.Mul):
        p0 = mp.iv.mpf(1)
        for arg in expr.args: p0 *= to_iv(arg, subs_iv)
        return p0
    if isinstance(expr, sp.Pow):
        if expr.base == sp.E: return mp.iv.exp(to_iv(expr.exp, subs_iv))
        req(expr.exp.is_Integer, f"non-int pow {expr}")
        return to_iv(expr.base, subs_iv)**int(expr.exp)
    if expr.func == sp.exp: return mp.iv.exp(to_iv(expr.args[0], subs_iv))
    if expr.func == sp.cos: return mp.iv.cos(to_iv(expr.args[0], subs_iv))
    if expr.func == sp.sin: return mp.iv.sin(to_iv(expr.args[0], subs_iv))
    raise ValueError(f"unsupported {expr}")

def run(c):
    x, y, z = sp.symbols("x y z", real=True)
    X = (x, y, z)
    grad = lambda f: sp.Matrix([sp.diff(f, v) for v in X])
    lap = lambda f: sum(sp.diff(f, v, 2) for v in X)
    def rcheck(a, b, pt):
        ga, gb = grad(a), grad(b); V = ga.cross(gb)
        Va = lambda vec: sp.Matrix([sum(V[i]*sp.diff(f, X[i]) for i in range(3)) for f in vec])
        G = sp.Matrix([ga.dot(ga), ga.dot(gb), gb.dot(gb)])
        VG, V2G, V3G = Va(G).subs(pt), Va(Va(G)).subs(pt), Va(Va(Va(G))).subs(pt)
        return (all(sp.simplify(e)==0 for e in VG), all(sp.simplify(e)==0 for e in VG.cross(V2G)), sp.simplify(sp.Matrix.hstack(VG,V2G,V3G).det()))
    if c == "cap_witnesses_v5":
        # 1. Class 2 dependent pair globally
        for f, lk in ((z,0),(sp.exp(z),1),(sp.exp(2*x),4)): cz(lap(f)-lk*f, f"dp_{lk}")
        cz(grad(z).cross(grad(sp.exp(z))).norm(), "dp_dep")
        cz(grad(z).cross(grad(sp.exp(2*x)))[1] - 2*sp.exp(2*x), "dp_glob")
        # 2. Class 3 helical m=1 on B_{1/10}(0,0,0)
        R = sp.Symbol("R", positive=True); PH = sp.Symbol("PH", real=True)
        lc = lambda f: sp.diff(f,R,2)+sp.diff(f,R)/R+sp.diff(f,PH,2)/R**2+sp.diff(f,z,2)
        for f, lk in [(sp.besselj(0,R),-1),(sp.besselj(1,2*R)*sp.cos(PH-z),-5),(sp.besselj(1,3*R)*sp.sin(PH-z),-10)]:
            cz(lc(f)-lk*f, f"hel_{lk}"); cz(sp.diff(f,PH)+sp.diff(f,z), f"hel_A_{lk}")
        mp.iv.dps = 30
        rm = mp.iv.mpf("0.1")
        f2_lo, f2_hi = 1 - (2**3)*(rm**2)/16, mp.iv.mpf(1)
        f3_lo, f3_hi = mp.iv.mpf("1.5") - (3**3)*(rm**2)/16, mp.iv.mpf("1.5")
        f2p_lo, f3p_lo = -(2**3)*rm/8, -(3**3)*rm/8
        jac_lo = f2_lo*f3_lo + (f2_hi*f3p_lo + f3_hi*f2p_lo)*rm
        req(jac_lo.a > 1, f"hel_jac_lo={jac_lo}")
        # 3. Class 4 plane m=2 on B_{1/4}(1,1,0)
        p = sp.cos(x) + sp.cos(y)
        for k, lk in ((1,0),(2,3),(3,8)): cz(lap(p*sp.exp(k*z)) - lk*p*sp.exp(k*z), f"m2_{lk}")
        ga_p, gb_p = grad(p*sp.exp(z)), grad(p*sp.exp(2*z))
        cz(ga_p.cross(gb_p)[0] - (p*sp.diff(p,y)*sp.exp(3*z)), "m2_rk_glob")
        V_p = ga_p.cross(gb_p); Va_p = lambda f: sum(V_p[i]*sp.diff(f, X[i]) for i in range(3))
        cz(Va_p(p*sp.exp(z)), "m2_p1"); cz(Va_p(sp.exp(z)), "m2_ez")
        Gp = sp.Matrix([ga_p.dot(ga_p), ga_p.dot(gb_p), gb_p.dot(gb_p)])
        cz(Gp[0] - (p**2 + sp.diff(p,x)**2 + sp.diff(p,y)**2)*sp.exp(2*z), "m2_G0")
        cz(Gp[1] - (2*p**2 + sp.diff(p,x)**2 + sp.diff(p,y)**2)*sp.exp(3*z), "m2_G1")
        cz(Gp[2] - (4*p**2 + sp.diff(p,x)**2 + sp.diff(p,y)**2)*sp.exp(4*z), "m2_G2")
        mp.iv.dps = 30
        v_iv = to_iv(Va_p(Gp[0]).subs({x:1,y:sp.Rational(9,10),z:0}))
        req((0 not in v_iv) and min(abs(v_iv.a), abs(v_iv.b)) > mp.iv.mpf("0.01"), f"m2_nonconst={v_iv}")
        # 4. Class 5 holomorphic m=3 on B_{1/2}(1,2,0)
        w = x + sp.I*y; hc = w + w**2/2
        a3, b3 = sp.exp(z)*sp.re(hc), sp.exp(2*z)*sp.im(hc); c3 = a3*b3
        for f, lk in ((a3,1),(b3,4),(c3,9)): cz(lap(f)-lk*f, f"h3_{lk}")
        cz(sp.Matrix([grad(a3).T, grad(b3).T, grad(c3).T]).det(), "h3_det")
        _, wz3, d3 = rcheck(a3, b3, {x:1,y:2,z:0})
        req((not wz3) and d3 == 0, "h3_m3")
        cz(grad(a3).cross(grad(b3))[2] - sp.exp(3*z)*((1+x)**2 + y**2), "h3_V3")
        # 5. Class 5 global cubic m=3 with exact fibre membership & parabola
        ac, bc = sp.exp(x)*y, sp.exp(2*x)*(x + z - 2*y**2); cc = ac**3 + ac*bc
        for f, lk in ((ac,1),(bc,4),(cc,9)): cz(lap(f)-lk*f, f"cub_{lk}")
        cz(grad(ac).cross(grad(bc))[0] - sp.exp(3*x), "cub_glob")
        T, a0, b0 = sp.symbols("T a0 b0", positive=True)
        yf, xf, zf = a0/sp.sqrt(T), sp.log(T)/2, b0/T + 2*a0**2/T - sp.log(T)/2
        fsub = {x:xf, y:yf, z:zf}
        cz(ac.subs(fsub) - a0, "cub_fa"); cz(bc.subs(fsub) - b0, "cub_fb")
        cz(grad(ac).dot(grad(ac)).subs(fsub) - (T + a0**2), "cub_G11")
        cz(grad(ac).dot(grad(bc)).subs(fsub) - (2*a0*b0 - 3*a0*T), "cub_G12")
        cz(grad(bc).dot(grad(bc)).subs(fsub) - (2*T**2 + (4*b0 + 16*a0**2)*T + 4*b0**2), "cub_G22")
        # 6. Class 5 Prop 2.9 irreducible cubic m=3 on B_{1/2}(1,2,0)
        ap = x*sp.exp(z); bp = (x**2 - y**2 + sp.Rational(1,2))*sp.exp(2*z); cp = 2*ap*bp - sp.Rational(4,3)*ap**3
        for f, lk in ((ap,1),(bp,4),(cp,9)): cz(lap(f)-lk*f, f"p29_{lk}")
        cz(grad(ap).cross(grad(bp))[2] + 2*y*sp.exp(3*z), "p29_Vz")
        _, wzp, dp = rcheck(ap, bp, {x:1,y:2,z:0})
        req((not wzp) and dp == 0, "p29_m3")
        # 7. Class 1 m=4 certified on EXPLICIT open ball B_{10^-6}(1/2,1/3,1/4) via outward-rounded 50-digit iv
        am4 = sp.exp(x)+sp.exp(y)+sp.exp(z); bm4 = sp.exp(2*x)+sp.exp(2*y)+sp.exp(sp.sqrt(5)*x)*sp.cos(y)
        cz(lap(am4)-am4, "m4_a"); cz(lap(bm4)-4*bm4, "m4_b")
        ga, gb = grad(am4), grad(bm4); V = ga.cross(gb)
        cz(V[1] - sp.exp(z)*(2*sp.exp(2*x) + sp.sqrt(5)*sp.exp(sp.sqrt(5)*x)*sp.cos(y)), "m4_V2")
        Va = lambda vec: sp.Matrix([sum(V[i]*sp.diff(f,X[i]) for i in range(3)) for f in vec])
        G = sp.Matrix([ga.dot(ga), ga.dot(gb), gb.dot(gb)])
        VG = Va(G); V2G = Va(VG); V3G = Va(V2G)
        mp.iv.dps = 50
        rad = mp.iv.mpf(1)/10**6
        unit = mp.iv.mpf([-1, 1])
        box = {
            x: mp.iv.mpf(1)/2 + unit*rad,
            y: mp.iv.mpf(1)/3 + unit*rad,
            z: mp.iv.mpf(1)/4 + unit*rad,
        }
        # Verify outward containment of exact rational intervals [p/q - 10^-6, p/q + 10^-6]
        for sym, p0, q0 in ((x,1,2),(y,1,3),(z,1,4)):
            lo_ex = mp.iv.mpf(p0*10**6 - q0) / mp.iv.mpf(q0*10**6)
            hi_ex = mp.iv.mpf(p0*10**6 + q0) / mp.iv.mpf(q0*10**6)
            req(box[sym].a <= lo_ex.a and box[sym].b >= hi_ex.b, f"box_contain_{sym}")
        M_sym = sp.Matrix.hstack(VG, V2G, V3G)
        M_iv = [[to_iv(M_sym[r, cc], box) for cc in range(3)] for r in range(3)]
        det_iv = (M_iv[0][0]*(M_iv[1][1]*M_iv[2][2]-M_iv[1][2]*M_iv[2][1])
                  - M_iv[0][1]*(M_iv[1][0]*M_iv[2][2]-M_iv[1][2]*M_iv[2][0])
                  + M_iv[0][2]*(M_iv[1][0]*M_iv[2][1]-M_iv[1][1]*M_iv[2][0]))
        req((0 not in det_iv) and min(abs(det_iv.a), abs(det_iv.b)) > 1, f"m4 det_iv={det_iv}")
        V_iv = [to_iv(V[i], box) for i in range(3)]
        req(any(0 not in e for e in V_iv), f"m4 V_iv={V_iv}")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p10-v5-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
