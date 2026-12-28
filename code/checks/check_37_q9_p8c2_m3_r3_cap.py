import json, sys, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def run(c):
    x, y, z = sp.symbols("x y z", real=True)
    X = (x, y, z)
    grad = lambda f: sp.Matrix([sp.diff(f, v) for v in X])
    lap = lambda f: sum(sp.diff(f, v, 2) for v in X)
    def rk3(a, b, pt):
        ga, gb = grad(a), grad(b); V = ga.cross(gb)
        Va = lambda vec: sp.Matrix([sum(V[i]*sp.diff(f, X[i]) for i in range(3)) for f in vec])
        G = sp.Matrix([ga.dot(ga), ga.dot(gb), gb.dot(gb)])
        VG, V2G, V3G = Va(G).subs(pt), Va(Va(G)).subs(pt), Va(Va(Va(G))).subs(pt)
        wd = [sp.simplify(e) for e in VG.cross(V2G)]
        req(any(e != 0 for e in wd), "wedge==0")
        cz(sp.Matrix.hstack(VG, V2G, V3G).det(), "det!=0")
        return wd
    if c == "prop28_complete":
        t = sp.exp(2*x); r = y**2 - 2*x; a = sp.exp(x)*y
        al, be, ga, de = sp.symbols("al be ga de", real=True)
        bc = t*(-3*x + (al*z + be)*r + al*z**3 + (3*be + 6)*z**2 + ga*z + de)
        cz(lap(bc) - 4*bc, "cub_b"); cz(lap(a**3 + a*bc) - 9*(a**3 + a*bc), "cub_c")
        cz(sp.diff(bc.subs({al:0,be:-2,ga:0}), z), "cub_ex1")
        be2 = bc.subs({al:0, be:sp.Rational(-3,2), de:ga**2/6})
        Ve2 = grad(a).cross(grad(be2)); Te2 = lambda f: sum(Ve2[i]*sp.diff(f, X[i]) for i in range(3))
        G1, G2 = a**2 + t, grad(be2).dot(grad(be2))
        cz(Te2(G1)*Te2(Te2(G2)) - Te2(Te2(G1))*Te2(G2), "cub_ex2")
        rk3(a, bc.subs({al:1,be:1,ga:1,de:1}), {x:0, y:1, z:1})
        # Highlighted member b = t(x + z - 2 y^2), i.e., (0, -2, 1, 0)
        bh = t*(x + z - 2*y**2)
        cz(bh - bc.subs({al:0,be:-2,ga:1,de:0}), "cub_hl_match")
        cz((grad(a).cross(grad(bh)))[0] - sp.exp(3*x), "cub_glob")
        rk3(a, bh, {x:0, y:1, z:1})
        # Exact fibre parabola for highlighted member: T=e^{2x}, y=a0/sqrt(T), z=b0/T + 2 a0^2/T - log(T)/2
        T, a0, b0 = sp.symbols("T a0 b0", positive=True)
        y_f = a0/sp.sqrt(T); x_f = sp.log(T)/2; z_f = b0/T + 2*a0**2/T - x_f
        gbh = grad(bh)
        cz(grad(a).dot(grad(a)).subs({x:x_f, y:y_f, z:z_f}) - (T + a0**2), "hl_G11")
        cz(gbh.dot(gbh).subs({x:x_f, y:y_f, z:z_f}) - (2*T**2 + (4*b0 + 16*a0**2)*T + 4*b0**2), "hl_G22")
        # Drift identity 6a G11 + 2 G12 = L_dr
        ga_c = grad(a); gb_c = grad(bc.subs({al:1,be:1,ga:1,de:1}))
        c_c = a**3 + a*bc.subs({al:1,be:1,ga:1,de:1})
        Ldr = 9*c_c - a*(3*a**2 + bc.subs({al:1,be:1,ga:1,de:1})) - 4*bc.subs({al:1,be:1,ga:1,de:1})*a
        cz(6*a*ga_c.dot(ga_c) + 2*ga_c.dot(gb_c) - Ldr, "cub_Ldr")
        # Quintic family
        Aq = sp.Rational(105,2)*z**2 + be*z + al
        Bq = sp.integrate(sp.integrate(14*Aq - 30, z), z) + ga*z + de
        bq = t**2*(-10*(r*x + x**2) + sp.Rational(5,4)*r**2 + Aq*r + Bq)
        cz(lap(bq) - 16*bq, "quin_b"); cz(lap(a**5 + a*bq) - 25*(a**5 + a*bq), "quin_c")
        rk3(a, bq.subs({al:1,be:1,ga:1,de:1}), {x:0, y:1, z:1})
        # Distance cone exact Gram decomposition & Wronskian check
        R = sp.Symbol("R", positive=True); PH = sp.Symbol("PH", real=True)
        tt = sp.Symbol("tt", positive=True); Rc = sp.Symbol("Rc", positive=True)
        L1 = sp.Function("L1")(tt); L2 = sp.Function("L2")(tt)
        Dc = sp.cos(PH/2)/sp.sqrt(R); tc = sp.sqrt((R - Rc)**2 + z**2)
        fc = Dc*L1.subs(tt, tc)
        cz(sp.diff(fc,R,2)+sp.diff(fc,R)/R+sp.diff(fc,PH,2)/R**2+sp.diff(fc,z,2)-Dc*(sp.diff(L1,tt,2)+sp.diff(L1,tt)/tt).subs(tt,tc), "cone_ode")
        gDc = (sp.diff(Dc, R), sp.diff(Dc, PH)/R, sp.diff(Dc, z))
        gtc = (sp.diff(tc, R), sp.diff(tc, PH)/R, sp.diff(tc, z))
        dotc = lambda v1, v2: sum(v1[i]*v2[i] for i in range(3))
        cz(dotc(gDc, gDc) - 1/(4*R**3), "cone_gDc2")
        cz(dotc(gtc, gtc) - 1, "cone_gt2")
        cz(dotc(gDc, gtc) - (-Dc/(2*tc) + Dc*Rc/(2*tc*R)), "cone_cross")
        # Wronskian of (R^-3, R^-1)
        cz(sp.diff(R**(-3), R)*sp.diff(R**(-1), R, 2) - sp.diff(R**(-3), R, 2)*sp.diff(R**(-1), R) - 6*R**(-7), "cone_wron")
        l1_v, l2_v, av = sp.symbols("l1_v l2_v av")
        cz((l2_v**2 + av*l2_v) - (l1_v**2 + av*l1_v) - (l2_v - l1_v)*(l1_v + l2_v + av), "cone_W12")
        # Second cone family
        rho = sp.sqrt(x**2 + y**2); Hz = sp.sqrt(rho + x)/rho; sz = rho + z
        for k in (1, 2, 3): cz(lap(Hz*sp.exp(k*sz)) - 2*k**2*Hz*sp.exp(k*sz), f"zcone_{k}")
        rk3(Hz*sp.exp(sz), Hz*sp.exp(2*sz), {x:0, y:1, z:0})
        # Cylinder
        u, v, wv = sp.symbols("u v wv", positive=True)
        au = u+1/u+v+wv; bu = u**2+1/u**2+v**2+wv**2
        gu = lambda f: sp.Matrix([u*sp.diff(f,u), v*sp.diff(f,v), wv*sp.diff(f,wv)])
        gau, gbu = gu(au), gu(bu); Vu = gau.cross(gbu)
        Tu = lambda f: sum(Vu[i]*s*sp.diff(f,s) for i,s in enumerate((u,v,wv)))/2
        pt = {u:2, v:3, wv:4}
        r1 = [sp.simplify(Tu(f).subs(pt)) for f in (gau.dot(gbu)/2, gbu.dot(gbu)/4)]
        r2 = [sp.simplify(Tu(Tu(f)).subs(pt)) for f in (gau.dot(gbu)/2, gbu.dot(gbu)/4)]
        req(64*(r1[0]*r2[1] - r1[1]*r2[0]) == 142580736, "cyl_det")
        ac0 = sp.exp(x)+sp.exp(-x)+sp.exp(y)+sp.exp(z); bc0 = sp.exp(2*x)+sp.exp(-2*x)+sp.exp(2*y)+sp.exp(2*z)
        for f, lk in ((ac0,1),(bc0,4),(ac0**2-bc0-2,2)): cz(lap(f) - lk*f, f"cyl_e_{lk}")
        cz(grad(ac0).dot(grad(ac0)) - (bc0 - 2), "cyl_g11")
        # Tangent-drift
        at = sp.exp(z)*sp.cos(x)*sp.cos(y); bt = sp.exp(2*z)*sp.sin(x)*sp.sin(y)
        for f, lk in ((at,-1),(bt,2),(at*bt,1)): cz(lap(f) - lk*f, f"td_{lk}")
        cz(grad(at).dot(grad(bt)), "td_orth")
        rk3(at, bt, {x:sp.atan(sp.Rational(1,2)), y:sp.pi/4, z:0})
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p8c2-v3-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
