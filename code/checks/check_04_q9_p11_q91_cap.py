import json, sys
import sympy as sp

def req(c, m):
    if not c:
        raise AssertionError(m)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip():
        return []
    d = json.loads(raw)
    ct, cs = d.get("certificate"), set(d.get("cases", []))
    if not isinstance(ct, dict) or ct.get("token") != "p11-cap-v5-check":
        return []
    rc = ct.get("run", [])
    if not isinstance(rc, list):
        return []
    out = []
    x, y, z, t = sp.symbols("x y z t", real=True)
    lap = lambda f: f.diff(x, 2) + f.diff(y, 2) + f.diff(z, 2)
    grad = lambda f: sp.Matrix([f.diff(x), f.diff(y), f.diff(z)])
    Zapp = lambda Zv, f: Zv[0]*f.diff(x) + Zv[1]*f.diff(y) + Zv[2]*f.diff(z)
    if "m4_witness" in rc and "m4_witness" in cs:
        r2 = sp.sqrt(2)
        al, be = sp.exp(x)+sp.exp(y), sp.exp(r2*x)+sp.exp(r2*z)
        u = sp.exp(t)*al + sp.exp(2*t)*be
        req(sp.simplify(lap(al)-al)==0 and sp.simplify(lap(be)-2*be)==0 and sp.simplify(u.diff(t)-lap(u))==0, "heat")
        ga, gb = grad(al), grad(be)
        Zv = ga.cross(gb)
        req(all(sp.simplify(Zv[i]-v)==0 for i,v in enumerate([r2*sp.exp(y+r2*z),-r2*sp.exp(x+r2*z),-r2*sp.exp(r2*x+y)])), "Z")
        G = sp.Matrix([ga.dot(ga), ga.dot(gb), gb.dot(gb)])
        pt = {x:0, y:0, z:0}
        G1 = sp.Matrix([Zapp(Zv,e) for e in G])
        G2 = sp.Matrix([Zapp(Zv,e) for e in G1])
        G3 = sp.Matrix([Zapp(Zv,e) for e in G2])
        M = sp.Matrix.vstack(G1.subs(pt).T, G2.subs(pt).T, G3.subs(pt).T)
        req(sp.simplify(G1.subs(pt)-sp.Matrix([0,2+2*r2,0]))==sp.zeros(3,1), "G1")
        req(sp.simplify(G2.subs(pt)-sp.Matrix([8,0,32]))==sp.zeros(3,1), "G2")
        req(sp.simplify(M.det()+1536*r2)==0, "det")
        w, C = sp.Matrix([[1,1]]), sp.Matrix([[1,0],[0,2]])
        req(sp.Matrix.vstack(w, w*C).det()==1, "wC")
        out.append("m4_witness")
    if "obstructions_34_35" in rc and "obstructions_34_35" in cs:
        p = sp.exp(x)*sp.cos(y)
        th = z + sp.Rational(1,2)*sp.sin(z/2)
        u34 = p + sp.exp(-t)*sp.sin(z) + sp.exp(-4*t)*sp.sin(2*z)
        req(sp.simplify(u34.diff(t)-lap(u34))==0 and sp.simplify(th.diff(z)-(1+sp.Rational(1,4)*sp.cos(z/2)))==0, "34")
        req(sp.simplify(grad(p).cross(grad(th)).dot(grad(p).cross(grad(th))).subs({x:0,y:0,z:0})-sp.Rational(25,16))==0, "34r")
        p35 = sp.exp(x)*sp.cos(z)+sp.exp(y)*sp.sin(z)
        s35 = -sp.exp(x)*sp.sin(z)+sp.exp(y)*sp.cos(z)
        u35 = (p35-s35)+(p35**2+s35**2)*sp.exp(4*t)
        req(sp.simplify(u35.diff(t)-lap(u35))==0 and sp.simplify(p35**2+s35**2-(sp.exp(2*x)+sp.exp(2*y)))==0, "35")
        cr = grad(p35).cross(grad(s35))
        req(all(sp.simplify(cr[i]-v)==0 for i,v in enumerate([-sp.exp(2*y),sp.exp(2*x),sp.exp(x+y)])), "35cr")
        req(sp.simplify(cr.dot(cr)-sp.Rational(3,4)*(sp.exp(2*x)+sp.exp(2*y))**2-sp.Rational(1,4)*(sp.exp(2*x)-sp.exp(2*y))**2)==0, "35bd")
        sp35 = grad(p35-s35).cross(grad(p35**2+s35**2)) - 2*(p35+s35)*cr
        req(all(sp.simplify(e)==0 for e in sp35), "35span")
        out.append("obstructions_34_35")
    if "m_arc_invariance" in rc and "m_arc_invariance" in cs:
        s = sp.Symbol("s", real=True)
        g11, g12, g22 = [sp.Function(nm)(s) for nm in ("g11","g12","g22")]
        p11, p12, p21, p22 = sp.symbols("p11 p12 p21 p22", real=True)
        J, Gs = sp.Matrix([[p11,p12],[p21,p22]]), sp.Matrix([[g11,g12],[g12,g22]])
        detJ, cs0, cr0 = J.det(), Gs, J*Gs*J.T
        for j in range(1, 4):
            cs0, cr0 = cs0.diff(s), detJ*cr0.diff(s)
            req(sp.simplify(cr0-detJ**j*J*cs0*J.T)==sp.zeros(2,2), f"inv{j}")
        out.append("m_arc_invariance")
    return out

print(json.dumps({"closed": close_cases()}))
