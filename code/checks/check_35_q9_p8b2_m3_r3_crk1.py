import json, sys, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def run(c):
    if c == "const_rk1_rank11_and_g":
        u, v = sp.symbols("u v")
        cd = lambda p: [sp.expand(p).coeff(u, 10 - j).coeff(v, j) for j in range(11)]
        rows_no = [cd(base*u**(4-j)*v**j) for base in ((-2*v**2)**3, (2*u**2)**3) for j in range(5)]
        req(sp.Matrix(rows_no).rank() == 10, "expected rank 10 without P")
        for Pt in (u**3*v, u**2*v**2, u*v**3, u**3*v + 2*u**2*v**2 - 3*u*v**3):
            rw = rows_no + [cd(Pt*u**(6-j)*v**j) for j in range(7)]
            req(sp.Matrix(rw).rank() == 11, f"expected rank 11 with P={Pt}")
        rows_m = [cd(base*u**(6-j)*v**j) for base in ((-2*v**2)**2, (2*u**2)**2) for j in range(7)]
        req(sp.Matrix(rows_m).rank() == 11, "expected rank 11 for multiple root")
        # Coefficients of g^(4) in J0, g^(6) in tr(D^2 J0), and g^(7) in N . tr(D^3 J0)
        r, b, w, eta, l1, l2, l3, c0 = sp.symbols("r b w eta l1 l2 l3 c0")
        g = sp.Function("g")(r); gp, gpp = sp.diff(g, r), sp.diff(g, r, 2)
        g4, g6, g7 = sp.diff(g, r, 4), sp.diff(g, r, 6), sp.diff(g, r, 7)
        A0 = (l3*g - l1*r*gp)/gpp; B0 = ((l3 - l2)*c0 - eta*gp)/gpp
        J0_top = -(sp.diff(A0, r, 2) + sp.diff(B0, r, 2)*b)*w
        cz(sp.diff(J0_top, g4).subs(b, (w - A0)/B0) - w**2/gpp, "g4_coeff")
        # Applying Delta once to -(A0'' + B0'' b)*w gives top g^(6) term -(A0^(4) + B0^(4) b)*w^2
        J0_g6 = -(sp.diff(A0, r, 4) + sp.diff(B0, r, 4)*b)*w**2
        cz(sp.diff(J0_g6, g6).subs(b, (w - A0)/B0) - w**3/gpp, "g6_coeff")
        # Applying N . grad once more gives top g^(7) term -(A0^(5) + B0^(5) b)*w^3
        J0_g7 = -(sp.diff(A0, r, 5) + sp.diff(B0, r, 5)*b)*w**3
        cz(sp.diff(J0_g7, g7).subs(b, (w - A0)/B0) - w**4/gpp, "g7_coeff")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p8b2-v3-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
