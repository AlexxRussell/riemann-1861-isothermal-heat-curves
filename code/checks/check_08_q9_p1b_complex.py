import json, sys, sympy as sp
def cz(e, msg):
    if sp.cancel(e) != 0: raise AssertionError(msg)
def run(c):
    if c == "complex_models":
        s, tau = sp.symbols("s tau")
        for n, c1, d1 in [(0, 60, 120), (1, 72, 576), (2, 84, 840)]:
            L = lambda f: sp.diff(f, s, 2) + n*sp.diff(f, s)/s
            p0 = s**5 + sp.I*s if n == 0 else s**6 + sp.I*s**2
            L1, L2, L3, L4 = L(p0), L(L(p0)), L(L(L(p0))), L(L(L(L(p0))))
            cz(L4, f"L4 n={n}")
            if n == 0:
                cz(sp.diff(p0, s)-(5*s**4+sp.I), "n00")
                cz(sp.diff(L1, s)-c1*s**2, "n01"); cz(sp.diff(L2, s)-d1, "n02")
            else:
                cz(sp.diff(p0, s)/(2*s)-(3*s**4+sp.I), f"n{n}0")
                cz(sp.diff(L1, s)/(2*s)-c1*s**2, f"n{n}1"); cz(sp.diff(L2, s)/(2*s)-d1, f"n{n}2")
        Lv = sp.Matrix([1-tau**2, sp.I*(1+tau**2), 2*tau])
        av = sp.Matrix([-1+tau-tau**3/3, -sp.I+sp.I*(tau+tau**3/3), -1+tau**2])
        cz(Lv.dot(Lv), "Lnull")
        for e in (av.diff(tau) - Lv): cz(e, "apL")
        cz(av.subs(tau,0).dot(Lv.subs(tau,0)), "inc0")
        cz((-av.subs(tau,0)).dot(Lv.diff(tau).subs(tau,0)) - 2, "Ds2")
        cz((-av.subs(tau,0)).dot(-av.subs(tau,0)) - 1, "s21")
        # Check discriminant identity delta' = -2*b*delta for b(s)=n/s
        for n in (0, 1, 2):
            b = n/s; ds = -2*sp.diff(b, s) - b**2
            cz(sp.diff(ds, s) + 2*b*ds, f"disc{n}")
    else: raise ValueError(c)
    return True
d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
