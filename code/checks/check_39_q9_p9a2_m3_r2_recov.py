import json, sys, sympy as sp

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def run(c):
    if c == "recovery_dagger":
        x, y, z = sp.symbols("x y z", real=True)
        X = (x, y, z)
        r_f = (x**2 + y**2 + z**2)/(2*z)
        n0 = sp.Matrix([sp.diff(r_f, v) for v in X])
        Astar = sp.simplify(n0.dot(n0))
        R = r_f; w = z - R
        l = sp.Matrix([-(y**2 + w**2), x*y + sp.I*R*w, x*w - sp.I*R*y])
        pt = {x: 1, y: 1, z: 2}
        cz(l.dot(l), "ll"); cz(l.dot(n0), "ln0")
        DL = lambda f: sum(l[i]*sp.diff(f, X[i]) for i in range(3))
        cz(sum(l[i]*l[j]*sp.diff(r_f, X[i], X[j]) for i in range(3) for j in range(3)), "D2rll")
        tau = sp.simplify(DL(Astar)/(2*Astar))
        cz((sum(n0[i]*l[j]*l[k]*sp.diff(r_f, X[i], X[j], X[k]) for i in range(3) for j in range(3) for k in range(3)) - 2*tau**2*Astar).subs(pt), "d3r")
        Dll = sp.Matrix([DL(l[i]) for i in range(3)])
        cz((DL(DL(Astar)) - sum(Dll[i]*sp.diff(Astar, X[i]) for i in range(3)) - 6*tau**2*Astar).subs(pt), "d2A")
        sig = 2*z**2/(x**2 + y**2 + z**2)
        for Yf in (z, z + z**2/2, z*r_f + z**2):
            ly = DL(Yf); k = DL(sig)/(sig*ly); D0k = DL(k)/ly
            Yll = sum(l[i]*l[j]*sp.diff(Yf, X[i], X[j]) for i in range(3) for j in range(3))
            cz((k*Yll + (D0k + k**2)*ly**2).subs(pt), f"dagger_{Yf}")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
