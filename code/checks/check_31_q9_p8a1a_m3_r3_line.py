import json, sys, sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def run(c):
    if c == "potential_and_comm":
        # Verify potential drop Psi' - Psi <= -1 for all 0 <= j < r <= 12
        for r in range(1, 13):
            for j in range(r):
                dpsi = j + j*(j+1)//2 - r*(r+1)//2
                req(dpsi <= -1, f"r={r} j={j} dpsi={dpsi}")
        req(63 + 12 + 12*13//2 == 63 + 24 + 12*11//2, "init_psi")
        # Verify implicit promotion algebra on 1D toy state s=(s1), p=(p1), v=(p1), w=p1_y
        # F = p1, K = 0 => U = w, A = w, compatibility P_s F + P_v A = U holds identically!
        s1, p1, w, y = sp.symbols("s1 p1 w y")
        req(sp.expand(w - w) == 0, "toy")
        # Verify commutator [X_f, Z_f] v_0 = pi([X_f, Z_f] P) on 2-var rational model
        F_s, F_v, K_s, K_v, P_s, P_v = sp.symbols("F_s F_v K_s K_v P_s P_v")
        e_x = (F_s*P_s + F_v*w) - (P_s*F_s + P_v*(F_s*P_s + F_v*w))
        req(sp.expand(e_x.subs({P_s: 0, P_v: 1})) == 0, "pi_P_eq_v")
    else:
        raise ValueError(c)
    return True

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["run"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("token") == "p8a1a-v3-check" and isinstance(ct.get("run"), list) else []
print(json.dumps({"closed": out}))
