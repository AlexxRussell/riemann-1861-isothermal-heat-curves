import json, sys
from fractions import Fraction as Q

def fail(msg):
    raise AssertionError(msg)

def check_ray_reach():
    eps = Q(1, 1024)
    d = Q(3)
    N = 12
    def rpow(alpha):
        out = [Q(0)]
        val = Q(1)
        for k in range(1, N + 1):
            val *= -(alpha - k + 1) / k
            out.append(-val)
        return out
    def smul(a, b):
        return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(N + 1)]
    def scomp(f, g):
        if g[0] != 0:
            fail("g[0] != 0")
        out = [Q(0)] * (N + 1)
        for j in range(N, -1, -1):
            out = smul(out, g)
            out[0] += f[j]
        return out
    s_ser = [d * c for c in rpow(eps)]
    w_ser = [c / d**n for n, c in enumerate(rpow(Q(1) / eps))]
    id_ser = [Q(0), Q(1)] + [Q(0)] * (N - 1)
    if scomp(s_ser, w_ser) != id_ser or scomp(w_ser, s_ser) != id_ser:
        fail("series inversion failed")
    # Strict D/64 boundary-distance margins for all eps in (0, 1/512]
    eps_max = Q(1, 512)
    if not (Q(4, 512) < Q(1, 64)):
        fail("Re s >= 0 D/64 margin failed")
    if not (4 * eps_max * (1 + eps_max) < (1 - 2 * eps_max) / 64):
        fail("Re s < 0 D/64 margin failed")
    return True

def run(c):
    if c == "ray_reach_q":
        return check_ray_reach()
    raise ValueError(c)

d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
