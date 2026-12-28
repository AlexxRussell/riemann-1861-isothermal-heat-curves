import json, sys
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip(): return []
    data = json.loads(raw)
    cert = data.get("certificate"); cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2b1-check": return []
    rc = cert.get("run", [])
    if not isinstance(rc, list): return []
    closed = []
    if "frame_and_M0" in rc and "frame_and_M0" in cases:
        t, P0, Q, h, f, A, B, c, L, M, x, u, As = sp.symbols("t P0 Q h f A B c L M x u As")
        F0 = P0*t + Q; m = M/B; X = x + u*t; Z = L + M/t - X**2; W = c*t*Z
        Y = Q - m + (P0/2 + c*X)*t
        RX = (f - A)*X - 2*Z + B*P0/2 + (B*Q + M)/t - B*Y/t
        Rb = f - A + 2*X - B*c
        req(sp.simplify(RX - (Rb*X - 2*L)) == 0, "RX")
        Lr = 2*(f - A - B*c)*L + 6*M*u; Mr = (2*f - A - 2*B*c + 6*x)*M
        req(sp.simplify(2*X*RX + 2*Rb*Z - (Lr + Mr/t - 2*(A/2 + X)*M/t)) == 0, "R(X2+Z)")
        Db = h - 2*(F0 - Y) - 2*c*t*(X + u*t)
        req(sp.simplify(Db - (h - 2*m - P0*t - 2*c*u*t**2)) == 0, "Db")
        DX = -2*X*(F0 - Y) + 2*W + As/2 - h*(A/2 - X) - c*(M + 2*X*u*t**2)
        req(sp.simplify(DX - (Db*X + 2*c*t*L + c*M + (As - h*A)/2)) == 0, "DX")
        # Check D_op(X^2 + beta^2) = 2 X DX + 2 beta^2 Db
        Dsum = sp.expand(2*X*DX + 2*Z*Db)
        Dexp = sp.expand(Db*(2*X**2 + 2*Z) + 4*c*t*L*X + 2*c*M*X + (As - h*A)*X)
        req(sp.simplify(Dsum - Dexp) == 0, "Dsum")
        # Case A (M=0): e^(4z) coefficient in (11)
        z = sp.Symbol("z", real=True)
        S = sp.Function("S")(z); R0 = sp.Function("R0")(z)
        f_r = R0 + sp.exp(2*z)*S
        x_s = (f_r.diff(z) + 1 + f_r)/2
        eq11 = sp.expand((f_r*x_s.diff(z) + (f_r.diff(z) + 2)*x_s).doit())
        E2 = sp.Symbol("E2")
        c4 = sp.expand(eq11.subs(sp.exp(2*z), E2)).coeff(E2, 2)
        c4_exp = sp.expand((S*(S.diff(z) + 3*S)).diff(z)/2 + 2*S*(S.diff(z) + 3*S))
        req(sp.simplify(c4 - c4_exp) == 0, "M0 e4z")
        # Case A: B_r P_s / 2 = x_s
        xr_ = (f - 1)*x - 2*x**2
        BP2 = (f*(2*x) - (2*x)**2/2 - 2*xr_ - 2*x**2)/2
        req(sp.simplify(BP2 - x) == 0, "BP2=x")
        closed.append("frame_and_M0")
    return closed

print(json.dumps({"closed": close_cases()}))
