import json, sys
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip():
        return []
    data = json.loads(raw)
    cert = data.get("certificate")
    cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2a2-check":
        return []
    rc = cert.get("run", [])
    if not isinstance(rc, list):
        return []
    closed = []
    if "qr0_and_minimal" in rc and "qr0_and_minimal" in cases:
        s, P, P1, P2, f, lam, Fm, Fp, Fpp, E_ = sp.symbols("s P P1 P2 f lam Fm Fp Fpp E_", positive=True)
        fp = -P2/(2*s**2) - 3*P*P1/s - 2*P**3 - 3*P*s*f
        Fsh = -2*P1/s**3 - 2*P**2/s**2 - 2*f/s
        Lsh = -fp/(2*s**2) - P*f/s
        Fr = -2*P2/s**3 - 4*P*P1/s**2 - 2*fp/s
        req(sp.simplify(Fr - (-4*s*P*Fsh - 4*s*Lsh)) == 0, "eq2")
        fm = -Fm/s; fmp = -Fp/s + Fm/s**2; hm = Fm - lam
        B2 = (-Fp*lam - 5*Fm*lam/s + 2*Fm**2/s - 4*E_)/(2*s)
        Dp = -2*s*E_ - lam**2 - 2*hm*lam
        uHalf = (Fp*lam - 2*E_ - fm*lam)/s**2 - 2*hm*lam/s**3
        req(sp.simplify((-2*s*B2 - 2*E_) + (-s**2*uHalf - 2*fm*hm) - (-2*Dp/s)) == 0, "eq4")
        lap = Fpp*lam + Fp*fm - 2*B2 - fm**2 - 2*fmp*lam + 2*hm*lam/s**2
        grad2 = ((Fp - fm)**2 + 2*B2)*lam - 4*(Fp - fm)*E_
        raw_5 = hm*lap - grad2 + (6*Fm - 2*lam)*hm**2/s**2
        exp_5 = (
            4*(Fp + 2*Fm/s)*E_ - Fm**2*Fp/s + 3*Fm**3/s**2
            + (Fm*Fpp - Fp**2 + 2*Fm*Fp/s - 9*Fm**2/s**2)*lam
            + (-Fpp - 2*Fp/s + 8*Fm/s**2)*lam**2
        )
        req(sp.simplify(raw_5 - exp_5) == 0, "eq5")
        e0, e1, e2, e0p, B0 = sp.symbols("e0 e1 e2 e0p B0")
        w0 = -e0**2; w1 = -2*e0*e1; w2 = B0/2 - e1**2 - 2*e0*e2
        c_lam1 = -2*e0*e0p + 4*e0*w2 + (2*e1 + fm)*w1 - 4*e1*w1 - 8*e2*w0
        req(sp.simplify(c_lam1 + 2*e0*(e0p - B0 + fm*e1)) == 0, "eq7")
        pv, cp = sp.symbols("pv cp", real=True)
        Fs = cp*s**pv; Fsp = Fs.diff(s); Fspp = Fsp.diff(s)
        den = 4*(Fsp + 2*Fs/s)
        e0L = sp.simplify((Fs**2*Fsp/s - 3*Fs**3/s**2)/den)
        e1L = sp.simplify(-(Fs*Fspp - Fsp**2 + 2*Fs*Fsp/s - 9*Fs**2/s**2)/den)
        lead = sp.simplify(e0L.diff(s) + 2*e0L/s - Fs**2/s**2 - (Fs/s)*e1L)
        req(sp.simplify(lead - cp**2*s**(2*pv - 2)*(pv**2 - 4*pv - 10)/(2*(pv + 2))) == 0, "e0!=0")
        req(all(val**2 - 4*val - 10 != 0 for val in (-1, 2, 3)), "poly_p")
        Cm = sp.Symbol("Cm", positive=True)
        F3 = Cm*s**3; F3p = F3.diff(s); F3pp = F3p.diff(s)
        den3 = 4*(F3p + 2*F3/s)
        e1_3 = sp.simplify(-(F3*F3pp - F3p**2 + 2*F3*F3p/s - 9*F3**2/s**2)/den3)
        e2_3 = sp.simplify(-(-F3pp - 2*F3p/s + 8*F3/s**2)/den3)
        W2_3 = sp.simplify(F3**2/(2*s**2) - e1_3**2)
        req(sp.simplify(e1_3 - 3*F3/(10*s)) == 0 and sp.simplify(e2_3 - 1/(5*s)) == 0, "e1e2")
        req(sp.simplify(W2_3 - 41*F3**2/(100*s**2)) == 0, "W2")
        closed.append("qr0_and_minimal")
    return closed

print(json.dumps({"closed": close_cases()}))
