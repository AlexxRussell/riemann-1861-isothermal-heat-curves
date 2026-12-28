import json, sys, sympy as sp
def cz(e, msg):
    if sp.cancel(e) != 0: raise AssertionError(msg)
def run(c):
    if c == "prop_laurent":
        L, k0, k0b, a0, a0b, a1, a1b, B, Cw, k = sp.symbols("L k0 k0b a0 a0b a1 a1b B Cw k")
        Pw = k0/L + a0 + a1*L; Pwb = k0b/L + a0b + a1b*L; kv = -B**2/Cw
        del0 = 2*(sp.diff(Pw, L) - (B/L + Cw) - Pw/L).subs(k0, kv)
        cz(sp.expand(del0).coeff(L, -2) + 4*kv, "del0")
        t0 = sp.expand(L*Pw*sp.diff(Pwb/L, L)); t0b = sp.expand(L*Pwb*sp.diff(Pw/L, L))
        Mp = sp.expand(t0 + t0b); Mm = sp.expand(t0 - t0b)
        cz(Mp.coeff(L, -3) + 4*k0*k0b, "Mp"); cz(Mm.coeff(L, -3), "Mm-3")
        cz(Mm.coeff(L, -2) - (k0*a0b - k0b*a0), "Mm-2")
        cz(sp.expand((-4*k0/L**2)*Mp - Pw*sp.diff(Mp, L)).coeff(L, -5) - 4*k0**2*k0b, "dMpXMp")
        dmMm = sp.expand((-4*k0/L**2)*Mm - Pw*sp.diff(Mm, L))
        cz(dmMm.coeff(L, -5), "dmMm-5")
        cz(dmMm.coeff(L, -6), "dmMm-6")
        cz(sp.expand(Pw*sp.diff(L**k, L)/L**k).coeff(L, -2) - k*k0, "XZZ")
    elif c == "slot_diag":
        l1, l2, c0, c1, c2, j11, j12, j21, j22, z, T = sp.symbols("l1 l2 c0 c1 c2 j11 j12 j21 j22 z T")
        a = (1-l2)/(l1-l2); b = (l1-1)/(l1-l2)
        cz(a + b - 1, "ab1"); cz(a*b + (l1-1)*(l2-1)/(l1-l2)**2, "ab")
        M1 = sp.Matrix([[0,1,0,0],[a,0,0,0],[0,0,0,1],[0,0,a,0]])
        M2 = sp.Matrix([[0,0,1,0],[0,0,0,1],[b,0,0,0],[0,b,0,0]])
        for e in list(M1*M2 - M2*M1) + list(M1*M1 - a*sp.eye(4)) + list(M2*M2 - b*sp.eye(4)):
            cz(e, "M")
        S = sp.Matrix([[1,0,0,0],[0,j11,j21,0],[0,j12,j22,0],[(c1*a+c2*b)*z,0,0,c0]])
        H = sp.diag(1, T, T, T*T); Pi = sp.diag(1, -1, -1, 1)
        for e in list(H.inv()*S.subs(z, T*T)*H - S.subs(z, 1)) + list(Pi*S*Pi - S):
            cz(e, "S")
        cz(S.det() - c0*(j11*j22 - j12*j21), "detS")
        Jm = sp.Matrix([[1, 2], [3, -1]]); Ji = Jm.inv()
        f12, ff, tf1, tf2 = sp.symbols("f12 ff tf1 tf2")
        Ht = sp.Matrix([[a*ff, f12], [f12, b*ff]]).subs({l1: 2, l2: 5})
        Hy = Jm.T * Ht * Jm; hs = sp.expand(Hy[0, 0])
        Sc = S.subs({l1:2, l2:5, j11:1, j12:2, j21:3, j22:-1, c0:hs.coeff(f12),
                     c1:Jm[0,0]**2, c2:Jm[1,0]**2})
        cz(Sc.subs(z, 1)[3, 0]*ff + Sc[3, 3]*f12 - hs, "Sc4")
        Wt = sp.Matrix([ff, tf1, tf2, f12])
        dHt = [sp.Matrix([[a*tf1, a*tf2], [a*tf2, b*tf1]]).subs({l1:2,l2:5}),
               sp.Matrix([[a*tf2, b*tf1], [b*tf1, b*tf2]]).subs({l1:2,l2:5})]
        dHy = [Jm.T*(Jm[0,j]*dHt[0]+Jm[1,j]*dHt[1])*Jm for j in range(2)]
        fy = Jm.T*sp.Matrix([tf1, tf2])
        W_dy = [sp.Matrix([fy[j], Hy[j,0], Hy[j,1], dHy[j][0,0]]) for j in range(2)]
        for col, Mref in [(0, M1), (1, M2)]:
            vc = Sc.subs(z, 1).inv()*(Ji[0,col]*W_dy[0]+Ji[1,col]*W_dy[1])
            mw = Mref.subs({l1:2,l2:5})*Wt
            for idx in range(4): cz(vc[idx]-mw[idx], f"conj{col}_{idx}")
    else: raise ValueError(c)
    return True
d = json.loads(sys.stdin.read() or "{}")
ct, cs = d.get("certificate"), d.get("cases", [])
out = [i for i in ct["cases"] if i in cs and run(i)] if isinstance(ct, dict) and ct.get("kind") == "run_cases" and isinstance(ct.get("cases"), list) else []
print(json.dumps({"closed": out}))
