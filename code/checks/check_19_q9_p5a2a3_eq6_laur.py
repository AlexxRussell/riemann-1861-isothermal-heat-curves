import json, sys
import sympy as sp

def req(cond, msg):
    if not cond:
        raise AssertionError(msg)

def cz(e, msg):
    if sp.simplify(e) != 0:
        raise AssertionError(msg)

def close_cases():
    raw = sys.stdin.read()
    if not raw.strip():
        return []
    data = json.loads(raw)
    cert = data.get("certificate")
    cases = set(data.get("cases", []))
    if not isinstance(cert, dict) or cert.get("token") != "p5a2a3-v4-check":
        return []
    rc = cert.get("run", [])
    if not isinstance(rc, list):
        return []
    closed = []
    if "eq4_and_laurent_v4" in rc and "eq4_and_laurent_v4" in cases:
        x, r = sp.symbols("x r", positive=True)
        h = sp.Function("h")(r, x); P = sp.Function("P")(r); T = sp.Function("T")(r, x)
        L0 = lambda f: sp.diff(f, r) + h*sp.diff(f, x)
        k = P*x + (x**2*h.diff(x) - x*h)/2
        R = 2*P*x**3 + x**4*(h.diff(x) + h/x)
        bg = h.diff(x) - 2*h/x
        psi = x**2*L0(h) + (R*h - T)/x**2
        Hn = -x**2*L0(k) - k**2 - x*psi
        mn = -sp.Rational(1,2)*x**2*(L0(psi) - bg*psi) - k*psi
        eq4 = x**2*L0(L0(k)) + (2*x*h + 6*k)*L0(k) + 4*k**3/x**2 + 2*x*L0(psi) + (6*P + 2*x*h.diff(x))*psi
        cz(-(L0(Hn) + 4*k*Hn/x**2 + 2/x*mn) - eq4, "eq4")
        # Integration of (3): verify derivative recovers RHS in all 3 cases
        Aw, Bw, Cw, Dw, Ew, Fw, Pk = sp.symbols("Aw Bw Cw Dw Ew Fw Pk", nonzero=True)
        rhs3 = -2*Pk*(Aw+Bw*x)**2 - x*(Aw+Bw*x)*(Cw+Dw*x) + (Ew+Fw*x)*(Aw+Bw*x)/x**3
        cz(sp.expand(rhs3*x).coeff(x, 0) - Bw*Fw, "eq3_log_coeff")
        cz(sp.diff(Bw*Fw*sp.log(x), x) - Bw*Fw/x, "eq3_log_int")
        # Check A=0 case exponents and B=0 case (D=0) exponents
        rhs3_A0 = rhs3.subs(Aw, 0)
        int_A0 = sp.integrate(rhs3_A0, x)
        cz(sp.diff(int_A0, x) - rhs3_A0, "eq3_A0_int")
        cz(int_A0.coeff(sp.log(x)) - Bw*Fw, "eq3_A0_log")
        rhs3_B0 = rhs3.subs({Bw: 0, Dw: 0})
        int_B0 = sp.integrate(rhs3_B0, x)
        cz(sp.diff(int_B0, x) - rhs3_B0, "eq3_B0_int")
        req(int_B0.coeff(sp.log(x)) == 0, "eq3_B0_nolog")
        # Cubic monomial and nonzero pole formula
        p, Cv, xs, ms, u = sp.symbols("p Cv xs ms u", positive=True)
        hv = Cv*x**p; kv = (x**2*hv.diff(x)-x*hv)/2; Rv = x**4*(hv.diff(x)+hv/x)
        Lv = lambda e: hv*e.diff(x); pv = x**2*Lv(hv) + Rv*hv/x**2
        c6 = x**2*Lv(Lv(kv)) + (2*x*hv+6*kv)*Lv(kv) + 4*kv**3/x**2 + 2*x*Lv(pv) + 2*x*hv.diff(x)*pv
        cz(c6 - (p+1)*(p+2)*(3*p+1)*Cv**3*x**(3*p+1), "cubic")
        req(((-4+1)*(-4+2)*(3*(-4)+1) == -66) and ((-3+1)*(-3+2)*(3*(-3)+1) == -16), "p_neg")
        hp = Cv*u**(-ms); kp = -ms*xs**2*hp/(2*u); Lkp = hp*kp.diff(u); LLkp = hp*Lkp.diff(u)
        lead_p = sp.simplify((xs**2*LLkp + 6*kp*Lkp + 4*kp**3/xs**2)*u**(3*ms+3))
        cz(lead_p + xs**4*Cv**3*(ms*(ms+1)**2 + sp.Rational(3,2)*ms**2*(ms+1) + ms**3/2), "pole")
        # Derivation of (7)
        l, m, n, D, tc, zc, Ic, Jc, Kc, Lc, Yc = [sp.Function(s)(r) for s in "lmnDtzIJKLY"]
        U1, U2, V1, V2 = [sp.Function(s)(r) for s in ("U1", "U2", "V1", "V2")]
        hL = l*x**(-2) + m*x**(-1) + n
        RL = D*x**3 - l*x
        TL = tc + zc*x - Ic*x**2 - Jc*x**3 - Kc*x**4 - Lc*x**5
        dq1 = sp.expand(V1*TL + x**4*(U1.diff(r,2) + x*V1.diff(r,2)) + RL*(U1.diff(r) + x*V1.diff(r)) + 2*x**4*hL*V1.diff(r))
        cz(dq1.coeff(x, 2) - (-V1*Ic + l*V1.diff(r)), "eq7_I")
        cz(dq1.coeff(x, 3) - (-V1*Jc + D*U1.diff(r) + 2*m*V1.diff(r)), "eq7_J")
        cz(dq1.coeff(x, 4) - (-V1*Kc + U1.diff(r,2) + (D + 2*n)*V1.diff(r)), "eq7_K")
        cz(dq1.coeff(x, 5) - (-V1*Lc + V1.diff(r,2)), "eq7_L")
        cz((dq1.coeff(x, 0) + dq1.coeff(x, 1)*x) - (V1*(tc + zc*x) - l*x*U1.diff(r)), "eq7_aff")
        # Laurent coefficients of (4)
        def lc(lv, mv, nv, Dv, tv, zv, Iv, Jv, Kv, Lv_):
            Pv = (Dv - nv)/2; hL_ = lv*x**(-2) + mv*x**(-1) + nv
            kL = Pv*x + (x**2*hL_.diff(x) - x*hL_)/2; RL_ = 2*Pv*x**3 + x**4*(hL_.diff(x)+hL_/x)
            TL_ = tv + zv*x - Iv*x**2 - Jv*x**3 - Kv*x**4 - Lv_*x**5
            LL = lambda e: e.diff(r) + hL_*e.diff(x)
            psiL = x**2*LL(hL_) + (RL_*hL_ - TL_)/x**2
            ex = sp.expand(x**2*LL(LL(kL)) + (2*x*hL_+6*kL)*LL(kL) + 4*kL**3/x**2 + 2*x*LL(psiL) + (6*Pv+2*x*hL_.diff(x))*psiL)
            return {e: sp.simplify(ex.coeff(x, e)) for e in range(-4, 5)}
        c0 = lc(0, m, n, D, tc, zc, 0, Jc, Kc, Lc)
        cz(c0[-3] - 6*m*tc, "c0-3")
        cz(c0[-2] - (-3*D*tc + 4*m*zc + 7*n*tc), "c0-2")
        cz(c0[-1] - (-sp.Rational(3,2)*D*m**2 - 3*D*zc + 5*n*zc - 2*tc.diff(r)), "c0-1")
        cz(c0[0] - (sp.Rational(3,2)*D*(D-n)*m - 2*zc.diff(r)), "c00")
        c1 = lc(l, m, n, 0, tc, zc, l.diff(r), 2*m*Yc, 2*n*Yc, Lc)
        cz(c1[-4] - (2*l**2*m + 8*l*tc), "c1-4")
        cz(c1[-3] - (sp.Rational(3,2)*l**2*n + sp.Rational(3,2)*l*m**2 + 6*l*zc + 6*m*tc), "c1-3")
        c2 = lc(l, m, n, 0, -l*m/4, -l*n/4, l.diff(r), 2*m*Yc, 2*n*Yc, Lc)
        cz(c2[-2] - (-5*l*l.diff(r) - l*m*n/4), "c2-2")
        cz(c2[-1] - (-4*Yc*l*m - l*m.diff(r) - l*n**2/4 - sp.Rational(5,2)*l.diff(r)*m), "c2-1")
        cz(c2[0] - (l*n.diff(r) - sp.Rational(7,2)*l.diff(r)*n), "c20")
        cz(c2[4] - 2*Lc.diff(r), "c24")
        # D1 FIX: Exact ODE elimination using omega = n^3 / (80 l)
        lv_f, mv_f, nv_f = sp.Function("lv")(r), sp.Function("mv")(r), sp.Function("nv")(r)
        Y_sub = lv_f.diff(r)/lv_f
        # Substitute m', n' into (-m n / 20)', then eliminate l' = -m n / 20
        lpp = sp.diff(-mv_f*nv_f/20, r).subs({
            mv_f.diff(r): -sp.Rational(13, 2)*Y_sub*mv_f - nv_f**2/4,
            nv_f.diff(r): sp.Rational(7, 2)*Y_sub*nv_f,
        })
        omega = nv_f**3/(80*lv_f)
        cz((lpp - (-3*Y_sub**2 + omega)*lv_f).subs(lv_f.diff(r), -mv_f*nv_f/20), "d1_lpp")
        # Check Y' = -4 Y^2 + omega and omega' = (19/2) Y omega
        Yf, wf = sp.Function("Yf")(r), sp.Function("wf")(r)
        sub_Yw = {Yf.diff(r): -4*Yf**2 + wf, wf.diff(r): sp.Rational(19, 2)*Yf*wf}
        Lam = -3*Yf**2 + wf
        cz(sp.diff(Lam, r).subs(sub_Yw) - Yf*(24*Yf**2 + sp.Rational(7, 2)*wf), "d1_Lamp")
        w_rel = -sp.Rational(48, 7)*Yf**2
        lhs_wp = sp.diff(w_rel, r).subs(sub_Yw).subs(wf, w_rel)
        rhs_wp = (sp.Rational(19, 2)*Yf*wf).subs(wf, w_rel)
        cz(lhs_wp - sp.Rational(7296, 49)*Yf**3, "d1_lhs_wp")
        cz(rhs_wp - (-sp.Rational(456, 7)*Yf**3), "d1_rhs_wp")
        cz((lhs_wp - rhs_wp) - sp.Rational(10488, 49)*Yf**3, "d1_contra")
        # Check H_n value at constant (l, m), n=D=P=0
        lc0, mc0 = sp.symbols("lc0 mc0", real=True, nonzero=True)
        h_fin = lc0*x**(-2) + mc0*x**(-1)
        k_fin = (x**2*h_fin.diff(x) - x*h_fin)/2
        R_fin = -lc0*x; T_fin = -lc0*mc0/4
        psi_fin = x**2*h_fin*h_fin.diff(x) + (R_fin*h_fin - T_fin)/x**2
        Hn_fin = -x**2*h_fin*k_fin.diff(x) - k_fin**2 - x*psi_fin
        cz(Hn_fin - (-sp.Rational(3, 4)*lc0*(lc0 + mc0*x)/x**2), "Hn_fin")
        # Check homothety constants normalizing (l_c, m_c) -> (1, -1)
        for sgn_l in (1, -1):
            lv_p, mv_p = sp.symbols("lv_p mv_p", positive=True)
            lv_s = sgn_l*lv_p; mv_s = -sgn_l*mv_p
            Bv = mv_p; Av = sgn_l*Bv**3/lv_s**2; Sv = Bv/lv_p
            cz((Av/(Bv*Sv**2))**2 - 1, "hom_w")
            cz(Av*lv_s/(Bv**2*Sv) - 1, "hom_Dr")
            cz(Sv*(-lv_s*mv_s/4)/Bv**2 - sp.Rational(1,4), "hom_Dx")
            cz(Av*mv_s/(Bv**2*Sv**2) + 1, "hom_dot")
        closed.append("eq4_and_laurent_v4")
    return closed

print(json.dumps({"closed": close_cases()}))
