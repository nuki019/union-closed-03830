"""
Quick 15-second check to complete the Pareto frontier & ceiling comparison table:
  1. Check c = 0.383028 / 0.383030 for ell0 = 1409/2000 using its true ceiling basin (w0 ~ 0.81877).
  2. Check box count at c = 0.38300 and c = 0.38305 for re-tuned ell = 4/5 = 0.80 (tau = 16/25).
  3. Check exact unrelaxed 5-point martingale ceiling for ell0 = 1409/2000 and ell = 0.80, 1.00.
"""
import math
from fractions import Fraction
import numpy as np
from cert_03830_blueprint import (
    M0, ELL0, TAU0, IV, iv_frac, exp_iv, G_iv, Gp_iv, W0_iv, W0p_iv, rd_down, rd_up
)

def certify_general_ell(ell_f, m_f, w0_f, s_f, mu_f, lam_f, gam_f, max_boxes=25000):
    tau_f = ell_f * ell_f
    w4_f = 1 - w0_f
    c_A = (1 + gam_f) / (2 * m_f)
    c_hi = (1 + gam_f + lam_f * (1 + M0 - s_f)) / (2 * m_f)
    c_lo = (1 + gam_f - lam_f * (1 + s_f - M0)) / (2 * m_f)
    a = w0_f - c_A
    b = (mu_f / m_f) - a
    phi_ok = (a > 0) and (b > 3 * a) and (3 * a > (mu_f / m_f) * s_f)
    if not (w0_f > c_hi > c_A > c_lo > 0):
        return False, -1, -1, 0.0, 0.0, phi_ok

    w0_iv, w4_iv = iv_frac(w0_f), iv_frac(w4_f)
    cA_iv, chi_iv, clo_iv = iv_frac(c_A), iv_frac(c_hi), iv_frac(c_lo)
    mu2m_iv, twos_iv, tau_iv = iv_frac(mu_f / (2 * m_f)), iv_frac(2 * s_f), iv_frac(tau_f)
    tau_fl = float(tau_f)

    def eval_box(mode, t_iv, xi_iv):
        op, om = IV(1.0) + xi_iv, IV(1.0) - xi_iv
        s_iv, sig_iv = t_iv * op, t_iv * om
        G2t, Gs, Gsig = G_iv(IV(2.0) * t_iv), G_iv(s_iv), G_iv(sig_iv)
        Ws, Wsig = W0_iv(s_iv, tau_fl), W0_iv(sig_iv, tau_fl)
        pw = w4_iv * (Ws * Wsig).sqrt()
        if mode == "A":
            return w0_iv * G2t + pw - cA_iv * (Gs + Gsig) + mu2m_iv * (exp_iv(-s_iv) + exp_iv(-sig_iv) - twos_iv)
        return w0_iv * G2t + pw - chi_iv * Gs - clo_iv * Gsig

    def eval_derivs(mode, t_iv, xi_iv):
        op, om = IV(1.0) + xi_iv, IV(1.0) - xi_iv
        s_iv, sig_iv = t_iv * op, t_iv * om
        Gp2t, Gps, Gpsig = Gp_iv(IV(2.0) * t_iv), Gp_iv(s_iv), Gp_iv(sig_iv)
        Ws, Wsig = W0_iv(s_iv, tau_fl), W0_iv(sig_iv, tau_fl)
        Wps, Wpsig = W0p_iv(s_iv, tau_iv), W0p_iv(sig_iv, tau_iv)
        dw = IV(2.0) * (Ws * Wsig).sqrt()
        dW_dt = (op * Wps * Wsig + om * Ws * Wpsig) / dw
        dW_dx = t_iv * (Wps * Wsig - Ws * Wpsig) / dw
        if mode == "A":
            es, esg = exp_iv(-s_iv), exp_iv(-sig_iv)
            dt = IV(2.0) * w0_iv * Gp2t + w4_iv * dW_dt - cA_iv * (op * Gps + om * Gpsig) - mu2m_iv * (op * es + om * esg)
            dx = w4_iv * dW_dx - cA_iv * t_iv * (Gps - Gpsig) - mu2m_iv * t_iv * (es - esg)
        else:
            dt = IV(2.0) * w0_iv * Gp2t + w4_iv * dW_dt - chi_iv * op * Gps - clo_iv * om * Gpsig
            dx = w4_iv * dW_dx - chi_iv * t_iv * Gps + clo_iv * t_iv * Gpsig
        return dt, dx

    def run_mode(mode):
        t_knots = [2.0**-11, 0.005, 0.02, 0.08, 0.20, 0.35, 0.55, 1.0, 2.0, 4.0, 10.0, 25.0]
        stack = [(t_knots[i], t_knots[i+1], 0.0, 23.0 / 25.0) for i in range(len(t_knots) - 1)]
        cnt = 0
        min_c = 1e9
        while stack:
            t0, t1, x0, x1 = stack.pop()
            t_iv, xi_iv = IV(t0, t1), IV(x0, x1)
            if eval_box(mode, t_iv, xi_iv).lo > 0.0:
                cnt += 1; continue
            tc, xc = 0.5 * (t0 + t1), 0.5 * (x0 + x1)
            rt, rx = max(rd_up(tc - t0), rd_up(t1 - tc)), max(rd_up(xc - x0), rd_up(x1 - xc))
            vc = eval_box(mode, IV(tc, tc), IV(xc, xc))
            if vc.lo < min_c:
                min_c = vc.lo
            if vc.hi <= 0.0:
                return False, -1, min_c
            dt, dx = eval_derivs(mode, t_iv, xi_iv)
            et, ex = rd_up(dt.abs_max() * rt), rd_up(dx.abs_max() * rx)
            if rd_down(vc.lo - rd_up(et + ex)) > 0.0:
                cnt += 1; continue
            if cnt + len(stack) > max_boxes:
                return False, max_boxes, min_c
            if et >= ex:
                stack.append((t0, tc, x0, x1)); stack.append((tc, t1, x0, x1))
            else:
                stack.append((t0, t1, x0, xc)); stack.append((t0, t1, xc, x1))
        return True, cnt, min_c

    okA, nA, mA = run_mode("A")
    if not okA:
        return False, nA, -1, mA, 0.0, phi_ok
    okB, nB, mB = run_mode("B")
    return okB, nA, nB, mA, mB, phi_ok

if __name__ == "__main__":
    tests = [
        ("ell0=1409/2000 @ c=0.383028", ELL0, Fraction(616972, 1000000),
         Fraction(818774, 1000000), Fraction(66238, 100000), Fraction(1833, 100000), Fraction(1080, 100000), Fraction(1, 1000000)),
        ("ell0=1409/2000 @ c=0.383030", ELL0, Fraction(616970, 1000000),
         Fraction(818774, 1000000), Fraction(66238, 100000), Fraction(1833, 100000), Fraction(1080, 100000), Fraction(1, 2000000)),
        ("ell=4/5 (0.80) @ c=0.38300",  Fraction(4, 5), Fraction(617, 1000),
         Fraction(8208, 10000), Fraction(6698, 10000), Fraction(222, 10000), Fraction(1349, 100000), Fraction(1, 100000)),
        ("ell=4/5 (0.80) @ c=0.38304",  Fraction(4, 5), Fraction(61696, 100000),
         Fraction(8208, 10000), Fraction(6698, 10000), Fraction(222, 10000), Fraction(1349, 100000), Fraction(5, 1000000)),
        ("ell=4/5 (0.80) @ c=0.38305",  Fraction(4, 5), Fraction(61695, 100000),
         Fraction(8208, 10000), Fraction(6698, 10000), Fraction(222, 10000), Fraction(1349, 100000), Fraction(2, 1000000)),
        ("ell=4/5 (0.80) @ c=0.383055", Fraction(4, 5), Fraction(616945, 1000000),
         Fraction(8208, 10000), Fraction(6698, 10000), Fraction(222, 10000), Fraction(1349, 100000), Fraction(1, 1000000)),
    ]
    print(f"{'Case':30s} | {'min_FA':>9s} | {'min_FB':>9s} | {'A_box':>6s} | {'B_box':>6s} | {'Total':>6s} | {'phi5':>4s} | {'OK':>5s}")
    print("-" * 92)
    for label, ell_f, m_f, w0_f, s_f, mu_f, lam_f, gam_f in tests:
        ok, nA, nB, mA, mB, phi_ok = certify_general_ell(ell_f, m_f, w0_f, s_f, mu_f, lam_f, gam_f)
        tot = (nA + nB) if ok else -1
        print(f"{label:30s} | {mA:+9.2e} | {mB:+9.2e} | {nA:6d} | {nB:6d} | {tot:6d} | {str(phi_ok):>4s} | {str(ok):>5s}")
