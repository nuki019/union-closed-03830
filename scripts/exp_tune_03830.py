"""
Tune exact rational parameters for Milestone 2 (c_UC >= 383/1000 = 0.3830, ell0 = 1409/2000)
to maximize margin and minimize total Lean 4 certificate boxes on the FULL rectangle
[1/2048, 25] x [0, 23/25] (NO tail pruning inside rectangle!), PLUS certify the 1D
auxiliary inequality G(24*v) >= 9*G(v) on [1/1000, 8] with outward-rounded intervals.
"""
import math
from fractions import Fraction
from cert_03830_blueprint import (
    M0, ELL0, TAU0, M_TARGET, IV, iv_frac, exp_iv, G_iv, Gp_iv, W0_iv, W0p_iv, rd_down, rd_up
)

def verify_G24_mid():
    """Outward-rounded MV check of G(24*v) - 9*G(v) > 0 on [1/1000, 8]."""
    stack = [(1.0 / 1000.0, 0.02), (0.02, 0.2), (0.2, 1.0), (1.0, 8.0)]
    boxes = 0
    min_c = 1e9
    while stack:
        a, b = stack.pop()
        v_iv = IV(a, b)
        val = G_iv(IV(24.0) * v_iv) - IV(9.0) * G_iv(v_iv)
        if val.lo > 0.0:
            boxes += 1
            if val.lo < min_c:
                min_c = val.lo
            continue
        c = 0.5 * (a + b)
        r = max(rd_up(c - a), rd_up(b - c))
        vc = G_iv(IV(24.0) * IV(c, c)) - IV(9.0) * G_iv(IV(c, c))
        df = IV(24.0) * Gp_iv(IV(24.0) * v_iv) - IV(9.0) * Gp_iv(v_iv)
        if rd_down(vc.lo - rd_up(df.abs_max() * r)) > 0.0:
            boxes += 1
            if vc.lo < min_c:
                min_c = vc.lo
            continue
        stack.append((a, c))
        stack.append((c, b))
    return boxes, min_c

def verify_full_rect(m, w0, w4, s_star, mu, lam, gamma, use_tail_prune=False):
    c_A = (1 + gamma) / (2 * m)
    c_hi = (1 + gamma + lam * (1 + M0 - s_star)) / (2 * m)
    c_lo = (1 + gamma - lam * (1 + s_star - M0)) / (2 * m)

    # Analytic precondition checks (exact Fraction!)
    a = w0 - c_A
    b = (mu / m) - a
    assert w0 > c_hi, f"w0 <= c_hi: {float(w0)} vs {float(c_hi)}"
    assert a > 0 and b > 3 * a and 3 * a > (mu / m) * s_star, "phi_A 5-line proof failed!"
    assert w4 * Fraction(24, 5) > c_A and w4 * Fraction(24, 5) > c_lo, "Case 1 failed!"

    w0_iv = iv_frac(w0)
    w4_iv = iv_frac(w4)
    cA_iv = iv_frac(c_A)
    chi_iv = iv_frac(c_hi)
    clo_iv = iv_frac(c_lo)
    mu2m_iv = iv_frac(mu / (2 * m))
    twos_iv = iv_frac(2 * s_star)
    tau_iv = iv_frac(TAU0)

    def eval_box(mode, t_iv, xi_iv):
        one_p_xi = IV(1.0) + xi_iv
        one_m_xi = IV(1.0) - xi_iv
        s_iv = t_iv * one_p_xi
        sig_iv = t_iv * one_m_xi
        G2t = G_iv(IV(2.0) * t_iv)
        Gs = G_iv(s_iv)
        Gsig = G_iv(sig_iv)
        Ws = W0_iv(s_iv)
        Wsig = W0_iv(sig_iv)
        prod_w = w4_iv * (Ws * Wsig).sqrt()
        if mode == "A":
            return w0_iv * G2t + prod_w - cA_iv * (Gs + Gsig) + mu2m_iv * (exp_iv(-s_iv) + exp_iv(-sig_iv) - twos_iv)
        return w0_iv * G2t + prod_w - chi_iv * Gs - clo_iv * Gsig

    def eval_derivs(mode, t_iv, xi_iv):
        one_p_xi = IV(1.0) + xi_iv
        one_m_xi = IV(1.0) - xi_iv
        s_iv = t_iv * one_p_xi
        sig_iv = t_iv * one_m_xi
        Gp2t = Gp_iv(IV(2.0) * t_iv)
        Gps = Gp_iv(s_iv)
        Gpsig = Gp_iv(sig_iv)
        Ws = W0_iv(s_iv)
        Wsig = W0_iv(sig_iv)
        Wps = W0p_iv(s_iv, tau_iv)
        Wpsig = W0p_iv(sig_iv, tau_iv)
        denom_w = IV(2.0) * (Ws * Wsig).sqrt()
        dW_dt = (one_p_xi * Wps * Wsig + one_m_xi * Ws * Wpsig) / denom_w
        dW_dxi = t_iv * (Wps * Wsig - Ws * Wpsig) / denom_w
        if mode == "A":
            exs = exp_iv(-s_iv)
            exsig = exp_iv(-sig_iv)
            df_dt = (IV(2.0) * w0_iv * Gp2t + w4_iv * dW_dt
                     - cA_iv * (one_p_xi * Gps + one_m_xi * Gpsig)
                     - mu2m_iv * (one_p_xi * exs + one_m_xi * exsig))
            df_dxi = (w4_iv * dW_dxi
                      - cA_iv * t_iv * (Gps - Gpsig)
                      - mu2m_iv * t_iv * (exs - exsig))
        else:
            df_dt = (IV(2.0) * w0_iv * Gp2t + w4_iv * dW_dt
                     - chi_iv * one_p_xi * Gps - clo_iv * one_m_xi * Gpsig)
            df_dxi = (w4_iv * dW_dxi
                      - chi_iv * t_iv * Gps + clo_iv * t_iv * Gpsig)
        return df_dt, df_dxi

    def run_mode(mode):
        t_knots = [2.0**-11, 0.005, 0.02, 0.08, 0.20, 0.35, 0.55, 1.0, 2.0, 4.0, 10.0, 25.0]
        stack = [(t_knots[i], t_knots[i+1], 0.0, 23.0 / 25.0) for i in range(len(t_knots) - 1)]
        n_dir = n_mv = n_tail = 0
        min_c = 1e9
        while stack:
            t0, t1, x0, x1 = stack.pop()
            t_iv = IV(t0, t1)
            xi_iv = IV(x0, x1)
            if use_tail_prune:
                sig_lo = rd_down(t0 * rd_down(1.0 - x1))
                s_hi = rd_up(t1 * rd_up(1.0 + x1))
                s_lo = rd_down(t0 * rd_down(1.0 + x0))
                sig_hi = rd_up(t1 * rd_up(1.0 - x0))
                if sig_lo >= 2.0 or s_hi <= 2.0**-10 or G_iv(IV(s_lo, s_lo)).lo >= rd_up(9.0 * G_iv(IV(sig_hi, sig_hi)).hi):
                    n_tail += 1; continue
            if eval_box(mode, t_iv, xi_iv).lo > 0.0:
                n_dir += 1; continue
            tc = 0.5 * (t0 + t1)
            xc = 0.5 * (x0 + x1)
            rt = max(rd_up(tc - t0), rd_up(t1 - tc))
            rx = max(rd_up(xc - x0), rd_up(x1 - xc))
            vc = eval_box(mode, IV(tc, tc), IV(xc, xc))
            if vc.lo < min_c:
                min_c = vc.lo
            if vc.hi <= 0.0:
                return False, 0, min_c
            df_dt, df_dxi = eval_derivs(mode, t_iv, xi_iv)
            err_t = rd_up(df_dt.abs_max() * rt)
            err_x = rd_up(df_dxi.abs_max() * rx)
            if rd_down(vc.lo - rd_up(err_t + err_x)) > 0.0:
                n_mv += 1; continue
            if n_dir + n_mv + n_tail + len(stack) > 15000:
                return False, -1, min_c
            if err_t >= err_x:
                stack.append((t0, tc, x0, x1)); stack.append((tc, t1, x0, x1))
            else:
                stack.append((t0, t1, x0, xc)); stack.append((t0, t1, xc, x1))
        return True, n_dir + n_mv + n_tail, min_c

    okA, nA, mA = run_mode("A")
    okB, nB, mB = run_mode("B")
    return okA and okB, nA, mA, nB, mB

if __name__ == "__main__":
    n1d, m1d = verify_G24_mid()
    print(f"1D Cert G(24*v) >= 9*G(v) on [1/1000, 8]: VERIFIED in {n1d} intervals! (min_lb = {m1d:+.6e})\n")

    configs = [
        ("gamma=1/50000 (no prune)", Fraction(4089, 5000), Fraction(6627, 10000), Fraction(37, 2000), Fraction(953, 100000), Fraction(1, 50000), False),
        ("gamma=1/100000 (no prune)", Fraction(4089, 5000), Fraction(6627, 10000), Fraction(37, 2000), Fraction(953, 100000), Fraction(1, 100000), False),
        ("gamma=1/100000 tuned (no prune)", Fraction(8178, 10000), Fraction(6627, 10000), Fraction(185, 10000), Fraction(954, 100000), Fraction(1, 100000), False),
        ("gamma=1/200000 tuned (no prune)", Fraction(8178, 10000), Fraction(6627, 10000), Fraction(185, 10000), Fraction(954, 100000), Fraction(1, 200000), False),
        ("c=0.38301 test (m=61699/100000)", Fraction(8178, 10000), Fraction(6627, 10000), Fraction(185, 10000), Fraction(954, 100000), Fraction(1, 200000), False),
    ]
    for name, w0, s_star, mu, lam, gamma, prune in configs:
        m = Fraction(61699, 100000) if "0.38301" in name else M_TARGET
        try:
            ok, nA, mA, nB, mB = verify_full_rect(m, w0, 1 - w0, s_star, mu, lam, gamma, use_tail_prune=prune)
            print(f"{name:34s}: ok={str(ok):5s} | A={nA:5d} (min={mA:+.2e}) | B={nB:5d} (min={mB:+.2e}) | total={nA+nB:5d}")
        except AssertionError as e:
            print(f"{name:34s}: PRECONDITION FAILED: {e}")
