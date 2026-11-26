"""
Map the exact upper reach & Pareto frontier (c_UC, box_count, min_margin) of the
Greedy-Ordering + A-Frozen Union-Closed Fiber + Martingale Second-Moment framework:
  Part 1: Exact ceiling & Pareto table for Milestone 1's ALREADY-VERIFIED ell0 = 1409/2000.
  Part 2: Sweep re-tuned ell in [0.65, 1.00] (plus 2-protocol Ex5(ell1)+Ex5(ell2)) to find
          the exact ceiling of the (INEQ A + INEQ B) 2D pointwise reduction.
  Part 3: Compare against the unrelaxed Greedy + A-Frozen Fiber martingale ceiling (both
          for ell0 = 1409/2000 and for optimal ell).
"""
import math
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

from cert_03830_blueprint import (
    M0, ELL0, TAU0, IV, iv_frac, exp_iv, G_iv, Gp_iv, W0_iv, W0p_iv, rd_down, rd_up
)

M0_F = float(M0)

def H_vec(x):
    """Underflow-safe natural-log binary entropy on [0, 1]."""
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = (x > 0.0) & (x < 1.0)
    xm = x[m]
    # Use log1p(-xm) for accuracy near 0 and near 1
    out[m] = -(xm * np.log(xm) + (1.0 - xm) * np.log1p(-xm))
    return out

def psi_vec(x, ell):
    tau = ell * ell
    g = x * x * (1.0 + tau * (1.0 - x) ** 2)
    return np.sqrt(np.maximum(0.0, H_vec(g)))

def build_grid():
    """Dense underflow-safe grid on (0, 1] emphasizing critical regions near 0, 0.5-0.8, 1."""
    g1 = np.geomspace(1e-10, 0.05, 35)
    g2 = np.linspace(0.05, 0.995, 115)
    g3 = 1.0 - np.geomspace(1e-6, 0.005, 15)
    u = np.unique(np.concatenate([g1, g2, g3]))
    U, V = np.meshgrid(u, u, indexing="ij")
    mask = U <= V
    us, vs = U[mask], V[mask]
    return us, vs

US, VS = build_grid()
UV = US * VS
HU = H_vec(US)
HV = H_vec(VS)
HUV = H_vec(UV)
SUM_H = US * HV + VS * HU
DIF_H = np.abs(US * HV - VS * HU)
DENOM = np.maximum(1e-18, 2.0 * US * VS)  # normalize to G-scale (~F_A, F_B) for fair comparison!

def eval_min_AB(m, w0, s_star, mu, lam, ell, m0=M0_F):
    """Return (min_FA, min_FB) on G-scale (divided by 2*m*u*v) over the dense grid."""
    w4 = 1.0 - w0
    pu = psi_vec(US, ell)
    pv = psi_vec(VS, ell)
    lhs_core = 2.0 * m * (w0 * HUV + w4 * pu * pv)
    # INEQ A: lhs_core + mu*u*v*(u+v-2*s_*) - (uH(v)+vH(u)) >= 0
    resA = lhs_core + mu * UV * (US + VS - 2.0 * s_star) - SUM_H
    # INEQ B: lhs_core - (1 - lam*(s_* - m0))*SUM_H - lam*DIF_H >= 0
    resB = lhs_core - (1.0 - lam * (s_star - m0)) * SUM_H - lam * DIF_H
    # Normalize by 2*m*u*v to match F_A, F_B in log coordinates!
    # Also check exact boundary u -> 1 (V = 1, U < 1):
    # At v=1: B requires 2*m*w0 >= 1 + lam*(1 + m0 - s_*)
    c_hi_gap = w0 - (1.0 + lam * (1.0 + m0 - s_star)) / (2.0 * m)
    norm = 2.0 * m * UV
    fA = np.min(resA / norm)
    fB = min(np.min(resB / norm), c_hi_gap)
    return float(fA), float(fB)

def max_margin_for_m_ell(m, ell, m0=M0_F, x0=None):
    """Maximize min(F_A, F_B) over (w0, s_star, mu, lam) for fixed (m, ell)."""
    pu = psi_vec(US, ell)
    pv = psi_vec(VS, ell)
    norm = 2.0 * m * UV

    # Precompute arrays independent of params!
    T_ind = HUV / UV
    T_ex5 = (pu * pv) / UV
    T_sum = SUM_H / norm
    T_dif = DIF_H / norm
    T_u_v = (US + VS) / (2.0 * m)
    T_1 = 1.0 / m

    def obj(p):
        w0, s_star, mu, lam = p
        if not (0.75 < w0 < 0.90 and 0.55 < s_star < 0.85 and 0.0 <= mu < 0.15 and 0.0 <= lam < 0.08):
            return 1.0
        w4 = 1.0 - w0
        core = w0 * T_ind + w4 * T_ex5
        fA = np.min(core + mu * (T_u_v - s_star * T_1) - T_sum)
        c_hi_gap = w0 - (1.0 + lam * (1.0 + m0 - s_star)) / (2.0 * m)
        fB = min(np.min(core - (1.0 - lam * (s_star - m0)) * T_sum - lam * T_dif), c_hi_gap)
        return -min(fA, fB)

    if x0 is None:
        x0 = [0.8178, 0.6627, 0.0185, 0.00954]
    res = minimize(obj, x0, method="Nelder-Mead",
                   options={"xatol": 1e-7, "fatol": 1e-8, "maxiter": 4000})
    w0, s_star, mu, lam = res.x
    fA, fB = eval_min_AB(m, w0, s_star, mu, lam, ell, m0)
    return min(fA, fB), fA, fB, (w0, s_star, mu, lam)

def find_max_c(ell, m0=M0_F):
    """Binary search maximum c = 1 - m where min(F_A, F_B) > 0."""
    lo_c, hi_c = 0.38295, 0.38325
    best_p = [0.8178, 0.6627, 0.0185, 0.00954]
    # Check upper bound
    mg, _, _, p = max_margin_for_m_ell(1.0 - hi_c, ell, m0, best_p)
    while mg > 0:
        lo_c = hi_c
        hi_c += 0.0002
        best_p = list(p)
        mg, _, _, p = max_margin_for_m_ell(1.0 - hi_c, ell, m0, best_p)
    for _ in range(18):
        mid = 0.5 * (lo_c + hi_c)
        mg, _, _, p = max_margin_for_m_ell(1.0 - mid, ell, m0, best_p)
        if mg > 0:
            lo_c = mid
            best_p = list(p)
        else:
            hi_c = mid
    return lo_c, best_p

def count_boxes_for_ell0(m_frac, w0_f, s_f, mu_f, lam_f, gamma_f, max_boxes=12000):
    """Run exact outward-rounded full-rectangle [1/2048, 25] x [0, 23/25] verifier for ell0=1409/2000."""
    w4_f = 1 - w0_f
    c_A = (1 + gamma_f) / (2 * m_frac)
    c_hi = (1 + gamma_f + lam_f * (1 + M0 - s_f)) / (2 * m_frac)
    c_lo = (1 + gamma_f - lam_f * (1 + s_f - M0)) / (2 * m_frac)
    if not (w0_f > c_hi > c_A > c_lo > 0):
        return False, -1, -1, 0.0, 0.0
    w0_iv, w4_iv = iv_frac(w0_f), iv_frac(w4_f)
    cA_iv, chi_iv, clo_iv = iv_frac(c_A), iv_frac(c_hi), iv_frac(c_lo)
    mu2m_iv, twos_iv, tau_iv = iv_frac(mu_f / (2 * m_frac)), iv_frac(2 * s_f), iv_frac(TAU0)

    def eval_box(mode, t_iv, xi_iv):
        op, om = IV(1.0) + xi_iv, IV(1.0) - xi_iv
        s_iv, sig_iv = t_iv * op, t_iv * om
        G2t, Gs, Gsig = G_iv(IV(2.0) * t_iv), G_iv(s_iv), G_iv(sig_iv)
        Ws, Wsig = W0_iv(s_iv), W0_iv(sig_iv)
        pw = w4_iv * (Ws * Wsig).sqrt()
        if mode == "A":
            return w0_iv * G2t + pw - cA_iv * (Gs + Gsig) + mu2m_iv * (exp_iv(-s_iv) + exp_iv(-sig_iv) - twos_iv)
        return w0_iv * G2t + pw - chi_iv * Gs - clo_iv * Gsig

    def eval_derivs(mode, t_iv, xi_iv):
        op, om = IV(1.0) + xi_iv, IV(1.0) - xi_iv
        s_iv, sig_iv = t_iv * op, t_iv * om
        Gp2t, Gps, Gpsig = Gp_iv(IV(2.0) * t_iv), Gp_iv(s_iv), Gp_iv(sig_iv)
        Ws, Wsig = W0_iv(s_iv), W0_iv(sig_iv)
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
        return False, nA, -1, mA, 0.0
    okB, nB, mB = run_mode("B")
    return okB, nA, nB, mA, mB

def max_margin_2prot(m, ell1, ell2, m0=M0_F):
    """Test 2-protocol mixture w0*Indep + w1*Ex5(ell1) + w2*Ex5(ell2)."""
    p1u, p1v = psi_vec(US, ell1), psi_vec(VS, ell1)
    p2u, p2v = psi_vec(US, ell2), psi_vec(VS, ell2)
    norm = 2.0 * m * UV
    T_ind = HUV / UV
    T_1 = (p1u * p1v) / UV
    T_2 = (p2u * p2v) / UV
    T_sum = SUM_H / norm
    T_dif = DIF_H / norm
    T_uv = (US + VS) / (2.0 * m)
    T_c = 1.0 / m

    def obj(p):
        w0, w1, s_star, mu, lam = p
        w2 = 1.0 - w0 - w1
        if not (0.75 < w0 < 0.90 and w1 >= 0 and w2 >= 0 and 0.55 < s_star < 0.85 and 0 <= mu < 0.15 and 0 <= lam < 0.08):
            return 1.0
        core = w0 * T_ind + w1 * T_1 + w2 * T_2
        fA = np.min(core + mu * (T_uv - s_star * T_c) - T_sum)
        c_hi_gap = w0 - (1.0 + lam * (1.0 + m0 - s_star)) / (2.0 * m)
        fB = min(np.min(core - (1.0 - lam * (s_star - m0)) * T_sum - lam * T_dif), c_hi_gap)
        return -min(fA, fB)

    res = minimize(obj, [0.818, 0.10, 0.663, 0.019, 0.0096], method="Nelder-Mead",
                   options={"xatol": 1e-7, "fatol": 1e-8, "maxiter": 5000})
    return -res.fun, res.x

if __name__ == "__main__":
    print("=" * 88)
    print("PART 1: EXACT CEILING & PARETO FRONTIER FOR MILESTONE 1 PROFILE (ell0 = 1409/2000)")
    print("=" * 88)
    c_max_ell0, p_max = find_max_c(float(ELL0))
    print(f"Exact 2D (INEQ A + INEQ B) ceiling for ell0 = 1409/2000: c_max = {c_max_ell0:.8f}")
    print(f"  At ceiling: w0={p_max[0]:.6f}, s_*={p_max[1]:.6f}, mu={p_max[2]:.6f}, lam={p_max[3]:.6f}\n")

    print("Pareto Frontier (outward-rounded FULL [1/2048, 25] x [0, 23/25], ell0 = 1409/2000):")
    print(f"{'c_UC':>10s} | {'gamma':>8s} | {'min_FA':>10s} | {'min_FB':>10s} | {'A boxes':>8s} | {'B boxes':>8s} | {'Total':>8s} | {'OK':>5s}")
    print("-" * 88)
    for c_str, m_frac, gam_frac in [
        ("0.38295", Fraction(61705, 100000), Fraction(1, 50000)),
        ("0.38300", Fraction(61700, 100000), Fraction(1, 100000)),
        ("0.38301", Fraction(61699, 100000), Fraction(1, 100000)),
        ("0.38302", Fraction(61698, 100000), Fraction(1, 200000)),
        ("0.38303", Fraction(61697, 100000), Fraction(1, 500000)),
        ("0.38304", Fraction(61696, 100000), Fraction(1, 1000000)),
    ]:
        mg, fA, fB, (w0, s_star, mu, lam) = max_margin_for_m_ell(float(m_frac), float(ELL0))
        # Round to clean rationals (denom 100000)
        w0_f = Fraction(round(w0 * 100000), 100000)
        s_f = Fraction(round(s_star * 10000), 10000)
        mu_f = Fraction(round(mu * 10000), 10000)
        lam_f = Fraction(round(lam * 100000), 100000)
        ok, nA, nB, mA, mB = count_boxes_for_ell0(m_frac, w0_f, s_f, mu_f, lam_f, gam_frac, max_boxes=15000)
        tot = (nA + nB) if ok else -1
        print(f"{c_str:>10s} | {float(gam_frac):8.1e} | {mA:+10.3e} | {mB:+10.3e} | {nA:8d} | {nB:8d} | {tot:8d} | {str(ok):>5s}")

    print("\n" + "=" * 88)
    print("PART 2: RE-TUNED ell SWEEP FOR (INEQ A + INEQ B) [single Ex5(ell), with m0 = 0.61711475]")
    print("=" * 88)
    print(f"{'ell':>7s} | {'c_max':>11s} | {'margin@0.3830':>13s} | {'w0*':>8s} | {'s_*':>8s} | {'mu*':>8s} | {'lam*':>8s}")
    print("-" * 88)
    for ell in [0.65, 0.7045, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
        c_max, p = find_max_c(ell)
        mg0, _, _, _ = max_margin_for_m_ell(0.6170, ell, M0_F, p)
        print(f"{ell:7.4f} | {c_max:11.8f} | {mg0:+13.6e} | {p[0]:8.5f} | {p[1]:8.5f} | {p[2]:8.5f} | {p[3]:8.5f}")

    print("\n" + "=" * 88)
    print("PART 3: 2-PROTOCOL MIXTURE (Indep + Ex5(ell1) + Ex5(ell2)) AT c = 0.38305..0.38315")
    print("=" * 88)
    for ell1, ell2 in [(0.7045, 1.00), (0.60, 0.95), (0.75, 1.00)]:
        lo, hi = 0.38300, 0.38325
        for _ in range(14):
            mid = 0.5 * (lo + hi)
            mg, xp = max_margin_2prot(1.0 - mid, ell1, ell2)
            if mg > 0:
                lo = mid
            else:
                hi = mid
        mg_lo, xp = max_margin_2prot(1.0 - lo, ell1, ell2)
        print(f"  Ex5({ell1:.4f}) + Ex5({ell2:.4f}): c_max = {lo:.8f} (w0={xp[0]:.5f}, w1={xp[1]:.5f}, w2={1-xp[0]-xp[1]:.5f})")
