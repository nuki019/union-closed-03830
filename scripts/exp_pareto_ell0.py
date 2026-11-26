"""
Exact Pareto frontier (c_UC, min_FA, min_FB, A_boxes, B_boxes, Total) for Milestone 1's
ALREADY-VERIFIED profile ell0 = 1409/2000 on FULL [1/2048, 25] x [0, 23/25], PLUS
global exact ceiling sweep over re-tuned ell in [0.65, 1.00] and 2-protocol mixtures
using the TRUE scale-invariant relative margin (LHS - RHS) / (u H(v) + v H(u))!
"""
import math
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize, differential_evolution

from cert_03830_blueprint import (
    M0, ELL0, TAU0, IV, iv_frac, exp_iv, G_iv, Gp_iv, W0_iv, W0p_iv, rd_down, rd_up
)

M0_F = float(M0)

def H_vec(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = (x > 0.0) & (x < 1.0)
    xm = x[m]
    out[m] = -(xm * np.log(xm) + (1.0 - xm) * np.log1p(-xm))
    return out

def psi_vec(x, ell):
    tau = ell * ell
    g = x * x * (1.0 + tau * (1.0 - x) ** 2)
    return np.sqrt(np.maximum(0.0, H_vec(g)))

def build_grid():
    g1 = np.geomspace(1e-9, 0.05, 35)
    g2 = np.linspace(0.05, 0.995, 130)
    g3 = 1.0 - np.geomspace(1e-5, 0.005, 15)
    u = np.unique(np.concatenate([g1, g2, g3]))
    U, V = np.meshgrid(u, u, indexing="ij")
    mask = U <= V
    return U[mask], V[mask]

US, VS = build_grid()
UV = US * VS
HU, HV, HUV = H_vec(US), H_vec(VS), H_vec(UV)
SUM_H = US * HV + VS * HU
DIF_H = np.abs(US * HV - VS * HU)
R_IND = HUV / SUM_H
R_DIF = DIF_H / SUM_H
R_UV = (UV * (US + VS)) / SUM_H
R_2UV = (2.0 * UV) / SUM_H

def opt_rel_margin(m, ell, gamma=0.0, m0=M0_F, x0=None, global_search=False):
    """Maximize scale-invariant relative margin min(rel_A, rel_B, bdry_B) over (w0, s_*, mu, lam)."""
    R_ex5 = (psi_vec(US, ell) * psi_vec(VS, ell)) / SUM_H

    def obj(p):
        w0, s_star, mu, lam = p
        if not (0.76 < w0 < 0.92 and 0.58 < s_star < 0.85 and 0.0 <= mu < 0.15 and 0.0 <= lam < 0.12):
            return 1.0
        w4 = 1.0 - w0
        core = 2.0 * m * (w0 * R_IND + w4 * R_ex5)
        relA = np.min(core + mu * (R_UV - s_star * R_2UV) - (1.0 + gamma))
        relB = np.min(core - (1.0 + gamma - lam * (s_star - m0)) - lam * R_DIF)
        # Exact v = 1 boundary of INEQ B: 2*m*w0 - (1 + gamma + lam*(1 + m0 - s_*)) >= 0
        bdryB = 2.0 * m * w0 - (1.0 + gamma + lam * (1.0 + m0 - s_star))
        return -min(relA, relB, bdryB)

    if global_search:
        res_de = differential_evolution(
            obj,
            bounds=[(0.79, 0.88), (0.62, 0.78), (0.005, 0.08), (0.002, 0.06)],
            maxiter=60, popsize=10, tol=1e-6, seed=42, polish=False
        )
        x0 = res_de.x
    if x0 is None:
        x0 = [0.8178, 0.6627, 0.0185, 0.00954]
    res = minimize(obj, x0, method="Nelder-Mead", options={"xatol": 1e-8, "fatol": 1e-9, "maxiter": 6000})
    return -res.fun, res.x

def find_max_c_ell(ell, m0=M0_F):
    # First do global search at c = 0.3830 to locate the right basin!
    mg0, p0 = opt_rel_margin(0.6170, ell, 0.0, m0, global_search=True)
    lo, hi = (0.3830, 0.38325) if mg0 > 0 else (0.38288, 0.3830)
    best_p = list(p0)
    while True:
        mg_hi, p_hi = opt_rel_margin(1.0 - hi, ell, 0.0, m0, x0=best_p)
        if mg_hi > 0:
            lo = hi
            hi += 0.0002
            best_p = list(p_hi)
        else:
            break
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        mg, p = opt_rel_margin(1.0 - mid, ell, 0.0, m0, x0=best_p)
        if mg > 0:
            lo = mid
            best_p = list(p)
        else:
            hi = mid
    return lo, mg0, best_p

def certify_ell0(m_f, w0_f, s_f, mu_f, lam_f, gam_f, max_boxes=30000):
    w4_f = 1 - w0_f
    c_A = (1 + gam_f) / (2 * m_f)
    c_hi = (1 + gam_f + lam_f * (1 + M0 - s_f)) / (2 * m_f)
    c_lo = (1 + gam_f - lam_f * (1 + s_f - M0)) / (2 * m_f)
    a = w0_f - c_A
    b = (mu_f / m_f) - a
    phi_ok = (a > 0) and (b > 3 * a) and (3 * a > (mu_f / m_f) * s_f)
    if not (w0_f > c_hi > c_A > c_lo > 0 and w4_f * Fraction(24, 5) > c_A):
        return False, -1, -1, 0.0, 0.0, phi_ok

    w0_iv, w4_iv = iv_frac(w0_f), iv_frac(w4_f)
    cA_iv, chi_iv, clo_iv = iv_frac(c_A), iv_frac(c_hi), iv_frac(c_lo)
    mu2m_iv, twos_iv, tau_iv = iv_frac(mu_f / (2 * m_f)), iv_frac(2 * s_f), iv_frac(TAU0)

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
        return False, nA, -1, mA, 0.0, phi_ok
    okB, nB, mB = run_mode("B")
    return okB, nA, nB, mA, mB, phi_ok

def find_max_c_2prot(ell1, ell2, m0=M0_F):
    R1 = (psi_vec(US, ell1) * psi_vec(VS, ell1)) / SUM_H
    R2 = (psi_vec(US, ell2) * psi_vec(VS, ell2)) / SUM_H

    def eval_m(m, x0=None, gs=False):
        def obj(p):
            w0, w1, s_star, mu, lam = p
            w2 = 1.0 - w0 - w1
            if not (0.78 < w0 < 0.90 and w1 >= 0 and w2 >= 0 and 0.60 < s_star < 0.80 and 0.0 <= mu < 0.12 and 0.0 <= lam < 0.08):
                return 1.0
            core = 2.0 * m * (w0 * R_IND + w1 * R1 + w2 * R2)
            relA = np.min(core + mu * (R_UV - s_star * R_2UV) - 1.0)
            relB = np.min(core - (1.0 - lam * (s_star - m0)) - lam * R_DIF)
            bdryB = 2.0 * m * w0 - (1.0 + lam * (1.0 + m0 - s_star))
            return -min(relA, relB, bdryB)
        if gs:
            res_de = differential_evolution(
                obj, bounds=[(0.80, 0.87), (0.0, 0.20), (0.63, 0.74), (0.01, 0.06), (0.005, 0.04)],
                maxiter=50, popsize=8, tol=1e-6, seed=42, polish=False
            )
            x0 = res_de.x
        res = minimize(obj, x0, method="Nelder-Mead", options={"xatol": 1e-8, "fatol": 1e-9, "maxiter": 6000})
        return -res.fun, res.x

    mg0, p0 = eval_m(0.6170, gs=True)
    lo, hi = 0.38300, 0.38325
    best_p = list(p0)
    for _ in range(16):
        mid = 0.5 * (lo + hi)
        mg, p = eval_m(1.0 - mid, x0=best_p)
        if mg > 0:
            lo = mid; best_p = list(p)
        else:
            hi = mid
    return lo, best_p

if __name__ == "__main__":
    print("=" * 102)
    print("PART 1: EXACT OUTWARD-ROUNDED PARETO FRONTIER FOR MILESTONE 1 PROFILE ell0 = 1409/2000")
    print("=" * 102)
    c_max0, mg0, p0 = find_max_c_ell(float(ELL0))
    print(f"Exact ceiling (gamma -> 0+) for ell0 = 1409/2000: c_max = {c_max0:.8f} (rel_margin@0.3830 = {mg0:+.3e})")
    print(f"  At ceiling: w0={p0[0]:.6f}, s_*={p0[1]:.6f}, mu={p0[2]:.6f}, lam={p0[3]:.6f}\n")

    print(f"{'c_UC':>9s} | {'gamma':>7s} | {'min_FA':>9s} | {'min_FB':>9s} | {'A_box':>6s} | {'B_box':>6s} | {'Total':>6s} | {'phi5':>4s} | {'w0_f':>9s} | {'lam_f':>9s}")
    print("-" * 102)
    x_prev = [0.8178, 0.6627, 0.0185, 0.00954]
    for c_str, m_f, gam_f in [
        ("0.38295",  Fraction(61705, 100000),  Fraction(1, 50000)),
        ("0.38300*", Fraction(61700, 100000),  Fraction(1, 100000)),
        ("0.38301",  Fraction(61699, 100000),  Fraction(1, 100000)),
        ("0.38302",  Fraction(61698, 100000),  Fraction(1, 200000)),
        ("0.383025", Fraction(616975, 1000000), Fraction(1, 500000)),
        ("0.383029", Fraction(616971, 1000000), Fraction(1, 1000000)),
    ]:
        if c_str == "0.38300*":
            # Exact locked Milestone 2 parameters!
            w0_f, s_f, mu_f, lam_f = Fraction(4089, 5000), Fraction(6627, 10000), Fraction(37, 2000), Fraction(477, 50000)
        else:
            mg, xp = opt_rel_margin(float(m_f), float(ELL0), float(gam_f), x0=x_prev)
            x_prev = list(xp)
            w0_f = Fraction(round(xp[0] * 1000000), 1000000)
            s_f = Fraction(round(xp[1] * 100000), 100000)
            mu_f = Fraction(round(xp[2] * 100000), 100000)
            lam_f = Fraction(round(xp[3] * 1000000), 1000000)
        ok, nA, nB, mA, mB, phi_ok = certify_ell0(m_f, w0_f, s_f, mu_f, lam_f, gam_f)
        tot = (nA + nB) if ok else -1
        print(f"{c_str:>9s} | {float(gam_f):7.1e} | {mA:+9.2e} | {mB:+9.2e} | {nA:6d} | {nB:6d} | {tot:6d} | {str(phi_ok):>4s} | {float(w0_f):9.6f} | {float(lam_f):9.6f}")

    print("\n" + "=" * 102)
    print("PART 2: GLOBAL RE-TUNED ell SWEEP FOR (INEQ A + INEQ B) [single Ex5(ell), m0 = 0.61711475]")
    print("=" * 102)
    print(f"{'ell':>7s} | {'c_max':>11s} | {'rel_mg@0.3830':>13s} | {'w0*':>8s} | {'s_*':>8s} | {'mu*':>8s} | {'lam*':>8s}")
    print("-" * 102)
    for ell in [0.65, 0.7045, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
        c_max, mg0, p = find_max_c_ell(ell)
        print(f"{ell:7.4f} | {c_max:11.8f} | {mg0:+13.5e} | {p[0]:8.5f} | {p[1]:8.5f} | {p[2]:8.5f} | {p[3]:8.5f}")

    print("\n" + "=" * 102)
    print("PART 3: 2-PROTOCOL MIXTURES (Indep + Ex5(ell1) + Ex5(ell2)) GLOBAL CEILING")
    print("=" * 102)
    for ell1, ell2 in [(0.7045, 0.95), (0.7045, 1.00), (0.75, 1.00)]:
        c_max, xp = find_max_c_2prot(ell1, ell2)
        print(f"  Ex5({ell1:.4f}) + Ex5({ell2:.4f}): c_max = {c_max:.8f} | w0={xp[0]:.5f}, w1={xp[1]:.5f}, w2={1-xp[0]-xp[1]:.5f}, s_*={xp[2]:.5f}, lam={xp[4]:.5f}")
