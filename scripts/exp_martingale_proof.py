"""
Deep exploration of the Martingale Fiber Proof for c_UC >= 0.3830 (and beyond!):
1. Test with BOTH:
   - Costa-Sadhu's Example 5: psi_CS(x) = sqrt(H(g_{ell0}(x))) (ALREADY PROVEN in Milestone 1 KernelBound.lean!!)
   - Liu Example 4 / optimal psi(x) that stays close to sqrt(ln 2) on [0.55, 0.707]!
2. Sweep (m, w0', lam) to find the MAXIMUM c = 1 - m where ALL martingales (S, x) with Phi'(P_S) <= 0
   have Term_x / E[H(x)] > 0!
3. Test the NORMALIZED LAGRANGIAN & POINTWISE SEPARATION:
   Can we prove a clean, 100% Lean-4-formalizable theorem of the form:
     (A) From Phi'(P_S) < 0, deduce a simple bound on P_S (e.g., E[phi_bad(S)] <= c * E[H(S)], or S's distribution),
     (B) Combine with a pointwise inequality on (x_1, x_2) to deduce Term_x >= 0!
"""
import numpy as np
from scipy.optimize import differential_evolution

LN2 = np.log(2.0)
M0 = 2468459.0 / 4000000.0  # 0.61711475 (Milestone 1!)

def H(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 1e-15) & (x < 1.0 - 1e-15)
    xm = x[mask]
    out[mask] = -xm * np.log(xm) - (1.0 - xm) * np.log(1.0 - xm)
    return out.item() if out.ndim == 0 else out

# Milestone 1's ALREADY PROVEN Costa-Sadhu profile (ell0 = 1409/2000)!
ELL0 = 1409.0 / 2000.0
TAU0 = ELL0 * ELL0
def psi_m1(x):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + TAU0 * (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

# Also Example 5 with ell = 1.0 (Liu's original Example 5 — ALREADY has H(r_1(x,y)) >= sqrt(H(g_1(x))*H(g_1(y))) proven in Costa-Sadhu Section 4!)
def psi_ex5_1(x):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

# And Example 5 with tunable ell (e.g. ell = 0.85, 0.9, 1.0)
def make_psi_ex5(ell):
    tau = ell * ell
    def fn(x):
        x = np.asarray(x, dtype=float)
        g = x * x * (1.0 + tau * (1.0 - x) * (1.0 - x))
        return np.sqrt(np.maximum(0.0, H(g)))
    return fn

def eval_1d(probs, vals, w0, w4, psi_fn):
    probs = np.asarray(probs, dtype=float)
    vals = np.asarray(vals, dtype=float)
    EH = float(np.sum(probs * H(vals)))
    if EH <= 1e-14:
        return 0.0, 0.0
    indep = float(np.sum(np.outer(probs, probs) * H(np.outer(vals, vals))))
    p_psi = float(np.sum(probs * psi_fn(vals)))
    phi = w0 * indep + w4 * (p_psi * p_psi) - EH
    return phi, EH

def check_delta_m_and_Pq(m, w0, psi_fn, name=""):
    w4 = 1.0 - w0
    # Check delta_m
    phi_dm, eh_dm = eval_1d([1.0], [m], w0, w4, psi_fn)
    # Check P_q for q in [m, 0.99]
    qs = np.linspace(m, 0.99, 500)
    rs = []
    for q in qs:
        a = m / q
        phi, eh = eval_1d([1 - a, a], [0.0, q], w0, w4, psi_fn)
        rs.append(phi / eh)
    rs = np.array(rs)
    neg = qs[rs <= 0]
    neg_range = f"[{neg[0]:.4f}, {neg[-1]:.4f}]" if len(neg) > 0 else "EMPTY!"
    print(f"  {name:18s}: m={m:.5f} (c={1-m:.5f}), w0={w0:.4f}: "
          f"Phi'(d_m)/H={phi_dm/eh_dm:+.6f}, min_q Phi'(P_q)/H={rs.min():+.6f} @ q={qs[np.argmin(rs)]:.4f}, neg_q={neg_range}")
    return phi_dm / eh_dm, neg

def run_adversarial_martingale(m, w0, lam, psi_fn, m0=M0, maxiter=100, seed=42):
    w4 = 1.0 - w0
    # Parameterize 5-point S: s0=0, s1, s2, s3, s4 in [0,1] (allowing s4=1!)
    # and 2-point conditional spread for each si!
    def obj(z):
        s = np.array([0.0, z[0], z[1], z[2], z[3]])
        w = np.array([z[4], z[5], z[6], z[7]])
        tot_m = float(np.sum(w * s[1:]))
        if tot_m <= 1e-10:
            return 10.0
        scale = m / tot_m
        p_pos = w * scale
        if float(np.sum(p_pos)) > 1.0:
            return 10.0 + 100.0 * (float(np.sum(p_pos)) - 1.0)
        p0 = 1.0 - float(np.sum(p_pos))
        s_probs = np.array([p0, p_pos[0], p_pos[1], p_pos[2], p_pos[3]])
        phi_S, EHS = eval_1d(s_probs, s, w0, w4, psi_fn)
        if EHS <= 1e-14:
            return 10.0
        rS = phi_S / EHS
        if rS > 0.0:
            return 1.0 + 200.0 * rS
        # Spread each s[1..4] into 2 points [u_i, v_i]
        all_p = [p0]
        all_x = [0.0]
        all_s = [0.0]
        for idx in range(4):
            pi = p_pos[idx]
            if pi <= 1e-15:
                continue
            sv = s[idx + 1]
            u = z[8 + 2 * idx] * sv
            v = sv + z[9 + 2 * idx] * (1.0 - sv)
            if v - u < 1e-10:
                all_p.append(pi)
                all_x.append(sv)
                all_s.append(sv)
            else:
                al = (v - sv) / (v - u)
                all_p.append(pi * al)
                all_x.append(u)
                all_s.append(sv)
                all_p.append(pi * (1.0 - al))
                all_x.append(v)
                all_s.append(sv)
        all_p = np.array(all_p)
        all_x = np.array(all_x)
        all_s = np.array(all_s)
        phi_x, EHx = eval_1d(all_p, all_x, w0, w4, psi_fn)
        if EHx <= 1e-14:
            return 10.0
        fiber = float(np.sum(all_p * (all_s - m0) * H(all_x)))
        return (phi_x + lam * fiber) / EHx

    bounds = [(0.001, 0.999)] * 4 + [(0.0, 1.0)] * 4 + [(0.0, 1.0)] * 8
    res = differential_evolution(obj, bounds, seed=seed, maxiter=maxiter, popsize=12, tol=1e-7, polish=True)
    return res

if __name__ == "__main__":
    print("=" * 78)
    print("1. COMPARE PROFILES ON delta_m AND P_q AT m = 0.6168 (c = 0.3832) AND m = 0.6165 (c = 0.3835)")
    print("=" * 78)
    for m, w0 in [(0.6168, 0.830), (0.6165, 0.840), (0.6160, 0.855), (0.6155, 0.870)]:
        check_delta_m_and_Pq(m, w0, psi_m1, "M1(ell=0.7045)")
        check_delta_m_and_Pq(m, w0, psi_ex5_1, "Ex5(ell=1.00)")
        check_delta_m_and_Pq(m, w0, make_psi_ex5(0.85), "Ex5(ell=0.85)")
        print()

    print("=" * 78)
    print("2. ADVERSARIAL 5-POINT MARTINGALE SEARCH WITH M1(ell=0.7045) AND Ex5(ell=1.00)")
    print("=" * 78)
    configs = [
        ("M1(ell=0.7045)", psi_m1, 0.6169, 0.828, 0.032),
        ("M1(ell=0.7045)", psi_m1, 0.6168, 0.832, 0.038),
        ("M1(ell=0.7045)", psi_m1, 0.6167, 0.836, 0.044),
        ("Ex5(ell=1.00)",  psi_ex5_1, 0.6168, 0.832, 0.038),
        ("Ex5(ell=1.00)",  psi_ex5_1, 0.6165, 0.845, 0.060),
        ("Ex5(ell=1.00)",  psi_ex5_1, 0.6160, 0.865, 0.095),
        ("Ex5(ell=1.00)",  psi_ex5_1, 0.6155, 0.885, 0.130),
    ]
    for name, fn, m, w0, lam in configs:
        res = run_adversarial_martingale(m, w0, lam, fn, maxiter=80, seed=42)
        print(f"  {name:15s} m={m:.4f} (c={1-m:.4f}) w0={w0:.3f} lam={lam:.3f} => min Term_x/H = {res.fun:+.8f}", flush=True)
        if res.fun < 0.001:
            z = res.x
            s = np.array([0.0, z[0], z[1], z[2], z[3]])
            w = np.array([z[4], z[5], z[6], z[7]])
            scale = m / float(np.sum(w * s[1:]))
            p_pos = w * scale
            p0 = 1.0 - float(np.sum(p_pos))
            print(f"     S: p0={p0:.4f}@0, " + ", ".join(f"{p_pos[i]:.4f}@{s[i+1]:.4f}" for i in range(4)), flush=True)
