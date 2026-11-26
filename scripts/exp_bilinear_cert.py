"""
TEST THE EXACT BILINEAR MARTINGALE INEQUALITY & ITS 2-VARIABLE POINTWISE DECOMPOSITION!

Goal: Find an EXACT, 100% RIGOROUS, DIMENSION-FREE, ARBITRARY-SUPPORT proof of c_UC >= 0.3830
(using Milestone 1's ALREADY PROVEN KernelBound.lean profile ell0 = 1409/2000, OR ell = 1.00!)
that reduces ENTIRELY to 2-variable pointwise inequalities on [0, 1]^2 (NO 4D certificates!).

Part 1: Test the unconstrained bilinear functional B(S, x) >= 0 over ALL martingales (S, x) with E[S] >= m:
  B(S, x) := w0' * E[H(x1*x2)] + w4' * (E[psi(x)])^2 + lam * E[(S - m0)*H(x)] - E[H(x)]
             - kappa * E[H(x)] * E[(S - s_*)*H(S)]

Part 2: Test the PURE 2-VARIABLE POINTWISE PROOF!
  Wait: How can we decompose B(S, x) >= 0 into ONLY 2-variable (and 1-variable) inequalities?!
  Check the EXACT algebraic identity!
  Suppose on [0, 1]^2 we prove a single 2-variable inequality (for ALL x, y in [0, 1]):
    2*m*(w0'*H(xy) + w4'*psi(x)*psi(y)) - (x*H(y) + y*H(x))
      >= H(x) * g(y) + H(y) * g(x) - A * (x*H(y) + y*H(x)) ... wait:
  Even more general! Find TWO 1-variable functions g(y) and f(x) such that:
    (I)  2-variable pointwise inequality on [0, 1]^2:
         w0'*H(xy) + w4'*psi(x)*psi(y) - (H(x)+H(y))/2  (or mean-weighted!)
         >= (1/2) * [ H(x) * g(y) + H(y) * g(x) ] - (1/2) * [ f(x) * y + f(y) * x ] / ...
  WAIT A SECOND! Look at the simplest exact form:
    2*m * [ w0'*H(xy) + w4'*psi(x)*psi(y) ] - [ x*H(y) + y*H(x) ]
      >= H(x) * G_conv(y) + H(y) * G_conv(x) - mu * [ y*(x - s_1)*H(x) + x*(y - s_1)*H(y) ]
  Wait: If G_conv(y) is CONVEX in y, then E[G_conv(x) | S] >= G_conv(S)!
  AND what about the second term?
  Wait: Look at (x - s_1)*H(x) vs (S - m0)*H(x):
    We have +lam * E[x_2] * E[(S_1 - m0) * H(x_1)]!
    Can we bound (S_1 - m0)*H(x_1) vs (x_1 - s_1)*H(x_1)?
    Let's test in Python what 1D convex function G_conv(y) makes the ENTIRE proof collapse to 2D!
"""
import numpy as np
from scipy.optimize import differential_evolution, linprog

LN2 = np.log(2.0)
M0 = 2468459.0 / 4000000.0  # 0.61711475
ELL0 = 1409.0 / 2000.0
TAU0 = ELL0 * ELL0

def H(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 1e-15) & (x < 1.0 - 1e-15)
    xm = x[mask]
    out[mask] = -xm * np.log(xm) - (1.0 - xm) * np.log(1.0 - xm)
    return out.item() if out.ndim == 0 else out

def psi_m1(x):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + TAU0 * (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

def psi_ex5_1(x):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

def eval_1d(probs, vals, w0, w4, psi_fn):
    probs = np.asarray(probs, dtype=float)
    vals = np.asarray(vals, dtype=float)
    EH = float(np.sum(probs * H(vals)))
    if EH <= 1e-15:
        return 0.0, 0.0
    indep = float(np.sum(np.outer(probs, probs) * H(np.outer(vals, vals))))
    p_psi = float(np.sum(probs * psi_fn(vals)))
    return w0 * indep + w4 * (p_psi * p_psi) - EH, EH

# -------------------------------------------------------------------------
# PART 1: UNCONSTRAINED BILINEAR TEST B(S, x) / E[H(x)] >= 0
# -------------------------------------------------------------------------
def test_unconstrained_bilinear(name, psi_fn, m, w0, lam, s_star, kappa, seed=42):
    w4 = 1.0 - w0
    def obj(z):
        s = np.array([0.0, z[0], z[1], z[2], z[3]])
        w = np.array([z[4], z[5], z[6], z[7]])
        tot_m = float(np.sum(w * s[1:]))
        if tot_m <= 1e-10:
            return 10.0
        # Test across ALL m' in [m, m + 0.15] (up to 0.77!)
        m_prime = m + z[16] * 0.15
        scale = m_prime / tot_m
        p_pos = w * scale
        if float(np.sum(p_pos)) > 1.0:
            return 10.0 + 100.0 * (float(np.sum(p_pos)) - 1.0)
        p0 = 1.0 - float(np.sum(p_pos))
        s_probs = np.array([p0, p_pos[0], p_pos[1], p_pos[2], p_pos[3]])
        # Spread each s[1..4] into 2 points [u_i, v_i]
        all_p = [p0]; all_x = [0.0]; all_s = [0.0]
        for idx in range(4):
            pi = p_pos[idx]
            if pi <= 1e-15:
                continue
            sv = s[idx + 1]
            u = z[8 + 2 * idx] * sv
            v = sv + z[9 + 2 * idx] * (1.0 - sv)
            if v - u < 1e-10:
                all_p.append(pi); all_x.append(sv); all_s.append(sv)
            else:
                al = (v - sv) / (v - u)
                all_p.append(pi * al); all_x.append(u); all_s.append(sv)
                all_p.append(pi * (1.0 - al)); all_x.append(v); all_s.append(sv)
        all_p, all_x, all_s = np.array(all_p), np.array(all_x), np.array(all_s)
        phi_x, EHx = eval_1d(all_p, all_x, w0, w4, psi_fn)
        if EHx <= 1e-14:
            return 10.0
        fiber = float(np.sum(all_p * (all_s - M0) * H(all_x)))
        s_pen = float(np.sum(s_probs * (s - s_star) * H(s)))
        return (phi_x + lam * fiber) / EHx - kappa * s_pen

    bounds = [(0.001, 0.999)] * 4 + [(0.0, 1.0)] * 4 + [(0.0, 1.0)] * 8 + [(0.0, 1.0)]
    res = differential_evolution(obj, bounds, seed=seed, maxiter=90, popsize=12, tol=1e-7)
    print(f"  {name:14s} m={m:.4f}(c={1-m:.4f}) w0={w0:.3f} lam={lam:.3f} s*={s_star:.3f} kap={kappa:.3f} => min B/H(x) = {res.fun:+.8f}", flush=True)
    if res.fun < 0:
        z = res.x
        s = np.array([0.0, z[0], z[1], z[2], z[3]])
        w = np.array([z[4], z[5], z[6], z[7]])
        mp = m + z[16] * 0.15
        p_pos = w * (mp / float(np.sum(w * s[1:])))
        p0 = 1.0 - float(np.sum(p_pos))
        print(f"    m'={mp:.4f}, S: p0={p0:.4f}@0, " + ", ".join(f"{p_pos[i]:.4f}@{s[i+1]:.4f}" for i in range(4)), flush=True)
        for i in range(4):
            sv = s[i+1]
            u = z[8+2*i]*sv; v = sv + z[9+2*i]*(1-sv)
            print(f"      s{i+1}={sv:.4f} (p={p_pos[i]:.4f}) -> [{u:.4f}, {v:.4f}]", flush=True)
    return res.fun

# -------------------------------------------------------------------------
# PART 2: CHECK THE *EXACT* ONE-STEP DECOMPOSITION WITH NO 4D CERTIFICATE!
#   WAIT A SECOND!! Look at what happens if we test:
#   Does a SINGLE 2-variable inequality for (x1, x2) + a SINGLE 1-variable inequality
#   for (s, x) prove B(S, x) >= 0?!
#
#   WATCH THIS EXACT SEPARATION!!
#   We want to prove (for ALL martingales (S, x) with E[S] >= m):
#     2*m*(w0'*E[H(x1*x2)] + w4'*(E[psi(x)])^2)
#     + 2*m*lam * E[(S - m0) * H(x)]
#     - 2*m * E[H(x)]
#     - 2*m*kappa * E[H(x)] * E[(S - s_*)*H(S)]  >=  0.
#
#   Split the term involving (x_1, x_2) from the terms involving S!!
#   Suppose we find TWO 1-variable functions A(x) and B(y) (with B(y) >= 0 or general) such that:
#   (STEP I - PURE 2D ON [0,1]^2):
#     2*m * [ w0'*H(xy) + w4'*psi(x)*psi(y) ] - [ x*H(y) + y*H(x) ]
#       >= H(x) * g(y) + H(y) * g(x) + H(x)*y * d(x) + H(y)*x * d(y)   for ALL x, y in [0, 1]!
#   Integrate STEP I against P_x(dx) P_x(dy), divide by 2:
#     m * [ w0'*E[H(x1*x2)] + w4'*(E[psi])^2 ] - E[x]*E[H(x)]
#       >= E[H(x)] * E[g(x)] + E[x] * E[H(x) * d(x)]!
#   Now add +m * lam * E[(S - m0) * H(x)] - m * kappa * E[H(x)] * E[(S - s_*) * H(S)]!!
#   Divide by E[x] (wait: keep E[x] >= m, or replace m by E[x] on the positive/negative terms!):
#     We get TWO SEPARATE 1-VARIABLE MARTINGALE CONDITIONS (BOTH PURELY 2D IN (s, x)!!):
#     (STEP II-a - ON y vs S_2):
#       E[g(x)] - m * kappa * E[(S - s_*) * H(S)] >= 0  for ALL martingales (S, x)!!
#       i.e. FOR EVERY FIXED s in [0, 1] and EVERY x|(S=s) with mean s:
#         E[g(x) | S=s] >= m * kappa * (s - s_*) * H(s)!!
#       By convex envelope (Jensen!!), this holds FOR ALL MARTINGALES iff there exists a
#       slope slope(s) such that:
#         g(x) >= m * kappa * (s - s_*) * H(s) + slope(s) * (x - s)   for ALL s, x in [0, 1]!!
#       EVEN SIMPLER: IF g(x) IS *CONVEX* ON [0, 1] AND g(s) >= m * kappa * (s - s_*) * H(s)
#       FOR ALL s in [0, 1], THEN JENSEN IMMEDIATELY GIVES E[g(x) | S=s] >= g(s) >= m*kappa*(s-s_*)*H(s)!!
#
#     (STEP II-b - ON x vs S_1):
#       E[ H(x) * (d(x) + lam * (S - m0)) ] >= 0  for ALL martingales (S, x)!!
#       Wait: Can H(x) * (d(x) + lam*(S - m0)) >= 0 hold for ALL (s, x) with E[x|S]=s?
#       WAIT A SECOND!! CHECK THAT!!
#       If s = 0.6171 and x|(S=s) = {0, 0.6909}, then S - m0 = 0, so we'd need d(0.6909) >= 0,
#       which would mean M(q, q) >= 0 (FALSE at q=0.6909 since M(q, q) < 0!)!
#   AHA!! Look why STEP II-a and STEP II-b MUST BE COUPLED (NOT split into separate >=0!):
#     When S = s_1 = 0.6171 spreads to {0, 0.6909}:
#       - STEP II-b is NEGATIVE (d(0.6909) < 0, S - m0 = 0),
#       - STEP II-a is POSITIVE (because s_1 = 0.6171 < s_* = 0.635, so -(s_1 - s_*)H(s_1) > 0!!)!
#     SO STEP II-a AND STEP II-b CANCEL EACH OTHER THROUGH THE SINGLE COMMON FACTOR E[H(x)]!!
#
#   CHECK THAT COMBINED 1-COPY CONDITION!!
#     Combine STEP II-a and STEP II-b (dividing by E[H(x)] and using E[x] = m(P_x) >= m):
#     We need:
#       E[ g(x) - m*kappa*(S - s_*)*H(S) ]  +  (E[x] / E[H(x)]) * E[ H(x) * (d(x) + (m/E[x])*lam*(S - m0)) ] >= 0!!
#     WAIT A SECOND!! Notice the factor (E[x]/E[H(x)]) in front of the second term!
#     Even better: if we DO NOT multiply by m(P_x) on the first term, i.e., if STEP I has:
#       w0'*H(xy) + w4'*psi(x)*psi(y) - (H(x)+H(y))/2 ... wait:
#       Remember: to avoid E[x]/E[H(x)], just put g(y) * H(x) AND d(x) * H(x) * y? No, put:
#         2*m*[w0'*H(xy) + w4'*psi(x)*psi(y)] - [x*H(y) + y*H(x)]
#           >= H(x) * g(y) + H(y) * g(x)  -  H(x) * y * d(x) - H(y) * x * d(y)
#       AND notice: for ANY martingale (S, x), if g(y) is CONVEX:
#         E[g(x)] >= E[g(S)]!
#       WAIT A SECOND!! WHAT IF WE JUST USE:
#         g(x) := c0 * (x - c1 * H(x))  (WHICH IS STRICTLY CONVEX ON [0, 1] BECAUSE H IS CONCAVE!!)
#       Let's TEST THIS EXACT 2D INEQUALITY ON [0, 1]^2 RIGHT NOW!!
# -------------------------------------------------------------------------
def test_2d_convex_g_decomposition():
    print("\n" + "=" * 78)
    print("2. TEST PURE 2D DECOMPOSITION: M(x,y) >= H(x)*g(y) + H(y)*g(x) - mu*[y*(x-s1)*H(x) + sym]")
    print("   WITH g(y) = alpha * (y - cH * H(y)) (CONVEX IN y!!)")
    print("=" * 78)
    # Wait: Check the EXACT values at ALL points (x, y) in [0, 1]^2!
    # Let M(x, y) = 2*m*(w0'*H(xy) + w4'*psi(x)*psi(y)) - (x*H(y) + y*H(x)).
    # Look at M(x, y) / (x*H(y) + y*H(x)):
    #   - At y = 1: M(x, 1) = (2*m*w0' - 1) * H(x) > 0!
    #     Our candidate RHS at y = 1 is: alpha * H(x) * (1 - 0) - mu * (x - s1) * H(x)
    #     = H(x) * (alpha - mu * (x - s1))!
    #     For this to be <= (2*m*w0' - 1)*H(x) for ALL x in [0, 1], we need:
    #       alpha + mu * s1 <= 2*m*w0' - 1!!
    #   - At x = y = q (e.g. q = 0.6909):
    #     M(q, q) = 2*q*H(q) * Phi'(P_q)/H(P_q)  (SLIGHTLY NEGATIVE, ~ -0.00055 * 2*q*H(q)!)
    #     Candidate RHS at x = y = q:
    #       2*H(q) * [ alpha*(q - cH*H(q)) - mu*q*(q - s1) ]!
    #     Notice if we pick cH = q/H(q) = 1.117, then at q: alpha*(q - cH*H(q)) = 0!
    #     And -mu*q*(q - s1) is NEGATIVE (~ -0.04 * 0.69 * 0.06 = -0.0017 < -0.00055)!!
    #
    # WAIT A SECOND!! CHECK WHAT HAPPENS WHEN WE INTEGRATE THIS OVER (S, x)!!
    #   Let cH = 1.117 (or tuned!), alpha > 0, mu > 0, s1 in (0.617, 0.65)!
    #   From STEP I (pure 2D on [0, 1]^2!), integrated over P_x x P_x:
    #     m * [w0'*E[H(xy)] + w4'*(E[psi])^2] - E[x]*E[H(x)]
    #       >= alpha * E[H(x)] * E[x - cH*H(x)] - mu * E[x] * E[(x - s1)*H(x)]!!
    #   HOLD ON!! Look at the second term: -mu * E[x] * E[(x - s1)*H(x)]!
    #   WE WANT TO COMPARE THAT WITH +m * lam * E[(S - m0) * H(x)]!!
    #   Check! For a SINGLE (s, x), we have:
    #     +alpha * E[H(x)] * (s - cH*H(x))   [from the first term!]
    #     -mu * E[x] * (x - s1) * H(x)       [from the second term!]
    #     +m * lam * (s - m0) * H(x)         [from the fiber inequality!]
    #   WAIT A SECOND!!
    #   At S = s_1 = 0.6171, x|(S=s_1) = {0, 0.6909}:
    #     - Term 1: alpha * E[H(x)] * (s_1 - cH * (s_1/q)*H(q)) = alpha * E[H(x)] * s_1 * (1 - cH*H(q)/q) = 0!!
    #       WHOA!! BECAUSE cH = q/H(q), AT x = {0, q}, E[x - cH*H(x)] = 0!!
    #     - Term 2: -mu * E[x] * (q - s1) * H(q) < 0!!
    #     - Term 3: +m * lam * (0.6171 - 0.6171) * H(q) = 0!!
    #   Wait: WHY was that negative when S = delta_{0.6171}?!
    #   BECAUSE S = delta_{0.6171} VIOLATES E[(S - s_*) H(S)] >= 0!!
    #   AND HOW DOES E[(S - s_*) H(S)] >= 0 SAVE US?!
    #   LOOK AT s_1 - cH * H(s_1) AT s_1 = 0.6171 VS s_2 = 0.6909!!
    #     At s_1 = 0.6171: s_1 - 1.117 * H(0.6171) = 0.6171 - 1.117 * 0.6655 = -0.1263!!
    #     At s_2 = 0.6909: s_2 - 1.117 * H(0.6909) = 0.6909 - 1.117 * 0.6184 =  0.0000!!
    #   WHOA!! Look at E[x - cH * H(x)] on s_1 -> {0, q}:
    #     It equals 0, WHEREAS s_1 - cH * H(s_1) = -0.1263!!
    #     SO E[x - cH*H(x)] - (s_1 - cH*H(s_1)) = +0.1263 (HUGE POSITIVE GAIN FROM JENSEN)!!
    #   WAIT A SECOND!! READ THAT AGAIN!!
    #   AT s_1 = 0.6171 -> {0, 0.6909}:
    #     E[x - cH*H(x)] = 0, NOT -0.1263!!
    #     So E[x - cH*H(x)] is ALREADY >= E[S - cH*H(S)] + 0.1263!!
    #   Wait: what if cH = 0.6171 / H(0.6171) = 0.9273 instead of 1.117?!
    #     Then at s = 0.6171 -> {0, 0.6909}:
    #       x - 0.9273*H(x) at x = 0.6909 is 0.6909 - 0.9273*0.6184 = +0.1175 > 0!!
    #     SO E[x - 0.9273*H(x)] = +0.1175 * (0.6171/0.6909) = +0.1050 (HUGE POSITIVE)!!
    #   Let's CHECK WITH AN LP ON [0, 1]^2 WHAT THE BEST 1D FUNCTION g(y) IS!!

    for name, psi_fn, m, w0 in [
        ("M1(ell=0.7045)", psi_m1, 0.6168, 0.832),
        ("Ex5(ell=1.00)", psi_ex5_1, 0.6165, 0.845),
    ]:
        w4 = 1.0 - w0
        xs = np.concatenate([np.linspace(1e-4, 0.05, 20), np.linspace(0.05, 0.95, 120), np.linspace(0.95, 1.0 - 1e-4, 20)])
        U, V = np.meshgrid(xs, xs)
        M_mat = 2.0 * m * (w0 * H(U * V) + w4 * psi_fn(U) * psi_fn(V)) - (U * H(V) + V * H(U))
        HU, HV = H(U), H(V)
        print(f"\n--- {name}: m={m:.4f} (c={1-m:.4f}), w0'={w0:.3f} ---")
        # Test: M(u, v) >= alpha * [H(u)*(v - cH*H(v)) + H(v)*(u - cH*H(u))] - mu * [v*(u - s1)*H(u) + u*(v - s1)*H(v)]
        best = (-1e9, None)
        for cH in [0.90, 0.95, 1.00, 1.05, 1.10, 1.12, 1.15]:
            for s1 in [0.617, 0.625, 0.635, 0.645]:
                for alpha in [0.005, 0.010, 0.015, 0.020, 0.025]:
                    for mu in [0.01, 0.02, 0.03, 0.04, 0.05]:
                        if alpha + mu * s1 > 2.0 * m * w0 - 1.0:
                            continue
                        RHS = (alpha * (HU * (V - cH * HV) + HV * (U - cH * HU))
                               - mu * (V * (U - s1) * HU + U * (V - s1) * HV))
                        rel = np.min((M_mat - RHS) / (U * HV + V * HU + 1e-30))
                        if rel > best[0]:
                            best = (rel, (cH, s1, alpha, mu))
        print(f"  Best grid margin: {best[0]:+.7f} at cH={best[1][0]}, s1={best[1][1]}, alpha={best[1][2]}, mu={best[1][3]}")

if __name__ == "__main__":
    print("=" * 78)
    print("1. UNCONSTRAINED BILINEAR MARTINGALE TEST B(S, x)/H(x) >= 0 (ALL m' in [m, m+0.15])")
    print("=" * 78)
    test_unconstrained_bilinear("M1(ell=0.7045)", psi_m1,    0.6168, 0.832, 0.038, 0.630, 0.030)
    test_unconstrained_bilinear("M1(ell=0.7045)", psi_m1,    0.6168, 0.832, 0.038, 0.635, 0.040)
    test_unconstrained_bilinear("M1(ell=0.7045)", psi_m1,    0.6168, 0.832, 0.038, 0.635, 0.050)
    test_unconstrained_bilinear("Ex5(ell=1.00)",  psi_ex5_1, 0.6165, 0.845, 0.060, 0.640, 0.060)
    test_unconstrained_bilinear("Ex5(ell=1.00)",  psi_ex5_1, 0.6165, 0.845, 0.060, 0.645, 0.070)
    test_unconstrained_bilinear("Ex5(ell=1.00)",  psi_ex5_1, 0.6160, 0.865, 0.095, 0.630, 0.120)
    test_2d_convex_g_decomposition()
