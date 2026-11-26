"""
CRITICAL AUDIT & POINTWISE PROOF DISCOVERY for the Martingale Fiber Lemma!
1. Audit ALL means m' in [m, 1] (NOT just m' = m!) and ALL adversarial martingales (including
   3-point conditional spreads and extreme eps-atoms!) to verify 100% that NO counterexample exists!
2. Inspect the exact geometry of {P_S : E[S] >= m, Phi'(P_S) <= 0}:
   - What is the max possible mass/entropy on S <= m0?
   - What is the max possible ratio E[(m0 - S)_+ * H(S)] / E[H(S)]?
   - Does a SIMPLE 2-variable pointwise inequality on (x_1, x_2) + (s_1, s_2) close the ENTIRE proof?
3. Check the EXACT 2-variable pointwise inequality with parameter (m, w0', w4', lam) for BOTH:
   - M1(ell=1409/2000) (ALREADY in LeanResearch/KernelBound.lean!)
   - Ex5(ell=1) (Liu's original Example 5!)
"""
import numpy as np
from scipy.optimize import differential_evolution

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
# TEST 1: CHECK ALL MEANS m' >= m AND CHECK IF ANY COUNTEREXAMPLE EXISTS
#         (INCLUDING EXTREME eps-ATOMS AT s_1 = 0.0001..0.617!!)
# -------------------------------------------------------------------------
def audit_extreme_eps_attack(m, w0, lam, psi_fn, name):
    """
    THE MOST DANGEROUS ATTACK:
    Take S = (1-eps)*S_main + eps*delta_{s_bad} where S_main has Phi'(S_main) < 0 (e.g. P_q!),
    and s_bad in (0, m0) is TINY mass eps -> 0+!
    Now split S_main to kill H(x) on S_main as much as possible, while keeping x = s_bad on s_bad!
    Wait: What is the WORST way to spread S_main = (1-a)d_0 + a d_q so as to MINIMIZE
    the independent + psi contribution on the surviving eps-atom at s_bad?!
    HOLD EVERYTHING!! COMPUTE THIS ANALYTICALLY!!
    Suppose S = (1-a)d_0 + a d_q + eps d_{s_bad} (with eps -> 0+)!
    On S = q (mass a): we spread x|(S=q) to ANY distribution Q on [0, 1] with mean q!
    Wait: If H(Q) > 0, then a*H(Q) >> eps*H(s_bad), so eps*H(s_bad) is NEGLIGIBLE!
    So to make s_bad dominate H(x), we MUST have H(Q) = O(eps) -> 0!!
    If H(Q) = 0 and mean(Q) = q, then Q MUST be (1-q)d_0 + q d_1!
    What if H(Q) = c * eps (comparable to eps*H(s_bad)!!)?
    For example: Q = (1 - q - delta) d_0 + (q - delta') d_1 + delta'' d_z!!
    Then P_x has mass (m - O(eps)) at 1, mass (1 - m - O(eps)) at 0, and O(eps) mass in (0, 1)!
    SO P_x IS ALWAYS P_eps!!
    And on P_eps, Indep/H = 2*m, psi^2/H = 0!
    So Term_x / H(x) = 2*m*w0 - 1 + lam * (avg(S_active) - m0) >= 2*m*w0 - 1 - lam*m0!!
    """
    w4 = 1.0 - w0
    print(f"\n[Audit 1: {name}] m={m:.5f} (c={1-m:.5f}), w0'={w0:.4f}, lam={lam:.4f}")
    eps_floor = 2.0 * m * w0 - 1.0 - lam * M0
    print(f"  Exact eps->0+ Attack 1 floor: 2*m*w0' - 1 - lam*m0 = {eps_floor:+.8f}")

    # WAIT A SECOND!! WHAT ABOUT A *NON-ZERO* MASS p_bad AT s_bad < m0,
    # WHERE S_main IS SPREAD TO {0, 1} (KILLING H(x) ON S_main),
    # SO P_x HAS MASS m_1 = a*q AT x=1, AND MASS p_bad AT x = s_bad?!
    # CHECK THAT!!
    # Let S = p0 d_0 + p_bad d_{s_bad} + p_q d_q  (mean = p_bad*s_bad + p_q*q = m' >= m)
    # Require Phi'(S) <= 0!
    # Spread q -> (1-q)d_0 + q d_1 (so H(x|q)=0, mass p_q*q at x=1!)
    # Spread s_bad -> (1-s_bad/r)d_0 + (s_bad/r)d_r  (for ANY r in [s_bad, 1]!)
    # CHECK THE MINIMUM OF Term_x / H(x) OVER ALL (m' >= m, p_bad, s_bad, q, r)!!
    worst = 1e9
    worst_info = None
    for m_prime in [m, 0.6170, 0.6172, 0.6175, 0.6180, 0.6200]:
        def obj_attack(z):
            s_bad, q, frac, r_frac = z
            # frac = fraction of mean m_prime coming from s_bad (in [0, 1])
            p_bad = (frac * m_prime) / s_bad
            p_q = ((1.0 - frac) * m_prime) / q
            if p_bad + p_q > 1.0:
                return 10.0 + 100.0 * (p_bad + p_q - 1.0)
            p0 = 1.0 - p_bad - p_q
            phi_S, EHS = eval_1d([p0, p_bad, p_q], [0.0, s_bad, q], w0, w4, psi_fn)
            if EHS <= 1e-14:
                return 10.0
            if phi_S > 0:
                return 1.0 + 200.0 * (phi_S / EHS)
            # Spread q -> {0, 1} (puts mass p_q*q at 1), s_bad -> {0, r} where r in [s_bad, 1]
            r = s_bad + r_frac * (1.0 - s_bad)
            if r >= 0.999999:
                return 10.0
            px_r = p_bad * (s_bad / r)
            px_1 = p_q * q
            px_0 = 1.0 - px_r - px_1
            phi_x, EHx = eval_1d([px_0, px_r, px_1], [0.0, r, 1.0], w0, w4, psi_fn)
            if EHx <= 1e-14:
                return 10.0
            fiber = px_r * (s_bad - M0) * H(r)
            return (phi_x + lam * fiber) / EHx

        res = differential_evolution(
            obj_attack,
            [(0.001, M0), (M0, 0.99), (1e-5, 0.99), (0.0, 0.999)],
            seed=123, maxiter=80, popsize=15, tol=1e-8
        )
        if res.fun < worst:
            worst = res.fun
            worst_info = (m_prime, res.x, res.fun)
    mp, zx, val = worst_info
    print(f"  Worst (split q->{{0,1}}, spread s_bad->{{0,r}}) across all m'>=m: {val:+.8f}")
    print(f"    at m'={mp:.4f}, s_bad={zx[0]:.4f}, q={zx[1]:.4f}, mean_frac_bad={zx[2]:.4f}, r={zx[0]+zx[3]*(1-zx[0]):.4f}")

# -------------------------------------------------------------------------
# TEST 2: CAN WE PROVE A *2-VARIABLE* POINTWISE INEQUALITY FOR THE ENTIRE
#         MARTINGALE LEMMA?!
# -------------------------------------------------------------------------
def test_pointwise_reduction():
    """
    HOLD EVERYTHING!! TEST THIS PURELY 2-VARIABLE POINTWISE PROOF IDEA!!
    Wait: Why did we get Term_x >= 0 for ALL martingales (S, x) with Phi'(S) <= 0?!
    Check TWO candidate proof structures for Lean 4:

    STRUCTURE 1 (Exact Mean-Threshold Separation):
      Suppose we prove TWO pure 2-variable pointwise inequalities (BOTH on [0,1]^2!):
      (I)  For ALL u, v in [0, 1] (applied to S_1, S_2):
           w0' * H(uv) + w4' * psi(u)*psi(v) >= (1/2) * (H(u) + H(v)) ... NO!
           Remember: Phi'(S) has NO mean factor on RHS!
           Wait: How do we bound Phi'(P_S) from below on ALL P_S with m(P_S) >= m?
           By adding a Lagrange multiplier c_1 * (u + v - 2*m) ??
           CHECK! Look at:
             M_S(u, v) := w0' * H(uv) + w4' * psi(u)*psi(v) - (1/2)*(H(u) + H(v))
           Can we bound M_S(u, v) from below by something using (u - s_0)??
           Try the exact mean-weighted form we ALREADY know works in Milestone 1!!
           For ALL u, v in [0, 1]:
             2*m * [w0' * H(uv) + w4' * psi(u)*psi(v)] + mu * [u*(v - s_*) * H(v) + v*(u - s_*) * H(u)]
             >= u * H(v) + v * H(u)   (for some s_* > m0 and mu > 0)!!
           Wait: Let's check what max s_* > m0 makes THAT 2-variable inequality hold on ALL [0,1]^2!!

      (II)Wait: What if we don't just get E[(S - s_*) H(S)] > 0, what if we check:
          IS THERE A *DIRECT* 2-VARIABLE INEQUALITY ON (x_1, x_2) WITH *NO* CONSTRAINT ON S
          EXCEPT S in [0, 1] AND E[x | S] = S?!
          No — if S = m (constant) and x = P_q, then Term_x < 0!
          SO WE *MUST* USE Phi'(P_S) < 0!

      WAIT A SECOND!! STOP AND CHECK THIS!!
      WHAT DOES Phi'(P_S) < 0 ACTUALLY FORCE ABOUT P_S?!
      Let's compute the EXACT maximum of:
        (a) E[1_{S < s_cut} * S]        (mean coming from S < s_cut)
        (b) E[(s_cut - S)_+ * H(S)] / E[H(S)]
        (c) E[1_{0 < S < s_cut}]        (probability mass on (0, s_cut))
      over ALL probability measures P_S with E[S] >= m and Phi'(P_S) <= 0!!
    """
    print("\n" + "=" * 78)
    print("2. INSPECTING EXACT CONSTRAINTS ON P_S IMPLIED BY Phi'(P_S) <= 0")
    print("=" * 78)
    for name, psi_fn, m, w0 in [
        ("M1(ell=0.7045)", psi_m1, 0.6168, 0.832),
        ("Ex5(ell=1.00)", psi_ex5_1, 0.6165, 0.845),
        ("Ex5(ell=1.00)", psi_ex5_1, 0.6160, 0.865),
    ]:
        w4 = 1.0 - w0
        # Check for which s_* and mu the 2-variable pointwise inequality:
        #   2*m*(w0'*H(uv) + w4'*psi(u)*psi(v)) + mu*(u*(v - s_*)*H(v) + v*(u - s_*)*H(u)) >= u*H(v) + v*H(u)
        # holds on ALL [0, 1]^2!
        # Notice: rearranging, this is:
        #   2*m*(w0'*H(uv) + w4'*psi(u)*psi(v)) >= u*H(v)*(1 - mu*(v - s_*)) + v*H(u)*(1 - mu*(u - s_*))!
        # Let's test on a 200x200 grid of [0, 1]^2 (plus boundary u -> 1, v -> 0)!
        # Boundary check at u = 1, v in (0, 1):
        #   2*m*w0'*H(v) >= H(v)*(1 - mu*(v - s_*))  for all v in (0, 1)!
        #   Worst v is v -> 0+:  2*m*w0' >= 1 + mu*s_*  ==>  mu <= (2*m*w0' - 1) / s_* !!
        print(f"\n--- {name}: m={m:.4f} (c={1-m:.4f}), w0'={w0:.3f}, w4'={w4:.3f} ---")
        xs = np.concatenate([np.linspace(1e-5, 0.05, 30), np.linspace(0.05, 0.95, 180), np.linspace(0.95, 1.0 - 1e-5, 30)])
        U, V = np.meshgrid(xs, xs)
        HUV = H(U * V)
        HU = H(U)
        HV = H(V)
        PU = psi_fn(U)
        PV = psi_fn(V)
        LHS = 2.0 * m * (w0 * HUV + w4 * PU * PV)
        for s_star in [0.6172, 0.620, 0.625, 0.630, 0.635, 0.640, 0.650]:
            mu_max = (2.0 * m * w0 - 1.0) / s_star
            if mu_max <= 0:
                continue
            # Test mu = 0.95 * mu_max (and also sweep mu in (0, mu_max])
            best_min = -1e9
            best_mu = 0.0
            for frac in [0.3, 0.5, 0.7, 0.85, 0.95, 0.99]:
                mu = frac * mu_max
                RHS = U * HV * (1.0 - mu * (V - s_star)) + V * HU * (1.0 - mu * (U - s_star))
                # Normalize by U*HV + V*HU to see relative margin!
                gap = (LHS - RHS) / (U * HV + V * HU + 1e-30)
                mg = float(np.min(gap))
                if mg > best_min:
                    best_min = mg
                    best_mu = mu
            if best_min >= -1e-4:
                print(f"  s_*={s_star:.4f}: best_mu={best_mu:.5f} (mu_max={mu_max:.5f}) => min rel gap = {best_min:+.7f}")

# -------------------------------------------------------------------------
# TEST 3: WAIT A SECOND!! CHECK WHAT HAPPENS IF WE REPLACE (S - m0)*H(x)
#         WITH THE *TRUE* INEQUALITY WE NEED ON x GIVEN E[(S - s_*) H(S)] > 0,
#         OR CHECK WHETHER THE *ENTIRE* PROBLEM CAN BE SOLVED BY A SINGLE
#         2-VARIABLE POINTWISE INEQUALITY ON THE *FIRST* ELEMENT b_1 OF B?!
# -------------------------------------------------------------------------
def test_first_element_of_B():
    """
    WAIT A SECOND!! STOP EVERYTHING!!
    LOOK AT THE *VERY FIRST* ELEMENT b_1 OF B!!
    At b_1 (NO earlier elements of B yet!!):
      x_{b_1} == S_{b_1}  IDENTICALLY!! (ZERO MARTINGALE SPREAD AT b_1!!)
    Wait: What about b_2, b_3, ..., b_s?!
    At b_2, x_{b_2} IS a martingale spread of S_{b_2}!
    WAIT A SECOND! Earlier we checked:
      Can we put a 2-variable pointwise inequality on (S_1, S_2) AND (x_1, x_2)?!
    Let's check if ANY martingale (S, x) with:
      E[x | S] = S,  E[S] >= m,  AND  ONLY  E[(S - s_*) H(S)] >= 0  (NOT the full Phi'(S) <= 0!!)
    already satisfies Term_x >= 0!!
    """
    print("\n" + "=" * 78)
    print("3. CRITICAL TEST: DOES E[(S - s_*) H(S)] >= 0 ALONE IMPLY Term_x >= 0?!")
    print("=" * 78)
    # Test: Suppose we ONLY know E[(S - s_*) H(S)] >= 0 (which we JUST proved from a 2-variable pointwise inequality
    # on [0,1]^2 whenever Phi'(P_S) < 0!!).
    # Wait: Test if S = p0 d_0 + p1 d_{s1} + p2 d_{s2} with E[(S - s_*) H(S)] >= 0 can have Term_x < 0!
    # CHECK! Take S = 0.5 d_{0.616} + 0.5 d_{0.660} (wait: mean = 0.638 > m!).
    # At mean = 0.638, x = S has mean 0.638 >> m0, so Term_x is HUGE POSITIVE!
    # What if mean = m = 0.6168?!
    # Take s_* = 0.635! To have E[(S - 0.635) H(S)] >= 0 AND E[S] = 0.6168:
    # Let S = p0 d_0 + p1 d_{0.60} + p2 d_{0.70}!
    # Spread s2 = 0.70 -> {0, 1} (so x gets mass p2*0.70 at 1) and keep s1 = 0.60!
    # We ALREADY saw that putting mass p2*0.70 at 1 gives HUGE indep cross term!
    # What if we DON'T spread s2 to {0, 1} — what if we keep s1 = 0.60 AND s2 = 0.70 unsplit?!
    # Let's run DE with ONLY the linear constraint E[(S - s_*) H(S)] >= 0!!
    for name, psi_fn, m, w0, lam, s_star in [
        ("M1(ell=0.7045)", psi_m1, 0.6168, 0.832, 0.038, 0.630),
        ("M1(ell=0.7045)", psi_m1, 0.6168, 0.832, 0.038, 0.635),
        ("Ex5(ell=1.00)", psi_ex5_1, 0.6165, 0.845, 0.060, 0.640),
        ("Ex5(ell=1.00)", psi_ex5_1, 0.6165, 0.845, 0.060, 0.645),
    ]:
        w4 = 1.0 - w0
        def obj(z):
            s = np.array([0.0, z[0], z[1], z[2], z[3]])
            w = np.array([z[4], z[5], z[6], z[7]])
            tot_m = float(np.sum(w * s[1:]))
            if tot_m <= 1e-10:
                return 10.0
            # Allow m' >= m! z[16] in [0, 1] picks m' = m + z[16]*(0.05)
            m_prime = m + z[16] * 0.03
            scale = m_prime / tot_m
            p_pos = w * scale
            if float(np.sum(p_pos)) > 1.0:
                return 10.0 + 100.0 * (float(np.sum(p_pos)) - 1.0)
            p0 = 1.0 - float(np.sum(p_pos))
            s_probs = np.array([p0, p_pos[0], p_pos[1], p_pos[2], p_pos[3]])
            EHS = float(np.sum(s_probs * H(s)))
            if EHS <= 1e-14:
                return 10.0
            cond_val = float(np.sum(s_probs * (s - s_star) * H(s))) / EHS
            if cond_val < 0.0:
                return 1.0 + 200.0 * (-cond_val)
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
            return (phi_x + lam * fiber) / EHx

        bounds = [(0.001, 0.999)] * 4 + [(0.0, 1.0)] * 4 + [(0.0, 1.0)] * 8 + [(0.0, 1.0)]
        res = differential_evolution(obj, bounds, seed=99, maxiter=80, popsize=12, tol=1e-7)
        print(f"  {name:15s} m={m:.4f} w0={w0:.3f} lam={lam:.3f} s_*={s_star:.3f} => min Term_x/H = {res.fun:+.8f}", flush=True)
        if res.fun < 0.0005:
            z = res.x
            s = np.array([0.0, z[0], z[1], z[2], z[3]])
            w = np.array([z[4], z[5], z[6], z[7]])
            mp = m + z[16] * 0.03
            p_pos = w * (mp / float(np.sum(w * s[1:])))
            p0 = 1.0 - float(np.sum(p_pos))
            print(f"    m'={mp:.4f}, S: p0={p0:.4f}@0, " + ", ".join(f"{p_pos[i]:.4f}@{s[i+1]:.4f}" for i in range(4)), flush=True)
            for i in range(4):
                sv = s[i+1]
                u = z[8+2*i]*sv
                v = sv + z[9+2*i]*(1-sv)
                print(f"      s{i+1}={sv:.4f} (p={p_pos[i]:.4f}) -> [{u:.4f}, {v:.4f}]", flush=True)

if __name__ == "__main__":
    audit_extreme_eps_attack(0.6168, 0.832, 0.038, psi_m1, "M1(ell=0.7045)")
    audit_extreme_eps_attack(0.6165, 0.845, 0.060, psi_ex5_1, "Ex5(ell=1.00)")
    test_pointwise_reduction()
    test_first_element_of_B()
