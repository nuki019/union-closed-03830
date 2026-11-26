"""
Test the Martingale Fiber Inequality (Greedy Ordering + A-Frozen Fiber Bound)!
Given a coordinate j in B at termination of the greedy loop:
  S = P(X_j = 0 | X_A),  x = P(X_j = 0 | X_A, X_{B,<j})
  Constraints:
    (F1) E[x | S] = S   (martingale / mean-preserving spread)
    (F2) E[S] = E[x] >= m
    (F3) Phi'(P_S) := w0' * E_{P_S x P_S}[H(uv)] + w4' * (E_{P_S}[psi])^2 - (1 + gamma) * E[H(S)] <= 0
  Goal: Check if FOR ALL (S, x) satisfying (F1)-(F3),
    Term_x := w0' * E_{P_x x P_x}[H(uv)] + w4' * (E_{P_x}[psi])^2 + lam * E[(S - m0) * H(x)] - (1 + gamma) * E[H(x)] >= 0!

We test this with an adversarial global optimizer (differential_evolution + L-BFGS/SLSQP + targeted attacks)
using Costa-Sadhu's EXACT Example 5 profile psi(x) = sqrt(H(g_ell(x))) (and also idealized sqrt(ln 2) upper check).
"""
import numpy as np
from scipy.optimize import differential_evolution, minimize

LN2 = np.log(2.0)
M0 = 0.61711475  # Proven Milestone 1 constant (c0 = 0.38288525)

def H(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 1e-15) & (x < 1.0 - 1e-15)
    xm = x[mask]
    out[mask] = -xm * np.log(xm) - (1.0 - xm) * np.log(1.0 - xm)
    return out.item() if out.ndim == 0 else out

# Costa-Sadhu / Liu Example 5 profile: r_ell(x, y) = xy * (1 + ell^2 * (1-x)*(1-y))
# Wait: for ell_0 in Costa-Sadhu, let's check what ell_0 is optimal (ell_0 around 0.996 or 1.0, or Jiang's psi!).
# Let's implement BOTH:
#   (a) Costa-Sadhu's Example 5: psi_CS(x) = sqrt(H(x^2 * (1 + ell^2 * (1-x)^2)))
#   (b) Jiang's Example 4 profile (which reaches sqrt(ln 2) at x* = 0.690908!)
def psi_ex5(x, ell=0.996):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + (ell * ell) * (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

def psi_jiang(x):
    """Exact profile from Jiang (2609.08291) Section 5 (proven K(x,y) >= psi(x)*psi(y)!)."""
    x = np.asarray(x, dtype=float)
    x_star = 172727.0 / 250000.0
    z = 181.0 / 256.0
    A = 179.0 / 250.0
    B = 721.0 / 1000.0
    sigma = 99999999.0 / 100000000.0
    h_star = H(x_star)
    hp_star = np.log((1.0 - x_star) / x_star)
    E = -(hp_star / (2.0 * h_star)) * (x - x_star) - 0.7 * (x - x_star)**2
    D = np.where(x <= 0.5, H(x),
        np.where(x <= z, LN2, (LN2 / H(z * z)) * H(x * x)))
    phi = sigma * np.sqrt(np.maximum(0.0, D * H(x) / h_star)) * np.exp(E)
    s = np.sqrt(np.maximum(0.0, H(x * x)))
    theta = np.clip((x - A) / (B - A), 0.0, 1.0)
    return np.where(x <= A, phi, np.where(x >= B, s, (1.0 - theta) * phi + theta * s))

def eval_1d_functional(probs, vals, w0, w4, psi_fn, gamma=0.0):
    """Compute Phi'_gamma(mu) and E[H] for discrete measure (probs, vals)."""
    probs = np.asarray(probs, dtype=float)
    vals = np.asarray(vals, dtype=float)
    EH = float(np.sum(probs * H(vals)))
    if EH <= 1e-14:
        return 0.0, 0.0
    indep = float(np.sum(np.outer(probs, probs) * H(np.outer(vals, vals))))
    p_psi = float(np.sum(probs * psi_fn(vals)))
    phi = w0 * indep + w4 * (p_psi * p_psi) - (1.0 + gamma) * EH
    return phi, EH

def eval_martingale(s_probs, s_vals, x_cond_probs, x_cond_vals, w0, w4, lam, psi_fn, m0=M0, gamma=0.0):
    """
    Evaluate:
      - mean = E[S] = E[x]
      - phi_S / E[H(S)]
      - Term_x / E[H(x)]
    where for each i, given S = s_vals[i], x takes values x_cond_vals[i] with probs x_cond_probs[i]
    having conditional mean s_vals[i].
    """
    phi_S, EHS = eval_1d_functional(s_probs, s_vals, w0, w4, psi_fn, gamma=gamma)
    # Build joint & marginal of x
    all_p = []
    all_x = []
    all_s = []
    for i in range(len(s_probs)):
        if s_probs[i] <= 0:
            continue
        for j in range(len(x_cond_probs[i])):
            pj = s_probs[i] * x_cond_probs[i][j]
            if pj > 0:
                all_p.append(pj)
                all_x.append(x_cond_vals[i][j])
                all_s.append(s_vals[i])
    all_p = np.array(all_p)
    all_x = np.array(all_x)
    all_s = np.array(all_s)
    phi_x, EHx = eval_1d_functional(all_p, all_x, w0, w4, psi_fn, gamma=gamma)
    fiber_term = float(np.sum(all_p * (all_s - m0) * H(all_x)))
    term_x = phi_x + lam * fiber_term
    mean = float(np.sum(np.asarray(s_probs, dtype=float) * np.asarray(s_vals, dtype=float)))
    rS = phi_S / EHS if EHS > 1e-14 else 0.0
    rx = term_x / EHx if EHx > 1e-14 else 0.0
    return mean, rS, rx, phi_S, term_x, EHS, EHx

def test_targeted_attacks(m=0.6165, w0=0.84, lam=0.06, psi_fn=psi_jiang):
    w4 = 1.0 - w0
    print("=" * 74)
    print(f"TARGETED ATTACKS: m={m:.6f} (c={1-m:.6f}), w0'={w0:.4f}, w4'={w4:.4f}, lam={lam:.4f}")
    print("=" * 74)
    # First check what distributions S satisfy Phi'(S) <= 0!
    print("\n[Check 1] Values of Phi'(P_q)/H(P_q) for P_q = (1-a)d_0 + a d_q (a=m/q):")
    neg_qs = []
    for q in np.linspace(m, 0.95, 35):
        a = m / q
        phi, eh = eval_1d_functional([1 - a, a], [0.0, q], w0, w4, psi_fn)
        r = phi / eh
        if r <= 0:
            neg_qs.append(q)
        if abs(q - 0.69) < 0.08 or r <= 0.002:
            print(f"  q={q:.4f}, a={a:.4f}: Phi'(P_q)/H = {r:+.8f}")
    if neg_qs:
        print(f"  => Phi'(P_q) <= 0 ONLY for q in [{min(neg_qs):.4f}, {max(neg_qs):.4f}]!")
    else:
        print("  => Phi'(P_q) > 0 for ALL q! (Wait: check non-P_q!)")

    # Attack 1: S = (1-a-eps)d_0 + a d_q + eps d_y, x|(S=q) splits to {0, 1}, x|(S=y) = y
    print("\n[Attack 1] S = (1-a-eps)d_0 + a d_q + eps d_y, split S=q to {0,1}:")
    q = 0.6909
    for y in [0.01, 0.1, 0.3, 0.5]:
        eps = 1e-4
        a = (m - eps * y) / q
        p0 = 1.0 - a - eps
        mean, rS, rx, *_ = eval_martingale(
            [p0, a, eps], [0.0, q, y],
            [[1.0], [1.0 - q, q], [1.0]],
            [[0.0], [0.0, 1.0], [y]],
            w0, w4, lam, psi_fn
        )
        print(f"  y={y:.2f}: mean={mean:.6f}, Phi'(S)/H(S)={rS:+.6f}, Term_x/H(x)={rx:+.6f}")

    # Attack 2: S = (1-a')d_0 + a' d_{q'} (with q' where Phi'(S) <= 0), split S=q' to {0, q_big}
    print("\n[Attack 2] S = P_{q'}, split S=q' into (1 - q'/q2)d_0 + (q'/q2)d_{q2}:")
    for q1 in [0.66, 0.67, 0.68, 0.69, 0.70, 0.72]:
        a1 = m / q1
        for q2 in [q1, 0.6909, 0.75, 0.85, 0.99]:
            if q2 < q1:
                continue
            mean, rS, rx, *_ = eval_martingale(
                [1 - a1, a1], [0.0, q1],
                [[1.0], [1.0 - q1 / q2, q1 / q2]],
                [[0.0], [0.0, q2]],
                w0, w4, lam, psi_fn
            )
            if rS <= 0.001:
                print(f"  q1={q1:.4f} -> q2={q2:.4f}: Phi'(S)/H(S)={rS:+.6f}, Term_x/H(x)={rx:+.6f}")

    # Attack 3: WAIT A SECOND!! WHAT ABOUT A 2-POINT S = p1 d_{s1} + p2 d_{s2} WITH s1 < m0 < s2,
    #           WHERE Phi'(S) <= 0, AND WE SPLIT s2 TO {0, 1} WHILE KEEPING x = s1 (OR SPLITTING s1 TO {0, q})?!
    # CHECK THIS!! THIS IS THE MOST DANGEROUS ATTACK OF ALL!!
    print("\n[Attack 3 - CRITICAL!!] S = p0 d_0 + p1 d_{s1} + p2 d_{s2} (s1 < m0 < s2),")
    print("  split s2 to {0, 1} (so H(x|s2)=0), and keep s1 unsplit OR split s1 to {0, q}!!")
    worst_rx = 1e9
    worst_cfg = None
    rng = np.random.default_rng(42)
    for _ in range(100000):
        # random 3-point S on [0, 1] with mean = m
        s1 = rng.uniform(0.01, M0)
        s2 = rng.uniform(M0, 0.95)
        # choose p1, p2 >= 0 with p1*s1 + p2*s2 = m and p1 + p2 <= 1
        p2_max = min(1.0, m / s2)
        p2 = rng.uniform(0.5 * p2_max, p2_max)
        p1 = (m - p2 * s2) / s1
        if p1 < 0 or p1 + p2 > 1.0:
            continue
        p0 = 1.0 - p1 - p2
        phi_S, EHS = eval_1d_functional([p0, p1, p2], [0.0, s1, s2], w0, w4, psi_fn)
        if phi_S > 0:
            continue
        # Now try evil spreads of s1 and s2!
        # Spread A: s2 -> (1-s2)d_0 + s2 d_1 (kills H(x) on s2!), s1 -> stay s1
        # Spread B: s2 -> (1-s2/q2)d_0 + (s2/q2)d_{q2}, s1 -> (1-s1/q1)d_0 + (s1/q1)d_{q1}
        for q2_mode in [1.0, s2]:
            for q1_mode in [s1, 0.6909]:
                if q1_mode < s1:
                    continue
                xc2_p = [1.0 - s2 / q2_mode, s2 / q2_mode] if q2_mode > s2 else [1.0]
                xc2_v = [0.0, q2_mode] if q2_mode > s2 else [s2]
                xc1_p = [1.0 - s1 / q1_mode, s1 / q1_mode] if q1_mode > s1 else [1.0]
                xc1_v = [0.0, q1_mode] if q1_mode > s1 else [s1]
                mean, rS, rx, *_ = eval_martingale(
                    [p0, p1, p2], [0.0, s1, s2],
                    [[1.0], xc1_p, xc2_p],
                    [[0.0], xc1_v, xc2_v],
                    w0, w4, lam, psi_fn
                )
                if rx < worst_rx:
                    worst_rx = rx
                    worst_cfg = (p0, p1, p2, s1, s2, q1_mode, q2_mode, rS, rx)
    if worst_cfg is not None:
        p0, p1, p2, s1, s2, q1m, q2m, rS, rx = worst_cfg
        print(f"  WORST Attack 3 found: rx = {rx:+.8f} (rS = {rS:+.8f})")
        print(f"    S = {p0:.4f} d_0 + {p1:.4f} d_{s1:.4f} + {p2:.4f} d_{s2:.4f}")
        print(f"    spread: s1 -> {{0, {q1m:.4f}}}, s2 -> {{0, {q2m:.4f}}}")
    else:
        print("  NO feasible S with Phi'(S) <= 0 found in 100k samples!")

def global_adversarial_search(m=0.6165, w0=0.84, lam=0.06, psi_fn=psi_jiang):
    """
    UNRESTRICTED adversarial search over general 4-point S and 2-point conditional spreads x|S!
    Try to find ANY (S, x) with E[x|S]=S, E[S]>=m, Phi'(S)<=0, and Term_x < 0!
    """
    w4 = 1.0 - w0
    print("\n" + "=" * 74)
    print(f"UNRESTRICTED ADVERSARIAL SEARCH: m={m:.6f} (c={1-m:.6f}), w0'={w0:.4f}, lam={lam:.4f}")
    print("=" * 74)
    # Parameterize 4-point S: s0=0, s1, s2, s3 in [0, 1] with probs p0, p1, p2, p3.
    # For each si (i=1,2,3), x|si is 2-point on [0, 1]: u_i in [0, si], v_i in [si, 1] with prob
    #   alpha_i = (v_i - si)/(v_i - u_i) at u_i, 1 - alpha_i at v_i!
    # That covers ALL extreme points of 2-point conditional spreads!
    def obj(z):
        s1, s2, s3 = z[0], z[1], z[2]
        # weights via softmax or simplex -> rescale mean >= m
        w1, w2, w3 = z[3], z[4], z[5]
        # normalize so p1*s1 + p2*s2 + p3*s3 = m (if possible)
        tot_m = w1 * s1 + w2 * s2 + w3 * s3
        if tot_m <= 1e-9:
            return 10.0
        scale = m / tot_m
        p1, p2, p3 = w1 * scale, w2 * scale, w3 * scale
        if p1 + p2 + p3 > 1.0:
            # shift remaining mass to s=1
            return 10.0 + (p1 + p2 + p3 - 1.0) * 100.0
        p0 = 1.0 - p1 - p2 - p3
        s_probs = [p0, p1, p2, p3]
        s_vals = [0.0, s1, s2, s3]
        phi_S, EHS = eval_1d_functional(s_probs, s_vals, w0, w4, psi_fn)
        rS = phi_S / EHS if EHS > 1e-14 else 0.0
        if rS > 0:
            return 1.0 + 100.0 * rS  # penalty for violating Phi'(S) <= 0!
        # conditional spreads for s1, s2, s3
        xc_p = [[1.0]]
        xc_v = [[0.0]]
        for idx, sv in enumerate([s1, s2, s3]):
            u = z[6 + 2 * idx] * sv                # in [0, sv]
            v = sv + z[7 + 2 * idx] * (1.0 - sv)   # in [sv, 1]
            if v - u < 1e-10:
                xc_p.append([1.0])
                xc_v.append([sv])
            else:
                alpha = (v - sv) / (v - u)
                xc_p.append([alpha, 1.0 - alpha])
                xc_v.append([u, v])
        mean, rS2, rx, *_ = eval_martingale(s_probs, s_vals, xc_p, xc_v, w0, w4, lam, psi_fn)
        return rx

    bounds = [
        (0.001, 0.999), (0.001, 0.999), (0.001, 0.999),  # s1, s2, s3
        (0.0, 1.0), (0.0, 1.0), (0.0, 1.0),              # w1, w2, w3
        (0.0, 1.0), (0.0, 1.0),                          # u1, v1
        (0.0, 1.0), (0.0, 1.0),                          # u2, v2
        (0.0, 1.0), (0.0, 1.0),                          # u3, v3
    ]
    res = differential_evolution(obj, bounds, seed=42, maxiter=80, popsize=12, tol=1e-6, polish=True)
    print(f"  DE minimum Term_x / E[H(x)] = {res.fun:+.8f}")
    # Inspect the worst solution found!
    z = res.x
    s1, s2, s3 = z[0], z[1], z[2]
    w1, w2, w3 = z[3], z[4], z[5]
    scale = m / (w1 * s1 + w2 * s2 + w3 * s3)
    p1, p2, p3 = w1 * scale, w2 * scale, w3 * scale
    p0 = 1.0 - p1 - p2 - p3
    print(f"  Worst S: p0={p0:.4f}@0, p1={p1:.4f}@{s1:.4f}, p2={p2:.4f}@{s2:.4f}, p3={p3:.4f}@{s3:.4f}")
    for idx, sv in enumerate([s1, s2, s3]):
        u = z[6 + 2 * idx] * sv
        v = sv + z[7 + 2 * idx] * (1.0 - sv)
        print(f"    s{idx+1}={sv:.4f} -> spread [{u:.4f}, {v:.4f}]")
    return res.fun

if __name__ == "__main__":
    # First test a grid of (m, w0, lam) with Jiang's exact profile!
    for m, w0, lam in [
        (0.6169, 0.830, 0.035),
        (0.6165, 0.840, 0.055),
        (0.6160, 0.855, 0.080),
        (0.6155, 0.870, 0.105),
    ]:
        test_targeted_attacks(m=m, w0=w0, lam=lam, psi_fn=psi_jiang)
        global_adversarial_search(m=m, w0=w0, lam=lam, psi_fn=psi_jiang)
