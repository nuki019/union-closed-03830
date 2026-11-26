"""
TEST THE BUMP-FUNCTION 2D POINTWISE PROOF OF c_UC >= 0.3832 (using M1 ell0=1409/2000!)
AND c_UC >= 0.3835 (using Ex5 ell=1.00)!

Define the smooth nonnegative bump supported ONLY on [q0 - r, q0 + r]:
  B_+(s) = max(0, 1 - ((s - q0)/r)^2) * H(s)
and the zero-thresholded bump:
  b_tilde(s) = B_+(s) - eps0 * H(s)

Step A (PURE 2-VARIABLE POINTWISE INEQUALITY ON [0, 1]^2):
  2*m * [ w0' * H(uv) + w4' * psi(u)*psi(v) ]
    + mu * [ u * b_tilde(v) + v * b_tilde(u) ]
    >= (1 + gamma) * [ u * H(v) + v * H(u) ]      for ALL u, v in [0, 1]!
Integrating against P_S x P_S (when m(P_S) >= m and Phi'_gamma(P_S) < 0) IMMEDIATELY proves:
  E_{P_S}[b_tilde(S)] > 0    (i.e. E_{P_S}[B_+(S)] > eps0 * E_{P_S}[H(S)]!!).

Step B (CHECK UNCONSTRAINED BILINEAR MARTINGALE INEQUALITY):
  B_bump(S, x) := [ w0'*E[H(x1*x2)] + w4'*(E[psi(x)])^2 + lam*E[(S - m0)*H(x)] - (1+gamma)*E[H(x)] ]
                  - kappa * E[H(x)] * E[b_tilde(S)]  >=  0
  for ALL martingales (S, x) with E[x | S] = S and E[S] >= m (NO constraint on P_S!!).
We test ALL analytical corner cases (S = delta_m, S = P_q, S = P_0.78, Attack 1, Attack 5)
AND adversarial global optimization (explicitly including the p0=0 boundary!).

Step C (TEST IF STEP B ITSELF HAS A PURE 2D + 1D POINTWISE PROOF FOR ARBITRARY SUPPORT!!):
  Check if we can decompose Step B into:
    (B1) 2D pointwise inequality on (x1, x2) in [0, 1]^2:
         2*m*[w0'*H(x1*x2) + w4'*psi(x1)*psi(x2)] - (1+gamma)*[x2*H(x1) + x1*H(x2)]
         >= H(x1)*g(x2) + H(x2)*g(x1) - [x2*d(x1)*H(x1) + x1*d(x2)*H(x2)]
    (B2) 1D martingale inequality for fixed s in [0, 1] and x|(S=s)!!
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

def make_b_tilde(q0, r, eps0):
    def fn(s):
        s = np.asarray(s, dtype=float)
        bump = np.maximum(0.0, 1.0 - ((s - q0) / r) ** 2)
        return (bump - eps0) * H(s)
    return fn

def eval_1d(probs, vals, w0, w4, psi_fn, gamma=0.0):
    probs = np.asarray(probs, dtype=float)
    vals = np.asarray(vals, dtype=float)
    EH = float(np.sum(probs * H(vals)))
    if EH <= 1e-15:
        return 0.0, 0.0
    indep = float(np.sum(np.outer(probs, probs) * H(np.outer(vals, vals))))
    p_psi = float(np.sum(probs * psi_fn(vals)))
    return w0 * indep + w4 * (p_psi * p_psi) - (1.0 + gamma) * EH, EH

# -------------------------------------------------------------------------
# STEP A: Check 2D Pointwise Inequality on [0, 1]^2 for b_tilde!
# -------------------------------------------------------------------------
def check_step_A(name, psi_fn, m, w0, q0, r, eps0, mu, gamma=0.0):
    w4 = 1.0 - w0
    bt = make_b_tilde(q0, r, eps0)
    # Dense grid including near 0, near 1, near q0, near m
    xs = np.unique(np.concatenate([
        np.geomspace(1e-7, 1e-2, 25),
        np.linspace(0.01, 0.55, 60),
        np.linspace(0.55, 0.80, 120),
        np.linspace(0.80, 0.99, 40),
        1.0 - np.geomspace(1e-7, 1e-2, 25),
    ]))
    U, V = np.meshgrid(xs, xs)
    HU, HV = H(U), H(V)
    LHS = 2.0 * m * (w0 * H(U * V) + w4 * psi_fn(U) * psi_fn(V)) + mu * (U * bt(V) + V * bt(U))
    RHS = (1.0 + gamma) * (U * HV + V * HU)
    denom = U * HV + V * HU + 1e-30
    rel = (LHS - RHS) / denom
    idx = np.unravel_index(np.argmin(rel), rel.shape)
    min_rel = float(rel[idx])
    # Also check exact boundary u -> 1, v -> 0+: 2*m*w0 - mu*eps0 >= 1 + gamma
    bdry = 2.0 * m * w0 - mu * eps0 - (1.0 + gamma)
    print(f"  [Step A] {name:14s} m={m:.4f}(c={1-m:.4f}) w0={w0:.3f} q0={q0:.3f} r={r:.3f} eps0={eps0:.2f} mu={mu:.4f}")
    print(f"           min_rel_2D = {min_rel:+.7f} at (u={U[idx]:.5f}, v={V[idx]:.5f}); bdry(1,0+) = {bdry:+.7f}")
    return min(min_rel, bdry)

# -------------------------------------------------------------------------
# STEP B: Exhaustive Adversarial Test of Unconstrained B_bump(S, x) >= 0!
# -------------------------------------------------------------------------
def check_step_B(name, psi_fn, m, w0, lam, q0, r, eps0, kappa, gamma=0.0):
    w4 = 1.0 - w0
    bt = make_b_tilde(q0, r, eps0)

    def eval_B(s_probs, s_vals, xc_p, xc_v):
        all_p, all_x, all_s = [], [], []
        for i in range(len(s_probs)):
            if s_probs[i] <= 0:
                continue
            for j in range(len(xc_p[i])):
                pj = s_probs[i] * xc_p[i][j]
                if pj > 0:
                    all_p.append(pj); all_x.append(xc_v[i][j]); all_s.append(s_vals[i])
        all_p, all_x, all_s = np.array(all_p), np.array(all_x), np.array(all_s)
        phi_x, EHx = eval_1d(all_p, all_x, w0, w4, psi_fn, gamma=gamma)
        if EHx <= 1e-15:
            return 10.0
        fiber = float(np.sum(all_p * (all_s - M0) * H(all_x)))
        s_pen = float(np.sum(np.asarray(s_probs) * bt(s_vals)))
        return (phi_x + lam * fiber) / EHx - kappa * s_pen

    # Corner 1: S = delta_m, x = P_q for all q in [m, 0.99]
    c1_min = min(
        eval_B([1.0], [m], [[1.0 - m / q, m / q]], [[0.0, q]])
        for q in np.linspace(m, 0.99, 200)
    )
    # Corner 2: S = x = P_q for all q in [m, 0.99]
    c2_min = min(
        eval_B([1.0 - m / q, m / q], [0.0, q], [[1.0], [1.0]], [[0.0], [q]])
        for q in np.linspace(m, 0.99, 200)
    )
    # Corner 3: Attack 1 (S = P_q + eps d_y, spread q -> {0, 1}, keep y) for ALL q in [m, 0.99], y=0.001
    c3_min = min(
        eval_B(
            [1.0 - (m - 1e-5 * 0.001) / q - 1e-5, (m - 1e-5 * 0.001) / q, 1e-5],
            [0.0, q, 0.001],
            [[1.0], [1.0 - q, q], [1.0]],
            [[0.0], [0.0, 1.0], [0.001]]
        )
        for q in np.linspace(m, 0.99, 200)
    )
    # Corner 4: S = delta_{m'} for m' in [m, 0.99], x = P_q (q >= m')
    c4_min = 10.0
    for mp in np.linspace(m, 0.95, 50):
        for q in np.linspace(mp, 0.99, 50):
            v = eval_B([1.0], [mp], [[1.0 - mp / q, mp / q]], [[0.0, q]])
            if v < c4_min:
                c4_min = v
    # Corner 5: S = p1 d_{s1} + p2 d_{s2} (NO p0!), split s1 -> {0, q1}, s2 -> {0, q2} (including {0, 1})
    c5_min = 10.0
    c5_info = None
    rng = np.random.default_rng(777)
    for _ in range(40000):
        mp = m + (0.0 if rng.random() < 0.6 else rng.uniform(0, 0.1))
        s1 = rng.uniform(0.01, mp)
        s2 = rng.uniform(mp, 0.99)
        p1 = (s2 - mp) / (s2 - s1)
        p2 = 1.0 - p1
        q1 = s1 if rng.random() < 0.3 else rng.uniform(s1, 0.999)
        q2 = 1.0 if rng.random() < 0.4 else rng.uniform(s2, 0.999)
        xc1 = ([1.0], [s1]) if q1 <= s1 + 1e-9 else ([1.0 - s1 / q1, s1 / q1], [0.0, q1])
        xc2 = ([1.0], [s2]) if q2 <= s2 + 1e-9 else ([1.0 - s2 / q2, s2 / q2], [0.0, q2])
        v = eval_B([p1, p2], [s1, s2], [xc1[0], xc2[0]], [xc1[1], xc2[1]])
        if v < c5_min:
            c5_min = v
            c5_info = (mp, p1, s1, q1, p2, s2, q2)

    # Corner 6: Global DE allowing p0 = 0 directly (parameterize s_probs on simplex!)
    def obj_de(z):
        # z[0..3]: 4 s values in [0, 1] (with s0 fixed = 0 if z[16] < 0.5 else free!)
        s = np.array([0.0 if z[16] < 0.5 else z[0], z[1], z[2], z[3]])
        raw = np.exp(4.0 * z[4:8])
        probs = raw / np.sum(raw)
        mp = float(np.sum(probs * s))
        if mp < m:
            return 1.0 + 200.0 * (m - mp)
        xc_p, xc_v = [], []
        for i in range(4):
            sv = s[i]
            u = z[8 + 2 * i] * sv
            v = sv + z[9 + 2 * i] * (1.0 - sv)
            if v - u < 1e-10:
                xc_p.append([1.0]); xc_v.append([sv])
            else:
                al = (v - sv) / (v - u)
                xc_p.append([al, 1.0 - al]); xc_v.append([u, v])
        return eval_B(probs, s, xc_p, xc_v)

    bounds = [(0.0, 1.0)] * 4 + [(-2.0, 2.0)] * 4 + [(0.0, 1.0)] * 8 + [(0.0, 1.0)]
    res = differential_evolution(obj_de, bounds, seed=42, maxiter=80, popsize=12, tol=1e-7)

    print(f"  [Step B] {name:14s} lam={lam:.4f} kap={kappa:.5f}:")
    print(f"           C1(S=d_m,x=Pq)={c1_min:+.7f}  C2(S=x=Pq)={c2_min:+.7f}  C3(Atk1)={c3_min:+.7f}")
    print(f"           C4(S=d_m',x=Pq)={c4_min:+.7f}  C5(2pt_no_p0)={c5_min:+.7f}  C6(DE_all)={res.fun:+.7f}")
    if c5_min < 0:
        mp, p1, s1, q1, p2, s2, q2 = c5_info
        print(f"           C5 worst: m'={mp:.4f}, {p1:.3f}@{s1:.4f}->{{0,{q1:.4f}}}, {p2:.3f}@{s2:.4f}->{{0,{q2:.4f}}}")
    return min(c1_min, c2_min, c3_min, c4_min, c5_min, res.fun)

if __name__ == "__main__":
    print("=" * 80)
    print("TESTING BUMP-FUNCTION 2D PROOF (BOTH STEP A AND STEP B!)")
    print("=" * 80)

    # Config 1: Milestone 1's EXACT ALREADY-PROVEN profile (ell0 = 1409/2000) at c = 0.3832 (m = 0.6168)!!
    print("\n>>> CONFIG 1: M1(ell0=1409/2000) at m = 0.6168 (c = 0.3832) <<<")
    check_step_A("M1(ell0)", psi_m1, m=0.6168, w0=0.832, q0=0.685, r=0.055, eps0=0.45, mu=0.0020)
    check_step_B("M1(ell0)", psi_m1, m=0.6168, w0=0.832, lam=0.038, q0=0.685, r=0.055, eps0=0.45, kappa=0.0025)

    # Config 2: M1(ell0) at c = 0.3831 (m = 0.6169) — even bigger margin!
    print("\n>>> CONFIG 2: M1(ell0=1409/2000) at m = 0.6169 (c = 0.3831) <<<")
    check_step_A("M1(ell0)", psi_m1, m=0.6169, w0=0.828, q0=0.686, r=0.048, eps0=0.50, mu=0.0015)
    check_step_B("M1(ell0)", psi_m1, m=0.6169, w0=0.828, lam=0.030, q0=0.686, r=0.048, eps0=0.50, kappa=0.0016)

    # Config 3: Ex5(ell=1.00) at c = 0.3835 (m = 0.6165)!!
    print("\n>>> CONFIG 3: Ex5(ell=1.00) at m = 0.6165 (c = 0.3835) <<<")
    check_step_A("Ex5(1.0)", psi_ex5_1, m=0.6165, w0=0.845, q0=0.715, r=0.070, eps0=0.50, mu=0.0040)
    check_step_B("Ex5(1.0)", psi_ex5_1, m=0.6165, w0=0.845, lam=0.060, q0=0.715, r=0.070, eps0=0.50, kappa=0.0055)

    # Config 4: Ex5(ell=1.00) at c = 0.3840 (m = 0.6160)!!
    print("\n>>> CONFIG 4: Ex5(ell=1.00) at m = 0.6160 (c = 0.3840) <<<")
    check_step_A("Ex5(1.0)", psi_ex5_1, m=0.6160, w0=0.865, q0=0.710, r=0.080, eps0=0.30, mu=0.0050)
    check_step_B("Ex5(1.0)", psi_ex5_1, m=0.6160, w0=0.865, lam=0.095, q0=0.710, r=0.080, eps0=0.30, kappa=0.0120)
