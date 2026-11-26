"""
TEST THE EXACT SECOND-MOMENT POLYNOMIAL PROOF (ZERO BUMP FUNCTIONS!!):
  Step A (PURE 2-VARIABLE POINTWISE INEQUALITY ON [0, 1]^2):
    2*m * [ w0'*H(uv) + w4'*psi(u)*psi(v) ] - (1 + gamma)*[ u*H(v) + v*H(u) ]
      + mu * u * v * (u + v - 2*s_*) >= 0    for ALL u, v in [0, 1]!
  Integrating over P_S x P_S (when m(P_S) >= m and Phi'_gamma(P_S) < 0) IMMEDIATELY gives:
    E[S * (S - s_*)] > 0!!

  Step B (UNCONSTRAINED MARTINGALE INEQUALITY WITH lam = kappa!!):
    J(S, x) := 2*m * [ w0'*E[H(x1*x2)] + w4'*(E[psi(x)])^2 ]
               - 2*(1 + gamma - lam*(s_* - m0)) * E[x]*E[H(x)]
               + 2*lam * ( E[x]*E[S*H(x)] - E[H(x)]*E[S^2] ) >= 0
    for ALL martingales (S, x) with E[x | S] = S and E[S] >= m (NO constraint on P_S!!)!

  Step C (TEST IF STEP B ITSELF REDUCES TO A PURE 2D POINTWISE INEQUALITY ON [0, 1]^2!!):
    Wait: Look at J(S, x) when we bound -E[S^2] >= -E[x^2] AND bound E[S*H(x)]!
    WAIT A SECOND! Can we prove a DIRECT 2-variable inequality on (x1, x2) in [0, 1]^2:
      2*m*[w0'*H(x1*x2) + w4'*psi(x1)*psi(x2)] - 2*(1 - delta)*[x2*H(x1) + x1*H(x2)]/2
        + lam * [ (x2*x1*H(x1) - H(x1)*x2^2) + (x1*x2*H(x2) - H(x2)*x1^2) ] >= 0 ??
    WAIT A SECOND!! STOP AND LOOK AT THAT TERM:
      x2*x1*H(x1) - H(x1)*x2^2 = x2 * H(x1) * (x1 - x2)!!
    SYMMETRIZED:
      x2*H(x1)*(x1 - x2) + x1*H(x2)*(x2 - x1) = (x1 - x2) * (x2*H(x1) - x1*H(x2))!!
    WAIT A SECOND!!
    WHAT IS THE SIGN OF (x1 - x2) * (x2*H(x1) - x1*H(x2)) FOR ALL x1, x2 IN (0, 1)?!
    Divide by x1*x2:
      (x1 - x2) * (H(x1)/x1 - H(x2)/x2)!!
    BECAUSE x |-> H(x)/x IS STRICTLY DECREASING ON (0, 1),
      (x1 - x2) * (H(x1)/x1 - H(x2)/x2) <= 0  EVERYWHERE ON [0, 1]^2!
    (Of course: that's just Cov(x, H(x)/x) <= 0!)
    Let's test BOTH exact J(S, x) AND its exact 2D relaxation in Python right now!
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
# STEP A: Check 2D Pointwise Inequality on [0, 1]^2 with u*v*(u + v - 2*s_*)!
# -------------------------------------------------------------------------
def check_step_A_poly(name, psi_fn, m, w0, s_star, mu, gamma=0.0):
    w4 = 1.0 - w0
    xs = np.unique(np.concatenate([
        np.geomspace(1e-7, 1e-2, 25),
        np.linspace(0.01, 0.55, 50),
        np.linspace(0.55, 0.82, 120),
        np.linspace(0.82, 0.99, 40),
        1.0 - np.geomspace(1e-7, 1e-2, 25),
    ]))
    U, V = np.meshgrid(xs, xs)
    HU, HV = H(U), H(V)
    LHS = 2.0 * m * (w0 * H(U * V) + w4 * psi_fn(U) * psi_fn(V)) + mu * U * V * (U + V - 2.0 * s_star)
    RHS = (1.0 + gamma) * (U * HV + V * HU)
    denom = U * HV + V * HU + 1e-30
    rel = (LHS - RHS) / denom
    idx = np.unravel_index(np.argmin(rel), rel.shape)
    min_rel = float(rel[idx])
    print(f"  [Step A] {name:10s} m={m:.4f}(c={1-m:.4f}) w0={w0:.3f} s*={s_star:.3f} mu={mu:.4f}: "
          f"min_rel_2D = {min_rel:+.7f} at (u={U[idx]:.5f}, v={V[idx]:.5f})")
    return min_rel

# -------------------------------------------------------------------------
# STEP B: Exhaustive Adversarial Test of J(S, x) >= 0 (with lam = kappa!)
# -------------------------------------------------------------------------
def check_step_B_poly(name, psi_fn, m, w0, lam, s_star, gamma=0.0):
    w4 = 1.0 - w0
    def eval_J(s_probs, s_vals, xc_p, xc_v):
        s_probs = np.asarray(s_probs, dtype=float)
        s_vals = np.asarray(s_vals, dtype=float)
        all_p, all_x, all_s = [], [], []
        for i in range(len(s_probs)):
            if s_probs[i] <= 0:
                continue
            for j in range(len(xc_p[i])):
                pj = s_probs[i] * xc_p[i][j]
                if pj > 0:
                    all_p.append(pj); all_x.append(xc_v[i][j]); all_s.append(s_vals[i])
        all_p, all_x, all_s = np.array(all_p), np.array(all_x), np.array(all_s)
        Ex = float(np.sum(all_p * all_x))
        EHx = float(np.sum(all_p * H(all_x)))
        if EHx <= 1e-15 or Ex <= 1e-15:
            return 10.0
        indep = float(np.sum(np.outer(all_p, all_p) * H(np.outer(all_x, all_x))))
        p_psi = float(np.sum(all_p * psi_fn(all_x)))
        ESHx = float(np.sum(all_p * all_s * H(all_x)))
        ES2 = float(np.sum(s_probs * (s_vals ** 2)))
        J = (2.0 * m * (w0 * indep + w4 * p_psi * p_psi)
             - 2.0 * (1.0 + gamma - lam * (s_star - M0)) * Ex * EHx
             + 2.0 * lam * (Ex * ESHx - EHx * ES2))
        return J / (2.0 * Ex * EHx)

    # Check ALL analytical corners!
    # C1: S = delta_m, x = P_q
    c1 = min(eval_J([1.0], [m], [[1.0 - m / q, m / q]], [[0.0, q]]) for q in np.linspace(m, 0.99, 200))
    # C2: S = x = P_q
    c2 = min(eval_J([1.0 - m / q, m / q], [0.0, q], [[1.0], [1.0]], [[0.0], [q]]) for q in np.linspace(m, 0.99, 200))
    # C3: Attack 1 (S = P_q + eps d_y, spread q -> {0, 1}, keep y=0.001) AND S = (1-m)d_0 + m d_1 + eps d_0.001
    c3a = min(
        eval_J(
            [1.0 - (m - 1e-5 * 0.001) / q - 1e-5, (m - 1e-5 * 0.001) / q, 1e-5],
            [0.0, q, 0.001],
            [[1.0], [1.0 - q, q], [1.0]],
            [[0.0], [0.0, 1.0], [0.001]]
        )
        for q in np.linspace(m, 0.9999, 200)
    )
    # Exact Attack 1 limit at S = (1-m)d_0 + m d_1 + eps d_{0+}:
    c3_exact = (2.0 * m * w0 - (1.0 + gamma) - lam * (M0 + 1.0 - s_star))
    # C4: S = delta_{m'} (m' in [m, 0.99]), x = P_q
    c4 = min(
        eval_J([1.0], [mp], [[1.0 - mp / q, mp / q]], [[0.0, q]])
        for mp in np.linspace(m, 0.95, 40)
        for q in np.linspace(mp, 0.99, 40)
    )
    # C5: 2-point S with p0 = 0 (like the C5 that broke bump!)
    c5 = 10.0
    c5_info = None
    rng = np.random.default_rng(777)
    for _ in range(50000):
        mp = m + (0.0 if rng.random() < 0.6 else rng.uniform(0, 0.2))
        s1 = rng.uniform(0.001, mp)
        s2 = rng.uniform(mp, 0.999)
        p1 = (s2 - mp) / (s2 - s1)
        p2 = 1.0 - p1
        q1 = s1 if rng.random() < 0.3 else rng.uniform(s1, 0.999)
        q2 = 1.0 if rng.random() < 0.4 else rng.uniform(s2, 0.999)
        xc1 = ([1.0], [s1]) if q1 <= s1 + 1e-9 else ([1.0 - s1 / q1, s1 / q1], [0.0, q1])
        xc2 = ([1.0], [s2]) if q2 <= s2 + 1e-9 else ([1.0 - s2 / q2, s2 / q2], [0.0, q2])
        v = eval_J([p1, p2], [s1, s2], [xc1[0], xc2[0]], [xc1[1], xc2[1]])
        if v < c5:
            c5 = v; c5_info = (mp, p1, s1, q1, p2, s2, q2)
    # C6: 3-point S (with p0 > 0!) random + DE
    def obj_de(z):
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
        return eval_J(probs, s, xc_p, xc_v)
    bounds = [(0.0, 1.0)] * 4 + [(-2.0, 2.0)] * 4 + [(0.0, 1.0)] * 8 + [(0.0, 1.0)]
    res = differential_evolution(obj_de, bounds, seed=42, maxiter=80, popsize=12, tol=1e-7)

    print(f"  [Step B] {name:10s} lam={lam:.4f} s*={s_star:.3f}:")
    print(f"           C1(d_m,Pq)={c1:+.7f}  C2(Pq,Pq)={c2:+.7f}  C3a(Atk1)={c3a:+.7f}  C3_lim={c3_exact:+.7f}")
    print(f"           C4(d_m',Pq)={c4:+.7f}  C5(2pt)={c5:+.7f}  C6(DE_all)={res.fun:+.7f}")
    if c5 < 0:
        mp, p1, s1, q1, p2, s2, q2 = c5_info
        print(f"           C5 worst: m'={mp:.4f}, {p1:.3f}@{s1:.4f}->{{0,{q1:.4f}}}, {p2:.3f}@{s2:.4f}->{{0,{q2:.4f}}}")

# -------------------------------------------------------------------------
# STEP C: CHECK THE *PURE 2-VARIABLE* POINTWISE INEQUALITY ON (x1, x2) THAT
#         AUTOMATICALLY IMPLIES STEP B FOR *ALL* MARTINGALES OF ARBITRARY SUPPORT!!
# -------------------------------------------------------------------------
def check_step_C_pure2D(name, psi_fn, m, w0, lam, s_star, gamma=0.0):
    """
    HOLD EVERYTHING!! TEST THIS PURE 2D POINTWISE INEQUALITY ON [0, 1]^2!!
    Notice in J(S, x):
      2*m*[w0'*E[H(x1*x2)] + w4'*(E[psi(x)])^2]
      - 2*(1 + gamma - lam*(s_* - m0))*E[x]*E[H(x)]
      + 2*lam*(E[x]*E[S*H(x)] - E[H(x)]*E[S^2])
    WAIT A SECOND!
    Can we replace BOTH E[S*H(x)] AND -E[S^2] by pure functions of (x1, x2)?!
    Wait:
      (1) -E[S^2] >= -E[x^2]  (ALWAYS by Jensen, since t^2 is convex!!).
      (2) What about E[S*H(x)]?!
          Wait: Earlier we noticed E[S*H(x)] can be slightly SMALLER than E[x*H(x)] when x|(S=s)
          spreads to {0, q} (e.g. s=0.617 -> {0, 0.691}: E[S*H(x)] = 0.617*H(x), while E[x*H(x)] = 0.691*H(x)!).
          HOWEVER: E[S*H(x)] is ALWAYS >= 0!
          Wait: If we replace E[S*H(x)] by 0, we lose 2*lam*q*H(q) at P_q!
          INSTEAD: What is the EXACT lower bound on E[S*H(x) - (H(x)/E[x])*S^2]?!
          Check the PURE 2D inequality where we ONLY replace S by x (to see how tight it is):
            2*m*[w0'*H(uv) + w4'*psi(u)*psi(v)]
            - (1 + gamma - lam*(s_* - m0))*(u*H(v) + v*H(u))
            + lam * (u - v) * (v*H(u) - u*H(v))  >=  0!!
    """
    w4 = 1.0 - w0
    xs = np.unique(np.concatenate([
        np.geomspace(1e-6, 1e-2, 20),
        np.linspace(0.01, 0.55, 40),
        np.linspace(0.55, 0.85, 100),
        np.linspace(0.85, 0.99, 30),
        1.0 - np.geomspace(1e-6, 1e-2, 20),
    ]))
    U, V = np.meshgrid(xs, xs)
    HU, HV = H(U), H(V)
    LHS = (2.0 * m * (w0 * H(U * V) + w4 * psi_fn(U) * psi_fn(V))
           - (1.0 + gamma - lam * (s_star - M0)) * (U * HV + V * HU)
           + lam * (U - V) * (V * HU - U * HV))
    rel = LHS / (U * HV + V * HU + 1e-30)
    idx = np.unravel_index(np.argmin(rel), rel.shape)
    print(f"  [Step C (S=x 2D)] {name:10s} m={m:.4f} w0={w0:.3f} lam={lam:.4f} s*={s_star:.3f}: "
          f"min_rel_2D = {float(rel[idx]):+.7f} at (u={U[idx]:.5f}, v={V[idx]:.5f})")

if __name__ == "__main__":
    print("=" * 80)
    print("TESTING EXACT SECOND-MOMENT POLYNOMIAL PROOF (Step A + Step B + Step C)")
    print("=" * 80)

    configs = [
        # (name, psi_fn, m, w0, s_star, mu, lam)
        ("M1(ell0)", psi_m1,    0.6169, 0.835, 0.640, 0.030, 0.030),
        ("M1(ell0)", psi_m1,    0.6168, 0.840, 0.640, 0.040, 0.036),
        ("Ex5(1.0)", psi_ex5_1, 0.6168, 0.845, 0.655, 0.050, 0.042),
        ("Ex5(1.0)", psi_ex5_1, 0.6165, 0.855, 0.655, 0.065, 0.052),
        ("Ex5(1.0)", psi_ex5_1, 0.6165, 0.860, 0.660, 0.075, 0.058),
        ("Ex5(1.0)", psi_ex5_1, 0.6162, 0.870, 0.655, 0.090, 0.070),
    ]
    for name, fn, m, w0, s_star, mu, lam in configs:
        print(f"\n>>> {name}: m={m:.4f} (c={1-m:.4f}), w0'={w0:.3f}, s*={s_star:.3f}, mu={mu:.3f}, lam={lam:.3f} <<<")
        check_step_A_poly(name, fn, m, w0, s_star, mu)
        check_step_B_poly(name, fn, m, w0, lam, s_star)
        check_step_C_pure2D(name, fn, m, w0, lam, s_star)
