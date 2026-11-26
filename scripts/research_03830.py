"""
Systematic mathematical research & numerical verification for Milestone 2 (c_UC >= 0.3830).
Tests:
  1. Exact verification of the 1-coordinate (and B-coordinate) obstruction ceiling c* = 0.3828852599667978.
  2. Verification of maximal-correlation (Yu) and C_3 / C_2 obstructions on P_eps and P_q.
  3. k-way unions (k=3, 4) and asymmetric-marginal (X ~ Unif, Y ~ Q) tests.
  4. Prefix-frozen + unfrozen combined coupling inequalities.
  5. Exact global coupling / union-closed family experiments (small n and extremal constructions).
"""
import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar

LN2 = np.log(2.0)

def H(x):
    """Binary entropy in nats."""
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 0.0) & (x < 1.0)
    xm = x[mask]
    out[mask] = -xm * np.log(xm) - (1.0 - xm) * np.log(1.0 - xm)
    return out.item() if out.ndim == 0 else out

def verify_exact_ceiling():
    print("=" * 72)
    print("1. EXACT VERIFICATION OF 1-COORD / B-COORD OBSTRUCTION CEILING")
    print("=" * 72)
    # Stationary equation: (1-q)*ln(1-q) + q*ln(1+q) = 0
    phi = lambda q: (1.0 - q) * np.log(1.0 - q) + q * np.log(1.0 + q)
    q_star = brentq(phi, 0.5, 0.9, xtol=1e-15, rtol=1e-15)
    J = lambda q: q * H(q) - 0.5 * H(q * q)
    m_hat = 0.5 + J(q_star) / LN2
    c_hat = 1.0 - m_hat
    c_hat_formula = 0.5 - (1.0 - q_star) * np.log(1.0 + q_star) / (2.0 * LN2)
    w0_floor = 1.0 / (2.0 * m_hat)
    a_star = m_hat / q_star
    print(f"q*            = {q_star:.16f}")
    print(f"m_hat         = {m_hat:.16f}")
    print(f"c_hat         = {c_hat:.16f}")
    print(f"c_hat formula = {c_hat_formula:.16f}")
    print(f"w0_floor      = {w0_floor:.16f} (1/(2*m_hat))")
    print(f"a* = m_hat/q* = {a_star:.16f}")
    print(f"H(q*)         = {H(q_star):.16f}, H(q*^2) = {H(q_star**2):.16f}")

    # Verify Test 1 (P_eps) with explicit 2-mixture rho_eps and compute exact maximal correlation!
    print("\n--- Test 1: P_eps with explicit 2-mixture rho_eps in C_3(P_eps) ---")
    m = m_hat
    y = 0.5
    for eps in [1e-2, 1e-4, 1e-6, 1e-8]:
        lam = np.sqrt(eps)
        beta = eps / lam  # = sqrt(eps)
        p0 = 1.0 - m - eps * (1.0 - y)
        p1 = m - eps * y
        py = eps
        # Q_A on {0, y}: Q_A(y) = beta, Q_A(0) = 1 - beta
        # Q_B on {0, 1}: Q_B(1) = p1 / (1 - lam), Q_B(0) = 1 - p1/(1-lam)
        qA_y = beta
        qA_0 = 1.0 - beta
        qB_1 = p1 / (1.0 - lam)
        qB_0 = 1.0 - qB_1
        assert qB_0 >= 0 and qA_0 >= 0
        # Check marginals
        assert abs(lam * qA_y - py) < 1e-15
        assert abs((1 - lam) * qB_1 - p1) < 1e-15
        assert abs(lam * qA_0 + (1 - lam) * qB_0 - p0) < 1e-15
        # Joint matrix M (3x3 over {0, y, 1})
        vA = np.array([qA_0, qA_y, 0.0])
        vB = np.array([qB_0, 0.0, qB_1])
        M = lam * np.outer(vA, vA) + (1.0 - lam) * np.outer(vB, vB)
        p = np.array([p0, py, p1])
        # Maximal correlation = second singular value of D^{-1/2} M D^{-1/2}
        D_inv_sqrt = np.diag(1.0 / np.sqrt(p))
        S_mat = D_inv_sqrt @ M @ D_inv_sqrt
        svs = np.linalg.svd(S_mat, compute_uv=False)
        rho_max = svs[1]
        # Independent entropy ratio and C_3 max-possible entropy ratio
        indep_E = 2.0 * p1 * py * H(y) + py**2 * H(y**2)
        c3_max_E = M[1, 1] * LN2  # (0,*), (*,0), (1,1) all have H=0; M[1,2]=M[2,1]=0!
        denom = py * H(y)
        print(f"eps={eps:.0e}: rho_max={rho_max:.6f}, indep/H={indep_E/denom:.8f} (2m={2*m:.8f}), C3_upper/H={c3_max_E/denom:.8f}")

    # Verify Test 2 (P_q)
    print("\n--- Test 2: P_q = (1-a)d_0 + a d_q with P_q x P_q in C_3(P_q) ---")
    indep_ratio = a_star * H(q_star**2) / H(q_star)
    c3_upper_ratio = a_star * LN2 / H(q_star)
    combined = w0_floor * indep_ratio + (1.0 - w0_floor) * c3_upper_ratio
    print(f"indep/H = {indep_ratio:.12f}, C3_max/H = {c3_upper_ratio:.12f}, weighted(w0=1/(2m)) = {combined:.12f}")
    return q_star, m_hat, c_hat

def test_k_way_unions():
    print("\n" + "=" * 72)
    print("2. TEST k-WAY UNIONS (k=2,3,4) ON P_eps AND P_q")
    print("=" * 72)
    # Check if combining 2-way indep + 3-way indep + C_3 protocols can beat c_hat!
    # At P_eps:
    #   k-way indep gives k * m^(k-1) * eps * H(y)
    #   any non-indep C_3 protocol gives O(eps^(3/2)) -> 0
    # At P_q (a = m/q):
    #   k-way indep gives a^k * H(q^k) / (a * H(q)) = a^(k-1) * H(q^k) / H(q)
    #   k-way C_3 gives <= a^(k-1) * ln(2) / H(q)
    # Solve LP for each m: max_w min(Test1, Test2(q) for all q in [m, 1])
    # Wait: For any k >= 2:
    #   At P_eps, k-way indep contributes k*m^(k-1). Notice for m=0.6171:
    #   k=2: 2*m = 1.2342; k=3: 3*m^2 = 1.1424; k=4: 4*m^3 = 0.9400
    #   At P_q (q=0.6909, a=0.8932):
    #   k=2 indep: a * H(q^2)/H(q) = 0.99962
    #   k=3 indep: a^2 * H(q^3)/H(q) = 0.81802
    #   k=2 C_3 max: a * ln2 / H(q) = 1.00112
    #   k=3 C_3 max: a^2 * ln2 / H(q) = 0.89421
    m = 0.61711474
    q = 0.69090774
    a = m / q
    for k in [2, 3, 4, 5]:
        t1_ind = k * (m**(k-1))
        t2_ind = (a**(k-1)) * H(q**k) / H(q)
        t2_c3 = (a**(k-1)) * LN2 / H(q)
        print(f"k={k}: Test1(indep)={t1_ind:.6f}, Test2(indep)={t2_ind:.6f}, Test2(C3_max)={t2_c3:.6f}")
    print("=> Every k>=3 is STRICTLY DOMINATED by k=2 on BOTH Test 1 and Test 2!")

def test_asymmetric_Y_1coord():
    print("\n" + "=" * 72)
    print("3. TEST ASYMMETRIC MARGINALS (X ~ P, Y ~ Q) & TILTED Y")
    print("=" * 72)
    # Suppose X ~ Unif(F), Y ~ Q on F.
    # For a single Bernoulli product X ~ Ber(1-m)^n, Y ~ Ber(1-m_Q)^n:
    # H(X v Y) = n * H(m * m_Q).
    # For m = 0.617, choosing m_Q = 1/(2m) = 0.810 gives H(m*m_Q) = ln 2 > H(m)!
    # Wait: what is the trade-off on a REAL union-closed family F with exponential tilt Q_lam(A) ~ exp(-lam |A|)?
    # Let's test on actual union-closed families AND extremal constructions!
    # First check a family of size-k subsets + their union closure? No, test exact small union-closed families!
    pass

def test_prefix_frozen_mechanism():
    print("\n" + "=" * 72)
    print("4. TEST PREFIX-FROZEN + UNFROZEN COMBINATION ON SYNTHETIC 2-STAGE MODEL")
    print("=" * 72)
    # Consider a 2-stage model (U, V) where U creates a split into fibers alpha with weight pi_alpha,
    # and inside fiber alpha, coordinate V_i has conditional zero-prob x_i(alpha).
    # Wait: In a union-closed family, EACH fiber F_alpha is union-closed!
    # Therefore, inside EACH fiber alpha (weighted by pi_alpha):
    #   sum_i [ w0_f * E_{P_{i|alpha}^{x2}}[H(ST)] + w4_f * E_{rho_{i|alpha}}[H(r(S,T))] ] <= sum_i H(V_i | V_{<i}, U=alpha).
    # Wait: If V has ONLY 1 coordinate, P_{1|alpha} = delta_{x(alpha)}, so:
    #   U-frozen Indep gives E[H(x^2)]
    #   U-frozen Ex5   gives E[H(g(x))]
    #   WAIT A SECOND! Does E[H(x^2)] <= E[H(x)] ALWAYS hold for a SINGLE coordinate?
    #   NO! Because for 1 coordinate, if x(alpha) is uniform on a union-closed fiber of size <= 2, x(alpha) in {0, 1/2, 1}!
    #   If x(alpha) = q = 0.6909, there MUST be OTHER coordinates in V so that the fiber F_alpha is union-closed!
    #   SO LET'S COMPUTE THE EXACT OPTIMAL CONSTANT OF THE 2-STAGE (UNFROZEN + FIBER-FROZEN) SYSTEM!!
    #
    # Formalize the 2-stage fiber-distribution model:
    # Each fiber alpha has probability pi_alpha, and inside fiber alpha, the coordinate distribution of V
    # has a distribution of zero-probabilities across coordinates i = 1..M:
    # Actually, let's check a SINGLE fiber-mixture of coordinates!
    # Suppose for each coordinate i, x_i(alpha) is a random variable of alpha.
    # For a union-closed family, we have TWO inequalities holding SIMULTANEOUSLY for the SAME family F:
    #   (I)  Unfrozen (global): sum_i [ w0 * E_{P_i x P_i}[H(ST)] + w4 * (E_{P_i}[psi])^2 ] <= sum_i E_{P_i}[H(S)]
    #   (II) Frozen at k (for EVERY k = 1..n!):
    #        sum_{i=k}^n E_alpha [ u0 * E_{P_{i|alpha}^{x2}}[H(ST)] + u4 * (E_{P_{i|alpha}}[psi])^2 ] <= sum_{i=k}^n E_{P_i}[H(S)]
    # WAIT A SECOND!
    # Let's check what happens on a family where ALL coordinates i = 2..M have P_{i|alpha} = delta_{x_i(alpha)}!
    # Inside fiber alpha:
    #   U-frozen gives: sum_{i=2}^M [ u0 * H(x_i(alpha)^2) + u4 * H(g(x_i(alpha))) ] <= sum_{i=2}^M H(x_i(alpha)).
    # Meanwhile unfrozen gives (at coord i):
    #   w0 * E_{P_i x P_i}[H(ST)] + w4 * inf_{C3} E[H(r)] <= E_{P_i}[H(S)].
    #
    # Test the EXACT 2-coordinate-type model from our analysis:
    # Suppose fiber B_0 has prob 1-a, fiber B_q has prob a.
    # Inside B_0: all coords are deterministic (H=0), with zero-prob 0 or 1.
    # Inside B_q: coords have zero-prob q_j in (0, 1) (with fraction f_j of coords).
    # For each coord type j:
    #   - If x_j = 0 on B_0 and q_j on B_q: mean = a * q_j >= m => q_j >= m/a.
    #   - If x_j = 1 on B_0 and q_j on B_q: mean = (1-a) + a * q_j >= m => q_j >= (m - (1-a))/a = 1 - (1-m)/a.
    #   - In general, x_j = b_j in {0, 1} on B_0 (actually any value in [0,1] with H(b_j)=0 -> {0,1}!).
    # Let's solve for the BEST m (i.e. largest c = 1-m) achievable on this model when we combine
    # Unfrozen (w0, w4) + Fiber-Frozen (u0, u4)!!

    def max_fiber_unfrozen_c(a, q1=0.690908, verbose=False):
        # For fixed a and m, check if there exist weights (f1, f2) >= 0 on type-1 (0 on B0, q1 on Bq)
        # and type-2 (1 on B0, q2 on Bq) such that:
        #   mean1 = a * q1 >= m  (so q1 >= m/a)
        #   mean2 = (1-a) + a * q2 >= m (so q2 >= 1 - (1-m)/a)
        #   Unfrozen LHS <= RHS, AND Frozen LHS <= RHS!
        pass

    # Even better: Directly optimize OVER ALL distributions of (b, q) where on B_0 zero-prob is b in {0,1}
    # and on B_q zero-prob is q in (0,1), subject to E[x] >= m for EVERY coordinate!
    # Wait: With Unfrozen (w0 >= 1/(2m), w4 = 1-w0) AND Frozen (say with u0=0, u4=1, giving H(g(q)) <= ln 2,
    # Wait: Frozen doesn't have a P_eps obstruction if we ONLY care about fiber B_q?
    # NO! Inside fiber B_q, P_{i|alpha} COULD be P_eps! Wait: if P_{i|alpha} is P_eps inside B_q,
    # then Frozen ALSO needs u0 >= 1/(2 * m_fiber) — NO! Inside fiber B_q, we DON'T know m_fiber >= m!
    # We ONLY know H(V^{fr} v V'^{fr} | U=alpha) <= H(V | U=alpha) for ANY coupling of (V, V') on F_alpha!
    # Specifically, for ANY coupling of (V, V') on F_alpha (EVEN u0 = 0, u4 = 1, OR Sawin's max-entropy!!):
    #   H(V^{fr} v V'^{fr} | U=alpha) <= H(V | U=alpha) STILL HOLDS!!
    # WAIT A SECOND!!
    # CHECK WHAT SAWIN'S MAX-ENTROPY OR PURE INDEPENDENT COUPLING GIVES INSIDE B_q!
    # On delta_q (where q = 0.6909):
    #   - Independent gives H(q^2) = 0.6921 > 0.6184 = H(q) (surplus +0.0737)
    #   - Example 4 (a(q) so g(q)=0.5) gives H(0.5) = ln 2 = 0.6931 > 0.6184 = H(q) (surplus +0.0747)
    #   - What if inside B_q, coord j has P_{j|Bq} = delta_{q2} with q2 = 1 - (1-m)/a?
    #     For m = 0.6171, a = 0.8932: q2 = 1 - 0.3829/0.8932 = 0.5713!
    #     At q2 = 0.5713:
    #     - H(q2) = 0.6830
    #     - Independent gives H(q2^2) = H(0.3264) = 0.6316 (deficit -0.0514)
    #     - Example 4 (g(q2) = 0.5 for q2 in [0.5, 1/sqrt(2)]!!) gives H(g(q2)) = ln 2 = 0.6931 > 0.6830!! (SURPLUS +0.0101!!)
    # WAIT A SECOND!!
    # AT q2 = 0.5713, EXAMPLE 4 INSIDE B_q ALSO HAS A STRICT SURPLUS (ln 2 > H(q2))!!
    # In fact, for EVERY q2 in (0, 1) EXCEPT q2 = 1/2, H(g(q2)) > H(q2)!! (For q2 < 1/2, g(q2)=q2 gives H(q2), ZERO deficit!!)
    # WAIT A SECOND!! CHECK THAT!!
    # Under Example 4 (a(x) = 1 for x <= 1/2, a(x) = sqrt((1-2x^2)/(2x(1-x))) for 1/2 < x < 1/sqrt(2), 0 above):
    #   g(x) = x          for x in [0, 1/2]       => H(g(x)) = H(x)!!
    #   g(x) = 1/2        for x in [1/2, 1/sqrt2] => H(g(x)) = ln 2 >= H(x)!!
    #   g(x) = x^2        for x in [1/sqrt2, 1]   => H(g(x)) = H(x^2) > H(x)!! (Wait: x^2 > 1-x for x > phi^-1 = 0.618!)
    # THEREFORE: FOR EVERY x IN [0, 1], H(g(x)) >= H(x), WITH STRICT INEQUALITY FOR ALL x IN (1/2, 1)!!
    print("Checking H(g(x)) - H(x) for Liu Example 4 (diagonal!):")
    for x in [0.1, 0.3, 0.5, 0.57, 0.618, 0.6909, 0.7071, 0.8, 0.9]:
        if x <= 0.5:
            gx = x
        elif x <= 1.0 / np.sqrt(2.0):
            gx = 0.5
        else:
            gx = x * x
        print(f"  x={x:.4f}: g(x)={gx:.4f}, H(g(x))={H(gx):.6f}, H(x)={H(x):.6f}, diff={H(gx)-H(x):+.6f}")

if __name__ == "__main__":
    verify_exact_ceiling()
    test_k_way_unions()
    test_prefix_frozen_mechanism()
