"""
Test the Fiber-Frozen + Unfrozen inductive mechanism!
1. Check max_{F, pi} [ sum P(X_i=0) H(X_i|X_<i) / H(X) ] on real union-closed families.
   (Recall Costa-Sadhu proves this <= 0.61711475 for ALL F and ALL orderings pi!)
2. Test the EXACT martingale (S, x) optimization:
   Given a coordinate j in B after conditioning on X_A:
   - S = P(X_j = 0 | X_A), x = P(X_j = 0 | X_A, X_{B,<j}), so E[x | S] = S and E[S] = E[x] = m!
   - Unfrozen Indep:  E_{P x P}[H(x * y)]
   - Unfrozen C_3:    inf_{rho in C_3(P)} E_rho[H(r(x, y))]  (lower bounded by (E[psi(x)])^2)
   - A-Frozen Fiber:  E[(S - m_fiber) * H(x)] <= 0  (at fixed point m_fiber = m!)
   Check whether for ANY joint law of (S, x) with E[x | S] = S and E[S] = m:
     w0 * E[H(xy)] + w4 * (E[psi(x)])^2 + lam * E[(S - m) * H(x)] >= E[H(x)]
   can hold for m < 0.6170 (i.e. c > 0.3830)!!
   WAIT A SECOND! Check BOTH cases:
   - Case A: S = x (the split happened in A, BEFORE B!)
   - Case B: S = m (constant, the split happened INSIDE B!)
"""
import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2.0)

def H(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 0.0) & (x < 1.0)
    xm = x[mask]
    out[mask] = -xm * np.log(xm) - (1.0 - xm) * np.log(1.0 - xm)
    return out.item() if out.ndim == 0 else out

# -------------------------------------------------------------------------
# 1. Check max_{F, pi} sum P(X_i=0) H(X_i|X_<i) / H(X) on chains and UC families
# -------------------------------------------------------------------------
def check_mean_weighted_ratio():
    print("=" * 74)
    print("1. MAX RATIO sum P(X_i=0) H(X_i|X_<i) / H(X) ON UNION-CLOSED FAMILIES")
    print("=" * 74)
    # Chain of length L+1: {0, {1}, {1,2}, ..., {1..L}} in reverse order (L, L-1, ..., 1)
    for L in [1, 2, 3, 4, 5, 10, 20, 50, 100]:
        N = L + 1
        num = 0.0
        for k in range(1, L + 1):
            p0 = k / N  # P(X_k = 0)
            # Given X_{k+1} = ... = X_L = 0 (prob (k+1)/N), X_k = 1 has prob 1/(k+1)
            hk = ((k + 1) / N) * H(1.0 / (k + 1))
            num += p0 * hk
        ratio = num / np.log(N)
        print(f"  Chain(L={L:3d}, N={N:3d}) reverse order: ratio = {ratio:.6f}")

    # What about F = ({0} x 2^[d]) U ({1} x {[d]})? (size N = 2^d + 1, element 1 has P(X_1=0)=2^d/(2^d+1)!)
    print("\n  Star-top family ({0} x 2^[d]) U ({1} x {[d]}) in order (extra_elem, 1..d):")
    for d in [1, 2, 3, 4, 5, 8, 12]:
        N = (1 << d) + 1
        # Extra element e: P(e=0) = 2^d / N, H(e) = H(1/N)
        # Other elements i=1..d: P(i=0) = 2^(d-1)/N, H(i | prev) = (2^d/N) * ln 2
        num = (2**d / N) * H(1.0 / N) + d * (2**(d-1) / N) * (2**d / N) * LN2
        ratio = num / np.log(N)
        print(f"    d={d:2d}, N={N:5d}: ratio = {ratio:.6f}")

# -------------------------------------------------------------------------
# 2. Check the EXACT (S = x) Fiber-Boosted 1-coord ceiling!!
#    Suppose for EVERY coordinate we had the extra inequality E[(x - m) H(x)] <= 0!
#    Check what ceiling Test 1 (P_eps) + Test 2 (P_q) + ALL P give!!
# -------------------------------------------------------------------------
def check_S_equals_x_ceiling():
    print("\n" + "=" * 74)
    print("2. IF E[(x - m) * H(x)] <= 0 WERE AVAILABLE (S = x CASE)")
    print("=" * 74)
    # Inequality: w0 * E[H(xy)] + (1-w0) * (E[psi])^2 + lam * E[(x - m) H(x)] >= E[H(x)]
    # Test 1: P_eps = (1-m)*d_0 + m*d_1 + eps*d_y (mean = m)
    #   Indep/H = 2*m, C_3/H = 0, E[(x-m)H(x)]/H = y - m!
    #   So we need FOR ALL y in (0, 1):
    #     w0 * 2*m + lam * (y - m) >= 1
    #   Worst y is y -> 0+:
    #     w0 * 2*m - lam * m >= 1  ==>  w0 >= (1 + lam * m) / (2 * m) = 1/(2m) + lam/2 !!
    # Test 2: P_q = (1-a)*d_0 + a*d_q (a = m/q, mean = m)
    #   Indep/H = a*H(q^2)/H(q), C_3/H <= a*ln2/H(q), E[(x-m)H(x)]/H = q - m!
    #   Need for all q in [m, 1]:
    #     w0 * a * H(q^2)/H(q) + (1 - w0) * a * ln2/H(q) + lam * (q - m) >= 1!
    #   Plug in w0 = 1/(2m) + lam/2 (note w0 <= 1 => lam <= 2 - 1/m):
    #     LHS = a * [ln2 - (1/(2m) + lam/2)*(ln2 - H(q^2))]/H(q) + lam*(q - m)
    #   LOOK AT THE COEFFICIENT OF lam!!
    #     d(LHS)/d(lam) = (q - m) - (a/2)*(ln2 - H(q^2))/H(q)
    #   At q = 0.6909, m = 0.6171, a = 0.8932:
    #     q - m = +0.0738!!
    #     (a/2)*(ln2 - H(q^2))/H(q) = 0.4466 * 0.00103 / 0.6184 = 0.00074!!
    #   +0.0738 IS 100 TIMES LARGER THAN 0.00074!!
    print("Optimizing (m, lam) for Test 1 (y->0+) + Test 2 (all q in [m, 1]):")
    for lam in [0.0, 0.02, 0.05, 0.1, 0.2, 0.3, 0.37]:
        def min_gap(m):
            w0 = 1.0 / (2.0 * m) + 0.5 * lam
            if w0 > 1.0:
                return -1.0
            qs = np.linspace(m, 0.999, 2000)
            a = m / qs
            lhs = a * (w0 * H(qs * qs) + (1.0 - w0) * LN2) / H(qs) + lam * (qs - m)
            return float(np.min(lhs - 1.0))
        lo, hi = 0.55, 0.62
        if min_gap(hi) < 0:
            print(f"  lam={lam:.2f}: infeasible (w0 > 1)")
            continue
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if min_gap(mid) >= 0:
                hi = mid
            else:
                lo = mid
        w0_opt = 1.0 / (2.0 * hi) + 0.5 * lam
        print(f"  lam={lam:.2f}: w0={w0_opt:.5f}, m={hi:.8f} => c = {1.0-hi:.8f} !!")

    # WAIT A SECOND! At lam = 0.37, w0 = 1.000 (PURE INDEPENDENT COUPLING + FIBER INEQUALITY, ZERO EXAMPLE 5!!)
    # CHECK PURE INDEPENDENT COUPLING (w0 = 1, w4 = 0!) + lam * E[(x - m) * H(x)] <= 0!!
    print("\n--- WHOA!! CHECK PURE INDEPENDENT (w0=1, w4=0) + lam * E[(x-m)*H(x)] <= 0 ON ALL P!! ---")
    # Wait: if w0 = 1, w4 = 0, then on P = delta_x (NO 0-atom!):
    #   Need: H(x^2) + lam * (x - m) * H(x) >= H(x)  for ALL x in (0, 1)??
    #   NO! For P = delta_m, (x - m) = 0, so we need H(m^2) >= H(m) => m >= phi^-1 = 0.618034!
    #   So we DO need w4 > 0 (Example 5) to handle P = delta_m!!
    # Let's check Test 1 + Test 2 + P = delta_m (where S=x=m gives 0 from lam term!)
    print("Adding Test 3 (P = delta_x for all x >= m, where C_3 gives <= ln 2):")
    for lam in [0.0, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.30]:
        def min_gap_all3(m):
            w0 = 1.0 / (2.0 * m) + 0.5 * lam
            if w0 > 1.0:
                return -1.0
            qs = np.linspace(m, 0.999, 2000)
            a = m / qs
            # Test 2: P_q
            g2 = np.min(a * (w0 * H(qs * qs) + (1.0 - w0) * LN2) / H(qs) + lam * (qs - m) - 1.0)
            # Test 3: P = delta_x (x >= m)
            g3 = np.min((w0 * H(qs * qs) + (1.0 - w0) * LN2) / H(qs) + lam * (qs - m) - 1.0)
            return float(min(g2, g3))
        lo, hi = 0.55, 0.62
        if min_gap_all3(hi) < 0:
            print(f"  lam={lam:.2f}: infeasible")
            continue
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if min_gap_all3(mid) >= 0:
                hi = mid
            else:
                lo = mid
        w0_opt = 1.0 / (2.0 * hi) + 0.5 * lam
        print(f"  lam={lam:.2f}: w0={w0_opt:.5f}, w4={1-w0_opt:.5f}, m={hi:.8f} => c = {1.0-hi:.8f} !!")

if __name__ == "__main__":
    check_mean_weighted_ratio()
    check_S_equals_x_ceiling()
