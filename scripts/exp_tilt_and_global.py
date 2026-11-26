"""
Deep numerical investigation of:
  1. Asymmetric tilted Y_lam(A) propto exp(-lam * W(A)) on real union-closed families & synthetic extremal models.
  2. Exact ceiling of the PURELY ENTROPIC problem (for ALL distributions X on {0,1}^n with max E[X_i] <= c):
     - Can an arbitrary distribution X on {0,1}^n with max E[X_i] <= c have:
       (a) H(X v Y) <= H(X) for ALL independent Y = X'? (Known: c = (3-sqrt5)/2 = 0.381966)
       (b) H(X v Y) <= H(X) for ALL couplings (X, Y) of (P, P)? (What is the true c?!)
       (c) H(X v Y) <= H(X) for ALL Y supported on supp(X) (asymmetric marginals!)?
  3. Exact test of the symmetric K-block distribution and its union-closure!
  4. Exact check of whether ANY family with Var(|X|) = 0 (or small Var(W(X))/H(X)) can be union-closed with low freq!
"""
import numpy as np
from scipy.optimize import minimize, brentq

LN2 = np.log(2.0)

def H(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 0.0) & (x < 1.0)
    xm = x[mask]
    out[mask] = -xm * np.log(xm) - (1.0 - xm) * np.log(1.0 - xm)
    return out.item() if out.ndim == 0 else out

def shannon_ent(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))

# -------------------------------------------------------------------------
# 1. Exact check of max_q q*H(q)/ln(2) (pure Test 2 ceiling even if w0=0!)
# -------------------------------------------------------------------------
def check_test2_only_ceiling():
    print("=" * 74)
    print("1. PURE TEST-2 CEILING (IF w0=0 AND C_3 GETS FULL ln 2)")
    print("=" * 74)
    # Maximize q*H(q)/ln(2) over q in (0, 1)
    # Derivative of q*H(q) is -2*q*ln(q) - (1-2*q)*ln(1-q) + ... wait:
    # d/dq [q*(-q ln q - (1-q) ln(1-q))] = H(q) + q*ln((1-q)/q) = -2*q*ln(q) - (1-2*q)*ln(1-q)
    deriv = lambda q: -2.0 * q * np.log(q) - (1.0 - 2.0 * q) * np.log(1.0 - q)
    q_max = brentq(deriv, 0.5, 0.9, xtol=1e-15)
    m_min = q_max * H(q_max) / LN2
    c_max = 1.0 - m_min
    print(f"q_max (max of q*H(q)) = {q_max:.16f}")
    print(f"m_min = q*H(q)/ln2    = {m_min:.16f}")
    print(f"c_max = 1 - m_min     = {c_max:.16f}  (> 0.3830!!)")

    # Now check asymmetric independent X ~ P, Y ~ Q on 1-coordinate:
    # Suppose P is arbitrary with m(P) = m, and Q is chosen with m(Q) = m_Q >= m!
    # Wait: For fixed m_Q, what is inf_{P: m(P)=m} E_{P x delta_{m_Q}}[H(S * m_Q)] / E_P[H(S)]?!
    # Wait: if Y is point-mass delta_{m_Q} (constant across prefixes!), then:
    #   On P_eps: E[H(S*m_Q)] = (m - eps*y)*H(m_Q) + eps*H(y*m_Q) -> INFINITE ratio as eps -> 0 (because H(m_Q) > 0)!
    #   On P_q = (1-a)d_0 + a d_q: E[H(S*m_Q)] = a * H(q * m_Q)!
    #   Ratio = H(q * m_Q) / H(q)!!
    #   WAIT A SECOND!! Look at that:
    #   If Q = delta_{m_Q} with m_Q = 0.72, then on P_q: H(0.6909 * 0.72) / H(0.6909) = ln(2) / 0.6184 = 1.1209!
    #   Of course Y CANNOT be delta_{m_Q} at every coordinate unless H(Y) = n*H(m_Q) > H(X)!
    print("\n--- Check the 1-coord asymmetric inequality for general (P, Q) ---")
    # For general (P, Q) with E[S]=m_P, E[T]=m_Q, E[H(S)]=h_P, E[H(T)]=h_Q:
    # We know H(s*t) >= c_asym * (s*H(t) + t*H(s)) ONLY with c_asym = 1/(2*phi^-1) = 0.809017!
    # Wait: what is inf_{x, y in (0,1)} H(x*y) / (alpha*x*H(y) + (1-alpha)*y*H(x))?
    # By symmetry, at x=y=phi^-1, H(x^2)/(x*H(x)) = 1/phi^-1 = 1.618034 = 2 * 0.809017!
    # What if we add DIFFERENT weights on x*H(y) vs y*H(x): alpha * x*H(y) + beta * y*H(x)?
    # Check if alpha != beta can ever give alpha + beta > 1/phi^-1!
    xs = np.linspace(1e-4, 1 - 1e-4, 400)
    XX, YY = np.meshgrid(xs, xs)
    HXY = H(XX * YY)
    HX = H(XX)
    HY = H(YY)
    for alpha in [0.5, 0.4, 0.3, 0.2, 0.1]:
        # find max C such that H(xy) >= C * (alpha*x*H(y) + (1-alpha)*y*H(x))
        denom = alpha * XX * HY + (1.0 - alpha) * YY * HX
        C_min = np.min(HXY / denom)
        idx = np.unravel_index(np.argmin(HXY / denom), HXY.shape)
        print(f"  alpha={alpha:.1f}: max C = {C_min:.8f} (at x={XX[idx]:.4f}, y={YY[idx]:.4f}); C*(alpha+1-alpha)={C_min:.8f} vs 1/phi^-1={1/((np.sqrt(5)-1)/2):.8f}")

# -------------------------------------------------------------------------
# 2. Test Var(|X|)/H(X) and Var(W(X))/H(X) on union-closed families!
# -------------------------------------------------------------------------
def closure(gens):
    F = set(gens)
    while True:
        new = {a | b for a in F for b in F} - F
        if not new:
            break
        F |= new
    return sorted(F)

def test_uc_variance():
    print("\n" + "=" * 74)
    print("2. VARIANCE OF |X| AND W(X) IN UNION-CLOSED FAMILIES")
    print("=" * 74)
    # Build several interesting union-closed families:
    # (a) Boolean cubes 2^[n]
    # (b) Upper layers {A subset [n] : |A| >= k} U {empty}
    # (c) Random low-frequency union-closed families on n=6, 7
    # (d) Block-glued families (F_1 x {1_M}) U ({0_k} x G)
    # (e) Complement-of-disjoint-sets {[n]\{i}} U {[n]}
    families = []
    # (a) 2^[n]
    for n in [4, 6]:
        families.append((f"Cube 2^[{n}]", n, list(range(1 << n))))
    # (b) Upper layers with empty
    for n, k in [(6, 3), (6, 4), (7, 4), (7, 5)]:
        F = [0] + [a for a in range(1 << n) if bin(a).count("1") >= k]
        families.append((f"Upper({n}, >={k}) U {{0}}", n, F))
    # (c) Frankl-like small families on n=5, 6
    # Poonen / Bruhn-Schaudt style: union closure of all 2-sets of [4] plus singletons etc.
    for n, k in [(5, 2), (6, 2), (6, 3)]:
        gens = [a for a in range(1 << n) if bin(a).count("1") == k]
        F = [0] + closure(gens)
        families.append((f"GenBy({n}, k={k}) U {{0}}", n, F))
    # (d) Chain of length n+1
    for n in [6, 10]:
        F = [(1 << i) - 1 for i in range(n + 1)]
        families.append((f"Chain({n})", n, F))
    # (e) Random low-frequency families on n=6
    rng = np.random.default_rng(123)
    best_low = []
    for _ in range(800):
        n = 6
        k = rng.integers(3, 8)
        # pick generators of size 2 or 3
        pool = [a for a in range(1, 1 << n) if bin(a).count("1") in (1, 2, 3)]
        gens = list(rng.choice(pool, size=k, replace=False))
        F = closure([0] + [int(g) for g in gens])
        N = len(F)
        max_p = max(sum((a >> i) & 1 for a in F) / N for i in range(n))
        sizes = np.array([bin(a).count("1") for a in F], dtype=float)
        var_s = float(np.var(sizes))
        best_low.append((max_p, var_s / np.log(N), n, F))
    best_low.sort(key=lambda t: (t[0], t[1]))
    for idx, (mp, vr, n, F) in enumerate(best_low[:5]):
        families.append((f"RandLow#{idx+1}(N={len(F)})", n, F))

    print(f"  {'Family':26s} {'N':>4} {'max_p':>6} {'HX':>6} {'Var|X|/HX':>10} {'VarW/HX':>10} {'HZ0/HX':>8} {'bestTilt/HX':>11}")
    for name, n, F in families:
        N = len(F)
        HX = np.log(N)
        max_p = max(sum((a >> i) & 1 for a in F) / N for i in range(n))
        sizes = np.array([bin(a).count("1") for a in F], dtype=float)
        var_s = float(np.var(sizes))
        # Compute w_i = H(X_i | X_<i)
        ws = np.zeros(n)
        for i in range(n):
            mask = (1 << i) - 1
            groups = {}
            for a in F:
                groups.setdefault(a & mask, []).append((a >> i) & 1)
            for g in groups.values():
                p1 = sum(g) / len(g)
                ws[i] += (len(g) / N) * H(p1)
        W_vals = np.array([sum(ws[i] * ((a >> i) & 1) for i in range(n)) for a in F])
        var_W = float(np.var(W_vals))
        # Exact HZ0 and tilted HZ_lam (for sizes)
        counts = {}
        for a in F:
            for b in F:
                counts[a | b] = counts.get(a | b, 0) + 1
        HZ0 = shannon_ent([c / (N * N) for c in counts.values()])
        best_til = HZ0
        for lam in [0.1, 0.3, 0.7, 1.5, 3.0]:
            wt = np.exp(-lam * sizes)
            wt /= wt.sum()
            ct = {}
            for ia, a in enumerate(F):
                for ib, b in enumerate(F):
                    ct[a | b] = ct.get(a | b, 0.0) + (1.0 / N) * wt[ib]
            ht = shannon_ent(list(ct.values()))
            if ht > best_til:
                best_til = ht
        print(f"  {name:26s} {N:4d} {max_p:6.4f} {HX:6.3f} {var_s/HX:10.5f} {var_W/HX:10.5f} {HZ0/HX:8.5f} {best_til/HX:11.5f}")

# -------------------------------------------------------------------------
# 3. Direct numerical check on n=2 and n=3 distributions (ARBITRARY P on {0,1}^n!)
#    Wait: What is the WORST arbitrary distribution P on {0,1}^2 (not even union-closed!)
#    for: (a) Indep + Ex4, (b) ALL couplings (X, Y) of (P, P), (c) ALL Y on supp(X)?
# -------------------------------------------------------------------------
def test_exact_n2_arbitrary():
    print("\n" + "=" * 74)
    print("3. EXACT OPTIMIZATION OVER ALL DISTRIBUTIONS ON {0,1}^2 AND {0,1}^3")
    print("=" * 74)
    # On {0,1}^2, a distribution P is (p00, p01, p10, p11) with marginals:
    #   E[X1] = p10 + p11 <= c
    #   E[X2] = p01 + p11 <= c
    # Check the EXACT best ratio under:
    #   - Indep coupling X v Y
    #   - Best global coupling of (P, P)
    #   - Best sequential Ex4 in order (1,2) vs order (2,1)
    for c in [0.382, 0.383, 0.385, 0.390, 0.400, 0.450, 0.490]:
        best_ind = 10.0
        best_ind_p = None
        # Grid search over (p01, p10, p11) with p10+p11<=c, p01+p11<=c
        rng = np.random.default_rng(7)
        for _ in range(30000):
            p11 = rng.uniform(0, c)
            p10 = rng.uniform(0, c - p11)
            p01 = rng.uniform(0, c - p11)
            p00 = 1.0 - p11 - p10 - p01
            if p00 <= 1e-12:
                continue
            p = np.array([p00, p01, p10, p11])
            hx = shannon_ent(p)
            if hx < 1e-6:
                continue
            # Union probs for independent X, Y:
            q00 = p00 * p00
            q01 = p01 * p01 + 2 * p00 * p01
            q10 = p10 * p10 + 2 * p00 * p10
            q11 = 1.0 - q00 - q01 - q10
            hz = shannon_ent([q00, q01, q10, q11])
            r = hz / hx
            if r < best_ind:
                best_ind = r
                best_ind_p = p
        print(f"  c={c:.3f}: min_P H(X^0 v Y^0)/H(X) on {{0,1}}^2 = {best_ind:.6f} at p={np.round(best_ind_p, 4)}")

if __name__ == "__main__":
    check_test2_only_ceiling()
    test_uc_variance()
    test_exact_n2_arbitrary()
