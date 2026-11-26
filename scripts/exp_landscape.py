"""
Comprehensive numerical experiments exploring ALL escape hatches beyond 0.3828852599667978:
  Exp A: Asymmetric / Exponentially Tilted Y ~ Q_lam(A) propto exp(-lam |A|) on:
         (i) Bernoulli products, (ii) P_q / P_eps synthetic distributions, (iii) real union-closed families.
  Exp B: Exact mutual information gap I(Z_i; X_{<i}, Y_{<i} | Z_{<i}) on P_q & P_eps realizations
         (comparing OR-homomorphism triggers vs non-homomorphism triggers).
  Exp C: Reverse / Random coordinate ordering on Attempt B (P_q family) and real union-closed families.
  Exp D: Exact 2-coordinate and n-coordinate optimization of protocols WITH tracked prefix correlation
         (testing whether coupling X_1 = Y_1 or a(x)>0 for x>1/sqrt(2) helps in multi-coord setting).
  Exp E: Exact global couplings (independent, Liu Ex4, Jiang inverse-multiplicity P_*, optimal global coupling)
         and Prefix-Frozen couplings on extremal union-closed families.
"""
import itertools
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

def shannon_ent(probs):
    p = np.asarray(probs, dtype=float)
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))

def ex4_a(x):
    if x <= 0.5:
        return 1.0
    elif x < 1.0 / np.sqrt(2.0):
        return np.sqrt((1.0 - 2.0 * x * x) / (2.0 * x * (1.0 - x)))
    else:
        return 0.0

def ex4_r(x, y, a_fn=ex4_a):
    return x * y + a_fn(x) * a_fn(y) * (min(x, y) - x * y)

# -------------------------------------------------------------------------
# EXP A: Asymmetric tilted Y ~ Q_lam(A) propto exp(-lam * |A|)
# -------------------------------------------------------------------------
def exp_A_tilted_Y():
    print("=" * 74)
    print("EXP A: ASYMMETRIC TILTED Y ~ Q_lam(A) propto exp(-lam |A|)")
    print("=" * 74)
    # Test 1: Synthetic P_q family: X_1 ~ Ber(1-a); if X_1=1 then X_{2..M+1}=1; else Ber(1-q)^M
    # Compute EXACT H(X v Y_lam) for independent X ~ P, Y_lam ~ Q_lam!
    m = 0.61711474
    q = 0.69090774
    a = m / q
    print(f"\n[A1] P_q distribution (M=100, a={a:.4f}, q={q:.4f}, max_freq={1-m:.6f}):")
    M = 100
    # Under tilt exp(-lam |A|):
    #   Branch 1 (X_1=1, all-1s): |A| = M+1, weight (1-a) * exp(-lam*(M+1))
    #   Branch 0 (X_1=0, Ber(1-q)^M): sum_k C(M,k)(1-q)^k q^(M-k) exp(-lam*k) = (q + (1-q)e^{-lam})^M
    #   Inside branch 0, tilted X_j ~ Ber(1 - q_tilted) where q_tilted = q / (q + (1-q)e^{-lam})!
    for lam in [0.0, 0.05, 0.1, 0.2, 0.5, 1.0]:
        Z0 = a * (q + (1.0 - q) * np.exp(-lam))**M
        Z1 = (1.0 - a) * np.exp(-lam * (M + 1))
        a_til = Z0 / (Z0 + Z1)
        q_til = q / (q + (1.0 - q) * np.exp(-lam))
        # Exact H(X v Y_til):
        # Z_1 = 0 iff X_1=0 AND Y_1=0, prob = a * a_til!
        # Given Z_1 = 0, each Z_j has zero-prob q * q_til!
        # Given Z_1 = 1, Z_{2..M+1} = all-1s (entropy 0)!
        HX = H(a) + a * M * H(q)
        HZ = H(a * a_til) + a * a_til * M * H(q * q_til)
        print(f"  lam={lam:4.2f}: a_til={a_til:.6f}, q_til={q_til:.6f}, H(Z)/H(X)={HZ/HX:.8f}")

    # Test 2: What if we keep |A| CONSTANT on Branch 1 vs Branch 0?
    # Suppose Branch 1 has |A| = (1-q)*M (NOT all-1s!), e.g. uniform on fixed-weight sets!
    # Wait: On Branch 1, X_{2..M+1} = 1 forces |A| >= M, while on Branch 0, |A| ~ (1-q)*M = 0.309*M!
    # To make |A| EQUAL on Branch 1 and Branch 0, Branch 0 would need EXTRA elements of size 0.691*M
    # (which are 0 on Branch 1 and 1 on Branch 0)!
    # WAIT A SECOND!! CHECK THAT!!
    # If Branch 0 has EXTRA 0.691*M elements that are 1 on Branch 0 and 0 on Branch 1:
    # Then those extra elements have frequency a = 0.893 > 0.5!! IMPOSSIBLE when max_i E[X_i] <= 0.383!!
    print("\n[A2] Can a family with max_i E[X_i] <= c have Branch 0 and Branch 1 with EQUAL |A|?")
    print("  On Branch 1 (X_{2..M+1}=1), |A| >= M.")
    print("  For EVERY element j, E[X_j] <= c = 0.383.")
    print("  Therefore E[|X|] <= c * n. On Branch 0 (prob a=0.893), E[|X| | B0] <= (c*n - (1-a)*M)/a.")
    print("  For |X| to be constant across B0 and B1, we need n >= M / c = 2.61 * M,")
    print("  meaning 1.61 * M extra coordinates with freq <= c on B0 and 0 on B1!")
    print("  WAIT A SECOND! Check if 1.61*M extra coordinates with freq = 0.383/0.893 = 0.429 on B0")
    print("  and 0 on B1 makes |X| CONSTANT! Check their expected size on B0:")
    print("  On B0: 0.309*M (from M coords) + 1.61*M * 0.429 = (0.309 + 0.691)*M = 1.000*M == M!!")
    print("  HOLD ON! Check the entropy of those 1.61*M extra coordinates (P_extra = (1-a)d_1 + a d_0.571)!")
    q_ex = 1.0 - (1.0 - m) / a  # 0.5713
    r_ex_indep = (2.0 * a * (1.0 - a) * H(q_ex) + a * a * H(q_ex * q_ex)) / (a * H(q_ex))
    r_q_indep = a * H(q * q) / H(q)
    print(f"  Extra coords: q_ex={q_ex:.4f}, H(q_ex)={H(q_ex):.4f}, indep ratio={r_ex_indep:.6f} (HUGE SURPLUS!)")
    print(f"  M coords (P_q): q={q:.4f}, H(q)={H(q):.4f}, indep ratio={r_q_indep:.6f}")
    # Weighted average of M coords of P_q and 1.61*M coords of P_extra:
    w_M = M * a * H(q)
    w_ex = 1.61 * M * a * H(q_ex)
    avg_r = (w_M * r_q_indep + w_ex * r_ex_indep) / (w_M + w_ex)
    print(f"  Combined indep ratio = {avg_r:.6f} >> 1 (EVEN WITHOUT TILTING!!)")

    # Test 3: Wait! What if we just take a FIXED HAMMING WEIGHT distribution Unif(C(n, pn))?
    # Its variance of |A| is 0, so exp(-lam |A|) does NOTHING.
    # On Unif(C(n, pn)), indep gives H((1-p)^2)/H(p), which at p=0.383 is < 1,
    # while Example 4 gives ln(2)/H(p) = 1.0415 >> 1!
    print("\n[A3] Checking tilt Q_lam(A) propto exp(-lam |A|) on 1-coordinate (P, Q) pairs:")
    print("  Wait: If X ~ Unif(F), Y ~ Q_lam, then H(X v Y) <= ln|F| = H(X) STILL holds!")
    print("  Can we lower-bound H(X v Y_lam) in terms of Var(|X|) AND combine with Indep + Ex4?!")

# -------------------------------------------------------------------------
# EXP B: Exact evaluation of Reverse Order on P_q family under Ex4
# -------------------------------------------------------------------------
def exp_B_reverse_order_Pq():
    print("\n" + "=" * 74)
    print("EXP B: REVERSE ORDER ON P_q FAMILY UNDER LIU EXAMPLE 4")
    print("=" * 74)
    # Family: W ~ Ber(1-a). If W=1: X_1..X_M = 1. If W=0: X_1..X_M ~ Ber(1-q) iid.
    # Order: X_1, X_2, ..., X_M (WITHOUT seeing W first!).
    # Track exact joint distribution of states (sX, sY) in {ALL1, SEEN0}^2 at step t=1..M!
    m = 0.61711474
    q = 0.69090774
    a = m / q
    for name, a_fn in [("Jiang/CS a(x) (0 for x>1/sqrt2)", ex4_a),
                       ("Extended a(x)=min(1, ...), a=1 near 1", lambda x: 1.0 if x <= 0.5 else (np.sqrt((1-2*x*x)/(2*x*(1-x))) if x < 1/np.sqrt(2) else 0.5))]:
        print(f"\nProtocol: {name}")
        # State at start of step t (t=1..M):
        # p00 = P(both seen 0), p01 = P(X seen 0, Y all-1), p10 = p01, p11 = P(both all-1)
        p00, p01, p11 = 0.0, 0.0, 1.0
        sum_HZ_cond = 0.0
        sum_HX_cond = 0.0
        M = 50
        for t in range(1, M + 1):
            # Conditional prob of X_t=0 given state:
            # If seen 0: W=0 for sure, so x_seen0 = q.
            # If all 1s so far (t-1 ones): P(W=0 | t-1 ones) = a*(1-q)^(t-1) / ((1-a) + a*(1-q)^(t-1))
            pw0 = a * ((1.0 - q)**(t - 1)) / ((1.0 - a) + a * ((1.0 - q)**(t - 1)))
            x_all1 = pw0 * q
            x_seen0 = q
            # Marginal prob of all-1s is (1-a) + a*(1-q)^(t-1)
            p_all1 = p11 + p01
            p_seen0 = p00 + p01
            sum_HX_cond += p_all1 * H(x_all1) + p_seen0 * H(x_seen0)
            # Transitions under protocol r(x, y):
            r_00 = ex4_r(x_seen0, x_seen0, a_fn)
            r_01 = ex4_r(x_seen0, x_all1, a_fn)
            r_11 = ex4_r(x_all1, x_all1, a_fn)
            sum_HZ_cond += p00 * H(r_00) + 2.0 * p01 * H(r_01) + p11 * H(r_11)
            # Update joint state probabilities!
            # From (seen0, seen0): stays (seen0, seen0)
            # From (seen0, all1): Y sees 0 with prob x_all1 -> moves to (seen0, seen0), else stays
            # From (all1, all1):
            #   both see 0: r_11 -> (seen0, seen0)
            #   X sees 0, Y sees 1: x_all1 - r_11 -> (seen0, all1)
            #   X sees 1, Y sees 0: x_all1 - r_11 -> (all1, seen0)
            #   both see 1: 1 - 2*x_all1 + r_11 -> (all1, all1)
            new_p00 = p00 + 2.0 * p01 * x_all1 + p11 * r_11
            new_p01 = p01 * (1.0 - x_all1) + p11 * (x_all1 - r_11)
            new_p11 = p11 * (1.0 - 2.0 * x_all1 + r_11)
            p00, p01, p11 = new_p00, new_p01, new_p11
        print(f"  After M={M}: asymptotic P(S=q, T=q) = {p00:.6f} (vs indep a^2 = {a*a:.6f}, identical a = {a:.6f})")
        print(f"  sum H(Z_t|X_<t,Y_<t) / sum H(X_t|X_<t) = {sum_HZ_cond / sum_HX_cond:.8f}")
        print(f"  asymptotic per-coord ratio (t->inf)     = {p00 * LN2 / (a * H(q)):.8f} (vs a*ln2/H(q)={a*LN2/H(q):.8f})")

# -------------------------------------------------------------------------
# EXP C: Enumerate small union-closed families & compute exact gaps
# -------------------------------------------------------------------------
def generate_uc_families(n, max_count=500):
    """Generate diverse union-closed families on [n] (including small/low-freq ones)."""
    # For n=3,4 we can generate many families by taking union-closure of random generator sets!
    rng = np.random.default_rng(42)
    families = set()
    universe = list(range(1, 1 << n))
    for _ in range(3000):
        k = rng.integers(2, min(len(universe), 2 * n) + 1)
        gens = rng.choice(universe, size=k, replace=False)
        F = set(int(g) for g in gens)
        if rng.random() < 0.7:
            F.add(0)
        # Close under union
        changed = True
        while changed:
            changed = False
            new_el = set()
            fl = list(F)
            for a in fl:
                for b in fl:
                    u = a | b
                    if u not in F:
                        new_el.add(u)
            if new_el:
                F.update(new_el)
                changed = True
        families.add(frozenset(F))
        if len(families) >= max_count:
            break
    return [sorted(list(F)) for F in families]

def analyze_uc_family(F, n):
    N = len(F)
    # Element frequencies
    freqs = [sum((a >> i) & 1 for a in F) / N for i in range(n)]
    max_p = max(freqs)
    # Exact independent union entropy H(X v Y)
    counts = {}
    for a in F:
        for b in F:
            u = a | b
            counts[u] = counts.get(u, 0) + 1
    nu0 = np.array([counts[u] / (N * N) for u in counts])
    HZ0 = shannon_ent(nu0)
    HX = np.log(N)
    # Chain-rule lower bound for independent coupling (in order 0..n-1):
    # Compute H(Z_i | X_<i, Y_<i) directly
    chain_lb = 0.0
    for i in range(n):
        mask = (1 << i) - 1
        # group F by prefix a & mask
        groups = {}
        for a in F:
            pref = a & mask
            groups.setdefault(pref, []).append((a >> i) & 1)
        prefs = list(groups.keys())
        probs = np.array([len(groups[p]) / N for p in prefs])
        xs = np.array([1.0 - sum(groups[p]) / len(groups[p]) for p in prefs])
        # E[H(S T)]
        chain_lb += float(np.sum(np.outer(probs, probs) * H(np.outer(xs, xs))))
    # Best exponential tilt Y_lam (independent of X)
    best_til = HZ0
    best_lam = 0.0
    sizes = np.array([bin(a).count("1") for a in F], dtype=float)
    for lam in np.linspace(0.05, 3.0, 30):
        w = np.exp(-lam * sizes)
        w /= w.sum()
        c_til = {}
        for idx_a, a in enumerate(F):
            for idx_b, b in enumerate(F):
                u = a | b
                c_til[u] = c_til.get(u, 0.0) + (1.0 / N) * w[idx_b]
        H_til = shannon_ent(list(c_til.values()))
        if H_til > best_til:
            best_til = H_til
            best_lam = lam
    # Global inverse-multiplicity coupling P_* (Sinkhorn scaling of 1/r(A v B))
    K = np.zeros((N, N))
    for i, a in enumerate(F):
        for j, b in enumerate(F):
            K[i, j] = 1.0 / counts[a | b]
    u_vec = np.ones(N) / N
    for _ in range(200):
        v_vec = (1.0 / N) / (K.T @ u_vec)
        u_vec = (1.0 / N) / (K @ v_vec)
    P_star = (u_vec[:, None] * K) * v_vec[None, :]
    c_star = {}
    for i, a in enumerate(F):
        for j, b in enumerate(F):
            u = a | b
            c_star[u] = c_star.get(u, 0.0) + P_star[i, j]
    HZ_star = shannon_ent(list(c_star.values()))
    return {
        "N": N, "max_p": max_p, "HX": HX,
        "HZ0/HX": HZ0 / HX, "chain_lb/HX": chain_lb / HX,
        "MI_gap/HX": (HZ0 - chain_lb) / HX,
        "best_til/HX": best_til / HX, "best_lam": best_lam,
        "HZ_star/HX": HZ_star / HX,
    }

def exp_C_real_uc_families():
    print("\n" + "=" * 74)
    print("EXP C: EXACT ENTROPIES ON REAL UNION-CLOSED FAMILIES (n=4, 5)")
    print("=" * 74)
    for n in [4, 5]:
        fams = generate_uc_families(n, max_count=150)
        res = [analyze_uc_family(F, n) for F in fams if len(F) >= 3]
        # Find families with smallest max_p (closest to 0.5)
        res.sort(key=lambda d: (d["max_p"], d["HZ0/HX"]))
        print(f"\nn={n} (sampled {len(res)} families, top 8 lowest max_p):")
        print(f"  {'N':>3} {'max_p':>6} {'HZ0/HX':>8} {'chain/HX':>8} {'MI/HX':>8} {'tilt/HX':>8} {'lam':>5} {'P*/HX':>8}")
        for d in res[:8]:
            print(f"  {d['N']:3d} {d['max_p']:6.4f} {d['HZ0/HX']:8.5f} {d['chain_lb/HX']:8.5f} "
                  f"{d['MI_gap/HX']:8.5f} {d['best_til/HX']:8.5f} {d['best_lam']:5.2f} {d['HZ_star/HX']:8.5f}")

# -------------------------------------------------------------------------
# EXP D: Check the EXACT optimization of Costa-Sadhu's Proposition 7.2 (NO mean weighting!)
#        Wait: What if we ONLY forbid P_eps (or bound its mass)? What IS the next worst P?!
# -------------------------------------------------------------------------
def exp_D_sensitivity():
    print("\n" + "=" * 74)
    print("EXP D: WHAT IF WE BREAK TEST 1 (w0 < 1/(2m)) OR BREAK TEST 2 (P_q)?")
    print("=" * 74)
    # 1) Suppose Test 1 is unchanged (w0 >= 1/(2m)), and on Test 2 we get extra factor beta_boost on (1-w0)ln2
    #    (e.g. if P(S=q, T=q) = a^2 + delta * a*(1-a), for delta in [0, 1])!
    print("Case D1: If P(S=q, T=q) >= a^2 + delta*a*(1-a) on P_q (with w0 = 1/(2m)):")
    for delta in [0.0, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0]:
        # Need for all q in [m, 1]:
        #   w0 * a^2 * H(q^2) + (1-w0) * (a^2 + delta*a*(1-a)) * ln2 >= a * H(q)
        #   where a = m/q, w0 = 1/(2m)
        def min_gap(m):
            w0 = 1.0 / (2.0 * m)
            qs = np.linspace(m, 0.999, 2000)
            a = m / qs
            lhs = w0 * a * H(qs * qs) + (1.0 - w0) * (a + delta * (1.0 - a)) * LN2
            return float(np.min(lhs - H(qs)))
        # Binary search for smallest m with min_gap(m) >= 0
        lo, hi = 0.55, 0.62
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if min_gap(mid) >= 0:
                hi = mid
            else:
                lo = mid
        print(f"  delta={delta:5.2f} => m={hi:.10f}, c_UC = {1.0-hi:.10f}")

    # 2) Suppose Test 2 is unchanged, and Test 1 only forces w0 >= (1 - eta)/(2m)!
    print("\nCase D2: If Test 1 only forces w0 >= (1 - eta)/(2m) (e.g. if another term helps P_eps by eta):")
    for eta in [0.0, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2]:
        def min_gap2(m):
            w0 = (1.0 - eta) / (2.0 * m)
            qs = np.linspace(m, 0.999, 2000)
            a = m / qs
            lhs = w0 * a * H(qs * qs) + (1.0 - w0) * a * LN2
            return float(np.min(lhs - H(qs)))
        lo, hi = 0.55, 0.62
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if min_gap2(mid) >= 0:
                hi = mid
            else:
                lo = mid
        print(f"  eta={eta:5.3f} => m={hi:.10f}, c_UC = {1.0-hi:.10f}")

if __name__ == "__main__":
    exp_A_tilted_Y()
    exp_B_reverse_order_Pq()
    exp_C_real_uc_families()
    exp_D_sensitivity()
