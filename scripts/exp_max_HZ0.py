"""
Test structural hypotheses on real union-closed families:
  1. What is the MAXIMUM possible H(X v Y) / H(X) (for independent X, Y ~ Unif(F))
     over union-closed families F with max_i p_i <= 0.5 (or <= 0.55)?
  2. What is the MINIMUM possible D_KL(nu_0 || Unif(F)) / ln|F|?
  3. Test whether ANY union-closed family can have max_i p_i <= 0.5 and H(Z_0)/H(X) > 0.81128 (the 2^[n] value)!
  4. Test the EXACT Donsker-Varadhan + Tilted-Y combined bound on all generated union-closed families!
"""
import numpy as np

LN2 = np.log(2.0)

def shannon_ent(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))

def closure(gens):
    F = set(gens)
    while True:
        new = {a | b for a in F for b in F} - F
        if not new:
            break
        F |= new
    return sorted(F)

def eval_family(F, n):
    N = len(F)
    if N <= 1:
        return None
    freqs = [sum((a >> i) & 1 for a in F) / N for i in range(n)]
    max_p = max(freqs)
    counts = {}
    for a in F:
        for b in F:
            u = a | b
            counts[u] = counts.get(u, 0) + 1
    HZ0 = shannon_ent([c / (N * N) for c in counts.values()])
    HX = np.log(N)
    # Also compute P_* (Sinkhorn inverse multiplicity) for small N <= 150
    HZ_star = np.nan
    if N <= 150:
        K = np.zeros((N, N))
        for i, a in enumerate(F):
            for j, b in enumerate(F):
                K[i, j] = 1.0 / counts[a | b]
        u = np.ones(N) / N
        for _ in range(150):
            v = (1.0 / N) / (K.T @ u)
            u = (1.0 / N) / (K @ v)
        P = (u[:, None] * K) * v[None, :]
        cs = {}
        for i, a in enumerate(F):
            for j, b in enumerate(F):
                cs[a | b] = cs.get(a | b, 0.0) + P[i, j]
        HZ_star = shannon_ent(list(cs.values()))
    return N, max_p, HZ0 / HX, HZ_star / HX

def test_structured_families():
    print("=" * 74)
    print("1. STRUCTURED UNION-CLOSED FAMILIES (POSET DOWNSETS, HYPERGRAPHS, ETC.)")
    print("=" * 74)
    # (a) Downsets of posets (distributive lattices!)
    # Poset on [n]: represent by upper-closure of each element; downsets are complements of upsets!
    # Actually, upsets of any poset P are union-closed AND intersection-closed!
    def upsets_of_poset(n, edges):
        # edges: list of (u, v) meaning u < v, so u in A => v in A
        # transitive closure
        adj = [[False] * n for _ in range(n)]
        for i in range(n):
            adj[i][i] = True
        for u, v in edges:
            adj[u][v] = True
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    if adj[i][k] and adj[k][j]:
                        adj[i][j] = True
        F = []
        for mask in range(1 << n):
            ok = True
            for i in range(n):
                if (mask >> i) & 1:
                    for j in range(n):
                        if adj[i][j] and not ((mask >> j) & 1):
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                F.append(mask)
        return F

    # Test various posets:
    # 1. Disjoint chains of lengths (L1, L2, ...)
    # 2. Crown / bipartite posets / fence posets (zig-zag poset has freq near 1/2!)
    # 3. Rooted trees (directed up or down)
    posets = [
        ("Antichain(4)", 4, []),
        ("Chain(6)", 6, [(i, i+1) for i in range(5)]),
        ("Fence(6) zig-zag", 6, [(0,1), (2,1), (2,3), (4,3), (4,5)]),
        ("Fence(8) zig-zag", 8, [(0,1), (2,1), (2,3), (4,3), (4,5), (6,5), (6,7)]),
        ("Crown(6) K_{3,3}-M", 6, [(0,3),(0,4),(1,4),(1,5),(2,5),(2,3)]),
        ("Crown(8) C_8 bip", 8, [(0,4),(0,5),(1,5),(1,6),(2,6),(2,7),(3,7),(3,4)]),
        ("Bip K_{3,3}", 6, [(i, 3+j) for i in range(3) for j in range(3)]),
        ("Bip K_{4,4}", 8, [(i, 4+j) for i in range(4) for j in range(4)]),
        ("Bip K_{2,5}", 7, [(i, 2+j) for i in range(2) for j in range(5)]),
        ("Tree star up(6)", 6, [(0, i) for i in range(1, 6)]),
        ("Tree star dn(6)", 6, [(i, 0) for i in range(1, 6)]),
        ("2-chain x 3", 6, [(0,1), (2,3), (4,5)]),
    ]
    print(f"  {'Poset':22s} {'N':>4} {'max_p':>7} {'HZ0/HX':>8} {'HZ*/HX':>8} {'gap_0':>8}")
    for name, n, edges in posets:
        F = upsets_of_poset(n, edges)
        N, mp, r0, rs = eval_family(F, n)
        print(f"  {name:22s} {N:4d} {mp:7.4f} {r0:8.5f} {rs:8.5f} {1-r0:8.5f}")

    # Test: What about UNION-CLOSED families that are NOT intersection-closed (like Frankl's 1/2 families)?
    # Construct: F_5 = union-closure of all 3-subsets of [5] + empty? No, high freq.
    # Construct: Frankl's tight 1/2 family on n=5:
    # Take any family on n=5,6,7 by random search + hill climbing for MAX HZ0/HX with max_p <= 0.55!
    print("\n" + "=" * 74)
    print("2. RANDOM SEARCH OVER UNION-CLOSED FAMILIES (n=5,6,7) FOR MAX HZ0/HX")
    print("=" * 74)
    rng = np.random.default_rng(2026)
    records = []
    for n in [5, 6, 7]:
        pool = [a for a in range(1, 1 << n) if 1 <= bin(a).count("1") <= 3]
        for _ in range(800):
            k = rng.integers(2, min(10, len(pool)))
            gens = [int(g) for g in rng.choice(pool, size=k, replace=False)]
            if rng.random() < 0.8:
                gens.append(0)
            F = closure(gens)
            if len(F) > 120 or len(F) < 4:
                continue
            N, mp, r0, rs = eval_family(F, n)
            records.append((mp, r0, rs, N, n))
    # Print top HZ0/HX in buckets of max_p
    for lo, hi in [(0.49, 0.501), (0.501, 0.55), (0.55, 0.60), (0.60, 0.70), (0.70, 0.85)]:
        sub = [r for r in records if lo <= r[0] <= hi]
        sub.sort(key=lambda r: -r[1])
        print(f"\nBucket max_p in [{lo:.3f}, {hi:.3f}] (count={len(sub)}): top 5 by HZ0/HX:")
        for mp, r0, rs, N, n in sub[:5]:
            print(f"  n={n} N={N:3d} max_p={mp:.4f} HZ0/HX={r0:.5f} HZ*/HX={rs:.5f} (1-HZ0/HX={1-r0:.5f})")

    # Specifically test: Can a union-closed family with max_p == 0.5 EVER beat 0.81128 = H(1/4)/ln(2)?
    # Check ALL subsets of 2^[n] with max_p = 0.5:
    # Wait! What about F = {empty, {1,2}, {3,4}, {1,2,3,4}} (just 2^[2] duplicated -> 0.81128)
    # What about F = union-closure of a triangle {1,2}, {2,3}, {1,3} + empty?
    # F = {0, 12, 23, 13, 123}: N=5, freq=3/5=0.6.
    # What about union-closure of K_4 edges + empty? N=12? Let's check!
    print("\n" + "=" * 74)
    print("3. SPECIFIC LOW-FREQ NON-BOOLEAN UNION-CLOSED FAMILIES (FRANKL TIGHT FAMILIES)")
    print("=" * 74)
    # Tight 1/2 families (from Poonen 1992 / Bruhn-Schaudt):
    # Family on 5 elements: take all subsets of {1,2,3} of size >=2 plus ... wait:
    # Take the famous 28-set family or union-closure of 3-sets of [n] etc.
    # Check the "two-component glued" family: F = ({0} x 2^[m]) U (({1}, {1,2}, ..., {1..L}) x {[m]})?
    # Wait: For n=5, take all 2-element subsets of a 5-cycle C_5? Let's test!
    for label, n, gens in [
        ("C_5 edges + 0", 5, [0, 3, 6, 12, 24, 17]),
        ("C_6 edges + 0", 6, [0, 3, 6, 12, 24, 48, 33]),
        ("P_4 edges + 0", 5, [0, 3, 6, 12, 24]),
        ("K_4 edges + 0", 4, [0, 3, 5, 6, 9, 10, 12]),
        ("Fano lines + 0", 7, [0, 0b0000111, 0b0011001, 0b0101010, 0b1001100, 0b0110100, 0b1010010, 0b1100001]),
        ("Two-pt + 2^[4]?", 5, [0, 1, 2, 4, 8, 16]),
    ]:
        F = closure(gens)
        if len(F) <= 150:
            N, mp, r0, rs = eval_family(F, n)
            print(f"  {label:18s}: N={N:3d}, max_p={mp:.4f}, HZ0/HX={r0:.5f}, HZ*/HX={rs:.5f}")

if __name__ == "__main__":
    test_structured_families()
