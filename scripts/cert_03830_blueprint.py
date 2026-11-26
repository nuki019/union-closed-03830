"""
RIGOROUS OUTWARD-ROUNDED VERIFICATION BLUEPRINT FOR MILESTONE 2 (c_UC >= 383/1000 = 0.3830).
Reuses Milestone 1's ALREADY-VERIFIED KernelBound.lean profile:
  ell0 = 1409/2000, tau0 = 1985281/4000000, m0 = 2468459/4000000, W0(v) >= (8/5)*G(v).

Final Milestone 2 Exact Rational Parameters:
  m      = 617 / 1000          (c_UC = 1 - m = 383 / 1000 = 0.3830)
  w0'    = 4089 / 5000         (0.8178, indep protocol weight)
  w4'    = 911 / 5000          (0.1822, Example 5(ell0) weight; w0' + w4' = 1)
  s_*    = 6627 / 10000        (0.6627, second-moment threshold)
  mu     = 37 / 2000           (0.0185, INEQ A second-moment multiplier)
  lam    = 477 / 50000         (0.00954, fiber-entropy multiplier)
  gamma  = 1 / 100000          (0.00001, strict surplus factor 1 + gamma)

Verifies with 100% outward-rounded interval arithmetic:
  1. All exact rational analytic preconditions (boundaries, phi_A > 0, Cases 1-3 tails).
  2. 1D auxiliary inequality G(24*v) >= 9*G(v) on [1/1000, 8] (+ analytic tails).
  3. 2D INEQ A (F_A >= 0) on the ENTIRE compact rectangle [1/2048, 25] x [0, 23/25].
  4. 2D INEQ B (F_B >= 0) on the ENTIRE compact rectangle [1/2048, 25] x [0, 23/25].
"""
import math
from fractions import Fraction

M0 = Fraction(2468459, 4000000)      # 0.61711475 (Milestone 1)
ELL0 = Fraction(1409, 2000)          # 0.7045     (Milestone 1)
TAU0 = ELL0 * ELL0                   # 1985281 / 4000000

M_TARGET = Fraction(617, 1000)       # 0.6170     (c = 383/1000 = 0.3830)
W0_P = Fraction(4089, 5000)          # 0.8178
W4_P = Fraction(911, 5000)           # 0.1822
S_STAR = Fraction(6627, 10000)       # 0.6627
MU = Fraction(37, 2000)              # 0.0185
LAM = Fraction(477, 50000)           # 0.00954
GAMMA = Fraction(1, 100000)          # 0.00001


def rd_down(x, steps=1):
    for _ in range(steps):
        x = math.nextafter(x, -math.inf)
    return x


def rd_up(x, steps=1):
    for _ in range(steps):
        x = math.nextafter(x, math.inf)
    return x


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = float(lo)
        self.hi = float(hi)

    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(rd_down(self.lo + o.lo), rd_up(self.hi + o.hi))

    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(rd_down(self.lo - o.hi), rd_up(self.hi - o.lo))

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return IV(rd_down(min(ps)), rd_up(max(ps)))

    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        assert o.lo > 0.0 or o.hi < 0.0
        ps = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi]
        return IV(rd_down(min(ps)), rd_up(max(ps)))

    def sqrt(self):
        assert self.lo >= 0.0
        return IV(rd_down(math.sqrt(self.lo), 2), rd_up(math.sqrt(self.hi), 2))

    def abs_max(self):
        return max(abs(self.lo), abs(self.hi))


def iv_frac(f):
    x = float(f)
    return IV(rd_down(x, 2), rd_up(x, 2))


def exp_iv(x):
    return IV(rd_down(math.exp(x.lo), 4), rd_up(math.exp(x.hi), 4))


def log_iv(x):
    assert x.lo > 0.0
    return IV(rd_down(math.log(x.lo), 4), rd_up(math.log(x.hi), 4))


def G_pt(v):
    return v - math.expm1(v) * math.log(-math.expm1(-v))


def G_iv(v):
    """Exact monotone enclosure: G is strictly increasing on [0, inf)."""
    return IV(rd_down(G_pt(v.lo), 8), rd_up(G_pt(v.hi), 8))


def Gp_pt(v):
    """G'(v) = -e^v * log(1 - e^{-v}), strictly decreasing on (0, inf)."""
    return -math.exp(v) * math.log(-math.expm1(-v))


def Gp_iv(v):
    """Exact monotone enclosure: G' is strictly decreasing."""
    return IV(rd_down(Gp_pt(v.hi), 8), rd_up(Gp_pt(v.lo), 8))


def W0_pt(v, tau=float(TAU0)):
    z = math.exp(-v)
    omz = -math.expm1(-v)
    g = z * z * (1.0 + tau * omz * omz)
    omg = omz * (1.0 + z - tau * z * z * omz)
    Hg = g * (2.0 * v - math.log1p(tau * omz * omz)) - omg * math.log(omg)
    return math.exp(2.0 * v) * Hg


def W0_iv(v, tau=float(TAU0)):
    """Exact monotone enclosure: W0 is strictly increasing (KernelBound.lean)."""
    return IV(rd_down(W0_pt(v.lo, tau), 12), rd_up(W0_pt(v.hi, tau), 12))


def W0p_iv(v, tau_iv):
    """Exact interval enclosure of W0'(v) = e^{2v} [-2 log(1-g) + 2 tau z^3 (1-z) log((1-g)/g)]."""
    e2v = exp_iv(IV(2.0) * v)
    z = exp_iv(-v)
    omz = IV(rd_down(-math.expm1(-v.lo), 4), rd_up(-math.expm1(-v.hi), 4))
    z2 = z * z
    g = z2 * (IV(1.0) + tau_iv * omz * omz)
    omg = omz * (IV(1.0) + z - tau_iv * z2 * omz)
    assert g.lo > 0.0 and omg.lo > 0.0
    neg_log_omg = -log_iv(omg)
    Hp_g = log_iv(omg / g)
    bracket = IV(2.0) * neg_log_omg + IV(2.0) * tau_iv * z2 * z * omz * Hp_g
    return e2v * bracket


def verify_analytic_preconditions(m, w0, w4, s_star, mu, lam, gamma):
    assert w0 + w4 == 1
    assert w0 > 0 and w4 > 0 and m > 0 and mu > 0 and lam > 0 and gamma > 0
    assert 0 < s_star < 1

    c_A = (1 + gamma) / (2 * m)
    c_hi = (1 + gamma + lam * (1 + M0 - s_star)) / (2 * m)
    c_lo = (1 + gamma - lam * (1 + s_star - M0)) / (2 * m)

    # 1. Exact rational boundary & monotonicity checks
    assert w0 > c_hi > c_A > c_lo > 0, "Ordering w0 > c_hi > c_A > c_lo > 0 failed!"

    # 2. Exact 5-line elementary proof of phi_A(v) = (w0 - c_A)*G(v) + (mu/m)*(e^{-v} - s_*) > 0 for all v > 0:
    #    Let a = w0 - c_A > 0, b = mu/m - a > 0.
    #    Since b > 3*a > e*a, log(b/a) > 1.
    #    Using G(v) >= v + 1 - e^{-v} and b*e^{-v} >= a*(1 + log(b/a) - v):
    #    phi_A(v) >= a*(2 + log(b/a)) - (mu/m)*s_* > 3*a - (mu/m)*s_* > 0!
    a = w0 - c_A
    b = (mu / m) - a
    assert a > 0 and b > 3 * a, f"Need b > 3a: b={float(b):.8f}, 3a={float(3*a):.8f}"
    assert 3 * a > (mu / m) * s_star, f"Need 3a > (mu/m)*s_star: {float(3*a):.8f} vs {float((mu/m)*s_star):.8f}"

    # 3. Case 1 scalar check (K = 9, sqrt(K) = 3 EXACT RATIONAL!, W0 >= (8/5)*G from Milestone 1):
    case1_lhs = w4 * Fraction(24, 5)
    assert case1_lhs > c_A and case1_lhs > c_lo, "Case 1 scalar check failed!"

    # 4. Case 2 scalar check (s >= 2): w4 * W0(2) > c_hi > c_A
    case2_lo = (iv_frac(w4) * W0_iv(IV(2.0, 2.0))).lo
    assert case2_lo > iv_frac(c_hi).hi, "Case 2 scalar check failed!"

    # 5. Case 3 scalar check (sig <= 2^-10): 8 * w4 * ln(2) > c_hi > c_A
    case3_lo = (IV(8.0) * iv_frac(w4) * log_iv(IV(2.0, 2.0))).lo
    assert case3_lo > iv_frac(c_hi).hi, "Case 3 scalar check failed!"

    # 6. Analytic tails of G(24*v) >= 9*G(v):
    #    - v in (0, 1/1000]: 24*(1 - 5*(7/10) + (-log v)) > 9*(1 + (1000/999)*(1/1000 + (-log v))) for -log v > 6
    lhs_sm_tail = Fraction(24, 1) * (1 - Fraction(7, 2) + 6)
    rhs_sm_tail = Fraction(9, 1) * (1 + Fraction(1000, 999) * (Fraction(1, 1000) + 6))
    assert lhs_sm_tail > rhs_sm_tail, "G24 small tail failed!"
    #    - v >= 8: 24*v > 9*(v + 1) <=> 15*v > 9 (holds for all v >= 8!)
    assert 24 * 8 > 9 * (8 + 1)

    print("1. EXACT ANALYTIC PRECONDITIONS: ALL PASSED!")
    print(f"   c_A={float(c_A):.9f}, c_hi={float(c_hi):.9f}, c_lo={float(c_lo):.9f}, w0'-c_hi={float(w0-c_hi):+.2e}")
    print(f"   phi_A 5-line proof: b/(3a) = {float(b/(3*a)):.6f} > 1, 3a - (mu/m)*s_* = {float(3*a - (mu/m)*s_star):+.6f} > 0")
    print(f"   Case 1 (rational):  (24/5)*w4' = {float(case1_lhs):.6f} > c_A ({float(c_A):.6f}) > c_lo ({float(c_lo):.6f})")
    print(f"   Case 2 (s>=2):      w4'*W0(2)  >= {case2_lo:.6f} > c_hi ({float(c_hi):.6f})")
    print(f"   Case 3 (sig<=2^-10):8*w4'*ln2  >= {case3_lo:.6f} > c_hi ({float(c_hi):.6f})")
    print(f"   G24 small tail margin at -log v = 6: {float(lhs_sm_tail - rhs_sm_tail):+.4f} > 0")
    return c_A, c_hi, c_lo


def verify_G24_mid():
    """Outward-rounded 1D interval + MV check of G(24*v) >= 9*G(v) on [1/1000, 8]."""
    stack = [(1.0 / 1000.0, 0.02), (0.02, 0.2), (0.2, 1.0), (1.0, 8.0)]
    boxes = 0
    min_lb = 1e9
    while stack:
        a, b = stack.pop()
        v_iv = IV(a, b)
        val = G_iv(IV(24.0) * v_iv) - IV(9.0) * G_iv(v_iv)
        if val.lo > 0.0:
            boxes += 1
            min_lb = min(min_lb, val.lo)
            continue
        c = 0.5 * (a + b)
        r = max(rd_up(c - a), rd_up(b - c))
        vc = G_iv(IV(24.0) * IV(c, c)) - IV(9.0) * G_iv(IV(c, c))
        df = IV(24.0) * Gp_iv(IV(24.0) * v_iv) - IV(9.0) * Gp_iv(v_iv)
        mv = rd_down(vc.lo - rd_up(df.abs_max() * r))
        if mv > 0.0:
            boxes += 1
            min_lb = min(min_lb, mv)
            continue
        stack.append((a, c))
        stack.append((c, b))
    print(f"2. 1D CERT G(24*v) >= 9*G(v) on [1/1000, 8]: VERIFIED in {boxes} intervals (min_lb = {min_lb:+.4e})")
    return boxes


def verify_2d_full_rect(m, w0, w4, s_star, mu, c_A, c_hi, c_lo):
    w0_iv = iv_frac(w0)
    w4_iv = iv_frac(w4)
    cA_iv = iv_frac(c_A)
    chi_iv = iv_frac(c_hi)
    clo_iv = iv_frac(c_lo)
    mu2m_iv = iv_frac(mu / (2 * m))
    twos_iv = iv_frac(2 * s_star)
    tau_iv = iv_frac(TAU0)

    def eval_box(mode, t_iv, xi_iv):
        one_p_xi = IV(1.0) + xi_iv
        one_m_xi = IV(1.0) - xi_iv
        s_iv = t_iv * one_p_xi
        sig_iv = t_iv * one_m_xi
        G2t = G_iv(IV(2.0) * t_iv)
        Gs = G_iv(s_iv)
        Gsig = G_iv(sig_iv)
        Ws = W0_iv(s_iv)
        Wsig = W0_iv(sig_iv)
        prod_w = w4_iv * (Ws * Wsig).sqrt()
        if mode == "A":
            return w0_iv * G2t + prod_w - cA_iv * (Gs + Gsig) + mu2m_iv * (exp_iv(-s_iv) + exp_iv(-sig_iv) - twos_iv)
        return w0_iv * G2t + prod_w - chi_iv * Gs - clo_iv * Gsig

    def eval_derivs(mode, t_iv, xi_iv):
        one_p_xi = IV(1.0) + xi_iv
        one_m_xi = IV(1.0) - xi_iv
        s_iv = t_iv * one_p_xi
        sig_iv = t_iv * one_m_xi
        Gp2t = Gp_iv(IV(2.0) * t_iv)
        Gps = Gp_iv(s_iv)
        Gpsig = Gp_iv(sig_iv)
        Ws = W0_iv(s_iv)
        Wsig = W0_iv(sig_iv)
        Wps = W0p_iv(s_iv, tau_iv)
        Wpsig = W0p_iv(sig_iv, tau_iv)
        denom_w = IV(2.0) * (Ws * Wsig).sqrt()
        dW_dt = (one_p_xi * Wps * Wsig + one_m_xi * Ws * Wpsig) / denom_w
        dW_dxi = t_iv * (Wps * Wsig - Ws * Wpsig) / denom_w
        if mode == "A":
            exs = exp_iv(-s_iv)
            exsig = exp_iv(-sig_iv)
            df_dt = (IV(2.0) * w0_iv * Gp2t + w4_iv * dW_dt
                     - cA_iv * (one_p_xi * Gps + one_m_xi * Gpsig)
                     - mu2m_iv * (one_p_xi * exs + one_m_xi * exsig))
            df_dxi = (w4_iv * dW_dxi
                      - cA_iv * t_iv * (Gps - Gpsig)
                      - mu2m_iv * t_iv * (exs - exsig))
        else:
            df_dt = (IV(2.0) * w0_iv * Gp2t + w4_iv * dW_dt
                     - chi_iv * one_p_xi * Gps - clo_iv * one_m_xi * Gpsig)
            df_dxi = (w4_iv * dW_dxi
                      - chi_iv * t_iv * Gps + clo_iv * t_iv * Gpsig)
        return df_dt, df_dxi

    def run_mode(mode):
        t_knots = [2.0**-11, 0.005, 0.02, 0.08, 0.20, 0.35, 0.55, 1.0, 2.0, 4.0, 10.0, 25.0]
        stack = [(t_knots[i], t_knots[i+1], 0.0, 23.0 / 25.0) for i in range(len(t_knots) - 1)]
        n_dir = n_mv = 0
        min_c = 1e9
        min_pt = None
        while stack:
            t0, t1, x0, x1 = stack.pop()
            t_iv = IV(t0, t1)
            xi_iv = IV(x0, x1)
            v_dir = eval_box(mode, t_iv, xi_iv)
            if v_dir.lo > 0.0:
                n_dir += 1
                continue
            tc = 0.5 * (t0 + t1)
            xc = 0.5 * (x0 + x1)
            rt = max(rd_up(tc - t0), rd_up(t1 - tc))
            rx = max(rd_up(xc - x0), rd_up(x1 - xc))
            vc = eval_box(mode, IV(tc, tc), IV(xc, xc))
            if vc.lo < min_c:
                min_c = vc.lo
                min_pt = (tc, xc)
            if vc.hi <= 0.0:
                raise RuntimeError(f"Counterexample {mode} at t={tc}, xi={xc}: {vc.lo}")
            df_dt, df_dxi = eval_derivs(mode, t_iv, xi_iv)
            err_t = rd_up(df_dt.abs_max() * rt)
            err_x = rd_up(df_dxi.abs_max() * rx)
            if rd_down(vc.lo - rd_up(err_t + err_x)) > 0.0:
                n_mv += 1
                continue
            if err_t >= err_x:
                stack.append((t0, tc, x0, x1))
                stack.append((tc, t1, x0, x1))
            else:
                stack.append((t0, t1, x0, xc))
                stack.append((t0, t1, xc, x1))
        total = n_dir + n_mv
        print(f"3. 2D CERT INEQ {mode} on FULL [1/2048, 25] x [0, 23/25]: VERIFIED in {total} boxes (direct={n_dir}, MV={n_mv})")
        print(f"      min center = {min_c:+.6e} at t={min_pt[0]:.6f}, xi={min_pt[1]:.6f}")
        return total

    nA = run_mode("A")
    nB = run_mode("B")
    return nA, nB


if __name__ == "__main__":
    print("=" * 86)
    print("COMPLETE RIGOROUS VERIFICATION BLUEPRINT FOR MILESTONE 2: c_UC >= 383/1000 = 0.3830")
    print("Reusing Milestone 1 KernelBound.lean profile (ell0=1409/2000, m0=2468459/4000000)")
    print("=" * 86)
    c_A, c_hi, c_lo = verify_analytic_preconditions(M_TARGET, W0_P, W4_P, S_STAR, MU, LAM, GAMMA)
    n1d = verify_G24_mid()
    nA, nB = verify_2d_full_rect(M_TARGET, W0_P, W4_P, S_STAR, MU, c_A, c_hi, c_lo)
    print("=" * 86)
    print(f"ALL CHECKS PASSED!! 1D(G24)={n1d} intervals | 2D(A)={nA} boxes | 2D(B)={nB} boxes")
    print("=" * 86)
