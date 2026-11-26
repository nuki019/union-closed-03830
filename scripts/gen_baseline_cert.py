#!/usr/bin/env python3
"""
Exact bit-for-bit Python mirror of LeanResearch/IntervalCert.lean (S = 2^56)
that generates minimal, 100% kernel-verified (ZERO native_decide!) certificates
for Costa-Sadhu baseline_uc_2610_02295 (c_UC >= 0.38288525) and emits
LeanResearch/MixtureCert.lean.
"""

from __future__ import annotations
import math
import os
import sys
import time
from dataclasses import dataclass
from typing import List, Optional, Tuple, Union

# ---------------------------------------------------------------------------
# 1. Exact bit-for-bit mirror of IntervalCert.lean primitives
# ---------------------------------------------------------------------------

BITS = 56
S = 72057594037927936  # 2^56

LN2_LO = 49946518145322873
LN2_HI = 49946518145322874


def fl_div(a: int, b: int) -> int:
    # Lean Int.ediv for b > 0 equals Python floor division a // b
    assert b > 0
    return a // b


def cl_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


@dataclass(frozen=True)
class IV:
    lo: int
    hi: int


LN2 = IV(LN2_LO, LN2_HI)


def iv_pt(v: int) -> IV:
    return IV(v, v)


def iv_rat(num: int, den: int) -> IV:
    assert den > 0
    return IV(fl_div(num * S, den), cl_div(num * S, den))


def iv_add(a: IV, b: IV) -> IV:
    return IV(a.lo + b.lo, a.hi + b.hi)


def iv_sub(a: IV, b: IV) -> IV:
    return IV(a.lo - b.hi, a.hi - b.lo)


def iv_neg(a: IV) -> IV:
    return IV(-a.hi, -a.lo)


def iv_abs_max(a: IV) -> int:
    return max(max(a.lo, -a.lo), max(a.hi, -a.hi))


def iv_mul(a: IV, b: IV) -> IV:
    if a.lo >= 0 and b.lo >= 0:
        return IV(fl_div(a.lo * b.lo, S), cl_div(a.hi * b.hi, S))
    p1 = a.lo * b.lo
    p2 = a.lo * b.hi
    p3 = a.hi * b.lo
    p4 = a.hi * b.hi
    return IV(fl_div(min(min(p1, p2), min(p3, p4)), S),
              cl_div(max(max(p1, p2), max(p3, p4)), S))


def iv_scale_rat(num: int, den: int, a: IV) -> IV:
    assert den > 0
    if num >= 0:
        return IV(fl_div(num * a.lo, den), cl_div(num * a.hi, den))
    return IV(fl_div(num * a.hi, den), cl_div(num * a.lo, den))


def iv_div_pos(a: IV, b: IV) -> Optional[IV]:
    if not (b.lo > 0 and b.lo <= b.hi):
        return None
    if a.lo >= 0:
        return IV(fl_div(a.lo * S, b.hi), cl_div(a.hi * S, b.lo))
    elif a.hi <= 0:
        return IV(fl_div(a.lo * S, b.lo), cl_div(a.hi * S, b.hi))
    else:
        return IV(fl_div(a.lo * S, b.lo), cl_div(a.hi * S, b.lo))


def newton_step(n: int, s: int) -> int:
    return 0 if s == 0 else (s + n // s) // 2


def newton_loop(k: int, n: int, s: int) -> int:
    for _ in range(k):
        s = newton_step(n, s)
    return s


def fast_log2(n: int) -> int:
    b64 = 64 if n >= 18446744073709551616 else 0
    if n >= 18446744073709551616:
        n //= 18446744073709551616
    b32 = 32 if n >= 4294967296 else 0
    if n >= 4294967296:
        n //= 4294967296
    b16 = 16 if n >= 65536 else 0
    if n >= 65536:
        n //= 65536
    b8 = 8 if n >= 256 else 0
    if n >= 256:
        n //= 256
    b4 = 4 if n >= 16 else 0
    if n >= 16:
        n //= 16
    b2 = 2 if n >= 4 else 0
    if n >= 4:
        n //= 4
    b1 = 1 if n >= 2 else 0
    return b64 + b32 + b16 + b8 + b4 + b2 + b1


def sqrt_guess(n: int) -> int:
    return 1 << (fast_log2(n) // 2 + 1)


def isqrt_lo(n: int) -> int:
    if n == 0:
        return 0
    s = newton_loop(8, n, sqrt_guess(n))
    if s * s <= n:
        return s
    elif (s - 1) * (s - 1) <= n:
        return s - 1
    return 0


def isqrt_hi(n: int) -> int:
    if n == 0:
        return 0
    s = newton_loop(8, n, sqrt_guess(n))
    if n <= s * s:
        return s
    elif n <= (s + 1) * (s + 1):
        return s + 1
    return n + 1


def iv_sqrt(a: IV) -> Optional[IV]:
    if not (a.lo >= 0 and a.lo <= a.hi):
        return None
    return IV(isqrt_lo(a.lo * S), isqrt_hi(a.hi * S))


def horner_exp_nat(n: int, r: int, acc: int) -> int:
    for j in range(n, 0, -1):
        acc = S + (acc * r) // (S * j)
    return acc


def iv_scale_pow2(k: int, I: IV) -> IV:
    if k >= 0:
        p = 1 << k
        return IV(I.lo * p, I.hi * p)
    p = 1 << (-k)
    return IV(fl_div(I.lo, p), cl_div(I.hi, p))


def exp_pt(x: int) -> Optional[IV]:
    k = (x + LN2.lo // 2) // LN2.lo
    if k >= 0:
        rLo = x - k * LN2.hi
        rHi = x - k * LN2.lo
    else:
        rLo = x - k * LN2.lo
        rHi = x - k * LN2.hi
    lim = (2 * S) // 5
    if -lim <= rLo and rHi <= lim:
        if rLo >= 0:
            v = horner_exp_nat(14, rLo, S)
            return iv_scale_pow2(k, IV(v - 1, v + 15 + 2 * (rHi - rLo)))
        elif rHi <= 0:
            v = horner_exp_nat(14, -rHi, S)
            eLo = v - 1
            eHi = v + 15 + 2 * (rHi - rLo)
            if eLo > 0:
                return iv_scale_pow2(k, IV(fl_div(S * S, eHi), cl_div(S * S, eLo)))
            return None
        else:
            return iv_scale_pow2(k, IV(S + rLo, S + 2 * rHi))
    return None


def iv_exp(a: IV) -> Optional[IV]:
    if a.lo == a.hi:
        return exp_pt(a.lo)
    lo = exp_pt(a.lo)
    hi = exp_pt(a.hi)
    if lo is None or hi is None:
        return None
    return IV(lo.lo, hi.hi)


def horner_atanh_nat(n: int, u2: int, acc: int) -> int:
    for j in range(n - 1, -1, -1):
        acc = S // (2 * j + 1) + (u2 * acc) // S
    return acc


def find_log_shift_loop(fuel: int, x: int, k: int) -> int:
    for _ in range(fuel):
        if k >= 0:
            den = S << k
            if 3 * x > 4 * den:
                k += 1
            elif 3 * x < 2 * den:
                k -= 1
            else:
                return k
        else:
            num = x << (-k)
            if 3 * num > 4 * S:
                k += 1
            elif 3 * num < 2 * S:
                k -= 1
            else:
                return k
    return k


def log_from_shift(num: int, den: int, k: int) -> Optional[IV]:
    if not (2 * den <= 3 * num and 3 * num <= 4 * den and den > 0):
        return None
    diff = num - den
    sumN = num + den
    uN = (abs(diff) * S) // sumN
    u2N = (uN * uN) // S
    sN = horner_atanh_nat(11, u2N, S // 23)
    p = (2 * uN * sN) // S
    lm = IV(p - 1, p + 33) if diff >= 0 else IV(-p - 33, -p + 1)
    if k >= 0:
        return IV(lm.lo + k * LN2.lo, lm.hi + k * LN2.hi)
    return IV(lm.lo + k * LN2.hi, lm.hi + k * LN2.lo)


def log_pt(x: int) -> Optional[IV]:
    if x <= 0:
        return None
    k0 = fast_log2(x) - BITS
    k = find_log_shift_loop(6, x, k0)
    if k >= 0:
        return log_from_shift(x, S << k, k)
    return log_from_shift(x << (-k), S, k)


def iv_log(a: IV) -> Optional[IV]:
    if not (a.lo > 0 and a.lo <= a.hi):
        return None
    if a.lo == a.hi:
        return log_pt(a.lo)
    if (a.hi - a.lo) * 10000 <= a.lo:
        lo = log_pt(a.lo)
        if lo is None:
            return None
        return IV(lo.lo, lo.hi + cl_div((a.hi - a.lo) * S, a.lo))
    lo = log_pt(a.lo)
    hi = log_pt(a.hi)
    if lo is None or hi is None:
        return None
    return IV(lo.lo, hi.hi)


# Tuned constants matching KernelBound.lean / IntervalCert.lean
TAU0 = iv_rat(1985281, 4000000)
ALPHA0 = iv_rat(8102221, 10000000)
BETA0 = iv_rat(1897779, 10000000)
INV_2M0 = iv_rat(2000000, 2468459)


def g_pt(x: int) -> IV:
    xv = iv_pt(x)
    omx = iv_pt(S - x)
    wf = iv_add(IV(S, S), iv_mul(TAU0, iv_mul(omx, omx)))
    return iv_mul(iv_mul(xv, xv), wf)


def iv_g_tuned(xI: IV) -> Optional[IV]:
    if not (0 <= xI.lo and xI.lo <= xI.hi and xI.hi <= S):
        return None
    return IV(g_pt(xI.lo).lo, g_pt(xI.hi).hi)


def G_pt(u: int) -> Optional[IV]:
    if u <= 0:
        return None
    if u >= 12 * S:
        xI = exp_pt(-u)
        if xI is None:
            return None
        return IV(u + S - xI.hi, u + S)
    emu = exp_pt(-u)
    if emu is None:
        return None
    eu = iv_div_pos(IV(S, S), emu)
    lom = iv_log(IV(S - emu.hi, S - emu.lo))
    if eu is None or lom is None:
        return None
    return iv_add(iv_pt(u), iv_mul(IV(eu.lo - S, eu.hi - S), iv_neg(lom)))


def iv_G(uI: IV) -> Optional[IV]:
    if not (uI.lo > 0 and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        return G_pt(uI.lo)
    lo = G_pt(uI.lo)
    hi = G_pt(uI.hi)
    if lo is None or hi is None:
        return None
    return IV(lo.lo, hi.hi)


def Gp_pt(u: int) -> Optional[IV]:
    if u <= 0:
        return None
    if u >= 12 * S:
        xI = exp_pt(-u)
        if xI is None:
            return None
        omLo = S - xI.hi
        if omLo > 0:
            return IV(S, cl_div(S * S, omLo))
        return None
    emu = exp_pt(-u)
    if emu is None:
        return None
    eu = iv_div_pos(IV(S, S), emu)
    lom = iv_log(IV(S - emu.hi, S - emu.lo))
    if eu is None or lom is None:
        return None
    return iv_mul(eu, iv_neg(lom))


def iv_Gp(uI: IV) -> Optional[IV]:
    if not (uI.lo > 0 and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        return Gp_pt(uI.lo)
    lo = Gp_pt(uI.hi)
    hi = Gp_pt(uI.lo)
    if lo is None or hi is None:
        return None
    return IV(lo.lo, hi.hi)


def Gpp_pt(u: int) -> Optional[IV]:
    if u <= 0:
        return None
    emu = exp_pt(-u)
    if emu is None:
        return None
    omx = IV(S - emu.hi, S - emu.lo)
    eu = iv_div_pos(IV(S, S), emu)
    t1 = iv_div_pos(IV(S, S), omx)
    lom = iv_log(omx)
    if eu is None or t1 is None or lom is None:
        return None
    return iv_neg(iv_add(t1, iv_mul(eu, lom)))


def iv_Gpp(uI: IV) -> Optional[IV]:
    if not (uI.lo > 0 and uI.lo <= uI.hi):
        return None
    lo = Gpp_pt(uI.lo)
    hi = Gpp_pt(uI.hi)
    if lo is None or hi is None:
        return None
    return IV(lo.lo, hi.hi)


def W0_pt(u: int) -> Optional[IV]:
    if u <= 0:
        return None
    xI = exp_pt(-u)
    if xI is None:
        return None
    omx = IV(S - xI.hi, S - xI.lo)
    wf = iv_add(IV(S, S), iv_mul(TAU0, iv_mul(omx, omx)))
    lwf = iv_log(wf)
    qI = iv_g_tuned(xI)
    if lwf is None or qI is None:
        return None
    term1 = iv_mul(wf, iv_sub(IV(2 * u, 2 * u), lwf))
    omq = IV(S - qI.hi, S - qI.lo)
    if u >= 8 * S:
        if wf.lo >= 0 and omq.lo >= 0:
            return iv_add(term1, IV(fl_div(wf.lo * omq.lo, S), wf.hi))
        return None
    e2u = iv_div_pos(IV(S, S), iv_mul(xI, xI))
    lomq = iv_log(omq)
    if e2u is None or lomq is None:
        return None
    return iv_add(term1, iv_mul(iv_mul(e2u, omq), iv_neg(lomq)))


def iv_W0(uI: IV) -> Optional[IV]:
    if not (uI.lo > 0 and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        return W0_pt(uI.lo)
    lo = W0_pt(uI.lo)
    hi = W0_pt(uI.hi)
    if lo is None or hi is None:
        return None
    return IV(lo.lo, hi.hi)


def iv_W0p(uI: IV) -> Optional[IV]:
    if not (uI.lo > 0 and uI.lo <= uI.hi):
        return None
    xI = iv_exp(iv_neg(uI))
    if xI is None:
        return None
    omx = IV(S - xI.hi, S - xI.lo)
    wf = iv_add(IV(S, S), iv_mul(TAU0, iv_mul(omx, omx)))
    qI = iv_g_tuned(xI)
    lwf = iv_log(wf)
    if qI is None or lwf is None:
        return None
    omq = IV(S - qI.hi, S - qI.lo)
    if uI.hi >= 8 * S:
        if not (omq.lo > 0 and wf.lo >= 0 and qI.hi >= 0):
            return None
        t1 = IV(2 * wf.lo, cl_div(2 * wf.hi * S, omq.lo))
        lomq = IV(-cl_div(qI.hi * S, omq.lo), 0)
    else:
        e2u = iv_div_pos(IV(S, S), iv_mul(xI, xI))
        lomq = iv_log(omq)
        if e2u is None or lomq is None:
            return None
        t1 = iv_mul(e2u, iv_scale_rat(-2, 1, lomq))
    coeff = iv_scale_rat(2, 1, iv_mul(TAU0, iv_mul(xI, omx)))
    inner = iv_add(iv_sub(IV(2 * uI.lo, 2 * uI.hi), lwf), lomq)
    return iv_add(t1, iv_mul(coeff, inner))


def iv_W0pp(uI: IV) -> Optional[IV]:
    if not (uI.lo > 0 and uI.lo <= uI.hi):
        return None
    e2u = iv_exp(IV(2 * uI.lo, 2 * uI.hi))
    xI = iv_exp(iv_neg(uI))
    if e2u is None or xI is None:
        return None
    qI = iv_g_tuned(xI)
    if qI is None:
        return None
    omq = IV(S - qI.hi, S - qI.lo)
    omx = IV(S - xI.hi, S - xI.lo)
    oneM2x = IV(S - 2 * xI.hi, S - 2 * xI.lo)
    gp = iv_mul(IV(2 * xI.lo, 2 * xI.hi), iv_add(IV(S, S), iv_mul(TAU0, iv_mul(omx, oneM2x))))
    lomq = iv_log(omq)
    lq = iv_log(qI)
    if lomq is None or lq is None:
        return None
    hp = iv_sub(lomq, lq)
    x2 = iv_mul(xI, xI)
    x3 = iv_mul(x2, xI)
    N = iv_add(iv_scale_rat(-2, 1, lomq), iv_mul(iv_scale_rat(2, 1, iv_mul(TAU0, iv_mul(x3, omx))), hp))
    np1 = iv_div_pos(IV(2 * gp.lo, 2 * gp.hi), omq)
    np3 = iv_div_pos(iv_mul(iv_scale_rat(2, 1, iv_mul(TAU0, iv_mul(x3, omx))), gp), iv_mul(qI, omq))
    if np1 is None or np3 is None:
        return None
    poly = iv_sub(IV(3 * x2.lo, 3 * x2.hi), IV(4 * x3.lo, 4 * x3.hi))
    np2 = iv_mul(iv_scale_rat(2, 1, iv_mul(TAU0, poly)), hp)
    Np = iv_sub(iv_add(np1, np2), np3)
    return iv_mul(e2u, iv_sub(IV(2 * N.lo, 2 * N.hi), iv_mul(xI, Np)))


def iv_F0_direct(tI: IV, xiI: IV) -> Optional[IV]:
    omxi = IV(S - xiI.hi, S - xiI.lo)
    opxi = IV(S + xiI.lo, S + xiI.hi)
    sI = iv_mul(tI, omxi)
    sigI = iv_mul(tI, opxi)
    g2t = iv_G(IV(2 * tI.lo, 2 * tI.hi))
    gs = iv_G(sI)
    gsig = iv_G(sigI)
    ws = iv_W0(sI)
    wsig = iv_W0(sigI)
    if any(v is None for v in (g2t, gs, gsig, ws, wsig)):
        return None
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    return iv_add(iv_sub(iv_mul(ALPHA0, g2t), iv_mul(INV_2M0, iv_add(gs, gsig))), iv_mul(BETA0, R))


def iv_F0_pt(t0: int, xi0: int) -> Optional[IV]:
    sI = iv_mul(iv_pt(t0), iv_pt(S - xi0))
    sigI = iv_mul(iv_pt(t0), iv_pt(S + xi0))
    g2t = G_pt(2 * t0)
    gs = iv_G(sI)
    gsig = iv_G(sigI)
    ws = iv_W0(sI)
    wsig = iv_W0(sigI)
    if any(v is None for v in (g2t, gs, gsig, ws, wsig)):
        return None
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    return iv_add(iv_sub(iv_mul(ALPHA0, g2t), iv_mul(INV_2M0, iv_add(gs, gsig))), iv_mul(BETA0, R))


def iv_F0_grad(tI: IV, xiI: IV) -> Optional[Tuple[IV, IV]]:
    omxi = IV(S - xiI.hi, S - xiI.lo)
    opxi = IV(S + xiI.lo, S + xiI.hi)
    sI = iv_mul(tI, omxi)
    sigI = iv_mul(tI, opxi)
    gp2t = iv_Gp(IV(2 * tI.lo, 2 * tI.hi))
    gps = iv_Gp(sI)
    gpsig = iv_Gp(sigI)
    ws = iv_W0(sI)
    wsig = iv_W0(sigI)
    wps = iv_W0p(sI)
    wpsig = iv_W0p(sigI)
    if any(v is None for v in (gp2t, gps, gpsig, ws, wsig, wps, wpsig)):
        return None
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    twoR = IV(2 * R.lo, 2 * R.hi)
    Rs = iv_div_pos(iv_mul(wps, wsig), twoR)
    Rsig = iv_div_pos(iv_mul(ws, wpsig), twoR)
    if Rs is None or Rsig is None:
        return None
    dt1 = iv_scale_rat(2, 1, iv_mul(ALPHA0, gp2t))
    dt2 = iv_mul(INV_2M0, iv_add(iv_mul(omxi, gps), iv_mul(opxi, gpsig)))
    dt3 = iv_mul(BETA0, iv_add(iv_mul(omxi, Rs), iv_mul(opxi, Rsig)))
    df_dt = iv_add(iv_sub(dt1, dt2), dt3)
    dxi_in = iv_add(iv_mul(INV_2M0, iv_sub(gps, gpsig)), iv_mul(BETA0, iv_sub(Rsig, Rs)))
    df_dxi = iv_mul(tI, dxi_in)
    return df_dt, df_dxi


def iv_phi_diag(tc: int) -> Optional[IV]:
    g2t = G_pt(2 * tc)
    gt = G_pt(tc)
    wt = W0_pt(tc)
    if g2t is None or gt is None or wt is None:
        return None
    return iv_add(iv_sub(iv_mul(ALPHA0, g2t), iv_scale_rat(2, 1, iv_mul(INV_2M0, gt))), iv_mul(BETA0, wt))


def iv_phit_diag(tc: int) -> Optional[IV]:
    gp2t = Gp_pt(2 * tc)
    gpt = Gp_pt(tc)
    wpt = iv_W0p(iv_pt(tc))
    if gp2t is None or gpt is None or wpt is None:
        return None
    return iv_add(iv_sub(iv_scale_rat(2, 1, iv_mul(ALPHA0, gp2t)),
                         iv_scale_rat(2, 1, iv_mul(INV_2M0, gpt))),
                  iv_mul(BETA0, wpt))


def iv_hess(tI: IV, dI: IV) -> Optional[Tuple[IV, IV, IV]]:
    sI = iv_sub(tI, dI)
    sigI = iv_add(tI, dI)
    A = iv_W0(sI); Ap = iv_W0p(sI); App = iv_W0pp(sI)
    B = iv_W0(sigI); Bp = iv_W0p(sigI); Bpp = iv_W0pp(sigI)
    gpp2t = iv_Gpp(IV(2 * tI.lo, 2 * tI.hi))
    gpps = iv_Gpp(sI); gppsig = iv_Gpp(sigI)
    if any(v is None for v in (A, Ap, App, B, Bp, Bpp, gpp2t, gpps, gppsig)):
        return None
    R = iv_sqrt(iv_mul(A, B))
    u = iv_div_pos(Ap, A); v = iv_div_pos(Bp, B)
    AppA = iv_div_pos(App, A); BppB = iv_div_pos(Bpp, B)
    if any(x is None for x in (R, u, v, AppA, BppB)):
        return None
    up = iv_sub(AppA, iv_mul(u, u))
    vp = iv_sub(BppB, iv_mul(v, v))
    uv_sum = iv_add(u, v)
    uv_diff = iv_sub(v, u)
    up_sum = iv_add(up, vp)
    up_diff = iv_sub(vp, up)
    Rtt = iv_mul(R, iv_add(iv_scale_rat(1, 4, iv_mul(uv_sum, uv_sum)), iv_scale_rat(1, 2, up_sum)))
    Rtd = iv_mul(R, iv_add(iv_scale_rat(1, 4, iv_mul(uv_sum, uv_diff)), iv_scale_rat(1, 2, up_diff)))
    Rdd = iv_mul(R, iv_add(iv_scale_rat(1, 4, iv_mul(uv_diff, uv_diff)), iv_scale_rat(1, 2, up_sum)))
    Ptt = iv_add(iv_sub(iv_scale_rat(4, 1, iv_mul(ALPHA0, gpp2t)),
                        iv_mul(INV_2M0, iv_add(gpps, gppsig))),
                 iv_mul(BETA0, Rtt))
    Ptd = iv_add(iv_mul(INV_2M0, iv_sub(gpps, gppsig)), iv_mul(BETA0, Rtd))
    Pdd = iv_add(iv_neg(iv_mul(INV_2M0, iv_add(gpps, gppsig))), iv_mul(BETA0, Rdd))
    return Ptt, Ptd, Pdd


# ---------------------------------------------------------------------------
# 2. Certificate generation algorithms (1D monotone grids, Hessian tree, 2D trees)
# ---------------------------------------------------------------------------

def gen_grid_W0G(a: int, b: int) -> List[int]:
    """Return full list [a, p1, ..., pk, b] such that every adjacent (u, v) satisfies 8*G(v).hi <= 5*W0(u).lo."""
    pts = [a]
    cur = a
    while cur < b:
        wI = W0_pt(cur)
        assert wI is not None
        g_end = G_pt(b)
        if g_end is not None and 8 * g_end.hi <= 5 * wI.lo:
            pts.append(b)
            break
        # Binary search largest nxt <= b where 8 * G(nxt).hi <= 5 * W0(cur).lo
        lo, hi = cur, b
        for _ in range(55):
            mid = (lo + hi) // 2
            if mid == lo:
                break
            gI = G_pt(mid)
            if gI is not None and 8 * gI.hi <= 5 * wI.lo:
                lo = mid
            else:
                hi = mid
        assert lo > cur, f"Stuck in W0G at {cur / S}"
        # Slight safety pullback (99%) so boundary rounding never fails
        nxt = cur + max(1, (99 * (lo - cur)) // 100)
        g_chk = G_pt(nxt)
        assert g_chk is not None and 8 * g_chk.hi <= 5 * wI.lo
        pts.append(nxt)
        cur = nxt
    return pts


def gen_grid_G16(a: int, b: int) -> List[int]:
    """Return full list [a, p1, ..., pk, b] such that every adjacent (u, v) satisfies 178*G(v).hi <= 25*G(16*u).lo."""
    pts = [a]
    cur = a
    while cur < b:
        g16I = G_pt(16 * cur)
        assert g16I is not None
        g_end = G_pt(b)
        if g_end is not None and 178 * g_end.hi <= 25 * g16I.lo:
            pts.append(b)
            break
        lo, hi = cur, b
        for _ in range(55):
            mid = (lo + hi) // 2
            if mid == lo:
                break
            gI = G_pt(mid)
            if gI is not None and 178 * gI.hi <= 25 * g16I.lo:
                lo = mid
            else:
                hi = mid
        assert lo > cur, f"Stuck in G16 at {cur / S}"
        nxt = cur + max(1, (99 * (lo - cur)) // 100)
        g_chk = G_pt(nxt)
        assert g_chk is not None and 178 * g_chk.hi <= 25 * g16I.lo
        pts.append(nxt)
        cur = nxt
    return pts


# Tree representations
HessNode = Union[Tuple[str], Tuple[str, int, "HessNode", "HessNode"]]
Tree2DNode = Union[
    Tuple[str],
    Tuple[str, int, int],
    Tuple[str, int, "Tree2DNode", "Tree2DNode"],
]


def build_hess_tree(tI: IV, dI: IV, depth: int = 0) -> Tuple[HessNode, int]:
    res = iv_hess(tI, dI)
    if res is not None:
        Ptt, Ptd, Pdd = res
        tdMax = iv_abs_max(Ptd)
        if Ptt.lo > 0 and Pdd.lo > 0 and tdMax * tdMax < Ptt.lo * Pdd.lo:
            return ("leaf",), 1
    assert depth < 14, f"Hessian depth exceeded at t=[{tI.lo/S},{tI.hi/S}] d=[{dI.lo/S},{dI.hi/S}]"
    if (tI.hi - tI.lo) >= (dI.hi - dI.lo):
        m = (tI.lo + tI.hi) // 2
        l, nl = build_hess_tree(IV(tI.lo, m), dI, depth + 1)
        r, nr = build_hess_tree(IV(m, tI.hi), dI, depth + 1)
        return ("splitT", m, l, r), nl + nr
    else:
        m = (dI.lo + dI.hi) // 2
        l, nl = build_hess_tree(tI, IV(dI.lo, m), depth + 1)
        r, nr = build_hess_tree(tI, IV(m, dI.hi), depth + 1)
        return ("splitD", m, l, r), nl + nr


def build_2d_tree(tc: int, h: int, tI: IV, xiI: IV, depth: int = 0) -> Tuple[Tree2DNode, int]:
    # 1. Contact box check
    if (tc - h <= tI.lo and tI.hi <= tc + h and 0 <= xiI.lo and 0 <= tI.lo
            and cl_div(tI.hi * xiI.hi, S) <= h):
        return ("box",), 1
    # 2. Direct interval check
    fdir = iv_F0_direct(tI, xiI)
    if fdir is not None and fdir.lo > 0:
        return ("direct",), 1
    # 3. Mean-value check (try optimal corner first, then midpoint)
    grad = iv_F0_grad(tI, xiI)
    if grad is not None and 0 < tI.lo and 0 <= xiI.lo and xiI.hi < S:
        gt, gxi = grad
        # Snap candidates to multiples of 2^28 when inside cell so t0*(S±xi0) is divisible by S = 2^56,
        # triggering single-point GPt/W0Pt shortcut in Lean's ivF0Pt (2x faster!)
        ALIGN = 1 << 28
        def snap(v: int, lo: int, hi: int) -> int:
            s = ((v + ALIGN // 2) // ALIGN) * ALIGN
            if lo <= s <= hi:
                return s
            return v
        t0 = tI.lo if gt.lo >= 0 else (tI.hi if gt.hi <= 0 else (tI.lo + tI.hi) // 2)
        xi0 = xiI.lo if gxi.lo >= 0 else (xiI.hi if gxi.hi <= 0 else (xiI.lo + xiI.hi) // 2)
        tm = (tI.lo + tI.hi) // 2
        xim = (xiI.lo + xiI.hi) // 2
        candidates = []
        for ct, cxi in [(snap(t0, tI.lo, tI.hi), snap(xi0, xiI.lo, xiI.hi)),
                        (snap(tm, tI.lo, tI.hi), snap(xim, xiI.lo, xiI.hi)),
                        (t0, xi0), (tm, xim)]:
            if (ct, cxi) not in candidates:
                candidates.append((ct, cxi))
        for ct, cxi in candidates:
            f0 = iv_F0_pt(ct, cxi)
            if f0 is not None:
                penT = iv_mul(gt, IV(tI.lo - ct, tI.hi - ct))
                penXi = iv_mul(gxi, IV(xiI.lo - cxi, xiI.hi - cxi))
                if f0.lo + penT.lo + penXi.lo > 0:
                    return ("mv", ct, cxi), 1
        st_t = iv_abs_max(gt) * (tI.hi - tI.lo)
        st_xi = iv_abs_max(gxi) * (xiI.hi - xiI.lo)
        split_t = st_t >= st_xi
    else:
        split_t = (tI.hi - tI.lo) >= (xiI.hi - xiI.lo)

    assert depth < 24, f"2D depth exceeded at t=[{tI.lo/S},{tI.hi/S}] xi=[{xiI.lo/S},{xiI.hi/S}]"
    if split_t:
        m = (tI.lo + tI.hi) // 2
        l, nl = build_2d_tree(tc, h, IV(tI.lo, m), xiI, depth + 1)
        r, nr = build_2d_tree(tc, h, IV(m, tI.hi), xiI, depth + 1)
        return ("splitT", m, l, r), nl + nr
    else:
        m = (xiI.lo + xiI.hi) // 2
        l, nl = build_2d_tree(tc, h, tI, IV(xiI.lo, m), depth + 1)
        r, nr = build_2d_tree(tc, h, tI, IV(m, xiI.hi), depth + 1)
        return ("splitXi", m, l, r), nl + nr


def fmt_hess_tree(node: HessNode) -> str:
    if node[0] == "leaf":
        return ".leaf"
    tag, m, l, r = node
    return f"(.{tag} {m} {fmt_hess_tree(l)} {fmt_hess_tree(r)})"


def fmt_2d_tree(node: Tree2DNode) -> str:
    tag = node[0]
    if tag == "box":
        return ".box"
    elif tag == "direct":
        return ".direct"
    elif tag == "mv":
        _, t0, xi0 = node
        return f"(.mv {t0} {xi0})"
    else:
        _, m, l, r = node
        return f"(.{tag} {m} {fmt_2d_tree(l)} {fmt_2d_tree(r)})"


def split_chunks(pts: List[int], n_chunks: int) -> List[Tuple[int, int, List[int]]]:
    """Split point list [p0, ..., pN] into n_chunks overlapping chains (u, b, mid_list)."""
    total_segs = len(pts) - 1
    step = (total_segs + n_chunks - 1) // n_chunks
    chunks = []
    i = 0
    while i < total_segs:
        j = min(total_segs, i + step)
        sub = pts[i:j + 1]
        chunks.append((sub[0], sub[-1], sub[1:-1]))
        i = j
    return chunks


def split_2d_into_chunks(tc: int, h: int, max_leaves_per_chunk: int = 85):
    """Partition Q = [1/2048, 17] x [0, 15/17] into disjoint rectangles, each <= max_leaves_per_chunk leaves."""
    xi_max = cl_div(15 * S, 17)
    xi_b = fl_div(h * S, tc + h)
    # Initial clean partition of Q (no overlap, exact coverage!)
    # Strip 0: [1/2048, 1/16] x [0, xi_max]
    # Strip 1: [1/16, tc - h] x [0, xi_max]
    # Strip 2a: [tc - h, tc + h] x [0, xi_b]  (1 box leaf!)
    # Strip 2b: [tc - h, tc + h] x [xi_b, xi_max]
    # Strip 3: [tc + h, 2] x [0, xi_max]
    # Strip 4: [2, 17] x [0, xi_max]
    t0 = S // 2048
    t1 = S // 16
    t2 = tc - h
    t3 = tc + h
    t4 = 2 * S
    t5 = 17 * S
    initial_rects = [
        (IV(t0, t1), IV(0, xi_max)),
        (IV(t1, t2), IV(0, xi_max)),
        (IV(t2, t3), IV(0, xi_b)),
        (IV(t2, t3), IV(xi_b, xi_max)),
        (IV(t3, t4), IV(0, xi_max)),
        (IV(t4, t5), IV(0, xi_max)),
    ]

    # Build full tree on each initial rect, then recursively split any tree > max_leaves_per_chunk
    # at its own top split node so ZERO extra leaves are created!
    def split_node(tI: IV, xiI: IV, node: Tree2DNode, n_leaves: int):
        if n_leaves <= max_leaves_per_chunk or node[0] in ("box", "direct", "mv"):
            return [(tI, xiI, node, n_leaves)]
        tag, m, l, r = node
        def count_l(nd):
            return 1 if nd[0] in ("box", "direct", "mv") else count_l(nd[2]) + count_l(nd[3])
        nl = count_l(l)
        nr = count_l(r)
        if tag == "splitT":
            return split_node(IV(tI.lo, m), xiI, l, nl) + split_node(IV(m, tI.hi), xiI, r, nr)
        else:
            return split_node(tI, IV(xiI.lo, m), l, nl) + split_node(tI, IV(m, xiI.hi), r, nr)

    all_chunks = []
    # Also record binary-tree structure of chunks so Lean proof of coverage is automatic!
    def build_meta(tI: IV, xiI: IV):
        tree, n = build_2d_tree(tc, h, tI, xiI)
        def to_meta(tI_, xiI_, nd_, n_):
            if n_ <= max_leaves_per_chunk or nd_[0] in ("box", "direct", "mv"):
                idx = len(all_chunks)
                all_chunks.append((idx, tI_, xiI_, nd_, n_))
                return ("chunk", idx, tI_, xiI_)
            tag, m, l, r = nd_
            def count_l(x):
                return 1 if x[0] in ("box", "direct", "mv") else count_l(x[2]) + count_l(x[3])
            nl, nr = count_l(l), count_l(r)
            if tag == "splitT":
                return ("splitT", m, to_meta(IV(tI_.lo, m), xiI_, l, nl), to_meta(IV(m, tI_.hi), xiI_, r, nr))
            else:
                return ("splitXi", m, to_meta(tI_, IV(xiI_.lo, m), l, nl), to_meta(tI_, IV(m, xiI_.hi), r, nr))
        return to_meta(tI, xiI, tree, n)

    strip_metas = []
    for tI, xiI in initial_rects:
        strip_metas.append((tI, xiI, build_meta(tI, xiI)))
    return all_chunks, strip_metas, (t0, t1, t2, t3, t4, t5, xi_b, xi_max)


def emit_meta_proof(meta, indent: int = 2) -> List[str]:
    sp = " " * indent
    if meta[0] == "chunk":
        idx = meta[1]
        return [f"{sp}exact compact_chunk_{idx}_sound t ξ ht hξ"]
    tag, m, l, r = meta
    if tag == "splitT":
        lines = [
            f"{sp}by_cases htm : t ≤ ({m} : ℝ) / SR",
            f"{sp}· have ht : (IV.mk _ {m}).contains t := ⟨ht.1, htm⟩",
        ]
        # Actually pass exact IV bounds cleanly using rcases!
        _, _, ltI, lxiI = l if l[0] == "chunk" else (None, None, None, None)
        return emit_meta_proof_exact(meta, indent)
    return emit_meta_proof_exact(meta, indent)


def emit_meta_proof_exact(meta, indent: int = 2) -> List[str]:
    sp = " " * indent
    if meta[0] == "chunk":
        idx = meta[1]
        return [f"{sp}exact compact_chunk_{idx}_sound t ξ ht hξ"]
    tag, m, l, r = meta
    if tag == "splitT":
        lines = [
            f"{sp}by_cases htm : t ≤ (({m} : Int) : ℝ) / SR",
            f"{sp}· replace ht : (IV.mk _ {m}).contains t := ⟨ht.1, htm⟩",
        ]
        # Avoid wildcard underscore by passing explicit (tLo, tHi, xiLo, xiHi)!
        raise RuntimeError("use emit_meta_proof_bounds")
    raise RuntimeError("use emit_meta_proof_bounds")


def emit_meta_proof_bounds(meta, tLo: int, tHi: int, xiLo: int, xiHi: int, indent: int = 2) -> List[str]:
    sp = " " * indent
    if meta[0] == "chunk":
        idx = meta[1]
        return [f"{sp}exact compact_chunk_{idx}_sound t ξ ht hξ"]
    tag, m, l, r = meta
    if tag == "splitT":
        lines = [
            f"{sp}by_cases htm : t ≤ (({m} : Int) : ℝ) / SR",
            f"{sp}· have ht : (IV.mk {tLo} {m}).contains t := ⟨ht.1, htm⟩",
        ]
        lines += emit_meta_proof_bounds(l, tLo, m, xiLo, xiHi, indent + 2)
        lines += [
            f"{sp}· have ht : (IV.mk {m} {tHi}).contains t := ⟨le_of_not_ge htm, ht.2⟩",
        ]
        lines += emit_meta_proof_bounds(r, m, tHi, xiLo, xiHi, indent + 2)
        return lines
    else:
        lines = [
            f"{sp}by_cases hxim : ξ ≤ (({m} : Int) : ℝ) / SR",
            f"{sp}· have hξ : (IV.mk {xiLo} {m}).contains ξ := ⟨hξ.1, hxim⟩",
        ]
        lines += emit_meta_proof_bounds(l, tLo, tHi, xiLo, m, indent + 2)
        lines += [
            f"{sp}· have hξ : (IV.mk {m} {xiHi}).contains ξ := ⟨le_of_not_ge hxim, hξ.2⟩",
        ]
        lines += emit_meta_proof_bounds(r, tLo, tHi, m, xiHi, indent + 2)
        return lines


def main():
    t_start = time.time()
    print("=== Generating Costa-Sadhu baseline (c_UC >= 0.38288525) certificates ===", flush=True)

    # 1. Exact 1D grids on [1/1000, 8]
    v_lo = fl_div(S, 1000)   # <= 1/1000 * S
    v_hi = 8 * S             # = 8 * S
    pts_W0G = gen_grid_W0G(v_lo, v_hi)
    pts_G16 = gen_grid_G16(v_lo, v_hi)
    print(f"1D W0 >= 8/5 G: {len(pts_W0G)-1} intervals", flush=True)
    print(f"1D G(16v) >= 178/25 G(v): {len(pts_G16)-1} intervals", flush=True)

    # 2. Contact box parameters: exact t_c and h = 1/32
    tc_f = 0.3697813777293377
    tc = int(round(tc_f * S))
    h = S // 32  # exact 1/32
    phi0 = iv_phi_diag(tc)
    phit0 = iv_phit_diag(tc)
    assert phi0 is not None and phit0 is not None
    pen0 = cl_div(iv_abs_max(phit0) * h, S)
    assert phi0.lo - pen0 > 0, f"Contact box margin failed: {phi0.lo} - {pen0}"
    print(f"Contact box tc={tc} ({tc/S:.15f}), h={h} (1/32), margin={(phi0.lo - pen0)/S:.6e}", flush=True)

    hess_tree, n_hess = build_hess_tree(IV(tc - h, tc + h), IV(0, h))
    print(f"Hessian tree: {n_hess} leaves", flush=True)

    # Verify scalar 2 (W0(2) > 1/(2*m0*beta0))
    w2 = W0_pt(2 * S)
    assert w2 is not None
    # beta0 * W0(2) > 1/(2*m0)  <=>  (1897779/10000000) * (w2.lo / S) > 2000000 / 2468459
    assert 1897779 * 2468459 * w2.lo > 2000000 * 10000000 * S
    print(f"Scalar 2 W0(2) >= {w2.lo/S:.10f} (verified!)", flush=True)

    # 3. 2D compact trees chunked to <= 80 leaves each
    chunks_2d, strip_metas, bounds = split_2d_into_chunks(tc, h, max_leaves_per_chunk=80)
    t0, t1, t2, t3, t4, t5, xi_b, xi_max = bounds
    total_2d = sum(c[4] for c in chunks_2d)
    print(f"2D compact: {total_2d} leaves across {len(chunks_2d)} chunks: {[c[4] for c in chunks_2d]}", flush=True)

    # 4. Split 1D grids into 4 chunks each for fast decide
    w0g_chunks = split_chunks(pts_W0G, 4)
    g16_chunks = split_chunks(pts_G16, 4)

    # 5. Emit LeanResearch/MixtureCert.lean
    out_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "LeanResearch", "MixtureCert.lean"
    )
    lines: List[str] = []
    lines.append("import LeanResearch.KernelBound")
    lines.append("import LeanResearch.IntervalCert")
    lines.append("")
    lines.append("/-!")
    lines.append("# 基线混合不等式完整内核认证证书 (`MixtureCert.lean`)")
    lines.append("")
    lines.append("本文件由 `scripts/gen_baseline_cert.py` 自动生成，通过纯内核 `decide`（零 `native_decide`、")
    lines.append("零 `sorry`、零自定义公理）验证 `baseline_uc_2610_02295` 所需的全部紧区域数值不等式：")
    lines.append(f"- 一维单调网格 `W0 ≥ 8/5 G`：{len(pts_W0G)-1} 段（分 {len(w0g_chunks)} 块）")
    lines.append(f"- 一维单调网格 `G(16v) ≥ 178/25 G(v)`：{len(pts_G16)-1} 段（分 {len(g16_chunks)} 块）")
    lines.append(f"- 接触盒 Hessian 正定树 (`h = 1/32`)：{n_hess} 叶节点")
    lines.append(f"- 二维紧区域 `Q = [1/2048, 17] × [0, 15/17]` 证书树：{total_2d} 叶节点（分 {len(chunks_2d)} 块）")
    lines.append("- 三条标量不等式与最终组装定理 `mixture_bound_tuned`。")
    lines.append("-/")
    lines.append("")
    lines.append("namespace Proposal4_UnionClosed")
    lines.append("open IntervalCert")
    lines.append("")
    lines.append("set_option linter.style.longLine false")
    lines.append("set_option maxRecDepth 200000")
    lines.append("set_option maxHeartbeats 4000000")
    lines.append("")

    # Section A: 1D W0 >= 8/5 G
    lines.append("/-! ## 1. 一维证书：`W0_fun v ≥ (8/5) * G_fun v` (`v ∈ [1/1000, 8]`) -/")
    lines.append("")
    for idx, (u, b, mids) in enumerate(w0g_chunks):
        mids_str = ", ".join(str(x) for x in mids)
        lines.append(f"private def gridW0G_{idx} : List Int := [{mids_str}]")
        lines.append(f"private theorem gridW0G_{idx}_ok : checkGridW0G {u} {b} gridW0G_{idx} = true := by decide")
        lines.append("")

    lines.append("theorem cert_W0_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v := by")
    lines.append("  intro v hv")
    lines.append(f"  have hlo : (({v_lo} : Int) : ℝ) / SR ≤ v := by")
    lines.append("    have h1 : ((72057594037927 : Int) : ℝ) / SR ≤ (1 / 1000 : ℝ) := by unfold SR S; norm_num")
    lines.append("    exact le_trans h1 hv.1")
    lines.append(f"  have hhi : v ≤ (({v_hi} : Int) : ℝ) / SR := by")
    lines.append("    have h1 : (8 : ℝ) = (({} : Int) : ℝ) / SR := by unfold SR S; norm_num".format(v_hi))
    lines.append("    linarith [hv.2]")
    # Chain chunk proofs
    for idx, (u, b, _) in enumerate(w0g_chunks):
        sp = " " * (2 + 2 * idx)
        if idx < len(w0g_chunks) - 1:
            lines.append(f"{sp}by_cases h{idx} : v ≤ (({b} : Int) : ℝ) / SR")
            lines.append(f"{sp}· exact checkGridW0G_sound gridW0G_{idx} {u} {b} gridW0G_{idx}_ok v hlo h{idx}")
            lines.append(f"{sp}· have hlo : (({b} : Int) : ℝ) / SR ≤ v := le_of_not_ge h{idx}")
        else:
            lines.append(f"{sp}exact checkGridW0G_sound gridW0G_{idx} {u} {b} gridW0G_{idx}_ok v hlo hhi")
    lines.append("")

    # Section B: 1D G(16v) >= 178/25 G(v)
    lines.append("/-! ## 2. 一维证书：`G_fun (16 * v) ≥ (178/25) * G_fun v` (`v ∈ [1/1000, 8]`) -/")
    lines.append("")
    for idx, (u, b, mids) in enumerate(g16_chunks):
        mids_str = ", ".join(str(x) for x in mids)
        lines.append(f"private def gridG16_{idx} : List Int := [{mids_str}]")
        lines.append(f"private theorem gridG16_{idx}_ok : checkGridG16 {u} {b} gridG16_{idx} = true := by decide")
        lines.append("")

    lines.append("theorem cert_G16_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (178 / 25 : ℝ) * G_fun v ≤ G_fun (16 * v) := by")
    lines.append("  intro v hv")
    lines.append(f"  have hlo : (({v_lo} : Int) : ℝ) / SR ≤ v := by")
    lines.append("    have h1 : ((72057594037927 : Int) : ℝ) / SR ≤ (1 / 1000 : ℝ) := by unfold SR S; norm_num")
    lines.append("    exact le_trans h1 hv.1")
    lines.append(f"  have hhi : v ≤ (({v_hi} : Int) : ℝ) / SR := by")
    lines.append("    have h1 : (8 : ℝ) = (({} : Int) : ℝ) / SR := by unfold SR S; norm_num".format(v_hi))
    lines.append("    linarith [hv.2]")
    for idx, (u, b, _) in enumerate(g16_chunks):
        sp = " " * (2 + 2 * idx)
        if idx < len(g16_chunks) - 1:
            lines.append(f"{sp}by_cases h{idx} : v ≤ (({b} : Int) : ℝ) / SR")
            lines.append(f"{sp}· exact checkGridG16_sound gridG16_{idx} {u} {b} gridG16_{idx}_ok v hlo h{idx}")
            lines.append(f"{sp}· have hlo : (({b} : Int) : ℝ) / SR ≤ v := le_of_not_ge h{idx}")
        else:
            lines.append(f"{sp}exact checkGridG16_sound gridG16_{idx} {u} {b} gridG16_{idx}_ok v hlo hhi")
    lines.append("")

    # Section C: 3 Scalar inequalities
    lines.append("/-! ## 3. 三条标量不等式证书 -/")
    lines.append("")
    lines.append("theorem cert_scalar1 : 1 / (2 * m0) < (8 * beta0 / 5) * Real.sqrt (178 / 25) := by")
    lines.append("  have h1 : (1 / (2 * m0) / (8 * beta0 / 5)) ^ 2 < (178 / 25 : ℝ) := by")
    lines.append("    unfold m0 beta0; norm_num")
    lines.append("  have hpos : 0 < 8 * beta0 / 5 := by unfold beta0; norm_num")
    lines.append("  have hlt : 1 / (2 * m0) / (8 * beta0 / 5) < Real.sqrt (178 / 25) := by")
    lines.append("    rw [Real.lt_sqrt (by unfold m0 beta0; positivity)]")
    lines.append("    exact h1")
    lines.append("  exact (div_lt_iff₀' hpos).mp hlt")
    lines.append("")
    lines.append("private def checkW0Two : Bool :=")
    lines.append("  match W0Pt (2 * S) with")
    lines.append("  | some wI => decide (2000000 * 10000000 * S < 1897779 * 2468459 * wI.lo)")
    lines.append("  | none => false")
    lines.append("")
    lines.append("private theorem checkW0Two_ok : checkW0Two = true := by decide")
    lines.append("")
    lines.append("theorem cert_scalar2 : 1 / (2 * m0) < beta0 * W0_fun 2 := by")
    lines.append("  have h := checkW0Two_ok")
    lines.append("  unfold checkW0Two at h")
    lines.append("  cases hw : W0Pt (2 * S) with")
    lines.append("  | none => simp [hw] at h")
    lines.append("  | some wI =>")
    lines.append("    simp only [hw, decide_eq_true_eq] at h")
    lines.append("    have hwI : wI.contains (W0_fun 2) := by")
    lines.append("      have h1 := W0Pt_ok (2 * S) wI hw")
    lines.append("      have h2 : ((2 * S : Int) : ℝ) / SR = 2 := by unfold SR S; norm_num")
    lines.append("      rwa [h2] at h1")
    lines.append("    have hR : (2000000 * 10000000 : ℝ) * SR < (1897779 * 2468459 : ℝ) * (wI.lo : ℝ) := by")
    lines.append("      unfold SR; exact_mod_cast h")
    lines.append("    have hWlo : (2000000 : ℝ) / (2468459 * (1897779 / 10000000 : ℝ)) < (wI.lo : ℝ) / SR := by")
    lines.append("      rw [div_lt_div_iff₀ (by norm_num) SR_pos]; linarith")
    lines.append("    have hW : (2000000 : ℝ) / (2468459 * (1897779 / 10000000 : ℝ)) < W0_fun 2 :=")
    lines.append("      lt_of_lt_of_le hWlo hwI.1")
    lines.append("    have hbm : 1 / (2 * m0) = (2000000 : ℝ) / 2468459 := by unfold m0; norm_num")
    lines.append("    rw [hbm]; unfold beta0")
    lines.append("    have := mul_lt_mul_of_pos_left hW (by norm_num : (0 : ℝ) < 1897779 / 10000000)")
    lines.append("    linarith [show (1897779 / 10000000 : ℝ) * ((2000000 : ℝ) / (2468459 * (1897779 / 10000000 : ℝ))) = 2000000 / 2468459 by ring]")
    lines.append("")
    lines.append("theorem cert_scalar3 : 1 / (2 * m0) < 8 * beta0 * Real.log 2 := by")
    lines.append("  have hlog := Real.log_two_gt_d9")
    lines.append("  unfold m0 beta0")
    lines.append("  linarith")
    lines.append("")

    # Section D: Contact box Hessian certificate
    lines.append("/-! ## 4. 接触盒 `B = [t_c - 1/32, t_c + 1/32] × [0, 1/32]` 局部凸性证书 -/")
    lines.append("")
    lines.append(f"private def tcInt : Int := {tc}")
    lines.append(f"private def hInt : Int := {h}")
    lines.append(f"private def hessTree : CertTreeHess := {fmt_hess_tree(hess_tree)}")
    lines.append("")
    lines.append("private theorem contactBox_ok : checkContactBox tcInt hInt hessTree = true := by decide")
    lines.append("")
    lines.append("theorem cert_contact_box :")
    lines.append("    ∀ t d : ℝ,")
    lines.append("      ((tcInt - hInt : Int) : ℝ) / SR ≤ t → t ≤ ((tcInt + hInt : Int) : ℝ) / SR →")
    lines.append("      0 ≤ d → d ≤ (hInt : ℝ) / SR → 0 ≤ Phi_fun t d :=")
    lines.append("  checkContactBox_sound contactBox_ok")
    lines.append("")

    # Section E: 2D compact chunks
    lines.append("/-! ## 5. 二维紧区域 `Q = [1/2048, 17] × [0, 15/17]` 分块证书树 -/")
    lines.append("")
    for idx, tI, xiI, tree, n_l in chunks_2d:
        lines.append(f"private def tree2D_{idx} : CertTree2D := {fmt_2d_tree(tree)}")
        lines.append(f"private theorem tree2D_{idx}_ok : checkTree2D tcInt hInt tree2D_{idx} ⟨{tI.lo}, {tI.hi}⟩ ⟨{xiI.lo}, {xiI.hi}⟩ = true := by decide")
        lines.append(f"private theorem compact_chunk_{idx}_sound (t ξ : ℝ)")
        lines.append(f"    (ht : (IV.mk {tI.lo} {tI.hi}).contains t) (hξ : (IV.mk {xiI.lo} {xiI.hi}).contains ξ) :")
        lines.append(f"    0 ≤ F0_coord t ξ :=")
        lines.append(f"  checkTree2D_sound cert_contact_box tree2D_{idx} ⟨{tI.lo}, {tI.hi}⟩ ⟨{xiI.lo}, {xiI.hi}⟩ tree2D_{idx}_ok t ξ ht hξ")
        lines.append("")

    # Assemble cert_compact covering Q
    lines.append("theorem cert_compact :")
    lines.append("    ∀ t ∈ Set.Icc ((1 : ℝ) / 2048) 17, ∀ ξ ∈ Set.Icc (0 : ℝ) (15 / 17),")
    lines.append("      0 ≤ F0_fun m0 alpha0 beta0 (t * (1 - ξ)) (t * (1 + ξ)) := by")
    lines.append("  intro t ht_mem ξ hξ_mem")
    lines.append("  change 0 ≤ F0_coord t ξ")
    lines.append(f"  have ht_all : (IV.mk {t0} {t5}).contains t := by")
    lines.append(f"    have h1 : (({t0} : Int) : ℝ) / SR = (1 : ℝ) / 2048 := by unfold SR S; norm_num")
    lines.append(f"    have h2 : (({t5} : Int) : ℝ) / SR = 17 := by unfold SR S; norm_num")
    lines.append("    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩")
    lines.append(f"  have hξ_all : (IV.mk 0 {xi_max}).contains ξ := by")
    lines.append("    have h1 : ((0 : Int) : ℝ) / SR = 0 := by norm_num")
    lines.append(f"    have h2 : (15 / 17 : ℝ) ≤ (({xi_max} : Int) : ℝ) / SR := by unfold SR S; norm_num")
    lines.append("    exact ⟨by linarith [hξ_mem.1], le_trans hξ_mem.2 h2⟩")

    # Strip dispatch
    # Strips: [t0,t1], [t1,t2], [t2,t3] (split in xi at xi_b), [t3,t4], [t4,t5]
    # strip_metas has 6 entries corresponding to initial_rects
    lines.append(f"  by_cases hs0 : t ≤ (({t1} : Int) : ℝ) / SR")
    lines.append(f"  · have ht : (IV.mk {t0} {t1}).contains t := ⟨ht_all.1, hs0⟩")
    lines.append(f"    have hξ : (IV.mk 0 {xi_max}).contains ξ := hξ_all")
    lines += emit_meta_proof_bounds(strip_metas[0][2], t0, t1, 0, xi_max, 4)

    lines.append(f"  · by_cases hs1 : t ≤ (({t2} : Int) : ℝ) / SR")
    lines.append(f"    · have ht : (IV.mk {t1} {t2}).contains t := ⟨le_of_not_ge hs0, hs1⟩")
    lines.append(f"      have hξ : (IV.mk 0 {xi_max}).contains ξ := hξ_all")
    lines += emit_meta_proof_bounds(strip_metas[1][2], t1, t2, 0, xi_max, 6)

    lines.append(f"    · by_cases hs2 : t ≤ (({t3} : Int) : ℝ) / SR")
    lines.append(f"      · have ht : (IV.mk {t2} {t3}).contains t := ⟨le_of_not_ge hs1, hs2⟩")
    lines.append(f"        by_cases hxib : ξ ≤ (({xi_b} : Int) : ℝ) / SR")
    lines.append(f"        · have hξ : (IV.mk 0 {xi_b}).contains ξ := ⟨hξ_all.1, hxib⟩")
    lines += emit_meta_proof_bounds(strip_metas[2][2], t2, t3, 0, xi_b, 10)
    lines.append(f"        · have hξ : (IV.mk {xi_b} {xi_max}).contains ξ := ⟨le_of_not_ge hxib, hξ_all.2⟩")
    lines += emit_meta_proof_bounds(strip_metas[3][2], t2, t3, xi_b, xi_max, 10)

    lines.append(f"      · by_cases hs3 : t ≤ (({t4} : Int) : ℝ) / SR")
    lines.append(f"        · have ht : (IV.mk {t3} {t4}).contains t := ⟨le_of_not_ge hs2, hs3⟩")
    lines.append(f"          have hξ : (IV.mk 0 {xi_max}).contains ξ := hξ_all")
    lines += emit_meta_proof_bounds(strip_metas[4][2], t3, t4, 0, xi_max, 10)

    lines.append(f"        · have ht : (IV.mk {t4} {t5}).contains t := ⟨le_of_not_ge hs3, ht_all.2⟩")
    lines.append(f"          have hξ : (IV.mk 0 {xi_max}).contains ξ := hξ_all")
    lines += emit_meta_proof_bounds(strip_metas[5][2], t4, t5, 0, xi_max, 10)
    lines.append("")

    # Section F: Master theorem mixture_bound_tuned
    lines.append("/-! ## 6. 基线调优混合不等式主定理 -/")
    lines.append("")
    lines.append("theorem mixture_bound_tuned :")
    lines.append("    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,")
    lines.append("      2 * m0 * (alpha0 * H_bin (x * y) +")
    lines.append("        beta0 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) ≥")
    lines.append("        x * H_bin y + y * H_bin x :=")
    lines.append("  mixture_from_compact m0 alpha0 beta0")
    lines.append("    (by unfold m0; norm_num)")
    lines.append("    (by unfold m0 alpha0; norm_num)")
    lines.append("    (by unfold beta0; norm_num)")
    lines.append("    cert_W0_mid cert_G16_mid cert_scalar1 cert_scalar2 cert_scalar3 cert_compact")
    lines.append("")
    lines.append("end Proposal4_UnionClosed")
    lines.append("")

    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))

    elapsed = time.time() - t_start
    print(f"Wrote {out_path} ({len(lines)} lines) in {elapsed:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
