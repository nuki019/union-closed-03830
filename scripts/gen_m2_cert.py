#!/usr/bin/env python3
"""
Exact bit-for-bit Python mirror of LeanResearch/Milestone2CertEngine.lean (S = 2^56)
that generates minimal, 100% pure-kernel (`decide`, ZERO `native_decide`!) certificates
for Milestone 2 (`target_uc_03830`: c_UC >= 383/1000 = 0.3830) and emits:
  - LeanResearch/Milestone2CertA.lean  (`cert_G24_mid`, `cert_compact_A`, `ineqA_proved`)
  - LeanResearch/Milestone2CertB.lean  (`cert_compact_B`, `ineqB_proved`)
"""

from __future__ import annotations
import math
import os
import time
from dataclasses import dataclass
from typing import List, Optional, Tuple, Union

# ---------------------------------------------------------------------------
# 1. Exact bit-for-bit mirror of IntervalCert.lean + Milestone2CertEngine.lean
# ---------------------------------------------------------------------------

BITS = 56
S = 72057594037927936  # 2^56
ALIGN = 1 << 28        # 2^28-aligned splits & MV centers -> exact single-point s, sig

LN2_LO = 49946518145322873
LN2_HI = 49946518145322874


def fl_div(a: int, b: int) -> int:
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


def iv_mul(a: IV, b: IV) -> IV:
    if a.lo >= 0 and b.lo >= 0:
        return IV(fl_div(a.lo * b.lo, S), cl_div(a.hi * b.hi, S))
    p1 = a.lo * b.lo
    p2 = a.lo * b.hi
    p3 = a.hi * b.lo
    p4 = a.hi * b.hi
    return IV(
        fl_div(min(min(p1, p2), min(p3, p4)), S),
        cl_div(max(max(p1, p2), max(p3, p4)), S),
    )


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


def newton_step(n: int, s: int) -> int:
    return 0 if s == 0 else (s + n // s) // 2


def newton_loop(k: int, n: int, s: int) -> int:
    for _ in range(k):
        s = newton_step(n, s)
    return s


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


# Exact pre-evaluated Milestone 2 constants (verified bit-identical to Lean)
TAU0_M2 = IV(35763643087302902, 35763643087302903)
W0_M2 = IV(58928700404217466, 58928700404217467)
W4_M2 = IV(13128893633710469, 13128893633710470)
C_A = IV(58394096121449202, 58394096121449203)
C_HI = IV(58925775865304487, 58925775865304488)
C_LO = IV(57811627652789361, 57811627652789362)
MU_2M = IV(1080279975447055, 1080279975447056)
TWO_SSTAR = IV(95505135137869686, 95505135137869687)

assert TAU0_M2 == iv_rat(1985281, 4000000)
assert W0_M2 == iv_rat(4089, 5000)
assert W4_M2 == iv_rat(911, 5000)
assert C_A == iv_rat(100001, 123400)
assert C_HI == iv_rat(201823023343, 246800000000)
assert C_LO == iv_rat(198007023343, 246800000000)
assert MU_2M == iv_rat(37, 2468)
assert TWO_SSTAR == iv_rat(6627, 5000)


def g_pt(x: int) -> IV:
    xv = iv_pt(x)
    omx = iv_pt(S - x)
    wf = iv_add(IV(S, S), iv_mul(TAU0_M2, iv_mul(omx, omx)))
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
        return None if xI is None else IV(u + S - xI.hi, u + S)
    emu = exp_pt(-u)
    if emu is None:
        return None
    eu = iv_div_pos(IV(S, S), emu)
    lom = iv_log(IV(S - emu.hi, S - emu.lo))
    if eu is None or lom is None:
        return None
    return iv_add(iv_pt(u), iv_mul(IV(eu.lo - S, eu.hi - S), iv_neg(lom)))


def iv_G(uI: IV) -> Optional[IV]:
    if not (0 < uI.lo and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        return G_pt(uI.lo)
    lo = G_pt(uI.lo)
    hi = G_pt(uI.hi)
    return None if (lo is None or hi is None) else IV(lo.lo, hi.hi)


def Gp_pt(u: int) -> Optional[IV]:
    if u <= 0:
        return None
    if u >= 12 * S:
        xI = exp_pt(-u)
        if xI is None:
            return None
        omLo = S - xI.hi
        return IV(S, cl_div(S * S, omLo)) if omLo > 0 else None
    emu = exp_pt(-u)
    if emu is None:
        return None
    eu = iv_div_pos(IV(S, S), emu)
    lom = iv_log(IV(S - emu.hi, S - emu.lo))
    if eu is None or lom is None:
        return None
    return iv_mul(eu, iv_neg(lom))


def iv_Gp(uI: IV) -> Optional[IV]:
    if not (0 < uI.lo and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        return Gp_pt(uI.lo)
    lo = Gp_pt(uI.hi)
    hi = Gp_pt(uI.lo)
    return None if (lo is None or hi is None) else IV(lo.lo, hi.hi)


# Exact mirrors of Milestone2CertEngine.lean bundled evaluators
def g_pt_of_x(u: int, xI: IV) -> Optional[IV]:
    if u <= 0:
        return None
    if u >= 12 * S:
        return IV(u + S - xI.hi, u + S)
    eu = iv_div_pos(IV(S, S), xI)
    lom = iv_log(IV(S - xI.hi, S - xI.lo))
    if eu is None or lom is None:
        return None
    return iv_add(iv_pt(u), iv_mul(IV(eu.lo - S, eu.hi - S), iv_neg(lom)))


def gp_pt_of_x(u: int, xI: IV) -> Optional[IV]:
    if u <= 0:
        return None
    if u >= 12 * S:
        omLo = S - xI.hi
        return IV(S, cl_div(S * S, omLo)) if omLo > 0 else None
    eu = iv_div_pos(IV(S, S), xI)
    lom = iv_log(IV(S - xI.hi, S - xI.lo))
    if eu is None or lom is None:
        return None
    return iv_mul(eu, iv_neg(lom))


def w0_end_of_x(u: int, xI: IV):
    if u <= 0:
        return None
    omx = IV(S - xI.hi, S - xI.lo)
    wf = iv_add(IV(S, S), iv_mul(TAU0_M2, iv_mul(omx, omx)))
    lwf = iv_log(wf)
    qI = iv_g_tuned(xI)
    if lwf is None or qI is None:
        return None
    term1 = iv_mul(wf, iv_sub(IV(2 * u, 2 * u), lwf))
    omq = IV(S - qI.hi, S - qI.lo)
    if u >= 8 * S:
        if wf.lo >= 0 and omq.lo >= 0:
            return (iv_add(term1, IV(fl_div(wf.lo * omq.lo, S), wf.hi)), wf, qI, lwf, None)
        return None
    e2u = iv_div_pos(IV(S, S), iv_mul(xI, xI))
    lomq = iv_log(omq)
    if e2u is None or lomq is None:
        return None
    return (iv_add(term1, iv_mul(iv_mul(e2u, omq), iv_neg(lomq))), wf, qI, lwf, (e2u, lomq))


def val_bundle_iv(uI: IV) -> Optional[Tuple[IV, IV, IV]]:
    if not (0 < uI.lo and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        x = exp_pt(-uI.lo)
        if x is None:
            return None
        g = g_pt_of_x(uI.lo, x)
        wres = w0_end_of_x(uI.lo, x)
        if g is None or wres is None:
            return None
        return (g, wres[0], x)
    xLo = exp_pt(-uI.lo)
    xHi = exp_pt(-uI.hi)
    if xLo is None or xHi is None:
        return None
    gLo = g_pt_of_x(uI.lo, xLo)
    gHi = g_pt_of_x(uI.hi, xHi)
    wLo = w0_end_of_x(uI.lo, xLo)
    wHi = w0_end_of_x(uI.hi, xHi)
    if any(v is None for v in (gLo, gHi, wLo, wHi)):
        return None
    return (IV(gLo.lo, gHi.hi), IV(wLo[0].lo, wHi[0].hi), IV(xHi.lo, xLo.hi))


def grad_bundle_iv(uI: IV) -> Optional[Tuple[IV, IV, IV, IV]]:
    if not (0 < uI.lo and uI.lo <= uI.hi):
        return None
    if uI.lo == uI.hi:
        x = exp_pt(-uI.lo)
        if x is None:
            return None
        gp = gp_pt_of_x(uI.lo, x)
        w = w0_end_of_x(uI.lo, x)
        if gp is None or w is None:
            return None
        xLo, xHi, gpHi, gpLo, wLo, wHi = x, x, gp, gp, w, w
    else:
        xLo = exp_pt(-uI.lo)
        xHi = exp_pt(-uI.hi)
        if xLo is None or xHi is None:
            return None
        gpHi = gp_pt_of_x(uI.lo, xLo)
        gpLo = gp_pt_of_x(uI.hi, xHi)
        wLo = w0_end_of_x(uI.lo, xLo)
        wHi = w0_end_of_x(uI.hi, xHi)
        if any(v is None for v in (gpHi, gpLo, wLo, wHi)):
            return None
    gpI = IV(gpLo.lo, gpHi.hi)
    wI = IV(wLo[0].lo, wHi[0].hi)
    xI = IV(xHi.lo, xLo.hi)
    wfI = IV(wLo[1].lo, wHi[1].hi)
    qI = IV(wHi[2].lo, wLo[2].hi)
    lwfI = IV(wLo[3].lo, wHi[3].hi)
    omxI = IV(S - xI.hi, S - xI.lo)
    omqI = IV(S - qI.hi, S - qI.lo)
    if uI.hi >= 8 * S:
        if not (0 < omqI.lo and 0 <= wfI.lo and 0 <= qI.hi):
            return None
        t1 = IV(2 * wfI.lo, cl_div(2 * wfI.hi * S, omqI.lo))
        lomqI = IV(-cl_div(qI.hi * S, omqI.lo), 0)
    else:
        if wLo[4] is None or wHi[4] is None:
            return None
        e2uI = IV(wLo[4][0].lo, wHi[4][0].hi)
        lomqI = IV(wLo[4][1].lo, wHi[4][1].hi)
        t1 = iv_mul(e2uI, iv_scale_rat(-2, 1, lomqI))
    coeff = iv_scale_rat(2, 1, iv_mul(TAU0_M2, iv_mul(xI, omxI)))
    inner = iv_add(iv_sub(IV(2 * uI.lo, 2 * uI.hi), lwfI), lomqI)
    return (gpI, wI, iv_add(t1, iv_mul(coeff, inner)), xI)


def iv_FA_direct(tI: IV, xiI: IV) -> Optional[IV]:
    omxi = IV(S - xiI.hi, S - xiI.lo)
    opxi = IV(S + xiI.lo, S + xiI.hi)
    sI = iv_mul(tI, omxi)
    sigI = iv_mul(tI, opxi)
    g2t = iv_G(IV(2 * tI.lo, 2 * tI.hi))
    bs = val_bundle_iv(sI)
    bsig = val_bundle_iv(sigI)
    if g2t is None or bs is None or bsig is None:
        return None
    gs, ws, es = bs
    gsig, wsig, esig = bsig
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    return iv_add(
        iv_sub(iv_add(iv_mul(W0_M2, g2t), iv_mul(W4_M2, R)), iv_mul(C_A, iv_add(gs, gsig))),
        iv_mul(MU_2M, iv_sub(iv_add(es, esig), TWO_SSTAR)),
    )


def iv_FA_pt(t0: int, xi0: int) -> Optional[IV]:
    sI = iv_mul(iv_pt(t0), iv_pt(S - xi0))
    sigI = iv_mul(iv_pt(t0), iv_pt(S + xi0))
    g2t = G_pt(2 * t0)
    bs = val_bundle_iv(sI)
    bsig = val_bundle_iv(sigI)
    if g2t is None or bs is None or bsig is None:
        return None
    gs, ws, es = bs
    gsig, wsig, esig = bsig
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    return iv_add(
        iv_sub(iv_add(iv_mul(W0_M2, g2t), iv_mul(W4_M2, R)), iv_mul(C_A, iv_add(gs, gsig))),
        iv_mul(MU_2M, iv_sub(iv_add(es, esig), TWO_SSTAR)),
    )


def iv_FA_grad(tI: IV, xiI: IV) -> Optional[Tuple[IV, IV]]:
    omxi = IV(S - xiI.hi, S - xiI.lo)
    opxi = IV(S + xiI.lo, S + xiI.hi)
    sI = iv_mul(tI, omxi)
    sigI = iv_mul(tI, opxi)
    gp2t = iv_Gp(IV(2 * tI.lo, 2 * tI.hi))
    bs = grad_bundle_iv(sI)
    bsig = grad_bundle_iv(sigI)
    if gp2t is None or bs is None or bsig is None:
        return None
    gps, ws, wps, es = bs
    gpsig, wsig, wpsig, esig = bsig
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    twoR = IV(2 * R.lo, 2 * R.hi)
    Rs = iv_div_pos(iv_mul(wps, wsig), twoR)
    Rsig = iv_div_pos(iv_mul(ws, wpsig), twoR)
    if Rs is None or Rsig is None:
        return None
    dt1 = iv_scale_rat(2, 1, iv_mul(W0_M2, gp2t))
    dt2 = iv_mul(W4_M2, iv_add(iv_mul(omxi, Rs), iv_mul(opxi, Rsig)))
    dt3 = iv_mul(C_A, iv_add(iv_mul(omxi, gps), iv_mul(opxi, gpsig)))
    dt4 = iv_mul(MU_2M, iv_add(iv_mul(omxi, es), iv_mul(opxi, esig)))
    df_dt = iv_sub(iv_sub(iv_add(dt1, dt2), dt3), dt4)
    dxi_in = iv_add(
        iv_add(iv_mul(W4_M2, iv_sub(Rsig, Rs)), iv_mul(C_A, iv_sub(gps, gpsig))),
        iv_mul(MU_2M, iv_sub(es, esig)),
    )
    return df_dt, iv_mul(tI, dxi_in)


def iv_FB_direct(tI: IV, xiI: IV) -> Optional[IV]:
    omxi = IV(S - xiI.hi, S - xiI.lo)
    opxi = IV(S + xiI.lo, S + xiI.hi)
    sI = iv_mul(tI, omxi)
    sigI = iv_mul(tI, opxi)
    g2t = iv_G(IV(2 * tI.lo, 2 * tI.hi))
    bs = val_bundle_iv(sI)
    bsig = val_bundle_iv(sigI)
    if g2t is None or bs is None or bsig is None:
        return None
    gs, ws, _ = bs
    gsig, wsig, _ = bsig
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    return iv_sub(
        iv_sub(iv_add(iv_mul(W0_M2, g2t), iv_mul(W4_M2, R)), iv_mul(C_HI, gsig)),
        iv_mul(C_LO, gs),
    )


def iv_FB_pt(t0: int, xi0: int) -> Optional[IV]:
    sI = iv_mul(iv_pt(t0), iv_pt(S - xi0))
    sigI = iv_mul(iv_pt(t0), iv_pt(S + xi0))
    g2t = G_pt(2 * t0)
    bs = val_bundle_iv(sI)
    bsig = val_bundle_iv(sigI)
    if g2t is None or bs is None or bsig is None:
        return None
    gs, ws, _ = bs
    gsig, wsig, _ = bsig
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    return iv_sub(
        iv_sub(iv_add(iv_mul(W0_M2, g2t), iv_mul(W4_M2, R)), iv_mul(C_HI, gsig)),
        iv_mul(C_LO, gs),
    )


def iv_FB_grad(tI: IV, xiI: IV) -> Optional[Tuple[IV, IV]]:
    omxi = IV(S - xiI.hi, S - xiI.lo)
    opxi = IV(S + xiI.lo, S + xiI.hi)
    sI = iv_mul(tI, omxi)
    sigI = iv_mul(tI, opxi)
    gp2t = iv_Gp(IV(2 * tI.lo, 2 * tI.hi))
    bs = grad_bundle_iv(sI)
    bsig = grad_bundle_iv(sigI)
    if gp2t is None or bs is None or bsig is None:
        return None
    gps, ws, wps, _ = bs
    gpsig, wsig, wpsig, _ = bsig
    R = iv_sqrt(iv_mul(ws, wsig))
    if R is None:
        return None
    twoR = IV(2 * R.lo, 2 * R.hi)
    Rs = iv_div_pos(iv_mul(wps, wsig), twoR)
    Rsig = iv_div_pos(iv_mul(ws, wpsig), twoR)
    if Rs is None or Rsig is None:
        return None
    dt1 = iv_scale_rat(2, 1, iv_mul(W0_M2, gp2t))
    dt2 = iv_mul(W4_M2, iv_add(iv_mul(omxi, Rs), iv_mul(opxi, Rsig)))
    dt3 = iv_mul(C_HI, iv_mul(opxi, gpsig))
    dt4 = iv_mul(C_LO, iv_mul(omxi, gps))
    df_dt = iv_sub(iv_sub(iv_add(dt1, dt2), dt3), dt4)
    dxi_in = iv_add(
        iv_sub(iv_mul(W4_M2, iv_sub(Rsig, Rs)), iv_mul(C_HI, gpsig)),
        iv_mul(C_LO, gps),
    )
    return df_dt, iv_mul(tI, dxi_in)


# ---------------------------------------------------------------------------
# 2. Exact mirror checkers + tree builders + chunking
# ---------------------------------------------------------------------------

TreeNode = Union[
    Tuple[str],
    Tuple[str, int, int],
    Tuple[str, int, "TreeNode", "TreeNode"],
]


def check_grid_g24(u: int, b: int, mids: List[int]) -> bool:
    cur = u
    for v in mids:
        if not (0 < cur and cur <= v):
            return False
        g24 = G_pt(24 * cur)
        gv = G_pt(v)
        if g24 is None or gv is None or not (9 * gv.hi <= g24.lo):
            return False
        cur = v
    if not (0 < cur and cur <= b):
        return False
    g24 = G_pt(24 * cur)
    gb = G_pt(b)
    return g24 is not None and gb is not None and (9 * gb.hi <= g24.lo)


def check_tree(f_dir, f_pt, f_grad, node: TreeNode, tI: IV, xiI: IV) -> bool:
    tag = node[0]
    if tag == "direct":
        fI = f_dir(tI, xiI)
        return fI is not None and fI.lo > 0
    elif tag == "mv":
        _, t0, xi0 = node
        if not (0 < tI.lo <= t0 <= tI.hi and 0 <= xiI.lo <= xi0 <= xiI.hi < S):
            return False
        f0 = f_pt(t0, xi0)
        gr = f_grad(tI, xiI)
        if f0 is None or gr is None:
            return False
        gt, gxi = gr
        penT = iv_mul(gt, IV(tI.lo - t0, tI.hi - t0))
        penXi = iv_mul(gxi, IV(xiI.lo - xi0, xiI.hi - xi0))
        return f0.lo + penT.lo + penXi.lo > 0
    elif tag == "splitT":
        _, m, l, r = node
        if not (tI.lo <= m <= tI.hi):
            return False
        return check_tree(f_dir, f_pt, f_grad, l, IV(tI.lo, m), xiI) and check_tree(
            f_dir, f_pt, f_grad, r, IV(m, tI.hi), xiI
        )
    else:
        _, m, l, r = node
        if not (xiI.lo <= m <= xiI.hi):
            return False
        return check_tree(f_dir, f_pt, f_grad, l, tI, IV(xiI.lo, m)) and check_tree(
            f_dir, f_pt, f_grad, r, tI, IV(m, xiI.hi)
        )


def gen_grid_g24(a: int, b: int) -> List[int]:
    """Return [a, p1, ..., pk, b] such that every (u, v) satisfies 9*G(v).hi <= G(24*u).lo."""
    pts = [a]
    cur = a
    while cur < b:
        g24 = G_pt(24 * cur)
        assert g24 is not None
        g_end = G_pt(b)
        if g_end is not None and 9 * g_end.hi <= g24.lo:
            pts.append(b)
            break
        lo, hi = cur, b
        for _ in range(55):
            mid = (lo + hi) // 2
            if mid == lo:
                break
            gm = G_pt(mid)
            if gm is not None and 9 * gm.hi <= g24.lo:
                lo = mid
            else:
                hi = mid
        assert lo > cur, f"Stuck in G24 at {cur / S}"
        nxt = cur + max(1, (99 * (lo - cur)) // 100)
        g_chk = G_pt(nxt)
        assert g_chk is not None and 9 * g_chk.hi <= g24.lo
        pts.append(nxt)
        cur = nxt
    return pts


def snap(v: int, lo: int, hi: int) -> int:
    s = ((v + ALIGN // 2) // ALIGN) * ALIGN
    return s if lo <= s <= hi else v


def build_m2_tree(f_dir, f_pt, f_grad, tI: IV, xiI: IV, depth: int = 0) -> Tuple[TreeNode, int, int, int]:
    """Returns (tree, total_leaves, direct_leaves, mv_leaves)."""
    fdir = f_dir(tI, xiI)
    if fdir is not None and fdir.lo > 0:
        return ("direct",), 1, 1, 0

    gr = f_grad(tI, xiI)
    if gr is not None and 0 < tI.lo and 0 <= xiI.lo and xiI.hi < S:
        gt, gxi = gr
        t0 = tI.lo if gt.lo >= 0 else (tI.hi if gt.hi <= 0 else (gt.hi * tI.lo - gt.lo * tI.hi) // (gt.hi - gt.lo))
        xi0 = xiI.lo if gxi.lo >= 0 else (xiI.hi if gxi.hi <= 0 else (gxi.hi * xiI.lo - gxi.lo * xiI.hi) // (gxi.hi - gxi.lo))
        tm = (tI.lo + tI.hi) // 2
        xim = (xiI.lo + xiI.hi) // 2
        candidates = []
        for ct, cxi in [
            (snap(t0, tI.lo, tI.hi), snap(xi0, xiI.lo, xiI.hi)),
            (snap(tm, tI.lo, tI.hi), snap(xim, xiI.lo, xiI.hi)),
            (t0, xi0),
            (tm, xim),
        ]:
            if (ct, cxi) not in candidates:
                candidates.append((ct, cxi))
        for ct, cxi in candidates:
            f0 = f_pt(ct, cxi)
            if f0 is not None:
                penT = iv_mul(gt, IV(tI.lo - ct, tI.hi - ct))
                penXi = iv_mul(gxi, IV(xiI.lo - cxi, xiI.hi - cxi))
                if f0.lo + penT.lo + penXi.lo > 0:
                    return ("mv", ct, cxi), 1, 0, 1
        # Baumann/Kearfott gradient-width x box-width split selection
        wT = (gt.hi - gt.lo) * (tI.hi - tI.lo)
        wXi = (gxi.hi - gxi.lo) * (xiI.hi - xiI.lo)
        split_t = wT >= wXi
    else:
        split_t = (tI.hi - tI.lo) >= (xiI.hi - xiI.lo)

    assert depth < 26, f"Depth exceeded at t=[{tI.lo/S},{tI.hi/S}] xi=[{xiI.lo/S},{xiI.hi/S}]"
    if split_t:
        m = math.isqrt(tI.lo * tI.hi) if tI.hi > 2 * tI.lo else (tI.lo + tI.hi) // 2
        m = snap(m, tI.lo + 1, tI.hi - 1)
        l, nl, dl, ml = build_m2_tree(f_dir, f_pt, f_grad, IV(tI.lo, m), xiI, depth + 1)
        r, nr, dr, mr = build_m2_tree(f_dir, f_pt, f_grad, IV(m, tI.hi), xiI, depth + 1)
        return ("splitT", m, l, r), nl + nr, dl + dr, ml + mr
    else:
        m = snap((xiI.lo + xiI.hi) // 2, xiI.lo + 1, xiI.hi - 1)
        l, nl, dl, ml = build_m2_tree(f_dir, f_pt, f_grad, tI, IV(xiI.lo, m), depth + 1)
        r, nr, dr, mr = build_m2_tree(f_dir, f_pt, f_grad, tI, IV(m, xiI.hi), depth + 1)
        return ("splitXi", m, l, r), nl + nr, dl + dr, ml + mr


def count_leaves(node: TreeNode) -> int:
    return 1 if node[0] in ("direct", "mv") else count_leaves(node[2]) + count_leaves(node[3])


def chunk_tree(tree: TreeNode, tI: IV, xiI: IV, max_leaves: int = 50):
    """Split a full tree at its own internal split nodes into chunks with <= max_leaves leaves."""
    chunks = []

    def to_meta(tI_: IV, xiI_: IV, nd_: TreeNode):
        n_ = count_leaves(nd_)
        if n_ <= max_leaves or nd_[0] in ("direct", "mv"):
            idx = len(chunks)
            chunks.append((idx, tI_, xiI_, nd_, n_))
            return ("chunk", idx, tI_, xiI_)
        tag, m, l, r = nd_
        if tag == "splitT":
            return ("splitT", m, to_meta(IV(tI_.lo, m), xiI_, l), to_meta(IV(m, tI_.hi), xiI_, r))
        return ("splitXi", m, to_meta(tI_, IV(xiI_.lo, m), l), to_meta(tI_, IV(m, xiI_.hi), r))

    meta = to_meta(tI, xiI, tree)
    return chunks, meta


def fmt_tree(node: TreeNode) -> str:
    tag = node[0]
    if tag == "direct":
        return ".direct"
    elif tag == "mv":
        _, t0, xi0 = node
        return f"(.mv {t0} {xi0})"
    else:
        _, m, l, r = node
        return f"(.{tag} {m} {fmt_tree(l)} {fmt_tree(r)})"


def emit_meta_proof(meta, tLo: int, tHi: int, xiLo: int, xiHi: int, prefix: str, indent: int = 2) -> List[str]:
    sp = " " * indent
    if meta[0] == "chunk":
        idx = meta[1]
        return [f"{sp}exact {prefix}_chunk_{idx}_sound t ξ ht hξ"]
    tag, m, l, r = meta
    if tag == "splitT":
        lines = [
            f"{sp}by_cases htm : t ≤ (({m} : Int) : ℝ) / SR",
            f"{sp}· have ht : (IV.mk {tLo} {m}).contains t := ⟨ht.1, htm⟩",
        ]
        lines += emit_meta_proof(l, tLo, m, xiLo, xiHi, prefix, indent + 2)
        lines += [
            f"{sp}· have ht : (IV.mk {m} {tHi}).contains t := ⟨le_of_not_ge htm, ht.2⟩",
        ]
        lines += emit_meta_proof(r, m, tHi, xiLo, xiHi, prefix, indent + 2)
        return lines
    lines = [
        f"{sp}by_cases hxim : ξ ≤ (({m} : Int) : ℝ) / SR",
        f"{sp}· have hξ : (IV.mk {xiLo} {m}).contains ξ := ⟨hξ.1, hxim⟩",
    ]
    lines += emit_meta_proof(l, tLo, tHi, xiLo, m, prefix, indent + 2)
    lines += [
        f"{sp}· have hξ : (IV.mk {m} {xiHi}).contains ξ := ⟨le_of_not_ge hxim, hξ.2⟩",
    ]
    lines += emit_meta_proof(r, tLo, tHi, m, xiHi, prefix, indent + 2)
    return lines


def main():
    t_start = time.time()
    print("=== Generating Milestone 2 (c_UC >= 383/1000 = 0.3830) certificates ===", flush=True)

    # 1. 1D G(24v) >= 9 G(v) on [1/1000, 8]
    v_lo = fl_div(S, 1000)
    v_hi = 8 * S
    pts_g24 = gen_grid_g24(v_lo, v_hi)
    mids_g24 = pts_g24[1:-1]
    assert check_grid_g24(v_lo, v_hi, mids_g24), "G24 self-check failed!"
    print(f"1D G(24v) >= 9 G(v): {len(pts_g24)-1} monotone intervals (self-checked OK)", flush=True)

    # 2. Compact domain [1/2048, 25] x [0, 23/25] with 2^28-aligned endpoints
    t_lo = S // 2048
    t_hi = 25 * S
    xi_hi = ((cl_div(23 * S, 25) + ALIGN - 1) // ALIGN) * ALIGN
    assert xi_hi < S and 23 * S <= 25 * xi_hi
    tI_all = IV(t_lo, t_hi)
    xiI_all = IV(0, xi_hi)

    # 3. Build & chunk INEQ A tree
    tA0 = time.time()
    tree_A, nA, dA, mA = build_m2_tree(iv_FA_direct, iv_FA_pt, iv_FA_grad, tI_all, xiI_all)
    chunks_A, meta_A = chunk_tree(tree_A, tI_all, xiI_all, max_leaves=50)
    for idx, tI, xiI, nd, nl in chunks_A:
        assert check_tree(iv_FA_direct, iv_FA_pt, iv_FA_grad, nd, tI, xiI), f"A chunk {idx} self-check failed!"
    print(
        f"2D INEQ A: {nA} leaves (direct={dA}, mv={mA}) across {len(chunks_A)} chunks "
        f"(max {max(c[4] for c in chunks_A)}/chunk) in {time.time()-tA0:.2f}s (self-checked OK)",
        flush=True,
    )

    # 4. Build & chunk INEQ B tree
    tB0 = time.time()
    tree_B, nB, dB, mB = build_m2_tree(iv_FB_direct, iv_FB_pt, iv_FB_grad, tI_all, xiI_all)
    chunks_B, meta_B = chunk_tree(tree_B, tI_all, xiI_all, max_leaves=50)
    for idx, tI, xiI, nd, nl in chunks_B:
        assert check_tree(iv_FB_direct, iv_FB_pt, iv_FB_grad, nd, tI, xiI), f"B chunk {idx} self-check failed!"
    print(
        f"2D INEQ B: {nB} leaves (direct={dB}, mv={mB}) across {len(chunks_B)} chunks "
        f"(max {max(c[4] for c in chunks_B)}/chunk) in {time.time()-tB0:.2f}s (self-checked OK)",
        flush=True,
    )

    root_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

    # -----------------------------------------------------------------------
    # Emit LeanResearch/Milestone2CertA.lean
    # -----------------------------------------------------------------------
    path_A = os.path.join(root_dir, "LeanResearch", "Milestone2CertA.lean")
    lines_A: List[str] = [
        "import LeanResearch.Milestone2CertEngine",
        "import LeanResearch.MixtureCert",
        "",
        "/-!",
        "# Milestone 2 证书模块 A (`cert_G24_mid`、`cert_compact_A`、`ineqA_proved`)",
        "",
        "本文件由 `scripts/gen_m2_cert.py` 自动生成，通过纯内核 `decide`（零 `native_decide`、",
        "零 `sorry`、零自定义公理）验证 Milestone 2 (`c_UC ≥ 383/1000`) 所需的：",
        f"- 一维单调网格 `9 * G_fun v ≤ G_fun (24 * v)` (`v ∈ [1/1000, 8]`)：{len(pts_g24)-1} 段",
        f"- 二维紧区域 `F_A_fun ≥ 0` (`[1/2048, 25] × [0, 23/25]`)：{nA} 叶节点（分 {len(chunks_A)} 块，零 Hessian）",
        "- 并结合 `cert_W0_mid`、`scalar2_m2`、`scalar3_m2` 与 `ineqA_from_compact` 推出 `ineqA_proved`。",
        "-/",
        "",
        "namespace Proposal4_UnionClosed",
        "open IntervalCert",
        "",
        "set_option linter.style.longLine false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
        "/-! ## 1. 一维证书：`9 * G_fun v ≤ G_fun (24 * v)` (`v ∈ [1/1000, 8]`) -/",
        "",
        f"private def gridG24_mids : List Int := [{', '.join(str(x) for x in mids_g24)}]",
        f"private theorem gridG24_ok : checkGridG24 {v_lo} {v_hi} gridG24_mids = true := by decide",
        "",
        "theorem cert_G24_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, 9 * G_fun v ≤ G_fun (24 * v) := by",
        "  intro v hv",
        f"  have hlo : (({v_lo} : Int) : ℝ) / SR ≤ v := by",
        f"    have h1 : (({v_lo} : Int) : ℝ) / SR ≤ (1 / 1000 : ℝ) := by unfold SR S; norm_num",
        "    exact le_trans h1 hv.1",
        f"  have hhi : v ≤ (({v_hi} : Int) : ℝ) / SR := by",
        f"    have h1 : (8 : ℝ) = (({v_hi} : Int) : ℝ) / SR := by unfold SR S; norm_num",
        "    linarith [hv.2]",
        f"  exact checkGridG24_sound gridG24_mids {v_lo} {v_hi} gridG24_ok v hlo hhi",
        "",
        "/-! ## 2. 二维紧区域 `[1/2048, 25] × [0, 23/25]` 分块证书树 (`INEQ A`) -/",
        "",
    ]

    for idx, tI, xiI, nd, nl in chunks_A:
        lines_A.append(f"private def treeA_{idx} : CertTreeM2 := {fmt_tree(nd)}")
        lines_A.append(
            f"private theorem treeA_{idx}_ok : checkTreeA treeA_{idx} ⟨{tI.lo}, {tI.hi}⟩ ⟨{xiI.lo}, {xiI.hi}⟩ = true := by decide"
        )
        lines_A.append(f"private theorem certA_chunk_{idx}_sound (t ξ : ℝ)")
        lines_A.append(f"    (ht : (IV.mk {tI.lo} {tI.hi}).contains t) (hξ : (IV.mk {xiI.lo} {xiI.hi}).contains ξ) :")
        lines_A.append("    0 ≤ F_A_coord t ξ :=")
        lines_A.append(
            f"  checkTreeA_sound treeA_{idx} ⟨{tI.lo}, {tI.hi}⟩ ⟨{xiI.lo}, {xiI.hi}⟩ treeA_{idx}_ok t ξ ht hξ"
        )
        lines_A.append("")

    lines_A += [
        "theorem cert_compact_A :",
        "    ∀ t ∈ Set.Icc ((1 : ℝ) / 2048) 25, ∀ ξ ∈ Set.Icc (0 : ℝ) (23 / 25),",
        "      0 ≤ F_A_fun (t * (1 - ξ)) (t * (1 + ξ)) := by",
        "  intro t ht_mem ξ hξ_mem",
        "  change 0 ≤ F_A_coord t ξ",
        f"  have ht : (IV.mk {t_lo} {t_hi}).contains t := by",
        f"    have h1 : (({t_lo} : Int) : ℝ) / SR = (1 : ℝ) / 2048 := by unfold SR S; norm_num",
        f"    have h2 : (({t_hi} : Int) : ℝ) / SR = 25 := by unfold SR S; norm_num",
        "    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩",
        f"  have hξ : (IV.mk 0 {xi_hi}).contains ξ := by",
        "    have h1 : ((0 : Int) : ℝ) / SR = 0 := by norm_num",
        f"    have h2 : (23 / 25 : ℝ) ≤ (({xi_hi} : Int) : ℝ) / SR := by unfold SR S; norm_num",
        "    exact ⟨by linarith [hξ_mem.1], le_trans hξ_mem.2 h2⟩",
    ]
    lines_A += emit_meta_proof(meta_A, t_lo, t_hi, 0, xi_hi, "certA", indent=2)
    lines_A += [
        "",
        "/-! ## 3. `[INEQ A]` 全正方形主定理 -/",
        "",
        "theorem ineqA_proved :",
        "    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,",
        "      2 * m_target * (w0_m2 * H_bin (x * y) +",
        "        w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) +",
        "        mu_m2 * x * y * (x + y - 2 * s_star) ≥",
        "        (1 + gamma_m2) * (x * H_bin y + y * H_bin x) :=",
        "  ineqA_from_compact cert_W0_mid cert_G24_mid scalar2_m2 scalar3_m2 cert_compact_A",
        "",
        "end Proposal4_UnionClosed",
        "",
    ]

    with open(path_A, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines_A))

    # -----------------------------------------------------------------------
    # Emit LeanResearch/Milestone2CertB.lean
    # -----------------------------------------------------------------------
    path_B = os.path.join(root_dir, "LeanResearch", "Milestone2CertB.lean")
    lines_B: List[str] = [
        "import LeanResearch.Milestone2CertEngine",
        "import LeanResearch.Milestone2CertA",
        "",
        "/-!",
        "# Milestone 2 证书模块 B (`cert_compact_B`、`ineqB_proved`)",
        "",
        "本文件由 `scripts/gen_m2_cert.py` 自动生成，通过纯内核 `decide`（零 `native_decide`、",
        "零 `sorry`、零自定义公理）验证 Milestone 2 (`c_UC ≥ 383/1000`) 所需的：",
        f"- 二维紧区域 `F_B_fun ≥ 0` (`[1/2048, 25] × [0, 23/25]`)：{nB} 叶节点（分 {len(chunks_B)} 块，零 Hessian）",
        "- 并结合 `cert_W0_mid`、`cert_G24_mid`、`scalar2_m2`、`scalar3_m2` 与 `ineqB_from_compact` 推出 `ineqB_proved`。",
        "-/",
        "",
        "namespace Proposal4_UnionClosed",
        "open IntervalCert",
        "",
        "set_option linter.style.longLine false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
        "/-! ## 1. 二维紧区域 `[1/2048, 25] × [0, 23/25]` 分块证书树 (`INEQ B`) -/",
        "",
    ]

    for idx, tI, xiI, nd, nl in chunks_B:
        lines_B.append(f"private def treeB_{idx} : CertTreeM2 := {fmt_tree(nd)}")
        lines_B.append(
            f"private theorem treeB_{idx}_ok : checkTreeB treeB_{idx} ⟨{tI.lo}, {tI.hi}⟩ ⟨{xiI.lo}, {xiI.hi}⟩ = true := by decide"
        )
        lines_B.append(f"private theorem certB_chunk_{idx}_sound (t ξ : ℝ)")
        lines_B.append(f"    (ht : (IV.mk {tI.lo} {tI.hi}).contains t) (hξ : (IV.mk {xiI.lo} {xiI.hi}).contains ξ) :")
        lines_B.append("    0 ≤ F_B_coord t ξ :=")
        lines_B.append(
            f"  checkTreeB_sound treeB_{idx} ⟨{tI.lo}, {tI.hi}⟩ ⟨{xiI.lo}, {xiI.hi}⟩ treeB_{idx}_ok t ξ ht hξ"
        )
        lines_B.append("")

    lines_B += [
        "theorem cert_compact_B :",
        "    ∀ t ∈ Set.Icc ((1 : ℝ) / 2048) 25, ∀ ξ ∈ Set.Icc (0 : ℝ) (23 / 25),",
        "      0 ≤ F_B_fun (t * (1 - ξ)) (t * (1 + ξ)) := by",
        "  intro t ht_mem ξ hξ_mem",
        "  change 0 ≤ F_B_coord t ξ",
        f"  have ht : (IV.mk {t_lo} {t_hi}).contains t := by",
        f"    have h1 : (({t_lo} : Int) : ℝ) / SR = (1 : ℝ) / 2048 := by unfold SR S; norm_num",
        f"    have h2 : (({t_hi} : Int) : ℝ) / SR = 25 := by unfold SR S; norm_num",
        "    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩",
        f"  have hξ : (IV.mk 0 {xi_hi}).contains ξ := by",
        "    have h1 : ((0 : Int) : ℝ) / SR = 0 := by norm_num",
        f"    have h2 : (23 / 25 : ℝ) ≤ (({xi_hi} : Int) : ℝ) / SR := by unfold SR S; norm_num",
        "    exact ⟨by linarith [hξ_mem.1], le_trans hξ_mem.2 h2⟩",
    ]
    lines_B += emit_meta_proof(meta_B, t_lo, t_hi, 0, xi_hi, "certB", indent=2)
    lines_B += [
        "",
        "/-! ## 2. `[INEQ B]` 全正方形主定理 -/",
        "",
        "theorem ineqB_proved :",
        "    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,",
        "      2 * m_target * (w0_m2 * H_bin (x * y) +",
        "        w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) ≥",
        "        (1 + gamma_m2 - lam_m2 * (s_star - m0)) * (x * H_bin y + y * H_bin x) +",
        "        lam_m2 * |x * H_bin y - y * H_bin x| :=",
        "  ineqB_from_compact cert_W0_mid cert_G24_mid scalar2_m2 scalar3_m2 cert_compact_B",
        "",
        "end Proposal4_UnionClosed",
        "",
    ]

    with open(path_B, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines_B))

    print(f"Wrote {path_A} ({len(lines_A)} lines) and {path_B} ({len(lines_B)} lines) in {time.time()-t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
