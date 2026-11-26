"""
Ultra-paranoid audit of every analytic tail, 1D lemma, boundary case, and
parameter choice for the Milestone 2 breakthrough proof (c_UC >= 383/1000 = 0.3830)
using Milestone 1's ALREADY-VERIFIED KernelBound.lean profile (ell0 = 1409/2000).
"""
import math
from fractions import Fraction
import numpy as np

M0 = Fraction(2468459, 4000000)      # 0.61711475
ELL0 = Fraction(1409, 2000)          # 0.7045
TAU0 = ELL0 * ELL0                   # 1985281 / 4000000
M_TARGET = Fraction(617, 1000)       # 0.6170

def G(v):
    return v - math.expm1(v) * math.log(-math.expm1(-v))

def W0(v, tau=float(TAU0)):
    z = math.exp(-v)
    omz = -math.expm1(-v)
    g = z * z * (1.0 + tau * omz * omz)
    omg = omz * (1.0 + z - tau * z * z * omz)
    Hg = g * (2.0 * v - math.log1p(tau * omz * omz)) - omg * math.log(omg)
    return math.exp(2.0 * v) * Hg

# 1. Check min_{v>0} W0(v) / G(v) and min_{v>0} G(16v)/G(v) and G(24v)/G(v)
vs = np.concatenate([
    np.geomspace(1e-8, 1e-3, 1000),
    np.geomspace(1e-3, 8.0, 10000),
    np.geomspace(8.0, 200.0, 2000),
])
ratios_WG = [W0(v) / G(v) for v in vs]
idx_min = int(np.argmin(ratios_WG))
print(f"1. min_{{v>0}} W0(v)/G(v) = {ratios_WG[idx_min]:.8f} at v = {vs[idx_min]:.6f}")
print(f"   Compare 8/5 = {8/5:.6f}, 17/10 = {17/10:.6f}, 173/100 = {173/100:.6f}")

# Check tail of W0(v)/G(v) on (0, 1/1000] and [8, inf)
print(f"   At v=1e-3: W0/G = {W0(1e-3)/G(1e-3):.8f}")
print(f"   At v=8.0:  W0/G = {W0(8.0)/G(8.0):.8f}, (2v - tau0)/(v+1) = {(16 - float(TAU0))/9:.8f}")
print(f"   At v=10.0: (2v - tau0)/(v+1) = {(20 - float(TAU0))/11:.8f}")
print(f"   At v=12.0: (2v - tau0)/(v+1) = {(24 - float(TAU0))/13:.8f}")

# Check G(16v)/G(v), G(20v)/G(v), G(24v)/G(v)
for mult in [16, 20, 24]:
    rG = [G(mult * v) / G(v) for v in vs if mult * v < 500]
    i0 = int(np.argmin(rG))
    print(f"   min_{{v>0}} G({mult}*v)/G(v) = {rG[i0]:.8f} at v = {vs[i0]:.6f}")

# 2. Check our exact rational parameters
m = M_TARGET
w0 = Fraction(4089, 5000)
w4 = 1 - w0
s_star = Fraction(6627, 10000)
mu = Fraction(37, 2000)
lam = Fraction(953, 100000)
gamma = Fraction(1, 50000)

c_A = (1 + gamma) / (2 * m)
c_hi = (1 + gamma + lam * (1 + M0 - s_star)) / (2 * m)
c_lo = (1 + gamma - lam * (1 + s_star - M0)) / (2 * m)

print("\n2. Exact rational parameter audit:")
print(f"   m      = {m} = {float(m):.8f}")
print(f"   m0     = {M0} = {float(M0):.8f}")
print(f"   w0'    = {w0} = {float(w0):.8f}")
print(f"   w4'    = {w4} = {float(w4):.8f}")
print(f"   s_*    = {s_star} = {float(s_star):.8f}")
print(f"   mu     = {mu} = {float(mu):.8f}")
print(f"   lam    = {lam} = {float(lam):.8f}")
print(f"   gamma  = {gamma} = {float(gamma):.8f}")
print(f"   c_A    = {float(c_A):.10f}")
print(f"   c_hi   = {float(c_hi):.10f}")
print(f"   c_lo   = {float(c_lo):.10f}")
print(f"   w0' - c_hi = {float(w0 - c_hi):+.10f}  (MUST BE > 0)")
print(f"   w0' - c_A  = {float(w0 - c_A):+.10f}  (MUST BE > 0)")
print(f"   c_hi - c_lo = {float(c_hi - c_lo):+.10f} (MUST BE > 0)")

# 3. Check phi_A(v) = (w0' - c_A) * G(v) + (mu / m) * (e^{-v} - s_*)
phi_vals = [float(w0 - c_A) * G(v) + float(mu / m) * (math.exp(-v) - float(s_star)) for v in vs]
i_phi = int(np.argmin(phi_vals))
print(f"\n3. min_{{v>0}} phi_A(v) = {phi_vals[i_phi]:+.8f} at v = {vs[i_phi]:.6f}")

# Check elementary analytic lower bound on phi_A(v)!!
# Notice:
#  - For v <= 0.41: e^{-v} >= e^{-0.41} = 0.66365 > 0.6627 = s_*, and G(v) > 0 => phi_A(v) > 0 trivially!
#  - For v >= 0.41: use G(v) >= v + ... wait: what simple lower bound on G(v) gives phi_A(v) > 0?
#    Wait: G(v) = v + (e^v - 1)*(-log(1 - e^{-v})).
#    Since -log(1-z) >= z + z^2/2 for z = e^{-v} in (0,1), wait: (e^v - 1)*e^{-v} = 1 - e^{-v}!
#    Check (w0' - c_A) * (v + 1 - e^{-v}) + (mu/m)*(e^{-v} - s_*)!
#    Even better: -log(1-z) >= z + z^2/2 + z^3/3!
for k in [1, 2, 3, 4]:
    def G_poly_lb(v, deg=k):
        z = math.exp(-v)
        log_lb = sum((z**j)/j for j in range(1, deg + 1))
        return v + (math.exp(v) - 1.0) * log_lb
    v_test = np.linspace(0.4, 10.0, 10000)
    vals = [float(w0 - c_A) * G_poly_lb(v) + float(mu / m) * (math.exp(-v) - float(s_star)) for v in v_test]
    print(f"   Elementary LB deg {k}: min_{{v>=0.4}} = {min(vals):+.8f} at v = {v_test[int(np.argmin(vals))]:.4f}")

# Even simpler! Check simple linear tangent/piecewise bound using ONLY G(v) > v + 1 - e^{-v}?? No, at deg 1 check:
# What about G_fun_strictMonoOn on [0.41, 0.8], [0.8, 1.5], [1.5, 2.7], [2.7, inf)??
# Wait: for v >= 2.7, G(v) > v >= 2.7, so (w0'-c_A)*2.7 - (mu/m)*s_* = 0.007411*2.7 - 0.01987 = +0.00014!
print(f"   For v >= 2.7: (w0'-c_A)*2.7 - (mu/m)*s_* = {float(w0 - c_A)*2.7 - float(mu/m)*float(s_star):+.8f}")
# Check just evaluating at 5 rational breakpoints using monotonicity of G(v) and e^{-v}!!
# On [a, b]: (w0'-c_A)*G(v) + (mu/m)*(e^{-v} - s_*) >= (w0'-c_A)*G(a) + (mu/m)*(e^{-b} - s_*)!!
knots = [0.41, 0.55, 0.72, 0.92, 1.15, 1.45, 1.85, 2.30, 2.75]
print("   Step-function monotonicity check on [a, b]:")
all_ok = True
for a, b in zip(knots[:-1], knots[1:]):
    lb = float(w0 - c_A) * G(a) + float(mu / m) * (math.exp(-b) - float(s_star))
    print(f"     [{a:.2f}, {b:.2f}]: LB = {lb:+.6f}")
    if lb <= 0:
        all_ok = False
print(f"   ALL 8 monotone steps > 0? {all_ok} (and v <= 0.41 trivial, v >= 2.75 trivial via G(v)>v!)")

# 4. Check Case 1, Case 2, Case 3 scalar inequalities with BOTH options:
#    Option I: Reuse G16_ge (K = 178/25) + stronger W0_ge (173/100 instead of 8/5 = 160/100!)
#    Option II: Reuse W0_ge (8/5) + G24_ge (K = 9)
print("\n4. Scalar checks for Case 1, Case 2, Case 3:")
for name, C_w, K in [("Option I: W0 >= (173/100)G + EXISTING G16 (K=178/25) [SAME RECTANGLE!]", 173/100, 178/25),
                     ("Option Ia: W0 >= (17/10)G + EXISTING G16 (K=178/25) [SAME RECTANGLE!]", 17/10, 178/25),
                     ("Option II: EXISTING W0 >= (8/5)G + G24 >= 9G [rect up to t=25, xi=23/25]", 8/5, 9.0)]:
    lhs1 = float(w4) * C_w * math.sqrt(K)
    print(f"  {name}")
    print(f"    Case 1 A: {lhs1:.6f} > c_A  = {float(c_A):.6f}?  margin = {lhs1 - float(c_A):+.6f}")
    print(f"    Case 1 B: {lhs1:.6f} > c_lo = {float(c_lo):.6f}?  margin = {lhs1 - float(c_lo):+.6f}")
lhs2 = float(w4) * W0(2.0)
lhs3 = 8.0 * float(w4) * math.log(2.0)
print(f"  Case 2 (s >= 2):      w4'*W0(2) = {lhs2:.6f} > c_hi = {float(c_hi):.6f} (margin {lhs2 - float(c_hi):+.6f})")
print(f"  Case 3 (sig<=2^-10):  8*w4'*ln2 = {lhs3:.6f} > c_hi = {float(c_hi):.6f} (margin {lhs3 - float(c_hi):+.6f})")

# Check Option Ia analytic tail for W0(v) >= (17/10)*G(v) on (0, 1/1000] and [12, inf)
print("\n5. Checking W0(v) >= (17/10)*G(v) analytic tails:")
# For v <= 1/1000: in KernelBound.lean, W0(v) >= 2v * (-log(1 - g(e^{-v}))) and G(v) <= v*(1 + (1000/999)*(v - log v))
# Note as v -> 0, W0(v)/G(v) -> 2, and at v = 1/1000: W0(v)/G(v) = 1.8837 >> 1.7!
# Check exact formula from KernelBound.lean W0_ge_eight_fifths_G_of_mid:
# Wait: for v >= 12: (2*v - tau0) / (v + 1) = (24 - 0.4963) / 13 = 1.808 > 1.7!
# Even for v >= 9: (18 - 0.4963) / 10 = 1.75037 > 1.7!
# Wait: at v = 8: (16 - 0.4963) / 9 = 1.7226 > 1.7!!
print(f"   At v=8: (2v - tau0)/(v+1) = {(16 - float(TAU0))/9:.6f} > 1.700000!! (EVEN v>=8 STILL WORKS!!)")
# Check small tail v <= 1/1000 using KernelBound.lean's exact formula:
# KernelBound uses: W0(v) >= 2v*(-log(2v)) and G(v) <= v*(1 + (1000/999)*(v - log v))
v = 1e-3
lhs_sm = 2.0 * (-math.log(2 * v))
rhs_sm = 1.7 * (1.0 + (1000/999) * (v - math.log(v)))
print(f"   At v=1e-3: 2*(-log(2v)) = {lhs_sm:.6f} vs 1.7*(1 + 1000/999*(v - log v)) = {rhs_sm:.6f} (diff = {lhs_sm - rhs_sm:+.6f})")
v2 = 1e-4
print(f"   At v=1e-4: 2*(-log(2v)) = {2*(-math.log(2*v2)):.6f} vs 1.7*(...) = {1.7*(1 + (1000/999)*(v2 - math.log(v2))):.6f}")
