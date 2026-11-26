"""
Clean, underflow-free verification of INEQ A and INEQ B on [0, 1]^2!
Also check the EXACT binding points of INEQ A and INEQ B so we know the exact maximum c = 1 - m!
"""
import numpy as np
from scipy.optimize import differential_evolution

LN2 = np.log(2.0)
M0 = 2468459.0 / 4000000.0  # 0.61711475
ELL0 = 1409.0 / 2000.0
TAU0 = ELL0 * ELL0

def H(x):
    """Underflow-safe binary entropy using log1p for x near 0 or 1."""
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 0.0) & (x < 1.0)
    xm = x[mask]
    # For small xm: -xm*log(xm) - (1-xm)*log1p(-xm)
    # For xm near 1: let y = 1 - xm, use symmetry!
    small = xm <= 0.5
    res = np.empty_like(xm)
    xs = xm[small]
    res[small] = -xs * np.log(xs) - (1.0 - xs) * np.log1p(-xs)
    yl = 1.0 - xm[~small]
    res[~small] = -yl * np.log(yl) - (1.0 - yl) * np.log1p(-yl)
    out[mask] = res
    return out.item() if out.ndim == 0 else out

def psi_m1(x):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + TAU0 * (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

def psi_ex5(x, ell=1.0):
    x = np.asarray(x, dtype=float)
    g = x * x * (1.0 + (ell * ell) * (1.0 - x) * (1.0 - x))
    return np.sqrt(np.maximum(0.0, H(g)))

def check_detailed(name, psi_fn, m, w0, s_star, mu, lam, gamma=0.0):
    w4 = 1.0 - w0
    xs = np.unique(np.concatenate([
        np.geomspace(1e-12, 1e-3, 45),
        np.linspace(1e-3, 0.05, 50),
        np.linspace(0.05, 0.50, 80),
        np.linspace(0.50, 0.85, 180),
        np.linspace(0.85, 0.999, 60),
        1.0 - np.geomspace(1e-12, 1e-3, 45),
    ]))
    U, V = np.meshgrid(xs, xs)
    HU, HV = H(U), H(V)
    K_mix = 2.0 * m * (w0 * H(U * V) + w4 * psi_fn(U) * psi_fn(V))
    SUM = U * HV + V * HU
    ABS = np.abs(U * HV - V * HU)
    denom = SUM + 1e-300

    gapA = (K_mix + mu * U * V * (U + V - 2.0 * s_star) - (1.0 + gamma) * SUM) / denom
    idxA = np.unravel_index(np.argmin(gapA), gapA.shape)
    minA = float(gapA[idxA])

    gapB = (K_mix - (1.0 + gamma - lam * (s_star - M0)) * SUM - lam * ABS) / denom
    idxB = np.unravel_index(np.argmin(gapB), gapB.shape)
    minB = float(gapB[idxB])

    bdryA = 2.0 * m * w0 - (1.0 + gamma)
    bdryB = 2.0 * m * w0 - (1.0 + gamma + lam * (1.0 + M0 - s_star))

    print(f"  [{name:10s}] m={m:.6f} (c={1-m:.6f}), w0={w0:.5f}, s*={s_star:.5f}, mu={mu:.5f}, lam={lam:.5f}, gam={gamma:.1e}")
    print(f"    INEQ A: min_rel = {minA:+.8f} at (u={U[idxA]:.6g}, v={V[idxA]:.6g}) | bdry = {bdryA:+.8f}")
    print(f"    INEQ B: min_rel = {minB:+.8f} at (u={U[idxB]:.6g}, v={V[idxB]:.6g}) | bdry = {bdryB:+.8f}")
    return min(minA, bdryA), min(minB, bdryB)

def optimize_max_c(name, psi_fn):
    print("\n" + "=" * 84)
    print(f"OPTIMIZING (w0, s*, mu, lam) FOR {name}")
    print("=" * 84)
    xs = np.unique(np.concatenate([
        np.geomspace(1e-10, 1e-3, 20),
        np.linspace(1e-3, 0.50, 30),
        np.linspace(0.50, 0.85, 80),
        np.linspace(0.85, 0.999, 25),
        1.0 - np.geomspace(1e-10, 1e-3, 20),
    ]))
    U, V = np.meshgrid(xs, xs)
    HU, HV = H(U), H(V)
    HUV = H(U * V)
    PUPV = psi_fn(U) * psi_fn(V)
    SUM = U * HV + V * HU
    ABS = np.abs(U * HV - V * HU)
    DENOM = SUM + 1e-300
    UV = U * V
    UPV = U + V

    for c_try in [0.38295, 0.38300, 0.38305, 0.38310, 0.38320, 0.38330]:
        m_try = 1.0 - c_try
        def neg_margin(z):
            w0, s_star, mu, lam = z
            w4 = 1.0 - w0
            K_mix = 2.0 * m_try * (w0 * HUV + w4 * PUPV)
            minA = float(np.min((K_mix + mu * UV * (UPV - 2.0 * s_star) - SUM) / DENOM))
            minB = float(np.min((K_mix - (1.0 - lam * (s_star - M0)) * SUM - lam * ABS) / DENOM))
            bdryB = 2.0 * m_try * w0 - (1.0 + lam * (1.0 + M0 - s_star))
            return -min(minA, minB, bdryB)
        res = differential_evolution(
            neg_margin,
            [(0.812, 0.880), (0.618, 0.700), (0.001, 0.150), (0.001, 0.100)],
            seed=42, maxiter=80, popsize=12, tol=1e-7
        )
        marg = -res.fun
        z = res.x
        print(f"  c={c_try:.5f} (m={m_try:.5f}): max_min_margin = {marg:+.8f} (w0={z[0]:.5f}, s*={z[1]:.5f}, mu={z[2]:.5f}, lam={z[3]:.5f})", flush=True)
        if marg > -1e-4:
            check_detailed(name, psi_fn, m_try, z[0], z[1], z[2], z[3], gamma=0.0)

if __name__ == "__main__":
    print("=" * 84)
    print("UNDERFLOW-FREE DENSE 2D VERIFICATION (460x460 GRID DOWN TO 1e-12!)")
    print("=" * 84)
    check_detailed("M1(ell0)", psi_m1, m=0.6169, w0=0.835, s_star=0.640, mu=0.030, lam=0.030)
    check_detailed("Ex5(1.0)", lambda x: psi_ex5(x, 1.0), m=0.6168, w0=0.845, s_star=0.655, mu=0.050, lam=0.042)
    optimize_max_c("M1(ell0=1409/2000)", psi_m1)
    optimize_max_c("Ex5(ell=1.00)", lambda x: psi_ex5(x, 1.0))
    optimize_max_c("Ex5(ell=0.85)", lambda x: psi_ex5(x, 0.85))
