#!/usr/bin/env python3
"""50-digit high-precision mpmath verification for the Madiman-Melbourne-Xu
Conjecture 3.22 refutation and sharp structural phase diagram."""

import mpmath as mp

mp.mp.dps = 50


def Mp_exact(p, alpha, t):
    """50-digit evaluation of M_p(U + t W) where U ~ Unif[-1, 1] and
    W ~ (alpha/2) (1 + |w|)^{-(alpha+1)} are independent."""
    def F(w):
        return mp.mpf("0.5") * (1 + w) ** (-alpha)

    if p == 1:
        def phi(v):
            return -v * mp.log(v) if v > 0 else mp.mpf(0)

        f_in = lambda x: phi(1 - F((1 - x) / t) - F((1 + x) / t))
        f_out = lambda x: phi(F((x - 1) / t) - F((x + 1) / t))
        pts_in = [0, 1 - 10 * t, 1 - t, 1] if t < mp.mpf("0.05") else [0, 1]
        pts_out = [1, 1 + t, 1 + 10 * t, 1 + 100 * t, mp.inf]
        return 2 * mp.exp(mp.quad(f_in, pts_in) + mp.quad(f_out, pts_out))
    else:
        f_in = lambda x: (1 - F((1 - x) / t) - F((1 + x) / t)) ** p
        f_out = lambda x: (F((x - 1) / t) - F((x + 1) / t)) ** p
        pts_in = [0, 1 - 10 * t, 1 - t, 1] if t < mp.mpf("0.05") else [0, 1]
        pts_out = [1, 1 + t, 1 + 10 * t, 1 + 100 * t, mp.inf]
        return 2 * (mp.quad(f_in, pts_in) + mp.quad(f_out, pts_out)) ** (1 / (1 - p))


def Mp_W_exact(p, alpha):
    """Exact M_p(W) for W ~ (alpha/2) (1 + |w|)^{-(alpha+1)}."""
    beta = alpha + 1
    if p == 1:
        return (2 / alpha) * mp.exp(beta / alpha)
    return (2 / alpha) * ((p * beta - 1) / alpha) ** (1 / (p - 1))


def check_closed_form_kappa_neg_inf():
    """Verify exact closed-form M_2(U + c W) at kappa = -infty (alpha = 1) to 45 digits."""
    for c_str in ["0.01", "0.05", "0.1", "0.25", "1.0"]:
        c = mp.mpf(c_str)
        num_val = Mp_exact(mp.mpf(2), mp.mpf(1), c)
        cf_val = (8 * (c + 1)) / (2 * c**2 + 6 * c + 4 - c * (c + 2)**2 * mp.log(1 + 2 / c))
        assert abs(num_val - cf_val) < mp.mpf("1e-40"), f"Mismatch at c={c_str}"
    c = mp.mpf("0.05")
    m2 = (8 * (c + 1)) / (2 * c**2 + 6 * c + 4 - c * (c + 2)**2 * mp.log(1 + 2 / c))
    assert m2 > mp.mpf("2.383191")
    print("[HP 1 PASS] Exact closed-form M_2(U + c W) at kappa=-inf verified to <1e-40")


def check_pure_rational_kappa_neg2():
    """Verify exact algebraic M_2(U + t W) at kappa = -2 (alpha = 3/2) to 45 digits."""
    for u_num, u_den in [(1, 10), (1, 7), (1, 5)]:
        u = mp.mpf(u_num) / mp.mpf(u_den)
        t = 2 * u**2 / (1 - u**2)
        S2 = 1 - mp.mpf("1.75") * t + 2 * t * u + (t**2 * u) / (2 * (t + 1)**2) - (t**2 * (t + 1) * u) / 2 + t**3 / 2
        cf_val = 2 / S2
        num_val = Mp_exact(mp.mpf(2), mp.mpf("1.5"), t)
        assert abs(num_val - cf_val) < mp.mpf("1e-40")
    t1 = mp.mpf(2) / 99
    t2 = mp.mpf(1) / 24
    m1 = Mp_exact(mp.mpf(2), mp.mpf("1.5"), t1)
    m2 = Mp_exact(mp.mpf(2), mp.mpf("1.5"), t2)
    lam = t1 / t2
    deficit = m1 - ((1 - lam) * 2 + lam * m2)
    assert deficit > mp.mpf("0.0016")
    print(f"[HP 2 PASS] Pure-Q witness kappa=-2, p=2 verified to <1e-40 (deficit={mp.nstr(deficit, 12)})")


def check_asymptotic_t_alpha():
    """Verify Theorem 1 exact t^alpha non-convexity coefficient across p > 1 and alpha in (1, 2)."""
    for p_str in ["1.5", "2.0", "3.0", "5.0"]:
        p = mp.mpf(p_str)
        alpha = mp.mpf("1.5")
        t = mp.mpf("1e-8")
        m1 = Mp_exact(p, alpha, t)
        m2 = Mp_exact(p, alpha, 2 * t)
        obs = (2 * m1 - 2 - m2) / (t ** alpha)
        pred = (p * (2**alpha - 2)) / ((p - 1) * (2**(alpha - 1)) * (alpha - 1))
        assert abs(obs - pred) / pred < mp.mpf("1e-3"), (obs, pred)
    print("[HP 3 PASS] Exact t^alpha triangle-deficit asymptotics verified for p in {1.5, 2, 3, 5}")


def check_shannon_finite_variance():
    """Verify Theorem 3 Shannon witnesses at kappa = -1 (alpha = 2) and finite-variance kappa = -8/9 (alpha = 17/8)."""
    t = mp.mpf("0.02")
    d_neg1 = 2 * Mp_exact(1, mp.mpf(2), t) - 2 - Mp_exact(1, mp.mpf(2), 2 * t)
    assert d_neg1 > mp.mpf("6.4e-4")

    t_fv = mp.mpf("0.01")
    alpha_fv = mp.mpf(17) / 8
    d_fv = 2 * Mp_exact(1, alpha_fv, t_fv) - 2 - Mp_exact(1, alpha_fv, 2 * t_fv)
    assert d_fv > mp.mpf("1.9e-5"), f"d_fv={d_fv}"
    print(
        f"[HP 4 PASS] Shannon witnesses verified: kappa=-1 deficit={mp.nstr(d_neg1, 10)}, "
        f"finite-variance kappa=-8/9 deficit={mp.nstr(d_fv, 10)}"
    )


def check_sub_shannon_and_quasinorm():
    """Verify Theorem 3 sub-Shannon witness (p=1/2) and Theorem 4 quasi-norm upper bound K(p, kappa)."""
    t = mp.mpf("0.02")
    m_half = Mp_exact(mp.mpf("0.5"), mp.mpf("1.5"), t)
    rhs_half = 2 + t * Mp_W_exact(mp.mpf("0.5"), mp.mpf("1.5"))
    assert m_half / rhs_half > mp.mpf("1.15")

    # Check Theorem 4 quasi-norm upper bound across (p, kappa, c)
    for p_str in ["1.0", "1.5", "2.0", "3.0"]:
        p = mp.mpf(p_str)
        for kap_str in ["-4.0", "-2.0", "-1.0", "-0.5"]:
            kap = mp.mpf(kap_str)
            alpha = 1 - 1 / kap
            K = mp.exp(1 - kap) if p == 1 else (p - (p - 1) * kap) ** (1 / (p - 1))
            for c_str in ["0.05", "0.2", "1.0"]:
                c = mp.mpf(c_str)
                lhs = Mp_exact(p, alpha, c)
                rhs = 2 + c * Mp_W_exact(p, alpha)
                assert lhs <= K * rhs
    print("[HP 5 PASS] Sub-Shannon p=1/2 witness and Theorem 4 quasi-norm bounds verified")


def check_2d_convex_body_thm5():
    """Verify Theorem 5 (2D symmetric convex body norm property) on skewed hexagon for p in [1, 5]."""
    verts = [
        (mp.mpf(1), mp.mpf("0.3")),
        (mp.mpf("0.4"), mp.mpf(1)),
        (mp.mpf("-0.6"), mp.mpf("0.7")),
        (mp.mpf(-1), mp.mpf("-0.3")),
        (mp.mpf("-0.4"), mp.mpf(-1)),
        (mp.mpf("0.6"), mp.mpf("-0.7")),
    ]

    def poly_Mp(theta, p):
        c, s = mp.cos(theta), mp.sin(theta)
        pts = [(c * u + s * v, -s * u + c * v) for u, v in verts]
        n = len(pts)
        area = abs(sum(pts[i][0] * pts[(i + 1) % n][1] - pts[(i + 1) % n][0] * pts[i][1] for i in range(n))) / 2
        xs = sorted(set(x for x, _ in pts))

        def slen(x):
            ys = []
            for i in range(n):
                x1, y1 = pts[i]
                x2, y2 = pts[(i + 1) % n]
                if (x1 <= x <= x2) or (x2 <= x <= x1):
                    if abs(x2 - x1) < mp.mpf("1e-40"):
                        ys.extend([y1, y2])
                    else:
                        u = (x - x1) / (x2 - x1)
                        if 0 <= u <= 1:
                            ys.append(y1 + u * (y2 - y1))
            return max(ys) - min(ys) if ys else mp.mpf(0)

        tot = mp.mpf(0)
        for k in range(len(xs) - 1):
            x1, x2 = xs[k], xs[k + 1]
            dx = x2 - x1
            if dx < mp.mpf("1e-40"):
                continue
            ga = slen(x1 + dx * mp.mpf("0.25")) / area
            gb = slen(x1 + dx * mp.mpf("0.75")) / area
            g1 = max(mp.mpf(0), mp.mpf("1.5") * ga - mp.mpf("0.5") * gb)
            g2 = max(mp.mpf(0), mp.mpf("1.5") * gb - mp.mpf("0.5") * ga)
            if p == 1:
                def F1(g):
                    return (g**2 / 2) * (mp.log(g) - mp.mpf("0.5")) if g > 0 else mp.mpf(0)
                val = -g1 * mp.log(g1) if abs(g2 - g1) < mp.mpf("1e-35") else -(F1(g2) - F1(g1)) / (g2 - g1)
            else:
                val = g1**p if abs(g2 - g1) < mp.mpf("1e-35") else (g2**(p + 1) - g1**(p + 1)) / ((p + 1) * (g2 - g1))
            tot += dx * val
        return mp.exp(tot) if p == 1 else tot ** (1 / (1 - p))

    h = mp.mpf("1e-4")
    for p_str in ["1", "1.5", "2", "3", "5"]:
        p = mp.mpf(p_str)
        for k in range(18):
            th = k * mp.pi / 18 + mp.mpf("0.017")
            r0 = poly_Mp(th - h, p)
            r1 = poly_Mp(th, p)
            r2 = poly_Mp(th + h, p)
            assert r1 + (r2 - 2 * r1 + r0) / (h**2) > 0
    print("[HP 6 PASS] Theorem 5 (2D symmetric convex body norm) verified across p in {1, 1.5, 2, 3, 5}")


def main():
    check_closed_form_kappa_neg_inf()
    check_pure_rational_kappa_neg2()
    check_asymptotic_t_alpha()
    check_shannon_finite_variance()
    check_sub_shannon_and_quasinorm()
    check_2d_convex_body_thm5()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
