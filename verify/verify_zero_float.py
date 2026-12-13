#!/usr/bin/env python3
"""Zero-float exact-Q interval verifier for the Madiman-Melbourne-Xu
Conjecture 3.22 refutation and sharp structural phase diagram.

Strict AST (0, 0, 0) discipline:
  - Zero floating-point literals.
  - Zero calls to float() or imports of math/numpy/scipy/mpmath.
  - Pure fractions.Fraction exact rational and interval arithmetic.
  - Every transcendental series checks assert abs(y) < 1 and uses a rigorous
    geometric tail bound explicitly documented in paper/main.tex.
"""

from fractions import Fraction


def atanh_interval(y: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Rigorous exact-Q interval [lo, hi] for atanh(y) = sum_{k>=0} y^{2k+1}/(2k+1).

    Requires |y| < 1. For y >= 0, all terms are non-negative and the tail is
    bounded above by y^{2*terms+1} / ((2*terms + 1) * (1 - y^2)).
    For y < 0, uses oddness atanh(y) = -atanh(-y).
    """
    assert abs(y) < 1, f"atanh argument out of range: {y}"
    if y < 0:
        lo_p, hi_p = atanh_interval(-y, terms)
        return (-hi_p, -lo_p)
    s = Fraction(0, 1)
    y2 = y * y
    p = y
    for k in range(terms):
        s += p / (2 * k + 1)
        p *= y2
    tail = p / ((2 * terms + 1) * (Fraction(1, 1) - y2))
    return (s, s + tail)


def log_interval(x: Fraction, terms: int = 20) -> tuple[Fraction, Fraction]:
    """Rigorous exact-Q interval [lo, hi] for log(x), x > 0.

    Range-reduces x = 2^m * r with r in [3/4, 3/2] so |y| = |(r-1)/(r+1)| <= 1/5 < 1,
    and computes log(2) = 2 * atanh(1/3) and log(r) = 2 * atanh((r-1)/(r+1)).
    """
    assert x > 0, f"log argument must be positive: {x}"
    m = 0
    r = x
    while r > Fraction(3, 2):
        r /= 2
        m += 1
    while r < Fraction(3, 4):
        r *= 2
        m -= 1
    y2 = Fraction(1, 3)
    assert abs(y2) < 1
    l2_lo, l2_hi = atanh_interval(y2, terms)
    log2_lo, log2_hi = 2 * l2_lo, 2 * l2_hi

    yr = (r - 1) / (r + 1)
    assert abs(yr) < 1
    lr_lo, lr_hi = atanh_interval(yr, terms)
    logr_lo, logr_hi = 2 * lr_lo, 2 * lr_hi

    if m >= 0:
        lo_res, hi_res = m * log2_lo + logr_lo, m * log2_hi + logr_hi
    else:
        lo_res, hi_res = m * log2_hi + logr_lo, m * log2_lo + logr_hi
    return (round_down_q(lo_res, 10**14), round_up_q(hi_res, 10**14))


def exp_interval(x: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Rigorous exact-Q interval [lo, hi] for exp(x) via argument halving and Taylor series."""
    k_halve = 0
    y = x
    while abs(y) > Fraction(1, 2):
        y /= 2
        k_halve += 1
    assert abs(y) < 1
    s = Fraction(0, 1)
    term = Fraction(1, 1)
    for n in range(terms):
        s += term
        term = term * y / (n + 1)
    ay = abs(y)
    err = abs(term) / (Fraction(1, 1) - ay / (terms + 1))
    lo, hi = s - err, s + err
    assert lo > 0
    for _ in range(k_halve):
        lo, hi = lo * lo, hi * hi
    return (lo, hi)


def round_down_q(x: Fraction, prec: int = 10**14) -> Fraction:
    """Exact-Q outward-down rounding to denominator prec: result <= x."""
    return Fraction((x.numerator * prec) // x.denominator, prec)


def round_up_q(x: Fraction, prec: int = 10**14) -> Fraction:
    """Exact-Q outward-up rounding to denominator prec: result >= x."""
    num = x.numerator * prec
    den = x.denominator
    q, r = divmod(num, den)
    return Fraction(q + (1 if r > 0 else 0), prec)


def sqrt_interval(x: Fraction, prec: int = 10**14) -> tuple[Fraction, Fraction]:
    """Fast exact-Q sqrt interval using integer math.isqrt-free exact integer sqrt
    on scaled integers (bit-length bounded at prec, certified by exact squaring)."""
    assert x > 0
    # Compute floor(sqrt(x * prec^2)) = floor(sqrt(num * prec^2 // den)) via integer Newton!
    # We want integer k such that (k / prec)^2 <= x <= ((k + 1) / prec)^2,
    # i.e., k^2 * den <= num * prec^2 < (k + 1)^2 * den!
    target = (x.numerator * prec * prec) // x.denominator
    if target == 0:
        lo = Fraction(0, 1)
        hi = Fraction(1, prec)
        assert lo * lo <= x <= hi * hi
        return (lo, hi)
    # Exact integer square root via Newton
    k = 1 << ((target.bit_length() + 1) // 2)
    while True:
        kn = (k + target // k) // 2
        if kn >= k:
            break
        k = kn
    # Adjust k so k^2 * den <= num * prec^2 < (k+1)^2 * den
    scaled_num = x.numerator * prec * prec
    den = x.denominator
    while (k + 1) * (k + 1) * den <= scaled_num:
        k += 1
    while k * k * den > scaled_num:
        k -= 1
    lo = Fraction(k, prec)
    hi = Fraction(k + 1, prec)
    assert lo * lo <= x <= hi * hi
    return (lo, hi)


def eighth_root_interval(x: Fraction) -> tuple[Fraction, Fraction]:
    """Exact-Q 8th root via three nested certified square roots (fast, bounded denominators)."""
    a_lo, a_hi = sqrt_interval(x, prec=10**14)
    b_lo = sqrt_interval(a_lo, prec=10**14)[0]
    b_hi = sqrt_interval(a_hi, prec=10**14)[1]
    c_lo = sqrt_interval(b_lo, prec=10**14)[0]
    c_hi = sqrt_interval(b_hi, prec=10**14)[1]
    assert c_lo ** 8 <= x <= c_hi ** 8
    return (c_lo, c_hi)


def certify_kappa_neg_inf_p2() -> None:
    """Certify M_2(U + c W) > M_2(U) + M_2(c W) = 2 + 6c at c = 1/20, kappa = -infty.

    Exact formula (Theorem 2):
      M_2(U + c W) = 8(c + 1) / (2c^2 + 6c + 4 - c(c + 2)^2 * log(1 + 2/c)).
    At c = 1/20: 1 + 2/c = 41, M_2(U) + M_2(cW) = 23/10.
    """
    c = Fraction(1, 20)
    num = 8 * (c + 1)
    poly = 2 * c * c + 6 * c + 4
    coeff = c * (c + 2) * (c + 2)
    log41_lo, log41_hi = log_interval(Fraction(41, 1), terms=24)
    denom_hi = poly - coeff * log41_lo
    denom_lo = poly - coeff * log41_hi
    assert denom_lo > 0
    M2_lo = num / denom_hi
    M2_hi = num / denom_lo
    rhs = Fraction(2, 1) + 6 * c
    ratio_lo = M2_lo / rhs
    assert M2_lo > rhs, f"Failed witness: {M2_lo} <= {rhs}"
    assert ratio_lo > Fraction(10361, 10000), f"Ratio margin too small: {ratio_lo}"
    print(
        f"[CERT 1 PASS] kappa=-inf, p=2, c=1/20: "
        f"M2 in [{M2_lo.numerator * 10**6 // M2_lo.denominator}e-6, "
        f"{M2_hi.numerator * 10**6 // M2_hi.denominator}e-6] > 23/10, "
        f"ratio > 1.0361"
    )


def certify_p2_cubic_threshold() -> None:
    """Certify P(g) = 2g^3 - 2g^2 - 7g + 5 has unique root g_* in (0.67196, 0.67197)
    and direct coordinate witness R_2(4/5) = 275/168 > 1."""
    def P(g: Fraction) -> Fraction:
        return 2 * g**3 - 2 * g**2 - 7 * g + 5

    g_lo = Fraction(67196, 100000)
    g_hi = Fraction(67197, 100000)
    assert P(g_lo) > 0
    assert P(g_hi) < 0
    beta_lo = 1 + Fraction(1, 1) / g_hi
    beta_hi = 1 + Fraction(1, 1) / g_lo
    assert beta_lo > Fraction(248816, 100000)
    assert beta_hi < Fraction(248819, 100000)
    g_wit = Fraction(4, 5)
    R2_wit = (3 - g_wit) / (2 * (1 - g_wit) * (4 - g_wit * g_wit))
    assert R2_wit == Fraction(275, 168)
    assert R2_wit > 1
    print("[CERT 2 PASS] p=2 cubic threshold g_* in (0.67196, 0.67197), R_2(4/5) = 275/168 > 1")


def M2_kappa_neg2_rational(u: Fraction) -> tuple[Fraction, Fraction]:
    """For kappa = -2 (alpha = 3/2), parameterize t = 2 u^2 / (1 - u^2), u in (0, 1).
    Then sqrt(t / (t + 2)) = u is rational, so M_2(U + t W) is an exact rational number."""
    assert 0 < u < 1
    t = 2 * u * u / (1 - u * u)
    S2 = (
        Fraction(1, 1)
        - Fraction(7, 4) * t
        + 2 * t * u
        + (t * t * u) / (2 * (t + 1) * (t + 1))
        - (t * t * (t + 1) * u) / 2
        + (t * t * t) / 2
    )
    assert S2 > 0
    return (t, Fraction(2, 1) / S2)


def certify_kappa_neg2_p2_pure_rational() -> None:
    """Certify pure-rational triangle-inequality violation at kappa = -2, p = 2:
    t1 = 2/99 (u1 = 1/10), t2 = 1/24 (u2 = 1/7), lam = 16/33.
    For U~ = (17/33) U, V~ = (16/33)(U + (1/24) W), M_2(U~ + V~) > M_2(U~) + M_2(V~) in exact Q."""
    t1, m1 = M2_kappa_neg2_rational(Fraction(1, 10))
    t2, m2 = M2_kappa_neg2_rational(Fraction(1, 7))
    assert t1 == Fraction(2, 99)
    assert t2 == Fraction(1, 24)
    lam = t1 / t2
    assert lam == Fraction(16, 33)
    rhs = (1 - lam) * Fraction(2, 1) + lam * m2
    deficit = m1 - rhs
    assert deficit > Fraction(16, 10000), f"Deficit too small: {deficit}"
    print(
        f"[CERT 3 PASS] PURE-Q witness kappa=-2, p=2: t1=2/99, t2=1/24, "
        f"M2(U~+V~) - (M2(U~)+M2(V~)) = {deficit.numerator * 10**6 // deficit.denominator}e-6 > 0.0016"
    )


def phi_interval(v_lo: Fraction, v_hi: Fraction, log_terms: int = 12) -> tuple[Fraction, Fraction]:
    """Exact-Q interval for phi(v) = -v log(v) on [v_lo, v_hi] subset [0, 1].
    phi is strictly increasing on [0, 1/e] and strictly decreasing on [1/e, 1],
    with maximum 1/e in (3678/10000, 3679/10000)."""
    assert 0 <= v_lo <= v_hi <= 1

    def phi_pt(v: Fraction) -> tuple[Fraction, Fraction]:
        if v == 0 or v == 1:
            return (Fraction(0, 1), Fraction(0, 1))
        l_lo, l_hi = log_interval(v, terms=log_terms)
        return (-v * l_hi, -v * l_lo)

    a_lo, a_hi = phi_pt(v_lo)
    b_lo, b_hi = phi_pt(v_hi)
    lo = min(a_lo, b_lo)
    hi = max(a_hi, b_hi)
    inv_e_lo = Fraction(3678, 10000)
    inv_e_hi = Fraction(3679, 10000)
    if v_lo <= inv_e_hi and v_hi >= inv_e_lo:
        hi = max(hi, inv_e_hi)
    return (round_down_q(lo, 10**14), round_up_q(hi, 10**14))


def dyadic_segments_in(t: Fraction, m_core: int, m_outer: int) -> list[tuple[Fraction, Fraction, int]]:
    """Build dyadic graded partition of [0, 1] concentrated near x = 1."""
    pts = [Fraction(1, 1)]
    step = t
    while 1 - step > 0:
        pts.append(1 - step)
        step *= 2
    pts.append(Fraction(0, 1))
    pts.reverse()
    segs = []
    for i in range(len(pts) - 1):
        # Innermost 2 intervals near x=1 get m_core, outer dyadic intervals get m_outer
        m = m_core if i >= len(pts) - 3 else m_outer
        segs.append((pts[i], pts[i + 1], m))
    return segs


def dyadic_segments_out(t: Fraction, X_cut: Fraction, m_core: int, m_outer: int) -> list[tuple[Fraction, Fraction, int]]:
    """Build dyadic graded partition of [1, X_cut] concentrated near x = 1."""
    pts = [Fraction(1, 1)]
    step = t
    while 1 + step < X_cut:
        pts.append(1 + step)
        step *= 2
    pts.append(X_cut)
    segs = []
    for i in range(len(pts) - 1):
        m = m_core if i < 2 else m_outer
        segs.append((pts[i], pts[i + 1], m))
    return segs


def phi_pt_interval(v: Fraction, log_terms: int = 14) -> tuple[Fraction, Fraction]:
    """Exact-Q interval for phi(v) = -v log(v) at a single point v in [0, 1]."""
    assert 0 <= v <= 1
    if v == 0 or v == 1:
        return (Fraction(0, 1), Fraction(0, 1))
    l_lo, l_hi = log_interval(v, terms=log_terms)
    return (round_down_q(-v * l_hi, 10**14), round_up_q(-v * l_lo, 10**14))


def jensen_secant_phi_cell(
    v1_lo: Fraction,
    v1_hi: Fraction,
    v0_lo: Fraction,
    v0_hi: Fraction,
    vavg_lo: Fraction,
    vavg_hi: Fraction,
    log_terms: int = 12,
) -> tuple[Fraction, Fraction]:
    """O(h^2) exact-Q enclosure of (1/h) * int_{x0}^{x1} phi(v(x)) dx using concavity of phi(v) = -v log v.

    Requires 0 <= v1 <= v(x) <= v0 <= 1 on [x0, x1] and v_avg = (1/h) int_{x0}^{x1} v(x) dx in [vavg_lo, vavg_hi]:
      - Upper bound (Jensen's inequality for concave phi):
          (1/h) int phi(v(x)) dx <= phi(v_avg) <= max_{u in [vavg_lo, vavg_hi]} phi(u).
      - Lower bound (secant chord of concave phi on [v1, v0]):
          phi(v) >= ((v0 - v)/(v0 - v1)) phi(v1) + ((v - v1)/(v0 - v1)) phi(v0),
        and integrating over [x0, x1] gives:
          (1/h) int phi(v(x)) dx >= lam_0 * phi(v0) + (1 - lam_0) * phi(v1),
        where lam_0 = (v_avg - v1) / (v0 - v1) in [0, 1]!
    """
    # Upper bound via Jensen on [vavg_lo, vavg_hi]
    _, hi = phi_interval(max(Fraction(0, 1), vavg_lo), min(Fraction(1, 1), vavg_hi), log_terms=log_terms)

    # Lower bound via secant chord on outer bracket [v1_lo, v0_hi] (since phi is concave,
    # widening the chord interval [v1, v0] to [v1_lo, v0_hi] only LOWERS the chord!)
    a = max(Fraction(0, 1), v1_lo)
    b = min(Fraction(1, 1), v0_hi)
    if b <= a:
        lo = phi_pt_interval(a, log_terms=log_terms)[0]
        return (lo, hi)
    pa_lo, _ = phi_pt_interval(a, log_terms=log_terms)
    pb_lo, _ = phi_pt_interval(b, log_terms=log_terms)
    # Convex combination weight lam = (v_avg - a) / (b - a) in [lam_lo, lam_hi] subset [0, 1]
    lam_lo = max(Fraction(0, 1), min(Fraction(1, 1), (vavg_lo - a) / (b - a)))
    lam_hi = max(Fraction(0, 1), min(Fraction(1, 1), (vavg_hi - a) / (b - a)))
    # Minimum of (1 - lam) * pa_lo + lam * pb_lo over lam in [lam_lo, lam_hi] is attained at an endpoint!
    c1 = (1 - lam_lo) * pa_lo + lam_lo * pb_lo
    c2 = (1 - lam_hi) * pa_lo + lam_hi * pb_lo
    lo = min(c1, c2)
    return (round_down_q(lo, 10**14), round_up_q(hi, 10**14))


def h1_excess_interval_alpha2(
    t: Fraction, m_core: int = 50, m_outer: int = 25, X_cut: Fraction = Fraction(80, 1)
) -> tuple[Fraction, Fraction]:
    """O(h^2) rigorous exact-Q interval for h_1(U + t W) - log(2) at alpha = 2 (kappa = -1)
    using Jensen-secant concavity enclosure and exact antiderivative of F(w) = 1/(2(1+w)^2)."""
    assert 0 < t <= Fraction(1, 10) and X_cut >= 2

    def F(w: Fraction) -> Fraction:
        return Fraction(1, 2) / ((1 + w) * (1 + w))

    # Exact antiderivative of F(w) = 1/(2(1+w)^2) is G(w) = -1/(2(1+w)), so
    # int_a^b F((c + s*x)/t) dx = (t/s) * [G((c + s*b)/t) - G((c + s*a)/t)] for s in {+1, -1}!
    def int_F_lin(a: Fraction, b: Fraction, c: Fraction, s: int) -> Fraction:
        w_a = (c + s * a) / t
        w_b = (c + s * b) / t
        G_a = -Fraction(1, 2) / (1 + w_a)
        G_b = -Fraction(1, 2) / (1 + w_b)
        return (t / s) * (G_b - G_a)

    def v_in(x: Fraction) -> Fraction:
        return Fraction(1, 1) - F((1 - x) / t) - F((1 + x) / t)

    def v_out(x: Fraction) -> Fraction:
        return F((x - 1) / t) - F((x + 1) / t)

    lo_tot = Fraction(0, 1)
    hi_tot = Fraction(0, 1)

    for a, b, m in dyadic_segments_in(t, m_core, m_outer):
        h = (b - a) / m
        for i in range(m):
            x0 = a + i * h
            x1 = x0 + h
            v0 = v_in(x0)
            v1 = v_in(x1)
            vavg = Fraction(1, 1) - (int_F_lin(x0, x1, Fraction(1, 1), -1) + int_F_lin(x0, x1, Fraction(1, 1), 1)) / h
            p_lo, p_hi = jensen_secant_phi_cell(v1, v1, v0, v0, vavg, vavg, log_terms=12)
            lo_tot += h * p_lo
            hi_tot += h * p_hi

    for a, b, m in dyadic_segments_out(t, X_cut, m_core, m_outer):
        h = (b - a) / m
        for i in range(m):
            x0 = a + i * h
            x1 = x0 + h
            v0 = v_out(x0)
            v1 = v_out(x1)
            vavg = (int_F_lin(x0, x1, Fraction(-1, 1), 1) - int_F_lin(x0, x1, Fraction(1, 1), 1)) / h
            p_lo, p_hi = jensen_secant_phi_cell(v1, v1, v0, v0, vavg, vavg, log_terms=12)
            lo_tot += h * p_lo
            hi_tot += h * p_hi

    u0 = X_cut - 1
    assert 2 * t * t / (u0 ** 3) < Fraction(1, 3)
    _, lu_hi = log_interval(u0, terms=12)
    l2t2_lo, _ = log_interval(2 * t * t, terms=12)
    tail_hi = (t * t / (u0 * u0)) * (3 * lu_hi + Fraction(3, 2) - l2t2_lo)
    assert tail_hi > 0
    hi_tot += tail_hi
    return (round_down_q(lo_tot, 10**14), round_up_q(hi_tot, 10**14))


def certify_kappa_neg1_shannon() -> None:
    """Certify strict triangle-inequality violation at kappa = -1 (alpha = 2), p = 1, t = 1/50."""
    t = Fraction(1, 50)
    h1_lo, h1_hi = h1_excess_interval_alpha2(t, m_core=50, m_outer=25, X_cut=Fraction(80, 1))
    h2_lo, h2_hi = h1_excess_interval_alpha2(2 * t, m_core=50, m_outer=25, X_cut=Fraction(80, 1))
    M1_lo, M1_hi = 2 * exp_interval(h1_lo, terms=18)[0], 2 * exp_interval(h1_hi, terms=18)[1]
    M2_lo, M2_hi = 2 * exp_interval(h2_lo, terms=18)[0], 2 * exp_interval(h2_hi, terms=18)[1]
    deficit_lo = 2 * M1_lo - Fraction(2, 1) - M2_hi
    deficit_hi = 2 * M1_hi - Fraction(2, 1) - M2_lo
    assert deficit_lo > 0, f"Shannon kappa=-1 failed: deficit_lo={deficit_lo}"
    print(
        f"[CERT 4 PASS] Shannon p=1, kappa=-1 (alpha=2), t=1/50: "
        f"2*M1(t)-2-M1(2t) in [{deficit_lo.numerator * 10**6 // deficit_lo.denominator}e-6, "
        f"{deficit_hi.numerator * 10**6 // deficit_hi.denominator}e-6] > 0"
    )


def h1_excess_interval_alpha17_8(
    t: Fraction, m_core: int = 80, m_outer: int = 35, X_cut: Fraction = Fraction(100, 1)
) -> tuple[Fraction, Fraction]:
    """O(h^2) rigorous exact-Q interval for h_1(U + t W) - log(2) at alpha = 17/8 = 2.125
    (beta = 25/8, kappa = -8/9 > -1, finite variance E[W^2] = 128/9)."""
    assert 0 < t <= Fraction(1, 10) and X_cut >= 2

    def F_iv(w: Fraction) -> tuple[Fraction, Fraction]:
        u = 1 + w
        r_lo, r_hi = eighth_root_interval(u)
        u2 = u * u
        return (Fraction(1, 2) / (u2 * r_hi), Fraction(1, 2) / (u2 * r_lo))

    # Exact antiderivative of F(w) = (1/2) (1 + w)^{-17/8} is G(w) = -(4/9) (1 + w)^{-9/8}!
    def G_iv(w: Fraction) -> tuple[Fraction, Fraction]:
        u = 1 + w
        r_lo, r_hi = eighth_root_interval(u)
        return (-Fraction(4, 9) / (u * r_lo), -Fraction(4, 9) / (u * r_hi))

    def int_F_lin_iv(a: Fraction, b: Fraction, c: Fraction, s: int) -> tuple[Fraction, Fraction]:
        w_a = (c + s * a) / t
        w_b = (c + s * b) / t
        ga_lo, ga_hi = G_iv(w_a)
        gb_lo, gb_hi = G_iv(w_b)
        if s > 0:
            return ((t / s) * (gb_lo - ga_hi), (t / s) * (gb_hi - ga_lo))
        return ((t / (-s)) * (ga_lo - gb_hi), (t / (-s)) * (ga_hi - gb_lo))

    def v_in_iv(x: Fraction) -> tuple[Fraction, Fraction]:
        a_lo, a_hi = F_iv((1 - x) / t)
        b_lo, b_hi = F_iv((1 + x) / t)
        return (Fraction(1, 1) - a_hi - b_hi, Fraction(1, 1) - a_lo - b_lo)

    def v_out_iv(x: Fraction) -> tuple[Fraction, Fraction]:
        a_lo, a_hi = F_iv((x - 1) / t)
        b_lo, b_hi = F_iv((x + 1) / t)
        return (max(Fraction(0, 1), a_lo - b_hi), a_hi - b_lo)

    lo_tot = Fraction(0, 1)
    hi_tot = Fraction(0, 1)

    for a, b, m in dyadic_segments_in(t, m_core, m_outer):
        h = (b - a) / m
        for i in range(m):
            x0 = a + i * h
            x1 = x0 + h
            v0_lo, v0_hi = v_in_iv(x0)
            v1_lo, v1_hi = v_in_iv(x1)
            i1_lo, i1_hi = int_F_lin_iv(x0, x1, Fraction(1, 1), -1)
            i2_lo, i2_hi = int_F_lin_iv(x0, x1, Fraction(1, 1), 1)
            vavg_lo = Fraction(1, 1) - (i1_hi + i2_hi) / h
            vavg_hi = Fraction(1, 1) - (i1_lo + i2_lo) / h
            p_lo, p_hi = jensen_secant_phi_cell(v1_lo, v1_hi, v0_lo, v0_hi, vavg_lo, vavg_hi, log_terms=12)
            lo_tot += h * p_lo
            hi_tot += h * p_hi

    for a, b, m in dyadic_segments_out(t, X_cut, m_core, m_outer):
        h = (b - a) / m
        for i in range(m):
            x0 = a + i * h
            x1 = x0 + h
            v0_lo, v0_hi = v_out_iv(x0)
            v1_lo, v1_hi = v_out_iv(x1)
            i1_lo, i1_hi = int_F_lin_iv(x0, x1, Fraction(-1, 1), 1)
            i2_lo, i2_hi = int_F_lin_iv(x0, x1, Fraction(1, 1), 1)
            vavg_lo = max(Fraction(0, 1), (i1_lo - i2_hi) / h)
            vavg_hi = (i1_hi - i2_lo) / h
            p_lo, p_hi = jensen_secant_phi_cell(v1_lo, v1_hi, v0_lo, v0_hi, vavg_lo, vavg_hi, log_terms=12)
            lo_tot += h * p_lo
            hi_tot += h * p_hi

    u0 = X_cut - 1
    C_tail = Fraction(17, 8) * t * t
    assert C_tail / (u0 ** 3) < Fraction(1, 3)
    _, lu_hi = log_interval(u0, terms=12)
    lC_lo, _ = log_interval(C_tail, terms=12)
    tail_hi = (C_tail / (2 * u0 * u0)) * (3 * lu_hi + Fraction(3, 2) - lC_lo)
    assert tail_hi > 0
    hi_tot += tail_hi
    return (round_down_q(lo_tot, 10**14), round_up_q(hi_tot, 10**14))


def certify_finite_variance_shannon() -> None:
    """Certify strict triangle-inequality violation BEYOND finite variance at
    kappa = -8/9 > -1 (alpha = 17/8, beta = 25/8, E[W^2] = 128/9)."""
    t = Fraction(1, 100)
    h1_lo, h1_hi = h1_excess_interval_alpha17_8(t, m_core=80, m_outer=35, X_cut=Fraction(100, 1))
    h2_lo, h2_hi = h1_excess_interval_alpha17_8(2 * t, m_core=80, m_outer=35, X_cut=Fraction(100, 1))
    M1_lo, M1_hi = 2 * exp_interval(h1_lo, terms=18)[0], 2 * exp_interval(h1_hi, terms=18)[1]
    M2_lo, M2_hi = 2 * exp_interval(h2_lo, terms=18)[0], 2 * exp_interval(h2_hi, terms=18)[1]
    deficit_lo = 2 * M1_lo - Fraction(2, 1) - M2_hi
    deficit_hi = 2 * M1_hi - Fraction(2, 1) - M2_lo
    assert deficit_lo > 0, f"Finite-variance Shannon failed: deficit_lo={deficit_lo}"
    print(
        f"[CERT 5 PASS] FINITE-VARIANCE Shannon p=1, kappa=-8/9 (alpha=17/8, E[W^2]=128/9), t=1/100: "
        f"2*M1(t)-2-M1(2t) in [{deficit_lo.numerator * 10**7 // deficit_lo.denominator}e-7, "
        f"{deficit_hi.numerator * 10**7 // deficit_hi.denominator}e-7] > 0"
    )


def certify_sub_shannon_p_half() -> None:
    """Certify M_{1/2}(U + t W) > M_{1/2}(U) + M_{1/2}(t W) at p = 1/2, kappa = -2 (alpha = 3/2), t = 1/50."""
    t = Fraction(1, 50)
    rhs = Fraction(2, 1) + t * Fraction(48, 1)  # 74/25

    def F_iv(w: Fraction) -> tuple[Fraction, Fraction]:
        u = 1 + w
        r_lo, r_hi = sqrt_interval(u, prec=10**14)
        return (Fraction(1, 2) / (u * r_hi), Fraction(1, 2) / (u * r_lo))

    def v_in_lo(x: Fraction) -> Fraction:
        return Fraction(1, 1) - F_iv((1 - x) / t)[1] - F_iv((1 + x) / t)[1]

    def v_out_lo(x: Fraction) -> Fraction:
        return max(Fraction(0, 1), F_iv((x - 1) / t)[0] - F_iv((x + 1) / t)[1])

    I_lo = Fraction(0, 1)
    for a, b, m in [(Fraction(0, 1), Fraction(1, 1), 60)] + dyadic_segments_out(t, Fraction(2000, 1), 30, 15):
        h = (b - a) / m
        for i in range(m):
            x1 = a + (i + 1) * h
            vl = v_in_lo(x1) if b <= 1 else v_out_lo(x1)
            if vl > 0:
                I_lo += h * sqrt_interval(vl, prec=10**14)[0]
    M_lo = 2 * I_lo * I_lo
    assert M_lo > rhs, f"p=1/2 witness failed: {M_lo} <= {rhs}"
    ratio_lo = M_lo / rhs
    assert ratio_lo > Fraction(105, 100)
    print(
        f"[CERT 6 PASS] Sub-Shannon p=1/2, kappa=-2 (alpha=3/2), t=1/50: "
        f"M_{{1/2}}(U+tW) >= {M_lo.numerator * 10**5 // M_lo.denominator}e-5 > 74/25 "
        f"(ratio > {ratio_lo.numerator * 10**4 // ratio_lo.denominator}e-4)"
    )


def certify_dimensional_and_quasinorm() -> None:
    """Verify Borell s-concavity reduction identity across d = 2..20 and Theorem 4 constants."""
    kappas = [Fraction(-4, 1), Fraction(-2, 1), Fraction(-1, 1), Fraction(-8, 9), Fraction(-1, 2)]
    for d in range(2, 21):
        for kap in kappas:
            beta_d = Fraction(d, 1) - Fraction(1, 1) / kap
            s_d = -Fraction(1, 1) / beta_d
            assert s_d == kap / (Fraction(1, 1) - d * kap)
            alpha = beta_d - (d - 1)
            assert alpha == Fraction(1, 1) - Fraction(1, 1) / kap
            assert beta_d > d - 1
    assert (2 - Fraction(-2, 1)) == Fraction(4, 1)
    e2_lo, e2_hi = exp_interval(Fraction(2, 1), terms=24)
    assert Fraction(738, 100) < e2_lo < e2_hi < Fraction(740, 100)
    print("[CERT 7 PASS] Dimensional Borell reduction (d=2..20) & Theorem 4 constants verified")


def main() -> None:
    certify_kappa_neg_inf_p2()
    certify_p2_cubic_threshold()
    certify_kappa_neg2_p2_pure_rational()
    certify_kappa_neg1_shannon()
    certify_finite_variance_shannon()
    certify_sub_shannon_p_half()
    certify_dimensional_and_quasinorm()
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
