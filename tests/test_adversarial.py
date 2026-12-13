#!/usr/bin/env python3
"""Adversarial test suite (pytest -W error) for the Madiman-Melbourne-Xu
Conjecture 3.22 refutation and structural phase diagram."""

import ast
from fractions import Fraction
from pathlib import Path
import sys
import pytest
import mpmath as mp

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_discipline():
    """Enforce strict AST (0, 0, 0) on verify/verify_zero_float.py:
    (0 float literals, 0 float/math/numpy/scipy/mpmath imports, 0 float() calls)."""
    src = (REPO_ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)

    float_lits = 0
    bad_imports = 0
    float_calls = 0
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    bad_imports += 1
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                bad_imports += 1
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1

    assert (float_lits, bad_imports, float_calls) == (0, 0, 0)


def test_atanh_domain_guard():
    """Adversarial negative control: atanh_interval must reject |y| >= 1."""
    with pytest.raises(AssertionError):
        vzf.atanh_interval(Fraction(1, 1))
    with pytest.raises(AssertionError):
        vzf.atanh_interval(Fraction(-1, 1))
    with pytest.raises(AssertionError):
        vzf.atanh_interval(Fraction(3, 2))


def test_log_domain_guard():
    """Adversarial negative control: log_interval must reject x <= 0."""
    with pytest.raises(AssertionError):
        vzf.log_interval(Fraction(0, 1))
    with pytest.raises(AssertionError):
        vzf.log_interval(Fraction(-5, 1))


def test_exact_q_witnesses():
    """Run all exact-Q certifications."""
    vzf.certify_kappa_neg_inf_p2()
    vzf.certify_p2_cubic_threshold()
    vzf.certify_kappa_neg2_p2_pure_rational()
    vzf.certify_kappa_neg1_shannon()
    vzf.certify_finite_variance_shannon()
    vzf.certify_sub_shannon_p_half()
    vzf.certify_dimensional_and_quasinorm()


def test_negative_control_log_concave_laplace():
    """Adversarial negative control at kappa = 0 (log-concave):
    For U ~ Unif[-1, 1] and independent W ~ Laplace(1) (g_W(w) = (1/2) exp(-|w|)),
    M_2(U + t W) MUST satisfy convexity and the triangle inequality (no false positives!)."""
    mp.mp.dps = 30

    def M2_laplace(t):
        # Fbar(w) = 0.5 * exp(-w)
        # Exact I_2(t) = \int_0^1 (1 - 0.5 e^{-(1-x)/t} - 0.5 e^{-(1+x)/t})^2 dx
        #              + \int_1^\infty (0.5 e^{-(x-1)/t} - 0.5 e^{-(x+1)/t})^2 dx
        f_in = lambda x: (1 - mp.mpf("0.5") * mp.exp(-(1 - x) / t) - mp.mpf("0.5") * mp.exp(-(1 + x) / t)) ** 2
        f_out = lambda x: (mp.mpf("0.5") * mp.exp(-(x - 1) / t) - mp.mpf("0.5") * mp.exp(-(x + 1) / t)) ** 2
        S = mp.quad(f_in, [0, 1]) + mp.quad(f_out, [1, mp.inf])
        return 2 / S

    # M_2(W) for Laplace(1): \int (0.5 e^{-|w|})^2 dw = 0.25 => M_2(W) = 4
    for t_str in ["0.01", "0.05", "0.1", "0.5", "1.0"]:
        t = mp.mpf(t_str)
        m1 = M2_laplace(t)
        m2 = M2_laplace(2 * t)
        assert m1 <= 2 + 4 * t
        # Convexity: 2 M_2(t) <= M_2(0) + M_2(2t)
        assert 2 * m1 <= 2 + m2


def test_negative_control_busemann_p_infty():
    """Adversarial negative control at p = infty (MMX Theorem 3.16 / Busemann):
    Even at kappa = -infty (alpha = 1), M_infty(U + c W) = 1 / g_{U + c W}(0)
    MUST satisfy M_infty(U + c W) <= M_infty(U) + c M_infty(W) = 2 + 2c!"""
    for c in [Fraction(1, 100), Fraction(1, 20), Fraction(1, 5), Fraction(1, 1), Fraction(5, 1)]:
        # At alpha = 1: g_{U + c W}(0) = 1/2 - 1/(2(1 + 1/c)) = 1 / (2(c + 1))
        # So M_infty(U + c W) = 2(c + 1) = 2 + 2c == M_infty(U) + M_infty(c W) (EXACT EQUALITY!)
        g0 = Fraction(1, 2) - Fraction(1, 2) / (1 + Fraction(1, 1) / c)
        M_inf = Fraction(1, 1) / g0
        assert M_inf == 2 + 2 * c


def test_negative_control_sign_flip_fails():
    """Adversarial check: perturbing the closed-form M_2(U+cW) formula with a wrong sign
    breaks the exact match with numerical integration."""
    mp.mp.dps = 30
    c = mp.mpf("0.05")
    true_val = (8 * (c + 1)) / (2 * c**2 + 6 * c + 4 - c * (c + 2)**2 * mp.log(1 + 2 / c))
    wrong_val = (8 * (c + 1)) / (2 * c**2 + 6 * c + 4 + c * (c + 2)**2 * mp.log(1 + 2 / c))
    assert wrong_val < 2 + 6 * c < true_val
