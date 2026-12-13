# Refutation and Sharp Structural Phase Diagram of the Madiman-Melbourne-Xu Renyi Entropy Norm Conjecture

This repository accompanies the paper *"Refutation and Sharp Structural Phase Diagram of the Madiman-Melbourne-Xu Renyi Entropy Norm Conjecture for kappa-Concave Random Vectors"*, which refutes Conjecture 3.22 of Madiman, Melbourne, and Xu (2017, IMA Vol. 161, arXiv:1604.04225) in every dimension $d \ge 2$ and every finite Renyi order $p \in [1, \infty)$ across $\kappa \in [-\infty, -1)$ (and into the finite-variance regime at $\kappa = -8/9$ for Shannon entropy $p = 1$, plus all $\kappa < 0$ for sub-Shannon orders $p \in (0, 1)$), while proving complementary universal quasi-norm bounds for $\kappa \in (-\infty, 0)$ and the complete norm theorem for 2D symmetric convex bodies ($\kappa = 1/2$) across all $p \in [1, \infty]$.

## Verification Layers

1. **Zero-float exact-Q interval verifier (`verify/verify_zero_float.py`)**: Strict AST `(0, 0, 0)` (zero floating-point literals, zero `float()` calls, zero `math`/`numpy`/`scipy`/`mpmath` imports). Run with `python3 verify/verify_zero_float.py`.
2. **50-digit high-precision verification (`verify/hp_check.py`)**: `mpmath` at 50 decimal digits (`HP_ALL_PASS`). Run with `python3 verify/hp_check.py`.
3. **Adversarial test suite (`tests/test_adversarial.py`)**: `pytest -W error -v tests/test_adversarial.py`, enforcing AST `(0, 0, 0)`, domain guards, and negative controls.
4. **Lean 4.36.0 `Init`-only formalization (`lean/MMXRefutation.lean`, `lean/AuditAxioms.lean`)**: Zero Mathlib, `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly contained in `{propext, Quot.sound}`. Run inside `lean/`: `lake build MMXRefutation && lake env lean -DwarningAsError=true AuditAxioms.lean`.
5. **Manuscript (`paper/main.tex`)**: Self-contained proofs of Theorems 1 to 5 and full documentation of all verified inequalities and margins.
