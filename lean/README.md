# Lean 4.37.0 Companion Library

**Author:** James Kurz ([james.kurz@gmail.com](mailto:james.kurz@gmail.com), [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.
**Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`.

This directory contains a standalone, kernel-verified Lean 4.37.0 companion library for *Exact Unit-Step Pair Correlations in High Dimension and Fractional Clique Decompositions from Small Overlaps*. It proves **61 public theorems** across two `module`-headed libraries (`RealizabilityUniformAndFPS.lean` and `HammingBallAndCayley.lean`), with 100% axiom and signature auditing in `Audit.lean`.

## What is formalized

1. **`RealizabilityUniformAndFPS.lean` (35 theorems):**
   - Exact definitions and optimization for Lemma 9.1 and Theorem 3: $\mu = (7\sqrt{7} - 10)/27$, $t_* = (\sqrt{7} - 1)/3$, $c_1 = (\sqrt{1 + \mu} - 1)/\mu$, exact cubic factorization proving $t_*$ uniquely maximizes $\phi(t) = (1 - t)(t + t^2/2)$ on $[0, 1]$, positivity of the leading coupled-scheme margin $1 - 2c - \theta c^2 \phi(t) \ge 1 - 2c - \mu c^2 > 0$, exact rational bracket $0.465770 < c_1 < 0.465771$, and strict KLS improvement $c_1 > e^{-1}$ with $c_1 e > 1.266$.
   - Complete zero-Monte-Carlo analytic comparison with the Fernandez-Procacci-Scoppola sufficient bound for all $d \ge 4$ (Section 9.3): strict anti-monotonicity of $A_d(\pi/3)/A_d(\pi/2)$ in $d$, exact evaluations $A_5(\pi/3) = 53/480$, $A_5(\pi/2) = 8/15$, $g_2(5) = 353/512$, and $(1 + \sqrt{353/256})^{-1} < 0.460 < c_1$ for all $d \ge 5$; exact evaluations $A_4(\pi/3) = \pi/8 - 9\sqrt{3}/64$, $A_4(\pi/2) = 3\pi/16$, $g_2(4) = 9\sqrt{3}/(8\pi) > 0.62$, inclusion-exclusion lower bound $g_3 \ge 1 - 3\varepsilon_4 + 2\varepsilon_4^2 > 0.1488$, and exact completing-the-square inequality $1 + 1/u + 0.31 u + 0.0248 u^2 > 2.184$ for all $u > 0$, yielding $c_{\mathrm{FPS}}(4) < 0.458 < c_1$.

2. **`HammingBallAndCayley.lean` (26 theorems):**
   - Full coordinatewise-tilting overlap proof of Corollary 2.1 on $\mathbb{F}_2^m$ (Section 7.4): exact Hamming ball volume, coordinatewise tilting sum $\sum_{y \in \mathbb{F}_2^m} p^{|y|} = (1 + p)^m$, binomial mode lower bound $D p^R \ge (1 + p)^m / (m + 1)$, exact intersection coordinate factorization, pointwise overlap bound $I(x) \le (m + 1)\alpha^{|x|}$, exterior and core overlap bounds $\eta_{\mathrm{ext}} \le (m + 1)\alpha^{R + 1}$ and $\eta_{\mathrm{core}} \le (m + 1)^2 (1 - \theta(1 - \alpha))^m$, strict positivity $\gamma_0(\rho) > 0$, and strict weighted AM-GM $\alpha_\rho^\rho < 1 - \rho(1 - \alpha_\rho)$ for all $\rho \in (0, 1/2)$.
   - Exact Proposition 1.1(a) finite spectral upper bound $n \le 1 + (U - 1)/\widehat{B}(\chi)$ on any finite abelian group $\Gamma$, plus $n \le U$ whenever a nontrivial character equals $1$ on $B$.
   - Exact Section 10.1 $C_5$ blow-up forbidden set in $\mathbb{Z}_m \times \mathbb{Z}_5$: $D = 2m + 1$, $\eta_{\mathrm{core}} = (6m + 1)/(2m + 1)^2$, $\eta_{\mathrm{ext}} = 2m/(2m + 1)$ for $m \ge 2$, integer expectation obstruction $\mathbb{E}[Z(Z - 1)] - 4\mathbb{E}[Z] + 6 \ge 0$, and limiting failure on $((20 - 2\sqrt{10})/15, 1]$ attaining $-1/4$ at $c = 1$.

3. **`Audit.lean`:** Checks the exact type signature and axiom footprint of every public theorem across both modules (61/61 declarations).

## What remains paper-only

Theorems 1 and 2 (the high-dimensional Euclidean and finite-group probabilistic constructions), Proposition 1.1(b), the final invocation of Theorem 2 in Corollary 2.1, the geometric lens-volume derivation of $\varepsilon_d = 3 A_d(\pi/3)/(2 A_d(\pi/2))$, the $O(x)$ remainder induction in Lemma 9.1, and the torus-to-continuum/lattice transfer of Theorem 3 remain conventional mathematical proofs in [`../paper/paper.pdf`](../paper/paper.pdf). See [`FIDELITY_MANIFEST.md`](FIDELITY_MANIFEST.md) for the theorem-by-theorem alignment table.

## Reproducing the Lean verification

```sh
./verify_all.sh
```

This runs all four verification gates: SHA-256 integrity check (`SHA256SUMS.txt`), zero-warning compilation (`lake build --wfail`), independent fresh kernel replay (`lake env leanchecker --fresh -v Audit`), and a strict axiom and banned-token check confirming every theorem depends only on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, `native_decide`, `unsafe`, or custom `axiom` declarations.
