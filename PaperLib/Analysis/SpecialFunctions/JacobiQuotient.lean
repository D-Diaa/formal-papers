module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.ODE.Ermakov
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Glaisher Jacobi Elliptic Quotients, Periodicity, Smoothness, Differential Equations, and Blow-Up

For a real elliptic modulus $k$ and real argument $u$, Glaisher's quotient notation introduces the
three companion Jacobi elliptic functions
* `PaperLib.Real.jacobiCd k u = jacobiCn k u / jacobiDn k u` ($\mathrm{cd}(u, k)$);
* `PaperLib.Real.jacobiSd k u = jacobiSn k u / jacobiDn k u` ($\mathrm{sd}(u, k)$);
* `PaperLib.Real.jacobiNd k u = (jacobiDn k u)⁻¹` ($\mathrm{nd}(u, k)$).

When $k^2 < 1$, the denominator $\mathrm{dn}(u, k)$ is bounded between $\sqrt{1 - k^2} > 0$ and
$1$ everywhere on $\mathbb{R}$, so $\mathrm{cd}$, $\mathrm{sd}$, and $\mathrm{nd}$ are globally
continuous, $C^\infty$-smooth, and bounded on $\mathbb{R}$. This module develops their origin and
quarter-period values, argument and modulus parities, zero-modulus reductions, complementary
Pythagorean identities and uniform bounds, quarter-period shifts by $K(k)$, (anti)periodicity laws,
first derivatives, cubic autonomous second-order differential equations, the homogeneous linear
Hill/Mathieu ODE solved by $\mathrm{nd}(\cdot, k)$, and quarter-period blow-up as $k \to 1^-$.

All declarations in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Real.jacobiCd`, `PaperLib.Real.jacobiSd`, `PaperLib.Real.jacobiNd`,
  `PaperLib.Real.jacobiCd_def`, `PaperLib.Real.jacobiSd_def`, `PaperLib.Real.jacobiNd_def`:
  Glaisher's quotient functions $\mathrm{cd}$, $\mathrm{sd}$, and $\mathrm{nd}$.

## Main results

* `PaperLib.Real.jacobiCd_zero`, `PaperLib.Real.jacobiSd_zero`, `PaperLib.Real.jacobiNd_zero`,
  `PaperLib.Real.jacobiCd_neg`, `PaperLib.Real.jacobiSd_neg`, `PaperLib.Real.jacobiNd_neg`,
  `PaperLib.Real.jacobiCd_neg_modulus`, `PaperLib.Real.jacobiSd_neg_modulus`,
  `PaperLib.Real.jacobiNd_neg_modulus`, `PaperLib.Real.jacobiCd_zero_modulus`,
  `PaperLib.Real.jacobiSd_zero_modulus`, `PaperLib.Real.jacobiNd_zero_modulus`,
  `PaperLib.Real.jacobiCd_legendreK`, `PaperLib.Real.jacobiSd_legendreK`,
  `PaperLib.Real.jacobiNd_legendreK`: special values, parities, and $k = 0$ reductions.
* `PaperLib.Real.jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq`,
  `PaperLib.Real.jacobiNd_sq_sub_sq_mul_jacobiSd_sq`,
  `PaperLib.Real.one_sub_sq_mul_jacobiNd_sq_add_sq_mul_jacobiCd_sq`,
  `PaperLib.Real.jacobiCd_sq_add_jacobiSd_sq`, `PaperLib.Real.jacobiNd_pos`,
  `PaperLib.Real.one_le_jacobiNd`, `PaperLib.Real.jacobiNd_le_inv_sqrt`,
  `PaperLib.Real.jacobiNd_sq_le_inv`, `PaperLib.Real.jacobiSd_sq_le_inv`,
  `PaperLib.Real.abs_jacobiCd_le_one`: Pythagorean identities, uniform bounds on $\mathbb{R}$, and
  zero/endpoint characterizations.
* `PaperLib.Real.jacobiSn_add_legendreK`, `PaperLib.Real.jacobiCn_add_legendreK`,
  `PaperLib.Real.jacobiDn_add_legendreK`, `PaperLib.Real.jacobiCd_add_legendreK`,
  `PaperLib.Real.jacobiSd_add_legendreK`, `PaperLib.Real.jacobiNd_add_legendreK`: quarter-period
  shifts, $2K$-antiperiodicity of $\mathrm{cd}$ and $\mathrm{sd}$, $2K$-periodicity of
  $\mathrm{nd}$ and squared elliptic functions, and $4K$-periodicity of $\mathrm{cd}$ and
  $\mathrm{sd}$.
* `PaperLib.Real.hasDerivAt_jacobiCd`, `PaperLib.Real.hasDerivAt_jacobiSd`,
  `PaperLib.Real.hasDerivAt_jacobiNd`, `PaperLib.Real.hasDerivAt_jacobiCd_glaisher`,
  `PaperLib.Real.hasDerivAt_jacobiSd_glaisher`, `PaperLib.Real.deriv_jacobiCd_sq`,
  `PaperLib.Real.deriv_jacobiSd_sq`: first derivatives (denominator and Glaisher-product forms)
  and quadratic first-order differential equations.
* `PaperLib.Real.contDiff_jacobiAm`, `PaperLib.Real.contDiff_jacobiSn`,
  `PaperLib.Real.contDiff_jacobiCn`, `PaperLib.Real.contDiff_jacobiDn`,
  `PaperLib.Real.contDiff_jacobiCd`, `PaperLib.Real.contDiff_jacobiSd`,
  `PaperLib.Real.contDiff_jacobiNd`, `PaperLib.Real.hasDerivAt_deriv_jacobiSn`,
  `PaperLib.Real.hasDerivAt_deriv_jacobiCn`, `PaperLib.Real.hasDerivAt_deriv_jacobiDn`,
  `PaperLib.Real.hasDerivAt_deriv_jacobiCd`, `PaperLib.Real.hasDerivAt_deriv_jacobiSd`,
  `PaperLib.Real.isHillLinearSol_jacobiNd`: global $C^\infty$-regularity on $\mathbb{R}$, cubic
  second-order ODEs, and the Hill/Mathieu linear ODE for $\mathrm{nd}(\cdot, k)$.
* `PaperLib.Real.tendsto_jacobiNd_legendreK_nhdsLT_one`,
  `PaperLib.Real.tendsto_jacobiSd_legendreK_nhdsLT_one`: quarter-period blow-up as $k \to 1^-$.
* `PaperLib.Real.jacobiSd_one_half_legendreK`, `PaperLib.Real.one_lt_jacobiSd_one_half_legendreK`,
  `PaperLib.Real.deriv_deriv_jacobiCd_one_half_zero`, `PaperLib.Real.jacobiDn_one_pi_div_two`:
  concrete evaluations at $k = 1 / 2$ and sharpness of $k^2 < 1$ at $k = 1$.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 22 (§§22.2, 22.6, 22.13),
  <https://dlmf.nist.gov/22>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Chapter XXII.
* P. F. Byrd and M. D. Friedman, *Handbook of Elliptic Integrals for Engineers and Scientists*,
  2nd ed., Springer, 1971, `doi:10.1007/978-3-642-65138-0`.
* K. R. Meyer, "Jacobi Elliptic Functions from a Dynamical Systems Point of View",
  *The American Mathematical Monthly* 108 (2001), 729–737,
  `doi:10.1080/00029890.2001.11919804`.
* I. Kovacic, L. Cveticanin, M. Zukovic, and Z. Rakaric, "Jacobi elliptic functions: A review of
  nonlinear oscillatory application problems", *Journal of Sound and Vibration* 380 (2016), 1–36,
  `doi:10.1016/j.jsv.2016.05.051`.
-/

public section

noncomputable section

open Filter Set Real TauCeti.Real
open scoped ContDiff Topology

namespace PaperLib.Real

/-! ### Glaisher quotient functions, special values, and symmetries -/

/-- Glaisher's Jacobi elliptic quotient function
$\mathrm{cd}(u, k) = \mathrm{cn}(u, k) / \mathrm{dn}(u, k)$ with modulus `k` and argument `u`. -/
def jacobiCd (k u : ℝ) : ℝ :=
  jacobiCn k u / jacobiDn k u

/-- Glaisher's Jacobi elliptic quotient function
$\mathrm{sd}(u, k) = \mathrm{sn}(u, k) / \mathrm{dn}(u, k)$ with modulus `k` and argument `u`. -/
def jacobiSd (k u : ℝ) : ℝ :=
  jacobiSn k u / jacobiDn k u

/-- Glaisher's Jacobi elliptic reciprocal function
$\mathrm{nd}(u, k) = (\mathrm{dn}(u, k))^{-1}$ with modulus `k` and argument `u`. -/
def jacobiNd (k u : ℝ) : ℝ :=
  (jacobiDn k u)⁻¹

/-- Definitional unfolding of `PaperLib.Real.jacobiCd` as `jacobiCn k u / jacobiDn k u`. -/
theorem jacobiCd_def (k u : ℝ) : jacobiCd k u = jacobiCn k u / jacobiDn k u := by rfl

/-- Definitional unfolding of `PaperLib.Real.jacobiSd` as `jacobiSn k u / jacobiDn k u`. -/
theorem jacobiSd_def (k u : ℝ) : jacobiSd k u = jacobiSn k u / jacobiDn k u := by rfl

/-- Definitional unfolding of `PaperLib.Real.jacobiNd` as `(jacobiDn k u)⁻¹`. -/
theorem jacobiNd_def (k u : ℝ) : jacobiNd k u = (jacobiDn k u)⁻¹ := by rfl

/-- At `u = 0`, `jacobiCd k 0 = 1` for every real modulus `k`. -/
@[simp]
theorem jacobiCd_zero (k : ℝ) : jacobiCd k 0 = 1 := by
  simp [jacobiCd_def]

/-- At `u = 0`, `jacobiSd k 0 = 0` for every real modulus `k`. -/
@[simp]
theorem jacobiSd_zero (k : ℝ) : jacobiSd k 0 = 0 := by
  simp [jacobiSd_def]

/-- At `u = 0`, `jacobiNd k 0 = 1` for every real modulus `k`. -/
@[simp]
theorem jacobiNd_zero (k : ℝ) : jacobiNd k 0 = 1 := by
  simp [jacobiNd_def]

/-- `jacobiCd` is even in its argument `u`. -/
@[simp]
theorem jacobiCd_neg (k u : ℝ) : jacobiCd k (-u) = jacobiCd k u := by
  simp [jacobiCd_def]

/-- `jacobiSd` is odd in its argument `u`. -/
@[simp]
theorem jacobiSd_neg (k u : ℝ) : jacobiSd k (-u) = -jacobiSd k u := by
  simp [jacobiSd_def, neg_div]

/-- `jacobiNd` is even in its argument `u`. -/
@[simp]
theorem jacobiNd_neg (k u : ℝ) : jacobiNd k (-u) = jacobiNd k u := by
  simp [jacobiNd_def]

/-- `jacobiCd` is even in the modulus `k`. -/
@[simp]
theorem jacobiCd_neg_modulus (k : ℝ) : jacobiCd (-k) = jacobiCd k := by
  ext u
  simp [jacobiCd_def]

/-- `jacobiSd` is even in the modulus `k`. -/
@[simp]
theorem jacobiSd_neg_modulus (k : ℝ) : jacobiSd (-k) = jacobiSd k := by
  ext u
  simp [jacobiSd_def]

/-- `jacobiNd` is even in the modulus `k`. -/
@[simp]
theorem jacobiNd_neg_modulus (k : ℝ) : jacobiNd (-k) = jacobiNd k := by
  ext u
  simp [jacobiNd_def]

/-- At modulus `k = 0`, `jacobiCd 0` degenerates to `Real.cos`. -/
@[simp]
theorem jacobiCd_zero_modulus : jacobiCd 0 = cos := by
  ext u
  simp [jacobiCd_def]

/-- At modulus `k = 0`, `jacobiSd 0` degenerates to `Real.sin`. -/
@[simp]
theorem jacobiSd_zero_modulus : jacobiSd 0 = sin := by
  ext u
  simp [jacobiSd_def]

/-- At modulus `k = 0`, `jacobiNd 0` degenerates to the constant function `1`. -/
@[simp]
theorem jacobiNd_zero_modulus : jacobiNd 0 = 1 := by
  ext u
  simp [jacobiNd_def]

/-- For `k ^ 2 < 1`, `jacobiCd` vanishes at the quarter period `legendreK k`. -/
@[simp]
theorem jacobiCd_legendreK {k : ℝ} (hk : k ^ 2 < 1) : jacobiCd k (legendreK k) = 0 := by
  simp [jacobiCd_def, hk]

/-- For `k ^ 2 < 1`, `jacobiSd` at the quarter period `legendreK k` equals `1 / √(1 - k ^ 2)`. -/
theorem jacobiSd_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiSd k (legendreK k) = 1 / √(1 - k ^ 2) := by
  rw [jacobiSd_def, jacobiSn_legendreK hk, jacobiDn_legendreK hk]

/-- For `k ^ 2 < 1`, `jacobiNd` at the quarter period `legendreK k` equals `(√(1 - k ^ 2))⁻¹`. -/
@[simp]
theorem jacobiNd_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiNd k (legendreK k) = (√(1 - k ^ 2))⁻¹ := by
  simp [jacobiNd_def, hk]

/-! ### Pythagorean identities, range bounds, and boundary characterizations -/

/-- Rearranged circular Pythagorean identity `1 - sn(u, k) ^ 2 = cn(u, k) ^ 2`. -/
theorem one_sub_jacobiSn_sq (k u : ℝ) : 1 - jacobiSn k u ^ 2 = jacobiCn k u ^ 2 := by
  linarith [jacobiSn_sq_add_jacobiCn_sq k u]

/-- Rearranged circular Pythagorean identity `1 - cn(u, k) ^ 2 = sn(u, k) ^ 2`. -/
theorem one_sub_jacobiCn_sq (k u : ℝ) : 1 - jacobiCn k u ^ 2 = jacobiSn k u ^ 2 := by
  linarith [jacobiSn_sq_add_jacobiCn_sq k u]

/-- Complementary modulus identity `dn(u, k) ^ 2 - (1 - k ^ 2) = k ^ 2 * cn(u, k) ^ 2` for
`k ^ 2 ≤ 1`. -/
theorem jacobiDn_sq_sub_one_sub_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    jacobiDn k u ^ 2 - (1 - k ^ 2) = k ^ 2 * jacobiCn k u ^ 2 := by
  rw [jacobiDn_sq hk, ← one_sub_jacobiSn_sq]
  ring

/-- Fundamental Pythagorean identity for Glaisher's quotients when `k ^ 2 < 1`:
`cd(u, k) ^ 2 + (1 - k ^ 2) * sd(u, k) ^ 2 = 1`. -/
theorem jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCd k u ^ 2 + (1 - k ^ 2) * jacobiSd k u ^ 2 = 1 := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiCd_def, jacobiSd_def]
  field_simp [hd]
  rw [jacobiDn_sq hk.le, ← one_sub_jacobiSn_sq]
  ring

/-- Complementary Pythagorean identity `1 - cd(u, k) ^ 2 = (1 - k ^ 2) * sd(u, k) ^ 2` for
`k ^ 2 < 1`. -/
theorem one_sub_jacobiCd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    1 - jacobiCd k u ^ 2 = (1 - k ^ 2) * jacobiSd k u ^ 2 := by
  linarith [jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u]

/-- Complementary Pythagorean identity `1 - (1 - k ^ 2) * sd(u, k) ^ 2 = cd(u, k) ^ 2` for
`k ^ 2 < 1`. -/
theorem one_sub_one_sub_sq_mul_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    1 - (1 - k ^ 2) * jacobiSd k u ^ 2 = jacobiCd k u ^ 2 := by
  linarith [jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u]

/-- Quotient identity `1 - k ^ 2 * cd(u, k) ^ 2 = (1 - k ^ 2) / dn(u, k) ^ 2` for `k ^ 2 < 1`. -/
theorem one_sub_sq_mul_jacobiCd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    1 - k ^ 2 * jacobiCd k u ^ 2 = (1 - k ^ 2) / jacobiDn k u ^ 2 := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiCd_def]
  field_simp [hd]
  linarith [jacobiDn_sq_sub_one_sub_sq hk.le u]

/-- Quotient identity `1 + k ^ 2 * sd(u, k) ^ 2 = 1 / dn(u, k) ^ 2` for `k ^ 2 < 1`. -/
theorem one_add_sq_mul_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    1 + k ^ 2 * jacobiSd k u ^ 2 = 1 / jacobiDn k u ^ 2 := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiSd_def]
  field_simp [hd]
  exact jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u

/-- Pythagorean relation `nd(u, k) ^ 2 - k ^ 2 * sd(u, k) ^ 2 = 1` when `k ^ 2 < 1`. -/
theorem jacobiNd_sq_sub_sq_mul_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiNd k u ^ 2 - k ^ 2 * jacobiSd k u ^ 2 = 1 := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiNd_def, jacobiSd_def]
  field_simp [hd]
  linarith [jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u]

/-- Pythagorean relation `(1 - k ^ 2) * nd(u, k) ^ 2 + k ^ 2 * cd(u, k) ^ 2 = 1` when
`k ^ 2 < 1`. -/
theorem one_sub_sq_mul_jacobiNd_sq_add_sq_mul_jacobiCd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    (1 - k ^ 2) * jacobiNd k u ^ 2 + k ^ 2 * jacobiCd k u ^ 2 = 1 := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiNd_def, jacobiCd_def]
  field_simp [hd]
  linarith [jacobiDn_sq_sub_one_sub_sq hk.le u]

/-- Circular-quotient relation `cd(u, k) ^ 2 + sd(u, k) ^ 2 = nd(u, k) ^ 2` when `k ^ 2 < 1`. -/
theorem jacobiCd_sq_add_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCd k u ^ 2 + jacobiSd k u ^ 2 = jacobiNd k u ^ 2 := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiCd_def, jacobiSd_def, jacobiNd_def]
  field_simp [hd]
  linarith [jacobiSn_sq_add_jacobiCn_sq k u]

/-- `sn(u, k) ^ 2 ≤ 1` for all real `k` and `u`. -/
theorem jacobiSn_sq_le_one (k u : ℝ) : jacobiSn k u ^ 2 ≤ 1 := by
  linarith [jacobiSn_sq_add_jacobiCn_sq k u, sq_nonneg (jacobiCn k u)]

/-- `|sn(u, k)| ≤ 1` for all real `k` and `u`. -/
theorem abs_jacobiSn_le_one (k u : ℝ) : |jacobiSn k u| ≤ 1 := by
  rw [jacobiSn_def]
  exact abs_sin_le_one _

/-- `sn(u, k) ^ 2` lies in `[0, 1]` for all real `k` and `u`. -/
theorem jacobiSn_sq_mem_Icc (k u : ℝ) : jacobiSn k u ^ 2 ∈ Icc 0 1 :=
  ⟨sq_nonneg _, jacobiSn_sq_le_one k u⟩

/-- `cn(u, k) ^ 2 ≤ 1` for all real `k` and `u`. -/
theorem jacobiCn_sq_le_one (k u : ℝ) : jacobiCn k u ^ 2 ≤ 1 := by
  linarith [jacobiSn_sq_add_jacobiCn_sq k u, sq_nonneg (jacobiSn k u)]

/-- `|cn(u, k)| ≤ 1` for all real `k` and `u`. -/
theorem abs_jacobiCn_le_one (k u : ℝ) : |jacobiCn k u| ≤ 1 := by
  rw [jacobiCn_def]
  exact abs_cos_le_one _

/-- `cn(u, k) ^ 2` lies in `[0, 1]` for all real `k` and `u`. -/
theorem jacobiCn_sq_mem_Icc (k u : ℝ) : jacobiCn k u ^ 2 ∈ Icc 0 1 :=
  ⟨sq_nonneg _, jacobiCn_sq_le_one k u⟩

/-- For `k ^ 2 ≤ 1`, `dn(u, k)` is bounded below by the complementary modulus `√(1 - k ^ 2)`. -/
theorem sqrt_one_sub_sq_le_jacobiDn {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    √(1 - k ^ 2) ≤ jacobiDn k u := by
  rw [← sqrt_sq (jacobiDn_nonneg k u), jacobiDn_sq hk u]
  refine sqrt_le_sqrt ?_
  have hle : k ^ 2 * jacobiSn k u ^ 2 ≤ k ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg k) (jacobiSn_sq_le_one k u)
  linarith

private lemma one_sub_sq_le_jacobiDn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    1 - k ^ 2 ≤ jacobiDn k u ^ 2 := by
  have hdn : √(1 - k ^ 2) ^ 2 ≤ jacobiDn k u ^ 2 :=
    pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_one_sub_sq_le_jacobiDn hk.le u) 2
  rwa [sq_sqrt (sub_nonneg.mpr hk.le)] at hdn

/-- For `k ^ 2 ≤ 1`, `(1 - k ^ 2) * sd(u, k) ^ 2` is nonnegative. -/
theorem one_sub_sq_mul_jacobiSd_sq_nonneg {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    0 ≤ (1 - k ^ 2) * jacobiSd k u ^ 2 :=
  mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg _)

/-- Strict positivity `0 < nd(u, k)` when `k ^ 2 < 1`. -/
theorem jacobiNd_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : 0 < jacobiNd k u :=
  inv_pos.mpr (jacobiDn_pos hk u)

/-- Global lower bound `1 ≤ nd(u, k)` when `k ^ 2 < 1`. -/
theorem one_le_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : 1 ≤ jacobiNd k u :=
  (one_le_inv₀ (jacobiDn_pos hk u)).mpr (jacobiDn_le_one k u)

/-- Global upper bound `nd(u, k) ≤ (√(1 - k ^ 2))⁻¹` when `k ^ 2 < 1`. -/
theorem jacobiNd_le_inv_sqrt {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiNd k u ≤ (√(1 - k ^ 2))⁻¹ :=
  inv_anti₀ (sqrt_pos.mpr (sub_pos.mpr hk)) (sqrt_one_sub_sq_le_jacobiDn hk.le u)

/-- Global quadratic bound `nd(u, k) ^ 2 ≤ (1 - k ^ 2)⁻¹` when `k ^ 2 < 1`. -/
theorem jacobiNd_sq_le_inv {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiNd k u ^ 2 ≤ (1 - k ^ 2)⁻¹ := by
  rw [jacobiNd_def, inv_pow]
  exact inv_anti₀ (sub_pos.mpr hk) (one_sub_sq_le_jacobiDn_sq hk u)

/-- Global quadratic bound `sd(u, k) ^ 2 ≤ (1 - k ^ 2)⁻¹` when `k ^ 2 < 1`. -/
theorem jacobiSd_sq_le_inv {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSd k u ^ 2 ≤ (1 - k ^ 2)⁻¹ := by
  rw [jacobiSd_def, div_pow, div_eq_mul_inv]
  calc
    jacobiSn k u ^ 2 * (jacobiDn k u ^ 2)⁻¹
      ≤ 1 * (jacobiDn k u ^ 2)⁻¹ := by gcongr; exact jacobiSn_sq_le_one k u
    _ = (jacobiDn k u ^ 2)⁻¹ := one_mul _
    _ ≤ (1 - k ^ 2)⁻¹ := inv_anti₀ (sub_pos.mpr hk) (one_sub_sq_le_jacobiDn_sq hk u)

/-- For `k ^ 2 < 1`, `cd(u, k) ^ 2 ≤ 1`. -/
theorem jacobiCd_sq_le_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : jacobiCd k u ^ 2 ≤ 1 := by
  linarith [jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u,
    one_sub_sq_mul_jacobiSd_sq_nonneg hk.le u]

/-- For `k ^ 2 < 1`, `cd(u, k) ^ 2` lies in `[0, 1]`. -/
theorem jacobiCd_sq_mem_Icc {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : jacobiCd k u ^ 2 ∈ Icc 0 1 :=
  ⟨sq_nonneg _, jacobiCd_sq_le_one hk u⟩

/-- For `k ^ 2 < 1`, `|cd(u, k)| ≤ 1`. -/
theorem abs_jacobiCd_le_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : |jacobiCd k u| ≤ 1 :=
  abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [jacobiCd_sq_le_one hk u]) zero_le_one)

/-- For `k ^ 2 < 1`, `(1 - k ^ 2) * sd(u, k) ^ 2 ≤ 1`. -/
theorem one_sub_sq_mul_jacobiSd_sq_le_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    (1 - k ^ 2) * jacobiSd k u ^ 2 ≤ 1 := by
  linarith [jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u, sq_nonneg (jacobiCd k u)]

/-- For `k ^ 2 < 1`, `(1 - k ^ 2) * sd(u, k) ^ 2` lies in `[0, 1]`. -/
theorem one_sub_sq_mul_jacobiSd_sq_mem_Icc {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    (1 - k ^ 2) * jacobiSd k u ^ 2 ∈ Icc 0 1 :=
  ⟨one_sub_sq_mul_jacobiSd_sq_nonneg hk.le u, one_sub_sq_mul_jacobiSd_sq_le_one hk u⟩

/-- For `k ^ 2 < 1`, `cd(u, k) = 0` if and only if `cn(u, k) = 0`. -/
theorem jacobiCd_eq_zero_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiCd k u = 0 ↔ jacobiCn k u = 0 := by
  rw [jacobiCd_def, div_eq_zero_iff]
  exact or_iff_left (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `sd(u, k) = 0` if and only if `sn(u, k) = 0`. -/
theorem jacobiSd_eq_zero_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiSd k u = 0 ↔ jacobiSn k u = 0 := by
  rw [jacobiSd_def, div_eq_zero_iff]
  exact or_iff_left (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `cd(u, k) ^ 2 = 1` if and only if `sn(u, k) = 0`. -/
theorem jacobiCd_sq_eq_one_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiCd k u ^ 2 = 1 ↔ jacobiSn k u = 0 := by
  have h1k : 1 - k ^ 2 ≠ 0 := (sub_pos.mpr hk).ne'
  have hpyth := jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u
  constructor
  · intro hcd
    have hsd0 : jacobiSd k u ^ 2 = 0 := by
      have hmul : (1 - k ^ 2) * jacobiSd k u ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left h1k
    exact (jacobiSd_eq_zero_iff hk).mp (sq_eq_zero_iff.mp hsd0)
  · intro hsn
    have hsd : jacobiSd k u = 0 := (jacobiSd_eq_zero_iff hk).mpr hsn
    rw [hsd] at hpyth
    linarith

/-- For `k ^ 2 < 1`, `(1 - k ^ 2) * sd(u, k) ^ 2 = 1` if and only if `cn(u, k) = 0`. -/
theorem one_sub_sq_mul_jacobiSd_sq_eq_one_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    (1 - k ^ 2) * jacobiSd k u ^ 2 = 1 ↔ jacobiCn k u = 0 := by
  have hpyth := jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u
  constructor
  · intro hsd
    have hcd0 : jacobiCd k u ^ 2 = 0 := by linarith
    exact (jacobiCd_eq_zero_iff hk).mp (sq_eq_zero_iff.mp hcd0)
  · intro hcn
    have hcd : jacobiCd k u = 0 := (jacobiCd_eq_zero_iff hk).mpr hcn
    rw [hcd] at hpyth
    linarith

/-! ### Quarter-period shifts and periodicity -/

/-- Quarter-period shift of `sn`: for `k ^ 2 < 1`, `sn(u + K, k) = cd(u, k)`. -/
theorem jacobiSn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u + legendreK k) = jacobiCd k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiSn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk,
    jacobiCd_def]
  simp only [one_pow, mul_one, one_mul, mul_zero, zero_mul, zero_add]
  rw [← jacobiDn_sq hk.le]
  field_simp [hd]

/-- Quarter-period shift of `cn`: for `k ^ 2 < 1`, `cn(u + K, k) = -√(1 - k ^ 2) * sd(u, k)`. -/
theorem jacobiCn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u + legendreK k) = -√(1 - k ^ 2) * jacobiSd k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiCn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk,
    jacobiSd_def]
  simp only [one_pow, mul_one, mul_zero, zero_sub]
  rw [← jacobiDn_sq hk.le]
  field_simp [hd]

/-- Quarter-period shift of `dn`: for `k ^ 2 < 1`, `dn(u + K, k) = √(1 - k ^ 2) / dn(u, k)`. -/
theorem jacobiDn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u + legendreK k) = √(1 - k ^ 2) / jacobiDn k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiDn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  simp only [one_pow, mul_one, mul_zero, sub_zero]
  rw [← jacobiDn_sq hk.le]
  field_simp [hd]

/-- Quarter-period shift of `cd`: for `k ^ 2 < 1`, `cd(u + K, k) = -sn(u, k)`. -/
theorem jacobiCd_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCd k (u + legendreK k) = -jacobiSn k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have hsqrt : √(1 - k ^ 2) ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr hk)).ne'
  rw [jacobiCd_def, jacobiCn_add_legendreK hk, jacobiDn_add_legendreK hk, jacobiSd_def]
  field_simp [hd, hsqrt]

/-- Quarter-period shift of `sd`: for `k ^ 2 < 1`, `sd(u + K, k) = cn(u, k) / √(1 - k ^ 2)`. -/
theorem jacobiSd_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSd k (u + legendreK k) = jacobiCn k u / √(1 - k ^ 2) := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have hsqrt : √(1 - k ^ 2) ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr hk)).ne'
  rw [jacobiSd_def, jacobiSn_add_legendreK hk, jacobiDn_add_legendreK hk, jacobiCd_def]
  field_simp [hd, hsqrt]

/-- Quarter-period shift of `nd`: for `k ^ 2 < 1`, `nd(u + K, k) = dn(u, k) / √(1 - k ^ 2)`. -/
theorem jacobiNd_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiNd k (u + legendreK k) = jacobiDn k u / √(1 - k ^ 2) := by
  rw [jacobiNd_def, jacobiDn_add_legendreK hk, inv_div]

/-- Squared quarter-period shift of `sn`: `sn(u + K, k) ^ 2 = cd(u, k) ^ 2` for `k ^ 2 < 1`. -/
theorem jacobiSn_sq_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u + legendreK k) ^ 2 = jacobiCd k u ^ 2 := by
  rw [jacobiSn_add_legendreK hk]

/-- Squared quarter-period shift of `cn`: `cn(u + K, k) ^ 2 = (1 - k ^ 2) * sd(u, k) ^ 2` for
`k ^ 2 < 1`. -/
theorem jacobiCn_sq_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u + legendreK k) ^ 2 = (1 - k ^ 2) * jacobiSd k u ^ 2 := by
  rw [jacobiCn_add_legendreK hk, mul_pow, neg_sq, sq_sqrt (sub_nonneg.mpr hk.le)]

/-- Squared quarter-period shift of `dn`: `dn(u + K, k) ^ 2 = (1 - k ^ 2) / dn(u, k) ^ 2` for
`k ^ 2 < 1`. -/
theorem jacobiDn_sq_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u + legendreK k) ^ 2 = (1 - k ^ 2) / jacobiDn k u ^ 2 := by
  rw [jacobiDn_add_legendreK hk, div_pow, sq_sqrt (sub_nonneg.mpr hk.le)]

/-- Squared quarter-period shift of `cd`: `cd(u + K, k) ^ 2 = sn(u, k) ^ 2` for `k ^ 2 < 1`. -/
theorem jacobiCd_sq_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCd k (u + legendreK k) ^ 2 = jacobiSn k u ^ 2 := by
  rw [jacobiCd_add_legendreK hk, neg_sq]

/-- Squared quarter-period shift of `sd`: `sd(u + K, k) ^ 2 = cn(u, k) ^ 2 / (1 - k ^ 2)` for
`k ^ 2 < 1`. -/
theorem jacobiSd_sq_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSd k (u + legendreK k) ^ 2 = jacobiCn k u ^ 2 / (1 - k ^ 2) := by
  rw [jacobiSd_add_legendreK hk, div_pow, sq_sqrt (sub_nonneg.mpr hk.le)]

/-- Scaled squared quarter-period shift of `sd`:
`(1 - k ^ 2) * sd(u + K, k) ^ 2 = cn(u, k) ^ 2` for `k ^ 2 < 1`. -/
theorem one_sub_sq_mul_jacobiSd_sq_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    (1 - k ^ 2) * jacobiSd k (u + legendreK k) ^ 2 = jacobiCn k u ^ 2 := by
  rw [jacobiSd_sq_add_legendreK hk, mul_div_cancel₀ _ (sub_pos.mpr hk).ne']

/-- For `k ^ 2 < 1`, `jacobiCd k` is antiperiodic with half-period `2 * legendreK k`. -/
theorem jacobiCd_antiperiodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Antiperiodic (jacobiCd k) (2 * legendreK k) := fun u ↦ by
  rw [jacobiCd_def, jacobiCn_antiperiodic hk u, jacobiDn_periodic hk u, neg_div, ← jacobiCd_def]

/-- For `k ^ 2 < 1`, `jacobiSd k` is antiperiodic with half-period `2 * legendreK k`. -/
theorem jacobiSd_antiperiodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Antiperiodic (jacobiSd k) (2 * legendreK k) := fun u ↦ by
  rw [jacobiSd_def, jacobiSn_antiperiodic hk u, jacobiDn_periodic hk u, neg_div, ← jacobiSd_def]

/-- For `k ^ 2 < 1`, `u ↦ sn(u, k) ^ 2` is periodic with period `2 * legendreK k`. -/
theorem jacobiSn_sq_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (fun u ↦ jacobiSn k u ^ 2) (2 * legendreK k) := fun u ↦ by
  simp only [jacobiSn_antiperiodic hk u, neg_sq]

/-- For `k ^ 2 < 1`, `u ↦ cn(u, k) ^ 2` is periodic with period `2 * legendreK k`. -/
theorem jacobiCn_sq_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (fun u ↦ jacobiCn k u ^ 2) (2 * legendreK k) := fun u ↦ by
  simp only [jacobiCn_antiperiodic hk u, neg_sq]

/-- For `k ^ 2 < 1`, `u ↦ cd(u, k) ^ 2` is periodic with period `2 * legendreK k`. -/
theorem jacobiCd_sq_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (fun u ↦ jacobiCd k u ^ 2) (2 * legendreK k) := fun u ↦ by
  simp only [jacobiCd_antiperiodic hk u, neg_sq]

/-- For `k ^ 2 < 1`, `u ↦ sd(u, k) ^ 2` is periodic with period `2 * legendreK k`. -/
theorem jacobiSd_sq_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (fun u ↦ jacobiSd k u ^ 2) (2 * legendreK k) := fun u ↦ by
  simp only [jacobiSd_antiperiodic hk u, neg_sq]

/-- For `k ^ 2 < 1`, `jacobiCd k` is periodic with period `4 * legendreK k`. -/
theorem jacobiCd_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiCd k) (4 * legendreK k) := by
  have h := (jacobiCd_antiperiodic hk).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- For `k ^ 2 < 1`, `jacobiSd k` is periodic with period `4 * legendreK k`. -/
theorem jacobiSd_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiSd k) (4 * legendreK k) := by
  have h := (jacobiSd_antiperiodic hk).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- For `k ^ 2 < 1`, `jacobiNd k` is periodic with period `2 * legendreK k`. -/
theorem jacobiNd_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiNd k) (2 * legendreK k) := fun u ↦ by
  simp only [jacobiNd_def, jacobiDn_periodic hk u]

/-! ### Continuity, first derivatives, and first-order differential equations -/

/-- For `k ^ 2 < 1`, `jacobiCd k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) : Continuous (jacobiCd k) :=
  (continuous_jacobiCn k).div (continuous_jacobiDn k) fun u ↦ (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `jacobiSd k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) : Continuous (jacobiSd k) :=
  (continuous_jacobiSn k).div (continuous_jacobiDn k) fun u ↦ (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `jacobiNd k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) : Continuous (jacobiNd k) :=
  (continuous_jacobiDn k).inv₀ fun u ↦ (jacobiDn_pos hk u).ne'

/-- First derivative of `cd`: for `k ^ 2 < 1`,
`HasDerivAt (jacobiCd k) (-(1 - k ^ 2) * jacobiSd k u / jacobiDn k u) u`. -/
theorem hasDerivAt_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiCd k) (-(1 - k ^ 2) * jacobiSd k u / jacobiDn k u) u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have h := (hasDerivAt_jacobiCn hk u).div (hasDerivAt_jacobiDn hk u) hd
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ (jacobiCd_def k v).symm)
    |>.congr_deriv ?_
  rw [jacobiSd_def]
  field_simp [hd]
  rw [jacobiDn_sq hk.le, ← one_sub_jacobiSn_sq]
  ring

/-- First derivative of `sd`: for `k ^ 2 < 1`,
`HasDerivAt (jacobiSd k) (jacobiCd k u / jacobiDn k u) u`. -/
theorem hasDerivAt_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiSd k) (jacobiCd k u / jacobiDn k u) u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have h := (hasDerivAt_jacobiSn hk u).div (hasDerivAt_jacobiDn hk u) hd
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ (jacobiSd_def k v).symm)
    |>.congr_deriv ?_
  rw [jacobiCd_def]
  field_simp [hd]
  have hd2 := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  linear_combination jacobiCn k u * hd2

/-- First derivative of `nd`: for `k ^ 2 < 1`,
`HasDerivAt (jacobiNd k) (k ^ 2 * jacobiCd k u * jacobiSd k u) u`. -/
theorem hasDerivAt_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiNd k) (k ^ 2 * jacobiCd k u * jacobiSd k u) u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have h := (hasDerivAt_jacobiDn hk u).inv hd
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ (jacobiNd_def k v).symm)
    |>.congr_deriv ?_
  rw [jacobiCd_def, jacobiSd_def]
  field_simp [hd]

/-- Glaisher-product form of the first derivative of `cd` for `k ^ 2 < 1`:
`HasDerivAt (jacobiCd k) (-(1 - k ^ 2) * jacobiNd k u * jacobiSd k u) u`. -/
theorem hasDerivAt_jacobiCd_glaisher {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiCd k) (-(1 - k ^ 2) * jacobiNd k u * jacobiSd k u) u := by
  refine (hasDerivAt_jacobiCd hk u).congr_deriv ?_
  rw [jacobiNd_def]
  ring

/-- Glaisher-product form of the first derivative of `sd` for `k ^ 2 < 1`:
`HasDerivAt (jacobiSd k) (jacobiCd k u * jacobiNd k u) u`. -/
theorem hasDerivAt_jacobiSd_glaisher {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiSd k) (jacobiCd k u * jacobiNd k u) u := by
  refine (hasDerivAt_jacobiSd hk u).congr_deriv ?_
  rw [jacobiNd_def]
  ring

/-- For `k ^ 2 < 1`, `jacobiAm k` is differentiable on `ℝ`. -/
theorem differentiable_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiAm k) :=
  fun u ↦ (hasDerivAt_jacobiAm hk u).differentiableAt

/-- For `k ^ 2 < 1`, `jacobiSn k` is differentiable on `ℝ`. -/
theorem differentiable_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiSn k) :=
  fun u ↦ (hasDerivAt_jacobiSn hk u).differentiableAt

/-- For `k ^ 2 < 1`, `jacobiCn k` is differentiable on `ℝ`. -/
theorem differentiable_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiCn k) :=
  fun u ↦ (hasDerivAt_jacobiCn hk u).differentiableAt

/-- For `k ^ 2 < 1`, `jacobiDn k` is differentiable on `ℝ`. -/
theorem differentiable_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiDn k) :=
  fun u ↦ (hasDerivAt_jacobiDn hk u).differentiableAt

/-- For `k ^ 2 < 1`, `jacobiCd k` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiCd k) :=
  fun u ↦ (hasDerivAt_jacobiCd hk u).differentiableAt

/-- For `k ^ 2 < 1`, `jacobiSd k` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiSd k) :=
  fun u ↦ (hasDerivAt_jacobiSd hk u).differentiableAt

/-- For `k ^ 2 < 1`, `jacobiNd k` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiNd k) :=
  fun u ↦ (hasDerivAt_jacobiNd hk u).differentiableAt

/-- Pointwise derivative of `jacobiAm` for `k ^ 2 < 1`: `deriv (jacobiAm k) u = jacobiDn k u`. -/
theorem deriv_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiAm k) u = jacobiDn k u :=
  (hasDerivAt_jacobiAm hk u).deriv

/-- Pointwise derivative of `jacobiSn` for `k ^ 2 < 1`:
`deriv (jacobiSn k) u = jacobiCn k u * jacobiDn k u`. -/
theorem deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSn k) u = jacobiCn k u * jacobiDn k u :=
  (hasDerivAt_jacobiSn hk u).deriv

/-- Pointwise derivative of `jacobiCn` for `k ^ 2 < 1`:
`deriv (jacobiCn k) u = -jacobiSn k u * jacobiDn k u`. -/
theorem deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiCn k) u = -jacobiSn k u * jacobiDn k u :=
  (hasDerivAt_jacobiCn hk u).deriv

/-- Pointwise derivative of `jacobiDn` for `k ^ 2 < 1`:
`deriv (jacobiDn k) u = -k ^ 2 * jacobiSn k u * jacobiCn k u`. -/
theorem deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiDn k) u = -k ^ 2 * jacobiSn k u * jacobiCn k u :=
  (hasDerivAt_jacobiDn hk u).deriv

/-- Pointwise derivative of `jacobiCd` for `k ^ 2 < 1`:
`deriv (jacobiCd k) u = -(1 - k ^ 2) * jacobiSd k u / jacobiDn k u`. -/
theorem deriv_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiCd k) u = -(1 - k ^ 2) * jacobiSd k u / jacobiDn k u :=
  (hasDerivAt_jacobiCd hk u).deriv

/-- Pointwise derivative of `jacobiSd` for `k ^ 2 < 1`:
`deriv (jacobiSd k) u = jacobiCd k u / jacobiDn k u`. -/
theorem deriv_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSd k) u = jacobiCd k u / jacobiDn k u :=
  (hasDerivAt_jacobiSd hk u).deriv

/-- Pointwise derivative of `jacobiNd` for `k ^ 2 < 1`:
`deriv (jacobiNd k) u = k ^ 2 * jacobiCd k u * jacobiSd k u`. -/
theorem deriv_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiNd k) u = k ^ 2 * jacobiCd k u * jacobiSd k u :=
  (hasDerivAt_jacobiNd hk u).deriv

/-- First-order quadratic differential equation of `cd` for `k ^ 2 < 1`:
`(cd'(u, k)) ^ 2 = (1 - cd(u, k) ^ 2) * (1 - k ^ 2 * cd(u, k) ^ 2)`. -/
theorem deriv_jacobiCd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiCd k) u ^ 2 = (1 - jacobiCd k u ^ 2) * (1 - k ^ 2 * jacobiCd k u ^ 2) := by
  rw [deriv_jacobiCd hk, one_sub_jacobiCd_sq hk, one_sub_sq_mul_jacobiCd_sq hk]
  ring

/-- First-order quadratic differential equation of `sd` for `k ^ 2 < 1`:
`(sd'(u, k)) ^ 2 = (1 - (1 - k ^ 2) * sd(u, k) ^ 2) * (1 + k ^ 2 * sd(u, k) ^ 2)`. -/
theorem deriv_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSd k) u ^ 2 =
      (1 - (1 - k ^ 2) * jacobiSd k u ^ 2) * (1 + k ^ 2 * jacobiSd k u ^ 2) := by
  rw [deriv_jacobiSd hk, one_sub_one_sub_sq_mul_jacobiSd_sq hk, one_add_sq_mul_jacobiSd_sq hk]
  ring

/-! ### Global $C^\infty$-smoothness, cubic second-order equations, and Hill/Mathieu ODE -/

private lemma contDiff_nat_jacobiSn_cn_dn {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) :
    ContDiff ℝ n (jacobiSn k) ∧ ContDiff ℝ n (jacobiCn k) ∧ ContDiff ℝ n (jacobiDn k) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact ⟨continuous_jacobiSn k, continuous_jacobiCn k, continuous_jacobiDn k⟩
  | succ n ih =>
    rcases ih with ⟨hsn, hcn, hdn⟩
    have hsn' : deriv (jacobiSn k) = fun u ↦ jacobiCn k u * jacobiDn k u :=
      funext (deriv_jacobiSn hk)
    have hcn' : deriv (jacobiCn k) = fun u ↦ -jacobiSn k u * jacobiDn k u :=
      funext (deriv_jacobiCn hk)
    have hdn' : deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u :=
      funext (deriv_jacobiDn hk)
    push_cast
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨differentiable_jacobiSn hk, by simp, ?_⟩,
      contDiff_succ_iff_deriv.mpr ⟨differentiable_jacobiCn hk, by simp, ?_⟩,
      contDiff_succ_iff_deriv.mpr ⟨differentiable_jacobiDn hk, by simp, ?_⟩⟩
    · rw [hsn']
      exact hcn.mul hdn
    · rw [hcn']
      exact hsn.neg.mul hdn
    · rw [hdn']
      exact (contDiff_const.mul hsn).mul hcn

/-- For `k ^ 2 < 1`, `jacobiSn k` is $C^\infty$-smooth on `ℝ`. -/
theorem contDiff_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiSn k) :=
  contDiff_infty.mpr fun n ↦ (contDiff_nat_jacobiSn_cn_dn hk n).1

/-- For `k ^ 2 < 1`, `jacobiCn k` is $C^\infty$-smooth on `ℝ`. -/
theorem contDiff_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiCn k) :=
  contDiff_infty.mpr fun n ↦ (contDiff_nat_jacobiSn_cn_dn hk n).2.1

/-- For `k ^ 2 < 1`, `jacobiDn k` is $C^\infty$-smooth on `ℝ`. -/
theorem contDiff_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiDn k) :=
  contDiff_infty.mpr fun n ↦ (contDiff_nat_jacobiSn_cn_dn hk n).2.2

/-- For `k ^ 2 < 1`, the Jacobi amplitude `jacobiAm k` is $C^\infty$-smooth on `ℝ`. -/
theorem contDiff_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiAm k) := by
  rw [contDiff_infty_iff_deriv, funext (deriv_jacobiAm hk)]
  exact ⟨differentiable_jacobiAm hk, contDiff_jacobiDn hk⟩

/-- For `k ^ 2 < 1`, `jacobiCd k` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiCd k) :=
  (contDiff_jacobiCn hk).div (contDiff_jacobiDn hk) fun u ↦ (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `jacobiSd k` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiSd k) :=
  (contDiff_jacobiSn hk).div (contDiff_jacobiDn hk) fun u ↦ (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `jacobiNd k` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiNd k) :=
  (contDiff_jacobiDn hk).inv fun u ↦ (jacobiDn_pos hk u).ne'

/-- Second derivative of `sn` for `k ^ 2 < 1`:
`sn''(u, k) = -(1 + k ^ 2) * sn(u, k) + 2 * k ^ 2 * sn(u, k) ^ 3`. -/
theorem hasDerivAt_deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiSn k))
      (-(1 + k ^ 2) * jacobiSn k u + 2 * k ^ 2 * jacobiSn k u ^ 3) u := by
  rw [funext (deriv_jacobiSn hk)]
  refine ((hasDerivAt_jacobiCn hk u).mul (hasDerivAt_jacobiDn hk u)).congr_deriv ?_
  have hc := jacobiSn_sq_add_jacobiCn_sq k u
  have hd := jacobiDn_sq hk.le u
  linear_combination -jacobiSn k u * (hd + k ^ 2 * hc)

/-- Pointwise second derivative of `jacobiSn` for `k ^ 2 < 1`. -/
theorem deriv_deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (deriv (jacobiSn k)) u =
      -(1 + k ^ 2) * jacobiSn k u + 2 * k ^ 2 * jacobiSn k u ^ 3 :=
  (hasDerivAt_deriv_jacobiSn hk u).deriv

/-- Second derivative of `cn` for `k ^ 2 < 1`:
`cn''(u, k) = -(1 - 2 * k ^ 2) * cn(u, k) - 2 * k ^ 2 * cn(u, k) ^ 3`. -/
theorem hasDerivAt_deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiCn k))
      (-(1 - 2 * k ^ 2) * jacobiCn k u - 2 * k ^ 2 * jacobiCn k u ^ 3) u := by
  rw [funext (deriv_jacobiCn hk)]
  refine ((hasDerivAt_jacobiSn hk u).neg.mul (hasDerivAt_jacobiDn hk u)).congr_deriv ?_
  simp only [Pi.neg_apply]
  have hc := jacobiSn_sq_add_jacobiCn_sq k u
  have hd := jacobiDn_sq hk.le u
  linear_combination jacobiCn k u * (-hd + 2 * k ^ 2 * hc)

/-- Pointwise second derivative of `jacobiCn` for `k ^ 2 < 1`. -/
theorem deriv_deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (deriv (jacobiCn k)) u =
      -(1 - 2 * k ^ 2) * jacobiCn k u - 2 * k ^ 2 * jacobiCn k u ^ 3 :=
  (hasDerivAt_deriv_jacobiCn hk u).deriv

/-- Second derivative of `dn` for `k ^ 2 < 1`:
`dn''(u, k) = (2 - k ^ 2) * dn(u, k) - 2 * dn(u, k) ^ 3`. -/
theorem hasDerivAt_deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiDn k))
      ((2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3) u := by
  rw [funext (deriv_jacobiDn hk)]
  refine (((hasDerivAt_jacobiSn hk u).const_mul (-k ^ 2)).mul
    (hasDerivAt_jacobiCn hk u)).congr_deriv ?_
  have hc := jacobiSn_sq_add_jacobiCn_sq k u
  have hd := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  linear_combination jacobiDn k u * (2 * hd - k ^ 2 * hc)

/-- Pointwise second derivative of `jacobiDn` for `k ^ 2 < 1`. -/
theorem deriv_deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (deriv (jacobiDn k)) u =
      (2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3 :=
  (hasDerivAt_deriv_jacobiDn hk u).deriv

/-- Second derivative of `cd` for `k ^ 2 < 1`:
`cd''(u, k) = -(1 + k ^ 2) * cd(u, k) + 2 * k ^ 2 * cd(u, k) ^ 3`. -/
theorem hasDerivAt_deriv_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiCd k))
      (-(1 + k ^ 2) * jacobiCd k u + 2 * k ^ 2 * jacobiCd k u ^ 3) u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [funext (deriv_jacobiCd hk)]
  refine (((hasDerivAt_jacobiSd hk u).const_mul (-(1 - k ^ 2))).div
    (hasDerivAt_jacobiDn hk u) hd).congr_deriv ?_
  have h1 := one_sub_sq_mul_jacobiCd_sq hk u
  have h2 := jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u
  simp only [jacobiCd_def, jacobiSd_def] at h1 h2 ⊢
  field_simp [hd] at h1 h2 ⊢
  linear_combination jacobiCn k u * (h1 - k ^ 2 * h2)

/-- Pointwise second derivative of `jacobiCd` for `k ^ 2 < 1`. -/
theorem deriv_deriv_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (deriv (jacobiCd k)) u =
      -(1 + k ^ 2) * jacobiCd k u + 2 * k ^ 2 * jacobiCd k u ^ 3 :=
  (hasDerivAt_deriv_jacobiCd hk u).deriv

/-- Second derivative of `sd` for `k ^ 2 < 1`:
`sd''(u, k) = -(1 - 2 * k ^ 2) * sd(u, k) - 2 * k ^ 2 * (1 - k ^ 2) * sd(u, k) ^ 3`. -/
theorem hasDerivAt_deriv_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiSd k))
      (-(1 - 2 * k ^ 2) * jacobiSd k u - 2 * k ^ 2 * (1 - k ^ 2) * jacobiSd k u ^ 3) u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [funext (deriv_jacobiSd hk)]
  refine ((hasDerivAt_jacobiCd hk u).div (hasDerivAt_jacobiDn hk u) hd).congr_deriv ?_
  have h1 := one_add_sq_mul_jacobiSd_sq hk u
  have h2 := jacobiCd_sq_add_one_sub_sq_mul_jacobiSd_sq hk u
  simp only [jacobiCd_def, jacobiSd_def] at h1 h2 ⊢
  field_simp [hd] at h1 h2 ⊢
  linear_combination jacobiSn k u * ((1 - k ^ 2) * h1 + k ^ 2 * h2)

/-- Pointwise second derivative of `jacobiSd` for `k ^ 2 < 1`. -/
theorem deriv_deriv_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (deriv (jacobiSd k)) u =
      (-(1 - 2 * k ^ 2) * jacobiSd k u - 2 * k ^ 2 * (1 - k ^ 2) * jacobiSd k u ^ 3) :=
  (hasDerivAt_deriv_jacobiSd hk u).deriv

/-- Exact second-order homogeneous Hill/Mathieu ODE satisfied globally on `ℝ` by `nd(·, k)` for
`k ^ 2 < 1`:
`nd''(t, k) + k ^ 2 * ((2 - k ^ 2) * sd(t, k) ^ 2 - nd(t, k) ^ 2) * nd(t, k) = 0`. -/
theorem isHillLinearSol_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) :
    PaperLib.ODE.IsHillLinearSol
      (fun t ↦ k ^ 2 * ((2 - k ^ 2) * jacobiSd k t ^ 2 - jacobiNd k t ^ 2)) (jacobiNd k) := by
  intro t
  have hderiv_eq : deriv (jacobiNd k) = fun s ↦ k ^ 2 * jacobiCd k s * jacobiSd k s :=
    funext (deriv_jacobiNd hk)
  have hd2 : HasDerivAt (deriv (jacobiNd k))
      ((k ^ 2 * (-(1 - k ^ 2) * jacobiNd k t * jacobiSd k t)) * jacobiSd k t +
        (k ^ 2 * jacobiCd k t) * (jacobiCd k t * jacobiNd k t)) t := by
    rw [hderiv_eq]
    exact ((hasDerivAt_jacobiCd_glaisher hk t).const_mul (k ^ 2)).mul
      (hasDerivAt_jacobiSd_glaisher hk t)
  refine ⟨(hasDerivAt_jacobiNd hk t).differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv]
  linear_combination k ^ 2 * jacobiNd k t * jacobiCd_sq_add_jacobiSd_sq hk t

/-! ### Quarter-period blow-up as `k → 1⁻`, concrete evaluations, and sharpness -/

private lemma tendsto_inv_sqrt_one_sub_sq_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ (√(1 - k ^ 2))⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous fun k : ℝ ↦ √(1 - k ^ 2) := by fun_prop
    simpa only [one_pow, sub_self, sqrt_zero] using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
    rw [mem_Ioi, sqrt_pos]
    nlinarith [hk.1, hk.2]

/-- Blow-up of the quarter-period value `nd(K(k), k) = (√(1 - k ^ 2))⁻¹ → +∞` as `k → 1⁻`. -/
theorem tendsto_jacobiNd_legendreK_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ jacobiNd k (legendreK k)) (𝓝[<] 1) atTop := by
  refine tendsto_inv_sqrt_one_sub_sq_nhdsLT_one.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  exact (jacobiNd_legendreK hk2).symm

/-- Blow-up of the quarter-period value `sd(K(k), k) = (√(1 - k ^ 2))⁻¹ → +∞` as `k → 1⁻`. -/
theorem tendsto_jacobiSd_legendreK_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ jacobiSd k (legendreK k)) (𝓝[<] 1) atTop := by
  refine tendsto_inv_sqrt_one_sub_sq_nhdsLT_one.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  rw [jacobiSd_legendreK hk2, one_div]

/-- At modulus `k = 1 / 2`, `sd(K(1 / 2), 1 / 2) = 2 / √3`. -/
theorem jacobiSd_one_half_legendreK :
    jacobiSd (1 / 2) (legendreK (1 / 2)) = 2 / √3 := by
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [jacobiSd_legendreK hk, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num,
    sqrt_div (by norm_num), h4]
  ring

/-- Unlike `sn`, `cn`, and `cd`, the unscaled quotient `sd` exceeds `1`:
at modulus `k = 1 / 2`, `1 < sd(K(1 / 2), 1 / 2)`. -/
theorem one_lt_jacobiSd_one_half_legendreK :
    1 < jacobiSd (1 / 2) (legendreK (1 / 2)) := by
  rw [jacobiSd_one_half_legendreK, one_lt_div (by positivity)]
  have h34 : √(3 : ℝ) < √(4 : ℝ) := sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  linarith

/-- Concrete evaluation of the second derivative of `cd` at `k = 1 / 2` and `u = 0`:
`cd''(0, 1 / 2) = -3 / 4`. -/
theorem deriv_deriv_jacobiCd_one_half_zero :
    deriv (deriv (jacobiCd (1 / 2))) 0 = -3 / 4 := by
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  rw [deriv_deriv_jacobiCd hk 0, jacobiCd_zero]
  norm_num

/-- Sharpness of the subcritical modulus hypothesis `k ^ 2 < 1`: at the critical modulus `k = 1`,
the denominator `dn(π / 2, 1)` vanishes. -/
theorem jacobiDn_one_pi_div_two : jacobiDn 1 (π / 2) = 0 := by
  rw [jacobiDn_def, jacobiSn_def, jacobiAm_of_one_le_sq (by norm_num), id_eq, sin_pi_div_two]
  norm_num

end PaperLib.Real
