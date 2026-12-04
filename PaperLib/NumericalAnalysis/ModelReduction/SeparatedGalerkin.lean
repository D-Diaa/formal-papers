/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Tangent
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

/-!
# Separated Representations, Proper Generalised Decomposition, and Weighted SVD Lower Bounds

Reusable variational and matrix-analytic foundations for separated approximations and Proper
Generalised Decomposition (PGD; Ammar–Mokdad–Chinesta–Keunings 2006, Nouy 2010,
Chinesta–Keunings–Leygue 2013) on product spaces $\alpha \times \beta$ and discrete grids
$n_1 \times n_2$: separated rank-`m` expansions, product $L^2(\mu \otimes \nu)$ mode amplitudes
with Fubini norm factorisation, guarded relative residuals, Fubini marginal and tensor-sum
operator factorisations, `(m + 1)`-th mode residual splitting, symmetric Galerkin Pythagorean
optimality, Nouy's coupled velocity-mode subspace update, discrete separated matrix rank bounds,
general `PosDef` (`CFC.sqrt`) and diagonal weighted SVD lower bounds, and `Fin 2` sharpness
witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `NumericalAnalysis.separatedExpansion`: rank-`m` separated expansion
  $\sum_{i = 0}^{m - 1} X_i(x) V_i(y)$ on `α × β`.
- `NumericalAnalysis.pgdModeAmplitude`, `NumericalAnalysis.pgdRelResidual`: product
  $L^2(\mu \otimes \nu)$ mode amplitude and alternating-direction relative amplitude residual.
- `NumericalAnalysis.pgdEnrichmentWeakEq`: sequential `(m + 1)`-th mode PGD weak equation.
- `NumericalAnalysis.pgdCoupledSubspace`: Nouy's coupled trial subspace associated with fixed
  first-coordinate modes `X`.
- `NumericalAnalysis.pgdPlanarWeightedBilin`: concrete weighted $L^2$ bilinear form on
  `Fin 2 × Fin 2 → ℝ`.
- `Matrix.separatedMatrix`: discrete rank-`m` separated matrix
  $\sum_{i = 0}^{m - 1} X_i V_i^{\mathsf{T}}$.
- `Matrix.cfcWeightedTruncatedSVD`: general `(Mx, My)`-weighted rank-`r` truncated SVD via
  `CFC.sqrt`.

## Main results

- `NumericalAnalysis.separatedExpansion_inv_smul_smul`,
  `NumericalAnalysis.pgdModeAmplitude_smul_inv_smul`,
  `NumericalAnalysis.sqrt_integral_prod_sq_eq_pgdModeAmplitude`,
  `NumericalAnalysis.pgdRelResidual_eq_zero_iff`: rescaling invariance, product $L^2$ norm
  factorisation, and relative residual definiteness.
- `NumericalAnalysis.integral_snd_mul_separatedExpansion`,
  `NumericalAnalysis.integral_fst_mul_separatedExpansion`,
  `NumericalAnalysis.integral_prod_separatedOperator`,
  `NumericalAnalysis.integral_prod_separatedOperator_separatedExpansion`,
  `NumericalAnalysis.pgdEnrichmentWeakEq_iff`: Fubini marginal/operator factorisations and
  `(m + 1)`-th mode residual splitting.
- `NumericalAnalysis.bilin_sub_self_eq_add_of_galerkin_orth`,
  `NumericalAnalysis.bilin_sub_self_le_of_galerkin_orth`,
  `NumericalAnalysis.bilin_sub_self_lt_of_galerkin_orth`,
  `NumericalAnalysis.forall_mem_pgdCoupledSubspace_bilin_eq_zero_iff`,
  `NumericalAnalysis.pgdCoupledUpdate_energy_eq_add`,
  `NumericalAnalysis.pgdCoupledUpdate_energy_le`,
  `NumericalAnalysis.pgdCoupledUpdate_energy_lt`: symmetric Galerkin Pythagorean optimality and
  Nouy's coupled velocity-mode subspace update.
- `Matrix.rank_separatedMatrix_le`,
  `Matrix.weightedFrobeniusNorm_eq_frobenius_of_transpose_mul_self`,
  `Matrix.weightedFrobeniusNorm_sub_cfcWeightedTruncatedSVD_le`,
  `Matrix.weightedFrobeniusNorm_sub_cfcWeightedTruncatedSVD_le_separatedMatrix`,
  `Matrix.cfcWeightedTruncatedSVD_diagonal_eq_weightedTruncatedSVD`,
  `Matrix.weightedFrobeniusNorm_sub_weightedTruncatedSVD_le_separatedMatrix`,
  `Matrix.frobenius_norm_sub_truncatedSVD_le_separatedMatrix`: separated matrix rank bound and
  general/diagonal/Euclidean weighted SVD lower bounds.
- `NumericalAnalysis.pgd_coupled_update_strict_witness_fin_two`,
  `Matrix.separatedMatrix_strict_svd_gap_witness_fin_two`: concrete `Fin 2` non-vacuity and
  sharpness witnesses.

## References

- A. Ammar, B. Mokdad, F. Chinesta, and R. Keunings, "A new family of solvers for some classes of
  multidimensional partial differential equations encountered in kinetic theory modeling of complex
  fluids", *J. Non-Newtonian Fluid Mech.* **139** (2006), no. 3, 153–176,
  doi:10.1016/j.jnnfm.2006.07.007.
- A. Nouy, "Proper Generalized Decompositions and Separated Representations for the Numerical
  Solution of High Dimensional Stochastic Problems", *Arch. Comput. Methods Eng.* **17** (2010),
  no. 4, 403–434, doi:10.1007/s11831-010-9054-1.
- F. Chinesta, R. Keunings, and A. Leygue, *The Proper Generalized Decomposition for Advanced
  Numerical Simulations*, SpringerBriefs in Applied Sciences and Technology, Springer, 2013,
  doi:10.1007/978-3-319-02865-1.
-/

public section

open MeasureTheory
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace NumericalAnalysis

/-! ### 1. Separated Rank-`m` Expansions, Mode Amplitudes, and Relative Residuals -/

section SeparatedExpansion

variable {α β : Type*}

/-- The rank-`m` separated expansion $\sum_{i = 0}^{m - 1} X_i(x) V_i(y)$ on `α × β`. -/
@[expose] def separatedExpansion (m : ℕ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ) (p : α × β) :
    ℝ :=
  ∑ i : Fin m, X i p.1 * V i p.2

/-- Function-level unfolding of `NumericalAnalysis.separatedExpansion`. -/
theorem separatedExpansion_def (m : ℕ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m X V = fun p ↦ ∑ i : Fin m, X i p.1 * V i p.2 := rfl

/-- Pointwise evaluation of `NumericalAnalysis.separatedExpansion`. -/
@[simp, grind =] theorem separatedExpansion_apply (m : ℕ) (X : Fin m → α → ℝ)
    (V : Fin m → β → ℝ) (p : α × β) :
    separatedExpansion m X V p = ∑ i : Fin m, X i p.1 * V i p.2 := rfl

/-- The `0`-mode separated expansion is identically zero. -/
@[simp, grind =] theorem separatedExpansion_zero (X : Fin 0 → α → ℝ) (V : Fin 0 → β → ℝ) :
    separatedExpansion 0 X V = 0 := by ext p; simp

/-- Separated expansion with zero first-coordinate modes vanishes identically. -/
@[simp, grind =] theorem separatedExpansion_zero_left (m : ℕ) (V : Fin m → β → ℝ) :
    separatedExpansion m (0 : Fin m → α → ℝ) V = 0 := by ext p; simp

/-- Separated expansion with zero second-coordinate modes vanishes identically. -/
@[simp, grind =] theorem separatedExpansion_zero_right (m : ℕ) (X : Fin m → α → ℝ) :
    separatedExpansion m X (0 : Fin m → β → ℝ) = 0 := by ext p; simp

/-- Single-mode separated expansion formula `separatedExpansion 1 X V p = X 0 p.1 * V 0 p.2`. -/
theorem separatedExpansion_one (X : Fin 1 → α → ℝ) (V : Fin 1 → β → ℝ) (p : α × β) :
    separatedExpansion 1 X V p = X 0 p.1 * V 0 p.2 := by simp [separatedExpansion_apply]

/-- Progressive `(m + 1)`-mode recurrence for `NumericalAnalysis.separatedExpansion` at `p`. -/
theorem separatedExpansion_succ (m : ℕ) (X : Fin (m + 1) → α → ℝ) (V : Fin (m + 1) → β → ℝ)
    (p : α × β) :
    separatedExpansion (m + 1) X V p =
      (∑ i : Fin m, X i.castSucc p.1 * V i.castSucc p.2) +
        X (Fin.last m) p.1 * V (Fin.last m) p.2 :=
  Fin.sum_univ_castSucc _

/-- Function-level progressive `(m + 1)`-mode splitting into prefix plus last rank-1 mode. -/
theorem separatedExpansion_succ_eq (m : ℕ) (X : Fin (m + 1) → α → ℝ) (V : Fin (m + 1) → β → ℝ) :
    separatedExpansion (m + 1) X V =
      separatedExpansion m (fun i ↦ X i.castSucc) (fun i ↦ V i.castSucc) +
        fun p ↦ X (Fin.last m) p.1 * V (Fin.last m) p.2 := by
  ext p; exact separatedExpansion_succ m X V p

/-- Additivity of `NumericalAnalysis.separatedExpansion` in the first-coordinate mode family. -/
theorem separatedExpansion_add_left (m : ℕ) (X₁ X₂ : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m (X₁ + X₂) V = separatedExpansion m X₁ V + separatedExpansion m X₂ V := by
  ext p; simp only [separatedExpansion_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `NumericalAnalysis.separatedExpansion` in the second-coordinate mode family. -/
theorem separatedExpansion_add_right (m : ℕ) (X : Fin m → α → ℝ) (V₁ V₂ : Fin m → β → ℝ) :
    separatedExpansion m X (V₁ + V₂) = separatedExpansion m X V₁ + separatedExpansion m X V₂ := by
  ext p; simp only [separatedExpansion_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `NumericalAnalysis.separatedExpansion` in the first-coordinate modes. -/
theorem separatedExpansion_smul_left (m : ℕ) (c : ℝ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m (c • X) V = c • separatedExpansion m X V := by
  ext p; simp only [separatedExpansion_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Scalar homogeneity of `NumericalAnalysis.separatedExpansion` in the second-coordinate modes. -/
theorem separatedExpansion_smul_right (m : ℕ) (c : ℝ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m X (c • V) = c • separatedExpansion m X V := by
  ext p
  simp only [separatedExpansion_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Subtraction linearity of `separatedExpansion` in the first-coordinate modes. -/
theorem separatedExpansion_sub_left (m : ℕ) (X₁ X₂ : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m (X₁ - X₂) V = separatedExpansion m X₁ V - separatedExpansion m X₂ V := by
  ext p; simp only [separatedExpansion_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Subtraction linearity of `separatedExpansion` in the second-coordinate modes. -/
theorem separatedExpansion_sub_right (m : ℕ) (X : Fin m → α → ℝ) (V₁ V₂ : Fin m → β → ℝ) :
    separatedExpansion m X (V₁ - V₂) = separatedExpansion m X V₁ - separatedExpansion m X V₂ := by
  ext p; simp only [separatedExpansion_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Pointwise rank-1 reciprocal rescaling invariance `(c⁻¹ * X x) * (c * V y) = X x * V y` for
`c ≠ 0`. -/
theorem inv_mul_mode_mul_eq {c : ℝ} (hc : c ≠ 0) (X : α → ℝ) (V : β → ℝ) (x : α) (y : β) :
    (c⁻¹ * X x) * (c * V y) = X x * V y := by
  calc (c⁻¹ * X x) * (c * V y) = (c⁻¹ * c) * (X x * V y) := by ring
    _ = X x * V y := by rw [inv_mul_cancel₀ hc, one_mul]

/-- Modewise reciprocal rescaling invariance of `NumericalAnalysis.separatedExpansion`. -/
theorem separatedExpansion_inv_smul_smul {m : ℕ} {c : Fin m → ℝ} (hc : ∀ i, c i ≠ 0)
    (X : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m (fun i ↦ (c i)⁻¹ • X i) (fun i ↦ c i • V i) =
      separatedExpansion m X V := by
  ext p; simp only [separatedExpansion_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ inv_mul_mode_mul_eq (hc i) (X i) (V i) p.1 p.2

/-- Uniform reciprocal rescaling invariance under `(c⁻¹ • X, c • V)` for `c ≠ 0`. -/
theorem separatedExpansion_const_inv_smul_smul {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (X : Fin m → α → ℝ) (V : Fin m → β → ℝ) :
    separatedExpansion m (c⁻¹ • X) (c • V) = separatedExpansion m X V :=
  separatedExpansion_inv_smul_smul (fun _ ↦ hc) X V

end SeparatedExpansion

section ModeAmplitudeAndResidual

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The product $L^2(\mu \otimes \nu)$ mode amplitude
$\sqrt{\int X(x)^2\,\mathrm{d}\mu(x)} \cdot \sqrt{\int V(y)^2\,\mathrm{d}\nu(y)}$. -/
@[expose] noncomputable def pgdModeAmplitude (μ : Measure α) (ν : Measure β) (X : α → ℝ)
    (V : β → ℝ) : ℝ :=
  √(∫ x, X x ^ 2 ∂μ) * √(∫ y, V y ^ 2 ∂ν)

/-- Unfolded definition of `NumericalAnalysis.pgdModeAmplitude`. -/
theorem pgdModeAmplitude_def (μ : Measure α) (ν : Measure β) (X : α → ℝ) (V : β → ℝ) :
    pgdModeAmplitude μ ν X V = √(∫ x, X x ^ 2 ∂μ) * √(∫ y, V y ^ 2 ∂ν) := rfl

/-- Nonnegativity of `NumericalAnalysis.pgdModeAmplitude`. -/
theorem pgdModeAmplitude_nonneg (μ : Measure α) (ν : Measure β) (X : α → ℝ) (V : β → ℝ) :
    0 ≤ pgdModeAmplitude μ ν X V := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Product mode amplitude vanishes when the first factor is identically zero. -/
@[simp, grind =] theorem pgdModeAmplitude_zero_left (μ : Measure α) (ν : Measure β) (V : β → ℝ) :
    pgdModeAmplitude μ ν 0 V = 0 := by simp [pgdModeAmplitude_def]

/-- Product mode amplitude vanishes when the second factor is identically zero. -/
@[simp, grind =] theorem pgdModeAmplitude_zero_right (μ : Measure α) (ν : Measure β) (X : α → ℝ) :
    pgdModeAmplitude μ ν X 0 = 0 := by simp [pgdModeAmplitude_def]

/-- Joint scalar homogeneity `pgdModeAmplitude μ ν (a • X) (b • V) = |a * b| * pgdModeAmplitude`. -/
theorem pgdModeAmplitude_smul (μ : Measure α) (ν : Measure β) (a b : ℝ) (X : α → ℝ) (V : β → ℝ) :
    pgdModeAmplitude μ ν (a • X) (b • V) = |a * b| * pgdModeAmplitude μ ν X V := by
  rw [pgdModeAmplitude_def, pgdModeAmplitude_def]
  have hX : ∫ x, (a • X) x ^ 2 ∂μ = a ^ 2 * ∫ x, X x ^ 2 ∂μ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]; exact integral_const_mul (a ^ 2) _
  have hV : ∫ y, (b • V) y ^ 2 ∂ν = b ^ 2 * ∫ y, V y ^ 2 ∂ν := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]; exact integral_const_mul (b ^ 2) _
  rw [hX, hV, Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, abs_mul]; ring

/-- Scale invariance of `pgdModeAmplitude` under `(c⁻¹ • X, c • V)` for `c ≠ 0`. -/
theorem pgdModeAmplitude_smul_inv_smul (μ : Measure α) (ν : Measure β) {c : ℝ} (hc : c ≠ 0)
    (X : α → ℝ) (V : β → ℝ) :
    pgdModeAmplitude μ ν (c⁻¹ • X) (c • V) = pgdModeAmplitude μ ν X V := by
  rw [pgdModeAmplitude_smul, inv_mul_cancel₀ hc, abs_one, one_mul]

/-- **Exact product $L^2(\mu \otimes \nu)$ norm factorisation** for `SFinite` measures `μ` and
`ν`. -/
theorem sqrt_integral_prod_sq_eq_pgdModeAmplitude (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (X : α → ℝ) (V : β → ℝ) :
    √(∫ p : α × β, (X p.1 * V p.2) ^ 2 ∂(μ.prod ν)) = pgdModeAmplitude μ ν X V := by
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x ↦ X x ^ 2) (fun y ↦ V y ^ 2),
    Real.sqrt_mul (integral_nonneg fun x ↦ sq_nonneg (X x)), pgdModeAmplitude_def]

end ModeAmplitudeAndResidual

section RelativeResidual

/-- Relative mode-amplitude residual `|aCurr - aPrev| / aPrev` in alternating-direction PGD. -/
@[expose] noncomputable def pgdRelResidual (aPrev aCurr : ℝ) : ℝ := |aCurr - aPrev| / aPrev

/-- Unfolded definition of `NumericalAnalysis.pgdRelResidual`. -/
theorem pgdRelResidual_def (aPrev aCurr : ℝ) :
    pgdRelResidual aPrev aCurr = |aCurr - aPrev| / aPrev := rfl

/-- The relative amplitude residual of an amplitude with itself is zero. -/
@[simp, grind =] theorem pgdRelResidual_self (a : ℝ) : pgdRelResidual a a = 0 := by
  simp [pgdRelResidual_def]

/-- Nonnegativity of `NumericalAnalysis.pgdRelResidual` when `0 < aPrev`. -/
theorem pgdRelResidual_nonneg {aPrev : ℝ} (ha : 0 < aPrev) (aCurr : ℝ) :
    0 ≤ pgdRelResidual aPrev aCurr := div_nonneg (abs_nonneg _) ha.le

/-- Definiteness of `NumericalAnalysis.pgdRelResidual` when `0 < aPrev`. -/
theorem pgdRelResidual_eq_zero_iff {aPrev : ℝ} (ha : 0 < aPrev) {aCurr : ℝ} :
    pgdRelResidual aPrev aCurr = 0 ↔ aCurr = aPrev := by
  rw [pgdRelResidual_def, div_eq_zero_iff, or_iff_left ha.ne', abs_eq_zero, sub_eq_zero]

end RelativeResidual

/-! ### 2. Fubini Factorisation of Marginal Moments and Separated Bilinear Operators -/

section FubiniFactorization

/-- **Second-coordinate marginal moment factorisation** for `separatedExpansion`. -/
theorem integral_snd_mul_separatedExpansion {α β : Type*} [MeasurableSpace β] {ν : Measure β}
    {m : ℕ} (w : β → ℝ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ)
    (hInt : ∀ i : Fin m, Integrable (fun y ↦ w y * V i y) ν) (x : α) :
    ∫ y, w y * separatedExpansion m X V (x, y) ∂ν = ∑ i : Fin m, X i x * ∫ y, w y * V i y ∂ν := by
  have hexp : (fun y ↦ w y * separatedExpansion m X V (x, y)) =
      fun y ↦ ∑ i : Fin m, X i x * (w y * V i y) := by
    ext y; simp only [separatedExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦ (hInt i).const_mul (X i x)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (X i x) _

/-- **First-coordinate marginal moment factorisation** for `separatedExpansion`. -/
theorem integral_fst_mul_separatedExpansion {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℕ} (w : α → ℝ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ)
    (hInt : ∀ i : Fin m, Integrable (fun x ↦ w x * X i x) μ) (y : β) :
    ∫ x, w x * separatedExpansion m X V (x, y) ∂μ = ∑ i : Fin m, (∫ x, w x * X i x ∂μ) * V i y := by
  have hexp : (fun x ↦ w x * separatedExpansion m X V (x, y)) =
      fun x ↦ ∑ i : Fin m, (w x * X i x) * V i y := by
    ext x; simp only [separatedExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦ (hInt i).mul_const (V i y)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const (V i y) _

/-- **Separated tensor-sum operator weak-form factorisation** over `μ.prod ν`. -/
theorem integral_prod_separatedOperator {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {r : ℕ}
    (A : Fin r → (α → ℝ) → (α → ℝ)) (B : Fin r → (β → ℝ) → (β → ℝ))
    (Xstar X : α → ℝ) (Vstar V : β → ℝ)
    (hIntX : ∀ a : Fin r, Integrable (fun x ↦ Xstar x * A a X x) μ)
    (hIntV : ∀ a : Fin r, Integrable (fun y ↦ Vstar y * B a V y) ν) :
    ∫ p : α × β, (Xstar p.1 * Vstar p.2) * (∑ a : Fin r, A a X p.1 * B a V p.2) ∂(μ.prod ν) =
      ∑ a : Fin r, (∫ x, Xstar x * A a X x ∂μ) * (∫ y, Vstar y * B a V y ∂ν) := by
  have hexp : (fun p : α × β ↦ (Xstar p.1 * Vstar p.2) * ∑ a : Fin r, A a X p.1 * B a V p.2) =
      fun p : α × β ↦ ∑ a : Fin r, (Xstar p.1 * A a X p.1) * (Vstar p.2 * B a V p.2) := by
    ext p; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun a _ ↦ (hIntX a).mul_prod (hIntV a)]
  exact Finset.sum_congr rfl fun a _ ↦
    integral_prod_mul (fun x ↦ Xstar x * A a X x) (fun y ↦ Vstar y * B a V y)

/-- Multi-mode version of `NumericalAnalysis.integral_prod_separatedOperator` across `m` modes. -/
theorem integral_prod_separatedOperator_separatedExpansion {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {r m : ℕ}
    (A : Fin r → (α → ℝ) → (α → ℝ)) (B : Fin r → (β → ℝ) → (β → ℝ))
    (Xstar : α → ℝ) (Vstar : β → ℝ) (X : Fin m → α → ℝ) (V : Fin m → β → ℝ)
    (hIntX : ∀ (a : Fin r) (i : Fin m), Integrable (fun x ↦ Xstar x * A a (X i) x) μ)
    (hIntV : ∀ (a : Fin r) (i : Fin m), Integrable (fun y ↦ Vstar y * B a (V i) y) ν) :
    ∫ p : α × β, (Xstar p.1 * Vstar p.2) *
        (∑ a : Fin r, ∑ i : Fin m, A a (X i) p.1 * B a (V i) p.2) ∂(μ.prod ν) =
      ∑ a : Fin r, ∑ i : Fin m,
        (∫ x, Xstar x * A a (X i) x ∂μ) * (∫ y, Vstar y * B a (V i) y ∂ν) := by
  have hexp : (fun p : α × β ↦ (Xstar p.1 * Vstar p.2) *
        ∑ a : Fin r, ∑ i : Fin m, A a (X i) p.1 * B a (V i) p.2) =
      fun p : α × β ↦ ∑ a : Fin r, (Xstar p.1 * Vstar p.2) *
        ∑ i : Fin m, A a (X i) p.1 * B a (V i) p.2 := by ext p; exact Finset.mul_sum _ _ _
  have htermInt : ∀ a : Fin r, Integrable (fun p : α × β ↦ (Xstar p.1 * Vstar p.2) *
      ∑ i : Fin m, A a (X i) p.1 * B a (V i) p.2) (μ.prod ν) := fun a ↦ by
    have hsum : (fun p : α × β ↦ (Xstar p.1 * Vstar p.2) *
          ∑ i : Fin m, A a (X i) p.1 * B a (V i) p.2) =
        fun p : α × β ↦ ∑ i : Fin m,
          (Xstar p.1 * A a (X i) p.1) * (Vstar p.2 * B a (V i) p.2) := by
      ext p; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hIntX a i).mul_prod (hIntV a i)
  rw [hexp, integral_finsetSum Finset.univ fun a _ ↦ htermInt a]
  exact Finset.sum_congr rfl fun a _ ↦
    integral_prod_separatedOperator (fun i _ ↦ A a (X i)) (fun i _ ↦ B a (V i)) Xstar 0 Vstar 0
      (fun i ↦ hIntX a i) (fun i ↦ hIntV a i)

/-- The sequential `(m + 1)`-th mode PGD weak equation
`B (separatedExpansion (m + 1) X V) w = ℓ w`. -/
@[expose] def pgdEnrichmentWeakEq {α β : Type*}
    (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ) (ℓ : (α × β → ℝ) →ₗ[ℝ] ℝ)
    (m : ℕ) (X : Fin (m + 1) → α → ℝ) (V : Fin (m + 1) → β → ℝ) (w : α × β → ℝ) : Prop :=
  B (separatedExpansion (m + 1) X V) w = ℓ w

/-- Unfolded definition of `NumericalAnalysis.pgdEnrichmentWeakEq`. -/
theorem pgdEnrichmentWeakEq_def {α β : Type*}
    (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ) (ℓ : (α × β → ℝ) →ₗ[ℝ] ℝ)
    (m : ℕ) (X : Fin (m + 1) → α → ℝ) (V : Fin (m + 1) → β → ℝ) (w : α × β → ℝ) :
    pgdEnrichmentWeakEq B ℓ m X V w ↔ B (separatedExpansion (m + 1) X V) w = ℓ w := Iff.rfl

/-- **Sequential `(m + 1)`-th mode weak residual splitting**. -/
@[simp, grind =] theorem pgdEnrichmentWeakEq_iff {α β : Type*}
    (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ) (ℓ : (α × β → ℝ) →ₗ[ℝ] ℝ)
    (m : ℕ) (X : Fin (m + 1) → α → ℝ) (V : Fin (m + 1) → β → ℝ) (w : α × β → ℝ) :
    pgdEnrichmentWeakEq B ℓ m X V w ↔
      B (fun p ↦ X (Fin.last m) p.1 * V (Fin.last m) p.2) w =
        ℓ w - B (separatedExpansion m (fun i ↦ X i.castSucc) (fun i ↦ V i.castSucc)) w := by
  rw [pgdEnrichmentWeakEq_def, separatedExpansion_succ_eq, map_add, LinearMap.add_apply]
  constructor <;> intro h <;> linarith

end FubiniFactorization

/-! ### 3. Galerkin Orthogonality and Nouy's Coupled Subspace Update -/

section GalerkinAndCoupledUpdate

section AbstractBilinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Exact symmetric Galerkin Pythagorean identity** for `u_S ∈ S` orthogonal to `S`. -/
theorem bilin_sub_self_eq_add_of_galerkin_orth (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y : E, B x y = B y x) {S : Submodule ℝ E} {u u_S : E}
    (hu_S : u_S ∈ S) (horth : ∀ w ∈ S, B (u - u_S) w = 0) {v : E} (hv : v ∈ S) :
    B (u - v) (u - v) = B (u - u_S) (u - u_S) + B (u_S - v) (u_S - v) := by
  have h1 : B (u - u_S) (u_S - v) = 0 := horth (u_S - v) (S.sub_mem hu_S hv)
  have h2 : B (u_S - v) (u - u_S) = 0 := by rw [hsymm, h1]
  have hsplit : u - v = (u - u_S) + (u_S - v) := by abel
  rw [hsplit, map_add B, LinearMap.add_apply, map_add (B (u - u_S)), map_add (B (u_S - v)), h1, h2]
  ring

/-- **Symmetric positive-semidefinite Galerkin best-approximation optimality**. -/
theorem bilin_sub_self_le_of_galerkin_orth (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y : E, B x y = B y x) (hpsd : ∀ z : E, 0 ≤ B z z)
    {S : Submodule ℝ E} {u u_S : E} (hu_S : u_S ∈ S) (horth : ∀ w ∈ S, B (u - u_S) w = 0)
    {v : E} (hv : v ∈ S) : B (u - u_S) (u - u_S) ≤ B (u - v) (u - v) := by
  rw [bilin_sub_self_eq_add_of_galerkin_orth B hsymm hu_S horth hv]
  exact le_add_of_nonneg_right (hpsd (u_S - v))

/-- **Strict Galerkin energy improvement** when `0 < B (u_S - v) (u_S - v)`. -/
theorem bilin_sub_self_lt_of_galerkin_orth (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y : E, B x y = B y x) {S : Submodule ℝ E} {u u_S : E}
    (hu_S : u_S ∈ S) (horth : ∀ w ∈ S, B (u - u_S) w = 0) {v : E} (hv : v ∈ S)
    (hpos : 0 < B (u_S - v) (u_S - v)) : B (u - u_S) (u - u_S) < B (u - v) (u - v) := by
  rw [bilin_sub_self_eq_add_of_galerkin_orth B hsymm hu_S horth hv]; linarith

end AbstractBilinear

section CoupledSubspace

variable {α β : Type*}

/-- Nouy's (2010) coupled PGD trial subspace associated with fixed spatial modes `X`. -/
@[expose] def pgdCoupledSubspace (m : ℕ) (X : Fin m → α → ℝ) : Submodule ℝ (α × β → ℝ) where
  carrier := {u | ∃ W : Fin m → β → ℝ, separatedExpansion m X W = u}
  zero_mem' := ⟨0, separatedExpansion_zero_right m X⟩
  add_mem' := by
    rintro _ _ ⟨W₁, rfl⟩ ⟨W₂, rfl⟩; exact ⟨W₁ + W₂, separatedExpansion_add_right m X _ _⟩
  smul_mem' := by rintro c _ ⟨W, rfl⟩; exact ⟨c • W, separatedExpansion_smul_right m c X W⟩

/-- Carrier unfolding of `NumericalAnalysis.pgdCoupledSubspace`. -/
theorem pgdCoupledSubspace_def (m : ℕ) (X : Fin m → α → ℝ) :
    (pgdCoupledSubspace (β := β) m X : Set (α × β → ℝ)) =
      {u | ∃ W : Fin m → β → ℝ, separatedExpansion m X W = u} := rfl

/-- Membership characterisation for `NumericalAnalysis.pgdCoupledSubspace`. -/
@[simp, grind =] theorem mem_pgdCoupledSubspace_iff {m : ℕ} {X : Fin m → α → ℝ} {u : α × β → ℝ} :
    u ∈ pgdCoupledSubspace m X ↔ ∃ W : Fin m → β → ℝ, separatedExpansion m X W = u := Iff.rfl

/-- Every `m`-mode separated expansion with first-coordinate modes `X` lies in
`pgdCoupledSubspace m X`. -/
theorem separatedExpansion_mem_pgdCoupledSubspace (m : ℕ) (X : Fin m → α → ℝ)
    (W : Fin m → β → ℝ) : separatedExpansion m X W ∈ pgdCoupledSubspace m X := ⟨W, rfl⟩

/-- Every single rank-1 test mode `(x, y) ↦ X k x * w y` lies in `pgdCoupledSubspace m X`. -/
theorem singleMode_mem_pgdCoupledSubspace {m : ℕ} (X : Fin m → α → ℝ) (k : Fin m) (w : β → ℝ) :
    (fun p : α × β ↦ X k p.1 * w p.2) ∈ pgdCoupledSubspace m X := by
  refine ⟨fun i ↦ if i = k then w else 0, ?_⟩
  ext p; simp [separatedExpansion_apply, apply_ite (fun f : β → ℝ ↦ f p.2)]

/-- A residual `r` is `B`-orthogonal to `pgdCoupledSubspace m X` iff it is `B`-orthogonal to every
rank-1 test function `(x, y) ↦ X k x * w y`. -/
theorem forall_mem_pgdCoupledSubspace_bilin_eq_zero_iff
    (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ) (m : ℕ) (X : Fin m → α → ℝ) (r : α × β → ℝ) :
    (∀ z ∈ pgdCoupledSubspace m X, B r z = 0) ↔
      ∀ (k : Fin m) (w : β → ℝ), B r (fun p ↦ X k p.1 * w p.2) = 0 := by
  refine ⟨fun h k w ↦ h _ (singleMode_mem_pgdCoupledSubspace X k w), fun h z hz ↦ ?_⟩
  obtain ⟨W, rfl⟩ := hz
  have hsum : separatedExpansion m X W = ∑ k : Fin m, fun p : α × β ↦ X k p.1 * W k p.2 := by
    ext p; simp [separatedExpansion_apply]
  rw [hsum, map_sum]; exact Finset.sum_eq_zero fun k _ ↦ h k (W k)

/-- **Pythagorean energy decomposition for Nouy's coupled PGD subspace update**. -/
theorem pgdCoupledUpdate_energy_eq_add (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ)
    (hsymm : ∀ f g : α × β → ℝ, B f g = B g f)
    {m : ℕ} {X : Fin m → α → ℝ} {u : α × β → ℝ} {V_upd : Fin m → β → ℝ}
    (horth : ∀ (k : Fin m) (w : β → ℝ),
      B (u - separatedExpansion m X V_upd) (fun p ↦ X k p.1 * w p.2) = 0)
    (V_greedy : Fin m → β → ℝ) :
    B (u - separatedExpansion m X V_greedy) (u - separatedExpansion m X V_greedy) =
      B (u - separatedExpansion m X V_upd) (u - separatedExpansion m X V_upd) +
        B (separatedExpansion m X V_upd - separatedExpansion m X V_greedy)
          (separatedExpansion m X V_upd - separatedExpansion m X V_greedy) :=
  bilin_sub_self_eq_add_of_galerkin_orth B hsymm
    (separatedExpansion_mem_pgdCoupledSubspace m X V_upd)
    ((forall_mem_pgdCoupledSubspace_bilin_eq_zero_iff B m X _).mpr horth)
    (separatedExpansion_mem_pgdCoupledSubspace m X V_greedy)

/-- **Optimality of Nouy's coupled PGD velocity-mode subspace update**. -/
theorem pgdCoupledUpdate_energy_le (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ)
    (hsymm : ∀ f g : α × β → ℝ, B f g = B g f) (hpsd : ∀ z : α × β → ℝ, 0 ≤ B z z)
    {m : ℕ} {X : Fin m → α → ℝ} {u : α × β → ℝ} {V_upd : Fin m → β → ℝ}
    (horth : ∀ (k : Fin m) (w : β → ℝ),
      B (u - separatedExpansion m X V_upd) (fun p ↦ X k p.1 * w p.2) = 0)
    (V_greedy : Fin m → β → ℝ) :
    B (u - separatedExpansion m X V_upd) (u - separatedExpansion m X V_upd) ≤
      B (u - separatedExpansion m X V_greedy) (u - separatedExpansion m X V_greedy) :=
  bilin_sub_self_le_of_galerkin_orth B hsymm hpsd
    (separatedExpansion_mem_pgdCoupledSubspace m X V_upd)
    ((forall_mem_pgdCoupledSubspace_bilin_eq_zero_iff B m X _).mpr horth)
    (separatedExpansion_mem_pgdCoupledSubspace m X V_greedy)

/-- **Strict energy improvement of Nouy's coupled PGD subspace update**. -/
theorem pgdCoupledUpdate_energy_lt (B : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) →ₗ[ℝ] ℝ)
    (hsymm : ∀ f g : α × β → ℝ, B f g = B g f)
    {m : ℕ} {X : Fin m → α → ℝ} {u : α × β → ℝ} {V_upd V_greedy : Fin m → β → ℝ}
    (horth : ∀ (k : Fin m) (w : β → ℝ),
      B (u - separatedExpansion m X V_upd) (fun p ↦ X k p.1 * w p.2) = 0)
    (hpos : 0 < B (separatedExpansion m X V_upd - separatedExpansion m X V_greedy)
      (separatedExpansion m X V_upd - separatedExpansion m X V_greedy)) :
    B (u - separatedExpansion m X V_upd) (u - separatedExpansion m X V_upd) <
      B (u - separatedExpansion m X V_greedy) (u - separatedExpansion m X V_greedy) :=
  bilin_sub_self_lt_of_galerkin_orth B hsymm
    (separatedExpansion_mem_pgdCoupledSubspace m X V_upd)
    ((forall_mem_pgdCoupledSubspace_bilin_eq_zero_iff B m X _).mpr horth)
    (separatedExpansion_mem_pgdCoupledSubspace m X V_greedy) hpos

end CoupledSubspace

end GalerkinAndCoupledUpdate

/-! ### 4. Concrete `Fin 2 × Fin 2` Witness for Coupled Subspace Update vs Greedy PGD -/

section CoupledUpdateWitness

/-- Weighted $L^2$ bilinear form on `Fin 2 × Fin 2 → ℝ` with weights `![2, 1]` and `![1, 3]`. -/
@[expose] def pgdPlanarWeightedBilin : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun f g ↦ ∑ i : Fin 2, ∑ j : Fin 2, (![2, 1] i * ![1, 3] j : ℝ) * f (i, j) * g (i, j))
    (fun f₁ f₂ g ↦ by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun f g₁ g₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Pointwise evaluation formula for `NumericalAnalysis.pgdPlanarWeightedBilin`. -/
@[simp, grind =] theorem pgdPlanarWeightedBilin_apply (f g : Fin 2 × Fin 2 → ℝ) :
    pgdPlanarWeightedBilin f g =
      ∑ i : Fin 2, ∑ j : Fin 2, (![2, 1] i * ![1, 3] j : ℝ) * f (i, j) * g (i, j) := rfl

/-- **Sharpness witness on `Fin 2 × Fin 2` for Nouy's coupled PGD subspace update**: exact 2-step
greedy PGD leaves energy error `8 / 9 > 0`, whereas the coupled 2-mode update achieves `0`. -/
theorem pgd_coupled_update_strict_witness_fin_two :
    let B := pgdPlanarWeightedBilin
    let X : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 1]]
    let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 2 else 0
    let V_greedy : Fin 2 → Fin 2 → ℝ := ![![4 / 3, 0], ![-4 / 3, 0]]
    let V_upd : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![-2, 0]]
    (∀ f g, B f g = B g f) ∧ (∀ z, 0 ≤ B z z) ∧ (∀ z, z ≠ 0 → 0 < B z z) ∧
      (∀ w : Fin 2 → ℝ,
        B (u - fun p ↦ X 0 p.1 * V_greedy 0 p.2) (fun p ↦ X 0 p.1 * w p.2) = 0) ∧
      (∀ w : Fin 2 → ℝ,
        pgdEnrichmentWeakEq B (B u) 1 X V_greedy (fun p ↦ X 1 p.1 * w p.2)) ∧
      (∀ (k : Fin 2) (w : Fin 2 → ℝ),
        B (u - separatedExpansion 2 X V_upd) (fun p ↦ X k p.1 * w p.2) = 0) ∧
      B (u - separatedExpansion 2 X V_upd) (u - separatedExpansion 2 X V_upd) = 0 ∧
      B (u - separatedExpansion 2 X V_greedy) (u - separatedExpansion 2 X V_greedy) = 8 / 9 ∧
      B (u - separatedExpansion 2 X V_upd) (u - separatedExpansion 2 X V_upd) <
        B (u - separatedExpansion 2 X V_greedy) (u - separatedExpansion 2 X V_greedy) := by
  dsimp only
  set B := pgdPlanarWeightedBilin
  set X : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 1]]
  set u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 2 else 0
  set V_greedy : Fin 2 → Fin 2 → ℝ := ![![4 / 3, 0], ![-4 / 3, 0]]
  set V_upd : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![-2, 0]]
  -- Step 1: Verify symmetry, positive semidefiniteness, and positive definiteness of `B`.
  have hsymm : ∀ f g, B f g = B g f := fun f g ↦ by
    simp only [B, pgdPlanarWeightedBilin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpsd : ∀ z, 0 ≤ B z z := fun z ↦ by
    simp only [B, pgdPlanarWeightedBilin_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z (0, 0)), sq_nonneg (z (0, 1)),
      sq_nonneg (z (1, 0)), sq_nonneg (z (1, 1))]
  have hpd : ∀ z, z ≠ 0 → 0 < B z z := fun z hz ↦ by
    have hex : z (0, 0) ≠ 0 ∨ z (0, 1) ≠ 0 ∨ z (1, 0) ≠ 0 ∨ z (1, 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [hall]
    simp only [B, pgdPlanarWeightedBilin_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have s00 := sq_nonneg (z (0, 0))
    have s01 := sq_nonneg (z (0, 1))
    have s10 := sq_nonneg (z (1, 0))
    have s11 := sq_nonneg (z (1, 1))
    rcases hex with h | h | h | h <;> nlinarith [sq_pos_of_ne_zero h]
  -- Step 2: Check both sequential greedy PGD weak equations and compute the greedy energy error.
  have hstep1 : ∀ w : Fin 2 → ℝ,
      B (u - fun p ↦ X 0 p.1 * V_greedy 0 p.2) (fun p ↦ X 0 p.1 * w p.2) = 0 := fun w ↦ by
    simp only [B, u, X, V_greedy, pgdPlanarWeightedBilin_apply, Pi.sub_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hstep2 : ∀ w : Fin 2 → ℝ,
      pgdEnrichmentWeakEq B (B u) 1 X V_greedy (fun p ↦ X 1 p.1 * w p.2) := fun w ↦ by
    rw [pgdEnrichmentWeakEq_def]
    change B (separatedExpansion 2 X V_greedy) (fun p ↦ X 1 p.1 * w p.2) =
      B u (fun p ↦ X 1 p.1 * w p.2)
    simp only [B, u, X, V_greedy, pgdPlanarWeightedBilin_apply, separatedExpansion_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have herr_gr :
      B (u - separatedExpansion 2 X V_greedy) (u - separatedExpansion 2 X V_greedy) = 8 / 9 := by
    simp only [B, u, X, V_greedy, pgdPlanarWeightedBilin_apply, separatedExpansion_apply,
      Pi.sub_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  -- Step 3: Verify exact reconstruction by the coupled 2-mode update and strict error gap.
  have hupd_eq : separatedExpansion 2 X V_upd = u := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [u, X, V_upd, separatedExpansion_apply, Fin.sum_univ_two]
  have horth_upd : ∀ (k : Fin 2) (w : Fin 2 → ℝ),
      B (u - separatedExpansion 2 X V_upd) (fun p ↦ X k p.1 * w p.2) = 0 := fun k w ↦ by
    rw [hupd_eq, sub_self, map_zero, LinearMap.zero_apply]
  have herr_upd : B (u - separatedExpansion 2 X V_upd) (u - separatedExpansion 2 X V_upd) = 0 := by
    rw [hupd_eq, sub_self, map_zero]
  exact ⟨hsymm, hpsd, hpd, hstep1, hstep2, horth_upd, herr_upd, herr_gr, by
    rw [herr_upd, herr_gr]; norm_num⟩

end CoupledUpdateWitness

end NumericalAnalysis

namespace Matrix

/-! ### 5. Discrete Separated Matrix Rank and Weighted SVD Optimality Lower Bound -/

section SeparatedMatrix

variable {n₁ n₂ : Type*}

/-- The discrete rank-`m` separated matrix $\sum_{i = 0}^{m - 1} X_i V_i^{\mathsf{T}}$ formed as the
finite sum of rank-1 outer products `Matrix.vecMulVec (X i) (V i)`. -/
@[expose] def separatedMatrix (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ) :
    Matrix n₁ n₂ ℝ :=
  ∑ i : Fin m, Matrix.vecMulVec (X i) (V i)

/-- Unfolded definition of `Matrix.separatedMatrix`. -/
theorem separatedMatrix_def (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ) :
    separatedMatrix m X V = ∑ i : Fin m, Matrix.vecMulVec (X i) (V i) := rfl

/-- Entrywise evaluation of `Matrix.separatedMatrix`. -/
@[simp, grind =] theorem separatedMatrix_apply (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ)
    (j : n₁) (k : n₂) : separatedMatrix m X V j k = ∑ i : Fin m, X i j * V i k := by
  simp [separatedMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The `0`-mode discrete separated matrix is the zero matrix. -/
@[simp, grind =] theorem separatedMatrix_zero (X : Fin 0 → n₁ → ℝ) (V : Fin 0 → n₂ → ℝ) :
    separatedMatrix 0 X V = 0 := by ext j k; simp

/-- Entrywise agreement between `separatedMatrix` and `NumericalAnalysis.separatedExpansion`. -/
theorem separatedMatrix_apply_eq_separatedExpansion (m : ℕ) (X : Fin m → n₁ → ℝ)
    (V : Fin m → n₂ → ℝ) (j : n₁) (k : n₂) :
    separatedMatrix m X V j k = NumericalAnalysis.separatedExpansion m X V (j, k) := by simp

/-- Progressive `(m + 1)`-mode outer-product recurrence for `Matrix.separatedMatrix`. -/
theorem separatedMatrix_succ (m : ℕ) (X : Fin (m + 1) → n₁ → ℝ) (V : Fin (m + 1) → n₂ → ℝ) :
    separatedMatrix (m + 1) X V =
      separatedMatrix m (fun i ↦ X i.castSucc) (fun i ↦ V i.castSucc) +
        Matrix.vecMulVec (X (Fin.last m)) (V (Fin.last m)) := Fin.sum_univ_castSucc _

/-- Factor-matrix product representation `separatedMatrix m X V = U_X * U_Vᵀ`. -/
theorem separatedMatrix_eq_mul_transpose (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ) :
    separatedMatrix m X V = (Matrix.of fun j i ↦ X i j) * (Matrix.of fun k i ↦ V i k)ᵀ := by
  ext j k; simp [Matrix.mul_apply]

/-- **Discrete separated matrix rank bound**: `(separatedMatrix m X V).rank ≤ m`. -/
theorem rank_separatedMatrix_le [Fintype n₂] (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ) :
    (separatedMatrix m X V).rank ≤ m := by
  rw [separatedMatrix_eq_mul_transpose]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin m))

end SeparatedMatrix

section GramFrobeniusIsometry

open scoped Matrix.Norms.Frobenius

/-- **Gram-factor Frobenius isometric correspondence**: whenever `Axᵀ * Ax = Mx` and
`Ayᵀ * Ay = My`, `weightedFrobeniusNorm Mx My Z = ‖Ax * Z * Ayᵀ‖`. -/
theorem weightedFrobeniusNorm_eq_frobenius_of_transpose_mul_self
    {n₁ n₂ mx ny : Type*} [Fintype n₁] [Fintype n₂] [Fintype mx] [Fintype ny]
    {Mx : Matrix n₁ n₁ ℝ} {My : Matrix n₂ n₂ ℝ} {Ax : Matrix mx n₁ ℝ} {Ay : Matrix ny n₂ ℝ}
    (hMx : Axᵀ * Ax = Mx) (hMy : Ayᵀ * Ay = My) (Z : Matrix n₁ n₂ ℝ) :
    weightedFrobeniusNorm Mx My Z = ‖Ax * Z * Ayᵀ‖ := by
  have hsq : weightedFrobeniusNormSq Mx My Z = ‖Ax * Z * Ayᵀ‖ ^ 2 := by
    rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_eq_sum_of_transpose_mul_self hMx hMy,
      ← frobenius_real_inner_eq_sum_mul, real_inner_self_eq_norm_sq]
  rw [weightedFrobeniusNorm_def, hsq, Real.sqrt_sq (norm_nonneg _)]

end GramFrobeniusIsometry

section WeightedSVDLowerBound

open scoped MatrixOrder

variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- General `(Mx, My)`-weighted rank-`r` truncated SVD of `H : Matrix n₁ n₂ ℝ` via `CFC.sqrt`:
$(M_x^{1/2})^{-1} \cdot \mathrm{truncatedSVD}_r(M_x^{1/2} H M_y^{1/2}) \cdot (M_y^{1/2})^{-1}$. -/
@[expose] noncomputable def cfcWeightedTruncatedSVD (Mx : Matrix n₁ n₁ ℝ) (My : Matrix n₂ n₂ ℝ)
    (H : Matrix n₁ n₂ ℝ) (r : ℕ) : Matrix n₁ n₂ ℝ :=
  (CFC.sqrt Mx)⁻¹ * (CFC.sqrt Mx * H * CFC.sqrt My).truncatedSVD r * (CFC.sqrt My)⁻¹

/-- Unfolded definition of `Matrix.cfcWeightedTruncatedSVD`. -/
theorem cfcWeightedTruncatedSVD_def (Mx : Matrix n₁ n₁ ℝ) (My : Matrix n₂ n₂ ℝ)
    (H : Matrix n₁ n₂ ℝ) (r : ℕ) :
    cfcWeightedTruncatedSVD Mx My H r =
      (CFC.sqrt Mx)⁻¹ * (CFC.sqrt Mx * H * CFC.sqrt My).truncatedSVD r * (CFC.sqrt My)⁻¹ := rfl

/-- Rank-`0` CFC-weighted truncated SVD is the zero matrix. -/
@[simp, grind =] theorem cfcWeightedTruncatedSVD_zero_right (Mx : Matrix n₁ n₁ ℝ)
    (My : Matrix n₂ n₂ ℝ) (H : Matrix n₁ n₂ ℝ) :
    cfcWeightedTruncatedSVD Mx My H 0 = 0 := by
  rw [cfcWeightedTruncatedSVD_def, truncatedSVD_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The rank of `cfcWeightedTruncatedSVD Mx My H r` is at most `r`. -/
theorem rank_cfcWeightedTruncatedSVD_le (Mx : Matrix n₁ n₁ ℝ) (My : Matrix n₂ n₂ ℝ)
    (H : Matrix n₁ n₂ ℝ) (r : ℕ) : (cfcWeightedTruncatedSVD Mx My H r).rank ≤ r := by
  rw [cfcWeightedTruncatedSVD_def]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_truncatedSVD_le _ r))

private lemma cfcSqrt_transpose_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    (open scoped Classical in (CFC.sqrt M)ᵀ = CFC.sqrt M) := by
  classical
  rw [← conjTranspose_eq_transpose_of_trivial,
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]

/-- **General positive-definite weighted Eckart–Young–Mirsky optimality** over all `Z` with
`Z.rank ≤ r`. -/
theorem weightedFrobeniusNorm_sub_cfcWeightedTruncatedSVD_le
    {Mx : Matrix n₁ n₁ ℝ} {My : Matrix n₂ n₂ ℝ} (hMx : Mx.PosDef) (hMy : My.PosDef)
    (H : Matrix n₁ n₂ ℝ) (r : ℕ) {Z : Matrix n₁ n₂ ℝ} (hZ : Z.rank ≤ r) :
    weightedFrobeniusNorm Mx My (H - cfcWeightedTruncatedSVD Mx My H r) ≤
      weightedFrobeniusNorm Mx My (H - Z) := by
  open scoped Matrix.Norms.Frobenius in
  -- Step 1: Establish symmetry, Gram factorisation, and invertibility of the matrix square roots.
  have hRxT : (CFC.sqrt Mx)ᵀ = CFC.sqrt Mx := by convert cfcSqrt_transpose_eq Mx
  have hRyT : (CFC.sqrt My)ᵀ = CFC.sqrt My := by convert cfcSqrt_transpose_eq My
  have hRx : (CFC.sqrt Mx)ᵀ * CFC.sqrt Mx = Mx := by
    rw [hRxT]; exact CFC.sqrt_mul_sqrt_self Mx hMx.posSemidef.nonneg
  have hRy : (CFC.sqrt My)ᵀ * CFC.sqrt My = My := by
    rw [hRyT]; exact CFC.sqrt_mul_sqrt_self My hMy.posSemidef.nonneg
  have hRxDet : IsUnit (CFC.sqrt Mx).det :=
    (isUnit_iff_isUnit_det _).mp (hMx.isStrictlyPositive.isUnit_cfcSqrt Mx)
  have hRyDet : IsUnit (CFC.sqrt My).det :=
    (isUnit_iff_isUnit_det _).mp (hMy.isStrictlyPositive.isUnit_cfcSqrt My)
  -- Step 2: Reduce both weighted Frobenius norms isometrically to Euclidean Frobenius norms.
  rw [weightedFrobeniusNorm_eq_frobenius_of_transpose_mul_self hRx hRy,
    weightedFrobeniusNorm_eq_frobenius_of_transpose_mul_self hRx hRy, hRyT]
  have htr : CFC.sqrt Mx * (H - cfcWeightedTruncatedSVD Mx My H r) * CFC.sqrt My =
      (CFC.sqrt Mx * H * CFC.sqrt My) - (CFC.sqrt Mx * H * CFC.sqrt My).truncatedSVD r := by
    rw [cfcWeightedTruncatedSVD_def, Matrix.mul_sub, Matrix.sub_mul]; congr 1
    calc CFC.sqrt Mx * ((CFC.sqrt Mx)⁻¹ * (CFC.sqrt Mx * H * CFC.sqrt My).truncatedSVD r *
            (CFC.sqrt My)⁻¹) * CFC.sqrt My
        = (CFC.sqrt Mx * (CFC.sqrt Mx)⁻¹) * (CFC.sqrt Mx * H * CFC.sqrt My).truncatedSVD r *
            ((CFC.sqrt My)⁻¹ * CFC.sqrt My) := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt Mx * H * CFC.sqrt My).truncatedSVD r := by
          rw [mul_nonsing_inv _ hRxDet, nonsing_inv_mul _ hRyDet, Matrix.one_mul, Matrix.mul_one]
  -- Step 3: Apply the unweighted Eckart–Young–Mirsky bound to `CFC.sqrt Mx * Z * CFC.sqrt My`.
  have hZrank : (CFC.sqrt Mx * Z * CFC.sqrt My).rank ≤ r :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZ)
  rw [htr, Matrix.mul_sub, Matrix.sub_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq (CFC.sqrt Mx * H * CFC.sqrt My) r]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le _ hZrank

/-- **General positive-definite weighted SVD optimality lower bound for PGD**. -/
theorem weightedFrobeniusNorm_sub_cfcWeightedTruncatedSVD_le_separatedMatrix
    {Mx : Matrix n₁ n₁ ℝ} {My : Matrix n₂ n₂ ℝ} (hMx : Mx.PosDef) (hMy : My.PosDef)
    (H : Matrix n₁ n₂ ℝ) (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ) :
    weightedFrobeniusNorm Mx My (H - cfcWeightedTruncatedSVD Mx My H m) ≤
      weightedFrobeniusNorm Mx My (H - separatedMatrix m X V) :=
  weightedFrobeniusNorm_sub_cfcWeightedTruncatedSVD_le hMx hMy H m (rank_separatedMatrix_le m X V)

private lemma cfcSqrt_diagonal_eq {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal d) = diagonal (Real.sqrt ∘ d) := by
  refine (CFC.sqrt_eq_iff (diagonal d) (diagonal (Real.sqrt ∘ d))
    (nonneg_iff_posSemidef.mpr (PosSemidef.diagonal hd))
    (nonneg_iff_posSemidef.mpr (PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)))).mpr ?_
  rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i)

private lemma inv_diagonal_sqrt_eq {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal (Real.sqrt ∘ d))⁻¹ = diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := Fin k) (α := ℝ) with i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'

/-- Agreement between `Matrix.cfcWeightedTruncatedSVD` on positive diagonal weights and
`Matrix.weightedTruncatedSVD` from `WeightedLowRank`. -/
theorem cfcWeightedTruncatedSVD_diagonal_eq_weightedTruncatedSVD {k₁ k₂ : ℕ}
    {dx : Fin k₁ → ℝ} {dy : Fin k₂ → ℝ} (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (H : Matrix (Fin k₁) (Fin k₂) ℝ) (r : ℕ) :
    cfcWeightedTruncatedSVD (diagonal dx) (diagonal dy) H r = weightedTruncatedSVD dx dy H r := by
  rw [cfcWeightedTruncatedSVD_def, weightedTruncatedSVD_def,
    cfcSqrt_diagonal_eq (fun i ↦ (hdx i).le), cfcSqrt_diagonal_eq (fun j ↦ (hdy j).le),
    inv_diagonal_sqrt_eq hdx, inv_diagonal_sqrt_eq hdy]

/-- **Diagonal-weight SVD optimality lower bound for PGD** via `Matrix.weightedTruncatedSVD`. -/
theorem weightedFrobeniusNorm_sub_weightedTruncatedSVD_le_separatedMatrix {k₁ k₂ : ℕ}
    {dx : Fin k₁ → ℝ} {dy : Fin k₂ → ℝ} (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (H : Matrix (Fin k₁) (Fin k₂) ℝ) (m : ℕ)
    (X : Fin m → Fin k₁ → ℝ) (V : Fin m → Fin k₂ → ℝ) :
    weightedFrobeniusNorm (diagonal dx) (diagonal dy) (H - weightedTruncatedSVD dx dy H m) ≤
      weightedFrobeniusNorm (diagonal dx) (diagonal dy) (H - separatedMatrix m X V) :=
  weightedFrobeniusNorm_sub_weightedTruncatedSVD_le hdx hdy H m (rank_separatedMatrix_le m X V)

end WeightedSVDLowerBound

section EuclideanSVDLowerBound

open scoped Matrix.Norms.Frobenius

/-- **Euclidean Frobenius SVD optimality lower bound for PGD**. -/
theorem frobenius_norm_sub_truncatedSVD_le_separatedMatrix
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (H : Matrix n₁ n₂ ℝ) (m : ℕ) (X : Fin m → n₁ → ℝ) (V : Fin m → n₂ → ℝ) :
    ‖H - H.truncatedSVD m‖ ≤ ‖H - separatedMatrix m X V‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq H m]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le H (rank_separatedMatrix_le m X V)

end EuclideanSVDLowerBound

/-! ### 6. Concrete `Fin 2` Witness for Strict Weighted SVD Lower Bound -/

section SeparatedMatrixWitness

private lemma det_eq_zero_of_rank_le_one_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hr : A.rank ≤ 1) : A.det = 0 := by
  by_contra hdet
  have h2 : A.rank = 2 := by simpa using rank_of_det_ne_zero hdet
  omega

/-- **Non-vacuity and strict Eckart–Young gap witness on `Fin 2 × Fin 2`**: optimal rank-1 weighted
SVD error `2 < 6` for suboptimal 1-mode PGD factors on full-rank `H = diag(3, 1)`. -/
theorem separatedMatrix_strict_svd_gap_witness_fin_two :
    let dx : Fin 2 → ℝ := ![4, 1]; let dy : Fin 2 → ℝ := ![1, 4]
    let Mx : Matrix (Fin 2) (Fin 2) ℝ := diagonal dx
    let My : Matrix (Fin 2) (Fin 2) ℝ := diagonal dy
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let X : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]; let V : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    Mx.PosDef ∧ My.PosDef ∧ Mx ≠ 1 ∧ My ≠ 1 ∧ H.rank = 2 ∧
      weightedTruncatedSVD dx dy H 1 = diagonal ![3, 0] ∧
      cfcWeightedTruncatedSVD Mx My H 1 = diagonal ![3, 0] ∧
      weightedFrobeniusNorm Mx My (H - weightedTruncatedSVD dx dy H 1) = 2 ∧
      weightedFrobeniusNorm Mx My (H - separatedMatrix 1 X V) = 6 ∧
      weightedFrobeniusNorm Mx My (H - weightedTruncatedSVD dx dy H 1) <
        weightedFrobeniusNorm Mx My (H - separatedMatrix 1 X V) := by
  dsimp only
  set dx : Fin 2 → ℝ := ![4, 1]
  set dy : Fin 2 → ℝ := ![1, 4]
  set Mx : Matrix (Fin 2) (Fin 2) ℝ := diagonal dx
  set My : Matrix (Fin 2) (Fin 2) ℝ := diagonal dy
  set H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
  set X : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  set V : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  -- Step 1: Verify nontrivial positive definiteness of `(Mx, My)` and full rank of `H`.
  have hdx : ∀ i, 0 < dx i := fun i ↦ by fin_cases i <;> norm_num [dx]
  have hdy : ∀ j, 0 < dy j := fun j ↦ by fin_cases j <;> norm_num [dy]
  have hMx : Mx.PosDef := PosDef.diagonal hdx
  have hMy : My.PosDef := PosDef.diagonal hdy
  have hMxNe : Mx ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [Mx, dx] at h0
  have hMyNe : My ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp [My, dy] at h1
  have hHrank : H.rank = 2 := by simpa using rank_of_det_ne_zero (by simp [H] : H.det ≠ 0)
  -- Step 2: Pin down the unique optimal rank-1 weighted SVD truncation `Zopt = diag(3, 0)`.
  let Zopt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 0]
  have hZopt_sep : Zopt = separatedMatrix 1 (fun _ ↦ ![3, 0]) (fun _ ↦ ![1, 0]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Zopt]
  have hZopt_err : weightedFrobeniusNorm Mx My (H - Zopt) = 2 := by
    have hsq : weightedFrobeniusNormSq Mx My (H - Zopt) = 4 := by
      simp only [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def, Mx, My, dx, dy, H, Zopt,
        Matrix.sub_apply, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, Fin.isValue]
      norm_num
    rw [weightedFrobeniusNorm_def, hsq, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := weightedTruncatedSVD dx dy H 1
  have hW₁_le : weightedFrobeniusNorm Mx My (H - W₁) ≤ 2 :=
    hZopt_err ▸ weightedFrobeniusNorm_sub_weightedTruncatedSVD_le hdx hdy H 1
      (hZopt_sep ▸ rank_separatedMatrix_le 1 _ _)
  have hW₁_det : W₁.det = 0 :=
    det_eq_zero_of_rank_le_one_fin_two (rank_weightedTruncatedSVD_le dx dy H 1)
  have hW₁_eq : W₁ = Zopt := by
    have hsq_le : weightedFrobeniusNormSq Mx My (H - W₁) ≤ 4 := by
      have h := (sq_le_sq₀ (weightedFrobeniusNorm_nonneg Mx My _) (by norm_num)).mpr hW₁_le
      rwa [weightedFrobeniusNorm_sq hMx.posSemidef hMy.posSemidef,
        show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    set p := W₁ 0 0
    set q := W₁ 1 1
    set r := W₁ 0 1
    set s := W₁ 1 0
    have hpq : (2 * p) * (2 * q) = (4 * r) * s := by
      have hd : p * q - r * s = 0 := by simpa [det_fin_two, p, q, r, s] using hW₁_det
      linarith
    have hexp : weightedFrobeniusNormSq Mx My (H - W₁) =
        (6 - 2 * p) ^ 2 + (2 - 2 * q) ^ 2 + (4 * r) ^ 2 + s ^ 2 := by
      simp only [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def, Mx, My, dx, dy, H,
        Matrix.sub_apply, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
      dsimp only [p, q, r, s]
      ring
    rw [hexp] at hsq_le
    have hsos : ((6 - 2 * p) ^ 2 + (2 - 2 * q) ^ 2 + (4 * r) ^ 2 + s ^ 2) - 4 =
        (2 * p + (2 * q) / 3 - 6) ^ 2 + (8 / 9) * (2 * q) ^ 2 +
          (2 / 3) * ((4 * r) ^ 2 + s ^ 2) + (1 / 3) * (4 * r - s) ^ 2 := by
      linear_combination -(2 / 3) * hpq
    have hs1 := sq_nonneg (2 * p + (2 * q) / 3 - 6)
    have hs2 := sq_nonneg (2 * q)
    have hs3 := sq_nonneg (4 * r)
    have hs4 := sq_nonneg s
    have hs5 := sq_nonneg (4 * r - s)
    have hq0 : q = 0 := by nlinarith
    have hr0 : r = 0 := by nlinarith
    have hs0 : s = 0 := by nlinarith
    have hp3 : p = 3 := by
      have hlin : 2 * p + (2 * q) / 3 - 6 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) hs1)
      linarith
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Zopt] using hp3
    · simpa [Zopt] using hr0
    · simpa [Zopt] using hs0
    · simpa [Zopt] using hq0
  -- Step 3: Compare the optimal weighted SVD error `2` with the suboptimal 1-mode error `6`.
  have hcfc_eq : cfcWeightedTruncatedSVD Mx My H 1 = Zopt := by
    rw [cfcWeightedTruncatedSVD_diagonal_eq_weightedTruncatedSVD hdx hdy H 1]
    exact hW₁_eq
  have herr_opt : weightedFrobeniusNorm Mx My (H - W₁) = 2 := hW₁_eq ▸ hZopt_err
  have herr_sep : weightedFrobeniusNorm Mx My (H - separatedMatrix 1 X V) = 6 := by
    have hsq : weightedFrobeniusNormSq Mx My (H - separatedMatrix 1 X V) = 36 := by
      simp only [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def, Mx, My, dx, dy, H, X, V,
        Matrix.sub_apply, Matrix.mul_apply, diagonal_apply, separatedMatrix_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    rw [weightedFrobeniusNorm_def, hsq, show (36 : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨hMx, hMy, hMxNe, hMyNe, hHrank, hW₁_eq, hcfc_eq, herr_opt, herr_sep, by
    rw [herr_opt, herr_sep]; norm_num⟩

end SeparatedMatrixWitness

end Matrix
