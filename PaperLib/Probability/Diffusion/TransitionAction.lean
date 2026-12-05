/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ControlAffineAction
public import PaperLib.Probability.MonteCarlo.MaureyApproximation
public import PaperLib.Probability.StochasticCalculus.MultiIto

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Control-Diffusion Realizations, Transition-Density Action Bounds, and Maurey Variance

Develops the theory (under standard Lean axioms) surrounding Sheu-type two-sided control-affine
action bounds for
transition densities of uniformly elliptic Euclidean diffusions:

* **Diffusion covariance and uniform ellipticity**: `ProbabilityTheory.diffCovMat`,
  `ProbabilityTheory.IsUniformlyEllipticDiffCoeff`, Rayleigh equivalence
  (`ProbabilityTheory.isUniformlyEllipticDiffCoeff_iff_rayleigh`), positive definiteness, and
  two-sided determinant bounds `lam0 ^ d ≤ (diffCovMat g y).det ≤ lam1 ^ d`.
* **Controlled diffusion realizations and Sheu bounds**:
  `ProbabilityTheory.IsControlDiffusionRealization` and
  `ProbabilityTheory.HasSheuTransitionActionBounds` with projection APIs and elliptic prefactor
  bounds (`ProbabilityTheory.HasSheuTransitionActionBounds.le_upper_of_elliptic`).
* **Gaussian second-moment integral and Sheu-to-Maurey variance bounds**:
  `ProbabilityTheory.integrable_exp_neg_div`, `ProbabilityTheory.integrable_norm_sq_mul_exp_neg`,
  `ProbabilityTheory.integral_norm_sq_mul_exp_neg`,
  `ProbabilityTheory.integrable_density_of_sheuUpper`,
  `ProbabilityTheory.integrable_density_of_sheuUpperBound`,
  `ProbabilityTheory.integral_inner_eq_integral_density`,
  `ProbabilityTheory.memLp_inner_realization_of_sheuUpper`,
  `ProbabilityTheory.memLp_inner_realization_of_sheuUpperBound`,
  `ProbabilityTheory.maureyVariance_le_of_sheuUpper`,
  `ProbabilityTheory.maureyVariance_le_of_hasSheuBounds`, and
  `ProbabilityTheory.maureyVariance_le_of_hasSheuBounds_exp`.
* **Base-case witness and sharpness counterexamples**:
  `ProbabilityTheory.exists_brownian_controlDiffusionRealization_sheu`,
  `ProbabilityTheory.not_isUniformlyEllipticDiffCoeff_zero`,
  `ProbabilityTheory.not_isControlDiffusionRealization_nonpos`, and
  `ProbabilityTheory.not_hasSheuTransitionActionBounds_zero_density`.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Diffusion Covariance Matrix and Uniform Ellipticity -/

section DiffCovMat

variable {ι : Type*} [Fintype ι]

/-- Instantaneous diffusion covariance matrix `g x * (g x)ᵀ` for a dispersion field
`g : EuclideanSpace ℝ ι → Matrix ι ι ℝ`. -/
def diffCovMat (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  g x * (g x)ᵀ

/-- Function-level unfolding lemma for `ProbabilityTheory.diffCovMat`. -/
theorem diffCovMat_def (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    diffCovMat g = fun x ↦ g x * (g x)ᵀ := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.diffCovMat`. -/
@[simp, grind =]
theorem diffCovMat_apply (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    diffCovMat g x = g x * (g x)ᵀ := rfl

/-- `ProbabilityTheory.diffCovMat g x` is positive semidefinite for every `x`. -/
theorem posSemidef_diffCovMat (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (diffCovMat g x).PosSemidef := by
  simpa only [diffCovMat_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (g x)

/-- `ProbabilityTheory.diffCovMat g x` is symmetric (`Matrix.IsHermitian`) for every `x`. -/
theorem isHermitian_diffCovMat (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (diffCovMat g x).IsHermitian :=
  (posSemidef_diffCovMat g x).isHermitian

/-- Quadratic-form identity
`⟪w, Matrix.toEuclideanCLM (diffCovMat g x) w⟫_ℝ = ‖(g x)ᵀ w‖ ^ 2`. -/
theorem inner_toEuclideanCLM_diffCovMat [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x w : EuclideanSpace ℝ ι) :
    ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffCovMat g x) w⟫_ℝ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)ᵀ w‖ ^ 2 := by
  rw [diffCovMat_apply, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (g x), ← Matrix.adjoint_toEuclideanCLM,
    ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

end DiffCovMat

section UniformEllipticity

private lemma exists_unit_eigenvector_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (k : Fin (Fintype.card ι)) :
    ∃ w : EuclideanSpace ℝ ι,
      ‖w‖ = 1 ∧ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) B w⟫_ℝ = hB.eigenvalues₀ k := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨b k, b.orthonormal.1 k, ?_⟩
  have heig : B.toEuclideanLin (b k) = hB.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [Matrix.toEuclideanCLM_apply, heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
    b.orthonormal.1 k, one_pow, mul_one]

private lemma det_diffCovMat_eq_prod_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    (diffCovMat g y).det =
      ∏ k : Fin (Fintype.card ι), (isHermitian_diffCovMat g y).eigenvalues₀ k := by
  have hH := isHermitian_diffCovMat g y
  rw [hH.det_eq_prod_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl fun k _ ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.eigenvalues_apply_equivOfCardEq k

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (lam0 lam1 : ℝ)

/-- **Uniform ellipticity of diffusion coefficients** `g : EuclideanSpace ℝ ι → Matrix ι ι ℝ`
with spectral constants `0 < lam0 ≤ lam1`: for every `x`, all eigenvalues of `diffCovMat g x` lie
in `[lam0, lam1]`. -/
def IsUniformlyEllipticDiffCoeff : Prop :=
  0 < lam0 ∧ lam0 ≤ lam1 ∧ ∀ x,
    lam0 ≤ (isHermitian_diffCovMat g x).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
    (isHermitian_diffCovMat g x).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lam1

/-- Definitional equality for `ProbabilityTheory.IsUniformlyEllipticDiffCoeff`. -/
theorem isUniformlyEllipticDiffCoeff_def :
    IsUniformlyEllipticDiffCoeff g lam0 lam1 = (0 < lam0 ∧ lam0 ≤ lam1 ∧ ∀ x,
      lam0 ≤ (isHermitian_diffCovMat g x).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (isHermitian_diffCovMat g x).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lam1) := rfl

/-- Unfolding equivalence for `ProbabilityTheory.IsUniformlyEllipticDiffCoeff`. -/
@[grind =]
theorem isUniformlyEllipticDiffCoeff_iff :
    IsUniformlyEllipticDiffCoeff g lam0 lam1 ↔ 0 < lam0 ∧ lam0 ≤ lam1 ∧ ∀ x,
      lam0 ≤ (isHermitian_diffCovMat g x).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (isHermitian_diffCovMat g x).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lam1 := Iff.rfl

/-- Rayleigh quotient characterization of `ProbabilityTheory.IsUniformlyEllipticDiffCoeff`. -/
theorem isUniformlyEllipticDiffCoeff_iff_rayleigh :
    IsUniformlyEllipticDiffCoeff g lam0 lam1 ↔ 0 < lam0 ∧ lam0 ≤ lam1 ∧
      ∀ x w : EuclideanSpace ℝ ι,
        lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffCovMat g x) w⟫_ℝ ∧
        ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffCovMat g x) w⟫_ℝ ≤ lam1 * ‖w‖ ^ 2 := by
  constructor
  · rintro ⟨h0, h01, heig⟩
    refine ⟨h0, h01, fun x w ↦ ?_⟩
    have hs := (isHermitian_diffCovMat g x).rayleigh_sandwich_toEuclideanLin w
    rw [← Matrix.toEuclideanCLM_apply] at hs
    exact ⟨(mul_le_mul_of_nonneg_right (heig x).1 (sq_nonneg _)).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right (heig x).2 (sq_nonneg _))⟩
  · rintro ⟨h0, h01, hray⟩
    refine ⟨h0, h01, fun x ↦ ?_⟩
    obtain ⟨wMin, hwMin_n, hwMin_eq⟩ :=
      exists_unit_eigenvector_rayleigh (isHermitian_diffCovMat g x)
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    obtain ⟨wMax, hwMax_n, hwMax_eq⟩ :=
      exists_unit_eigenvector_rayleigh (isHermitian_diffCovMat g x) ⟨0, Fintype.card_pos⟩
    have hlo := (hray x wMin).1; rw [hwMin_n, one_pow, mul_one, hwMin_eq] at hlo
    have hhi := (hray x wMax).2; rw [hwMax_n, one_pow, mul_one, hwMax_eq] at hhi
    exact ⟨hlo, hhi⟩

end UniformEllipticity

namespace IsUniformlyEllipticDiffCoeff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam0 lam1 : ℝ}
  (h : IsUniformlyEllipticDiffCoeff g lam0 lam1)
include h

/-- Lower ellipticity constant `lam0` is strictly positive. -/
theorem lam0_pos : 0 < lam0 := h.1

/-- Ordering `lam0 ≤ lam1` of ellipticity constants. -/
theorem lam0_le_lam1 : lam0 ≤ lam1 := h.2.1

/-- Upper ellipticity constant `lam1` is strictly positive. -/
theorem lam1_pos : 0 < lam1 := h.lam0_pos.trans_le h.lam0_le_lam1

/-- Smallest eigenvalue of `diffCovMat g x` is bounded below by `lam0`. -/
theorem eigenvalues₀_last_ge (x : EuclideanSpace ℝ ι) :
    lam0 ≤ (isHermitian_diffCovMat g x).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := (h.2.2 x).1

/-- Largest eigenvalue of `diffCovMat g x` is bounded above by `lam1`. -/
theorem eigenvalues₀_zero_le (x : EuclideanSpace ℝ ι) :
    (isHermitian_diffCovMat g x).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lam1 := (h.2.2 x).2

/-- Lower Rayleigh quotient bound `lam0 * ‖w‖ ^ 2 ≤ ⟪w, toEuclideanCLM (diffCovMat g x) w⟫`. -/
theorem rayleigh_lower (x w : EuclideanSpace ℝ ι) :
    lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffCovMat g x) w⟫_ℝ :=
  (((isUniformlyEllipticDiffCoeff_iff_rayleigh g lam0 lam1).mp h).2.2 x w).1

/-- Upper Rayleigh quotient bound `⟪w, toEuclideanCLM (diffCovMat g x) w⟫ ≤ lam1 * ‖w‖ ^ 2`. -/
theorem rayleigh_upper (x w : EuclideanSpace ℝ ι) :
    ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffCovMat g x) w⟫_ℝ ≤ lam1 * ‖w‖ ^ 2 :=
  (((isUniformlyEllipticDiffCoeff_iff_rayleigh g lam0 lam1).mp h).2.2 x w).2

/-- `diffCovMat g x` is positive definite for every `x`. -/
theorem posDef_diffCovMat (x : EuclideanSpace ℝ ι) : (diffCovMat g x).PosDef :=
  (isHermitian_diffCovMat g x).posDef_of_eigenvalues₀_last_pos
    (h.lam0_pos.trans_le (h.eigenvalues₀_last_ge x))

/-- Determinant `(diffCovMat g x).det` is strictly positive for every `x`. -/
theorem det_diffCovMat_pos (x : EuclideanSpace ℝ ι) : 0 < (diffCovMat g x).det :=
  (h.posDef_diffCovMat x).det_pos

/-- Lower determinant bound `lam0 ^ Fintype.card ι ≤ (diffCovMat g y).det`. -/
theorem pow_card_le_det_diffCovMat (y : EuclideanSpace ℝ ι) :
    lam0 ^ Fintype.card ι ≤ (diffCovMat g y).det := by
  rw [det_diffCovMat_eq_prod_eigenvalues₀, show lam0 ^ Fintype.card ι =
    ∏ _k : Fin (Fintype.card ι), lam0 by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ h.lam0_pos.le) fun k _ ↦ ?_
  exact (h.eigenvalues₀_last_ge y).trans
    ((isHermitian_diffCovMat g y).eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt))

/-- Upper determinant bound `(diffCovMat g y).det ≤ lam1 ^ Fintype.card ι`. -/
theorem det_diffCovMat_le_pow_card (y : EuclideanSpace ℝ ι) :
    (diffCovMat g y).det ≤ lam1 ^ Fintype.card ι := by
  rw [det_diffCovMat_eq_prod_eigenvalues₀, show lam1 ^ Fintype.card ι =
    ∏ _k : Fin (Fintype.card ι), lam1 by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  refine Finset.prod_le_prod₀ (fun k _ ↦ (posSemidef_diffCovMat g y).eigenvalues₀_nonneg k)
    fun k _ ↦ ((isHermitian_diffCovMat g y).eigenvalues₀_antitone (Fin.zero_le k)).trans
      (h.eigenvalues₀_zero_le y)

end IsUniformlyEllipticDiffCoeff

/-! ### 2. Control-Diffusion Realizations and Sheu Transition-Action Bounds -/

section ControlDiffusionRealization

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (T : ℝ)
  (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ι → ℝ≥0 → Ω → ℝ)
  (X : EuclideanSpace ℝ ι → ℝ≥0 → Ω → EuclideanSpace ℝ ι)
  (p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)

/-- **Controlled-diffusion SDE realization with continuous transition density** `p`. -/
def IsControlDiffusionRealization : Prop :=
  ∃ hW : IsFilteredIndepPreBrownian ℱ W P, 0 < T ∧
    (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
    (∀ x i, Adapted ℱ (fun t ω ↦ (X x t ω).ofLp i)) ∧
    (∀ x, ∀ᵐ ω ∂P, Continuous (fun t ↦ X x t ω)) ∧
    (∀ x i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (X x s ω) i j)) ∧
    (∀ x i, ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s : ℝ ↦ (f (X x s.toNNReal ω)).ofLp i) volume 0 T) ∧
    (∀ x i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T.toNNReal →
      (X x t ω).ofLp i = x.ofLp i + (∫ s in (0 : ℝ)..(t : ℝ), (f (X x s.toNNReal ω)).ofLp i) +
        multiLocalItoIntegral hW (fun j s ω ↦ g (X x s ω) i j) t ω) ∧
    (∀ x y, 0 ≤ p x y) ∧ Continuous (Function.uncurry p) ∧
    Measurable (fun q : EuclideanSpace ℝ ι × Ω ↦ X q.1 T.toNNReal q.2) ∧
    (∀ x, Measure.map (fun ω ↦ X x T.toNNReal ω) P =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p x y)))

/-- Definitional equality for `ProbabilityTheory.IsControlDiffusionRealization`. -/
theorem isControlDiffusionRealization_def :
    IsControlDiffusionRealization f g T ℱ P W X p =
      (∃ hW : IsFilteredIndepPreBrownian ℱ W P, 0 < T ∧
        (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
        (∀ x i, Adapted ℱ (fun t ω ↦ (X x t ω).ofLp i)) ∧
        (∀ x, ∀ᵐ ω ∂P, Continuous (fun t ↦ X x t ω)) ∧
        (∀ x i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (X x s ω) i j)) ∧
        (∀ x i, ∀ᵐ ω ∂P, IntervalIntegrable
          (fun s : ℝ ↦ (f (X x s.toNNReal ω)).ofLp i) volume 0 T) ∧
        (∀ x i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T.toNNReal →
          (X x t ω).ofLp i = x.ofLp i +
            (∫ s in (0 : ℝ)..(t : ℝ), (f (X x s.toNNReal ω)).ofLp i) +
            multiLocalItoIntegral hW (fun j s ω ↦ g (X x s ω) i j) t ω) ∧
        (∀ x y, 0 ≤ p x y) ∧ Continuous (Function.uncurry p) ∧
        Measurable (fun q : EuclideanSpace ℝ ι × Ω ↦ X q.1 T.toNNReal q.2) ∧
        (∀ x, Measure.map (fun ω ↦ X x T.toNNReal ω) P =
          volume.withDensity (fun y ↦ ENNReal.ofReal (p x y)))) := rfl

/-- Unfolding equivalence for `ProbabilityTheory.IsControlDiffusionRealization`. -/
@[grind =]
theorem isControlDiffusionRealization_iff :
    IsControlDiffusionRealization f g T ℱ P W X p ↔
      ∃ hW : IsFilteredIndepPreBrownian ℱ W P, 0 < T ∧
        (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
        (∀ x i, Adapted ℱ (fun t ω ↦ (X x t ω).ofLp i)) ∧
        (∀ x, ∀ᵐ ω ∂P, Continuous (fun t ↦ X x t ω)) ∧
        (∀ x i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (X x s ω) i j)) ∧
        (∀ x i, ∀ᵐ ω ∂P, IntervalIntegrable
          (fun s : ℝ ↦ (f (X x s.toNNReal ω)).ofLp i) volume 0 T) ∧
        (∀ x i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T.toNNReal →
          (X x t ω).ofLp i = x.ofLp i +
            (∫ s in (0 : ℝ)..(t : ℝ), (f (X x s.toNNReal ω)).ofLp i) +
            multiLocalItoIntegral hW (fun j s ω ↦ g (X x s ω) i j) t ω) ∧
        (∀ x y, 0 ≤ p x y) ∧ Continuous (Function.uncurry p) ∧
        Measurable (fun q : EuclideanSpace ℝ ι × Ω ↦ X q.1 T.toNNReal q.2) ∧
        (∀ x, Measure.map (fun ω ↦ X x T.toNNReal ω) P =
          volume.withDensity (fun y ↦ ENNReal.ofReal (p x y))) := Iff.rfl

end ControlDiffusionRealization

namespace IsControlDiffusionRealization

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {T : ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
  {X : EuclideanSpace ℝ ι → ℝ≥0 → Ω → EuclideanSpace ℝ ι}
  {p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
  (h : IsControlDiffusionRealization f g T ℱ P W X p)
include h

/-- Driving independent filtered pre-Brownian motion `IsFilteredIndepPreBrownian ℱ W P`. -/
theorem isFilteredIndepPreBrownian : IsFilteredIndepPreBrownian ℱ W P := h.choose

/-- Underlying probability measure property `IsProbabilityMeasure P`. -/
theorem isProbabilityMeasure : IsProbabilityMeasure P :=
  h.isFilteredIndepPreBrownian.isProbabilityMeasure

/-- Positivity `0 < T` of the time horizon. -/
theorem horizon_pos : 0 < T := h.choose_spec.1

/-- Almost-sure sample-path continuity of every Brownian coordinate `W j`. -/
theorem ae_continuous_driver (j : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
  h.choose_spec.2.1 j

/-- `ℱ`-adaptedness of every coordinate `(X x · ω).ofLp i`. -/
theorem adapted (x : EuclideanSpace ℝ ι) (i : ι) : Adapted ℱ (fun t ω ↦ (X x t ω).ofLp i) :=
  h.choose_spec.2.2.1 x i

/-- Almost-sure sample-path continuity of `t ↦ X x t ω`. -/
theorem ae_continuous_state (x : EuclideanSpace ℝ ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ X x t ω) :=
  h.choose_spec.2.2.2.1 x

/-- Local Brownian integrability of the dispersion integrand `g (X x s ω) i j`. -/
theorem locallyBrownianIntegrable (x : EuclideanSpace ℝ ι) (i j : ι) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (X x s ω) i j) := h.choose_spec.2.2.2.2.1 x i j

/-- Almost-sure interval integrability of the drift `(f (X x s.toNNReal ω)).ofLp i` on `[0, T]`. -/
theorem ae_intervalIntegrable_drift (x : EuclideanSpace ℝ ι) (i : ι) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ (f (X x s.toNNReal ω)).ofLp i) volume 0 T :=
  h.choose_spec.2.2.2.2.2.1 x i

/-- Almost-sure integral SDE representation up to `T.toNNReal` for any proof
`hW' : IsFilteredIndepPreBrownian ℱ W P`. -/
theorem ae_sde_integral_eq (hW' : IsFilteredIndepPreBrownian ℱ W P)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T.toNNReal →
      (X x t ω).ofLp i = x.ofLp i +
        (∫ s in (0 : ℝ)..(t : ℝ), (f (X x s.toNNReal ω)).ofLp i) +
        multiLocalItoIntegral hW' (fun j s ω ↦ g (X x s ω) i j) t ω := by
  simpa only [Subsingleton.elim h.choose hW'] using h.choose_spec.2.2.2.2.2.2.1 x i

/-- Nonnegativity `0 ≤ p x y` of the transition density. -/
theorem density_nonneg (x y : EuclideanSpace ℝ ι) : 0 ≤ p x y := h.choose_spec.2.2.2.2.2.2.2.1 x y

/-- Joint continuity of `(x, y) ↦ p x y`. -/
theorem density_continuous : Continuous (Function.uncurry p) := h.choose_spec.2.2.2.2.2.2.2.2.1

/-- Joint measurability of `(x, ω) ↦ X x T.toNNReal ω`. -/
theorem joint_measurable : Measurable (fun q : EuclideanSpace ℝ ι × Ω ↦ X q.1 T.toNNReal q.2) :=
  h.choose_spec.2.2.2.2.2.2.2.2.2.1

/-- Pushforward law identity
`Measure.map (X x T.toNNReal ·) P = volume.withDensity (ENNReal.ofReal ∘ p x)`. -/
theorem map_eq_withDensity (x : EuclideanSpace ℝ ι) :
    Measure.map (fun ω ↦ X x T.toNNReal ω) P =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p x y)) :=
  h.choose_spec.2.2.2.2.2.2.2.2.2.2 x

end IsControlDiffusionRealization

section SheuBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (T : ℝ)
  (p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (k1 k2 c1 c2 : ℝ)

/-- **Sheu two-sided control-affine action bounds** for a transition density `p x y` of a
diffusion with drift `f` and dispersion `g` at horizon `T`. -/
def HasSheuTransitionActionBounds : Prop :=
  0 < k1 ∧ 0 < k2 ∧ 0 < c1 ∧ 0 < c2 ∧ ∀ x y : EuclideanSpace ℝ ι,
    let I := Dynamics.controlAffineAction f
      (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y
    let denom := Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det)
    (k1 / denom) * Real.exp (-c1 * I) ≤ p x y ∧ p x y ≤ (k2 / denom) * Real.exp (-c2 * I)

/-- Definitional equality for `ProbabilityTheory.HasSheuTransitionActionBounds`. -/
theorem hasSheuTransitionActionBounds_def :
    HasSheuTransitionActionBounds f g T p k1 k2 c1 c2 =
      (0 < k1 ∧ 0 < k2 ∧ 0 < c1 ∧ 0 < c2 ∧ ∀ x y : EuclideanSpace ℝ ι,
        let I := Dynamics.controlAffineAction f
          (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y
        let denom := Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det)
        (k1 / denom) * Real.exp (-c1 * I) ≤ p x y ∧ p x y ≤ (k2 / denom) * Real.exp (-c2 * I)) :=
  rfl

/-- Unfolding equivalence for `ProbabilityTheory.HasSheuTransitionActionBounds`. -/
@[grind =]
theorem hasSheuTransitionActionBounds_iff :
    HasSheuTransitionActionBounds f g T p k1 k2 c1 c2 ↔
      0 < k1 ∧ 0 < k2 ∧ 0 < c1 ∧ 0 < c2 ∧ ∀ x y : EuclideanSpace ℝ ι,
        let I := Dynamics.controlAffineAction f
          (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y
        let denom := Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det)
        (k1 / denom) * Real.exp (-c1 * I) ≤ p x y ∧ p x y ≤ (k2 / denom) * Real.exp (-c2 * I) :=
  Iff.rfl

end SheuBounds

namespace HasSheuTransitionActionBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {T : ℝ}
  {p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {k1 k2 c1 c2 : ℝ}
  (h : HasSheuTransitionActionBounds f g T p k1 k2 c1 c2)
include h

/-- Lower prefactor `k1` is strictly positive. -/
theorem k1_pos : 0 < k1 := h.1

/-- Upper prefactor `k2` is strictly positive. -/
theorem k2_pos : 0 < k2 := h.2.1

/-- Lower exponent factor `c1` is strictly positive. -/
theorem c1_pos : 0 < c1 := h.2.2.1

/-- Upper exponent factor `c2` is strictly positive. -/
theorem c2_pos : 0 < c2 := h.2.2.2.1

/-- Sheu lower transition-density bound. -/
theorem lower_le (x y : EuclideanSpace ℝ ι) :
    (k1 / Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det)) *
        Real.exp (-c1 * Dynamics.controlAffineAction f
          (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y) ≤ p x y :=
  (h.2.2.2.2 x y).1

/-- Sheu upper transition-density bound. -/
theorem le_upper (x y : EuclideanSpace ℝ ι) :
    p x y ≤ (k2 / Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det)) *
      Real.exp (-c2 * Dynamics.controlAffineAction f
        (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y) :=
  (h.2.2.2.2 x y).2

/-- Elliptic prefactor upper bound replacing `det(diffCovMat g y)` with `lam0 ^ Fintype.card ι`. -/
theorem le_upper_of_elliptic [Nonempty ι] {lam0 lam1 : ℝ} (hT : 0 < T)
    (hg_ell : IsUniformlyEllipticDiffCoeff g lam0 lam1) (x y : EuclideanSpace ℝ ι) :
    p x y ≤ (k2 / Real.sqrt ((2 * Real.pi * lam0 * T) ^ Fintype.card ι)) *
      Real.exp (-c2 * Dynamics.controlAffineAction f
        (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y) := by
  have hlam0 := hg_ell.lam0_pos
  have hprod : (2 * Real.pi * lam0 * T) ^ Fintype.card ι =
      (2 * Real.pi * T) ^ Fintype.card ι * lam0 ^ Fintype.card ι := by
    rw [← mul_pow]; congr 1; ring
  have hrad_le : (2 * Real.pi * lam0 * T) ^ Fintype.card ι ≤
      (2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (hg_ell.pow_card_le_det_diffCovMat y) (by positivity)
  have hdiv_le := div_le_div_of_nonneg_left h.k2_pos.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt hrad_le)
  exact (h.le_upper x y).trans (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le)

end HasSheuTransitionActionBounds

/-! ### 3. Isotropic Gaussian Second-Moment Integral -/

section GaussianMoments

variable {ι : Type*} [Fintype ι]

private lemma isotropic_gaussian_pdf_eq [DecidableEq ι] (m : EuclideanSpace ℝ ι) {σsq : ℝ}
    (hσ : 0 < σsq) (y : EuclideanSpace ℝ ι) :
    (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
        multivariateGaussianPDFReal m (Matrix.diagonal fun _ ↦ σsq) y =
      Real.exp (-‖y - m‖ ^ 2 / (2 * σsq)) := by
  have hdet : (Matrix.diagonal fun _ : ι ↦ σsq).det = σsq ^ Fintype.card ι := by
    simp [Matrix.det_diagonal]
  have hSinv : (Matrix.diagonal fun _ : ι ↦ σsq)⁻¹ = Matrix.diagonal fun _ ↦ σsq⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ hσ.ne'])
  have hinner : ⟪y - m, (Matrix.diagonal fun _ : ι ↦ σsq)⁻¹.toEuclideanLin (y - m)⟫_ℝ =
      σsq⁻¹ * ‖y - m‖ ^ 2 := by
    rw [hSinv, real_inner_comm]
    have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) (fun _ ↦ σsq⁻¹)
      (y - m)
    simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] at hdiag
    rw [hdiag, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, mul_comm]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hconst : (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (σsq ^ Fintype.card ι) ^ (-(1 : ℝ) / 2)) = 1 := by
    rw [Real.mul_rpow h2pi.le hσ.le, ← Real.rpow_natCast σsq (Fintype.card ι),
      ← Real.rpow_mul hσ.le]
    have h1 : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pi]; ring_nf; simp
    have h2 : σsq ^ ((Fintype.card ι : ℝ) / 2) *
        σsq ^ ((Fintype.card ι : ℝ) * (-(1 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hσ]; ring_nf; simp
    calc (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σsq ^ ((Fintype.card ι : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            σsq ^ ((Fintype.card ι : ℝ) * (-(1 : ℝ) / 2)))
      _ = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (σsq ^ ((Fintype.card ι : ℝ) / 2) *
            σsq ^ ((Fintype.card ι : ℝ) * (-(1 : ℝ) / 2))) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  rw [multivariateGaussianPDFReal_def]; dsimp only; rw [hdet, hinner]
  have hexp : -‖y - m‖ ^ 2 / (2 * σsq) = -(σsq⁻¹ * ‖y - m‖ ^ 2) / 2 := by field_simp [hσ.ne']
  calc (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (σsq ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) * Real.exp (-(σsq⁻¹ * ‖y - m‖ ^ 2) / 2))
    _ = ((2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            (σsq ^ Fintype.card ι) ^ (-(1 : ℝ) / 2))) *
          Real.exp (-‖y - m‖ ^ 2 / (2 * σsq)) := by rw [hexp]; ring
    _ = Real.exp (-‖y - m‖ ^ 2 / (2 * σsq)) := by rw [hconst, one_mul]

private lemma coord_sq_integrable_multivariateGaussian [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {σsq : ℝ} (hσ : 0 < σsq) (i : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i) ^ 2)
      (multivariateGaussian m (Matrix.diagonal fun _ ↦ σsq)) := by
  have hS : (Matrix.diagonal fun _ : ι ↦ σsq).PosDef := Matrix.PosDef.diagonal fun _ ↦ hσ
  have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS.posSemidef (i := i)
  exact hmp.integrable_comp_of_integrable
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal' 2 (by simp)))

/-- Lebesgue integrability of the isotropic Gaussian kernel `y ↦ exp (-‖y - m‖ ^ 2 / (2 * σsq))`.
-/
theorem integrable_exp_neg_div (m : EuclideanSpace ℝ ι) {σsq : ℝ} (hσ : 0 < σsq) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-‖y - m‖ ^ 2 / (2 * σsq))) volume := by
  classical
  let S : Matrix ι ι ℝ := Matrix.diagonal fun _ ↦ σsq
  have h1 : Integrable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) (multivariateGaussian m S) :=
    integrable_const 1
  rw [multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal fun _ ↦ hσ) m,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF m S)
      (Eventually.of_forall fun y ↦ multivariateGaussianPDF_lt_top m S y)] at h1
  have hpdf : Integrable (multivariateGaussianPDFReal m S) volume :=
    h1.congr (Eventually.of_forall fun y ↦ by simp [toReal_multivariateGaussianPDF])
  refine (hpdf.const_mul ((2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2))).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [S]
  exact isotropic_gaussian_pdf_eq m hσ y

/-- Lebesgue integrability of `y ↦ ‖y‖ ^ 2 * exp (-‖y - m‖ ^ 2 / (2 * σsq))`. -/
theorem integrable_norm_sq_mul_exp_neg (m : EuclideanSpace ℝ ι) {σsq : ℝ} (hσ : 0 < σsq) :
    Integrable
      (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 * Real.exp (-‖y - m‖ ^ 2 / (2 * σsq))) volume := by
  classical
  let S : Matrix ι ι ℝ := Matrix.diagonal fun _ ↦ σsq
  have hnorm : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (multivariateGaussian m S) := by
    have heq : (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) = fun y ↦ ∑ i : ι, (y i) ^ 2 := by
      ext y; simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ coord_sq_integrable_multivariateGaussian m hσ i
  rw [multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal fun _ ↦ hσ) m,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF m S)
      (Eventually.of_forall fun y ↦ multivariateGaussianPDF_lt_top m S y)] at hnorm
  have hprod : Integrable
      (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 * multivariateGaussianPDFReal m S y) volume :=
    hnorm.congr (Eventually.of_forall fun y ↦ by simp [toReal_multivariateGaussianPDF, mul_comm])
  refine (hprod.const_mul ((2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2))).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [S]; rw [← isotropic_gaussian_pdf_eq m hσ y]; ring

/-- Exact closed-form evaluation of the Gaussian second-moment integral:
`∫ y, ‖y‖ ^ 2 * exp (-‖y - m‖ ^ 2 / (2 * σsq)) =
  (2 * π * σsq) ^ (card ι / 2) * (card ι * σsq + ‖m‖ ^ 2)`. -/
theorem integral_norm_sq_mul_exp_neg (m : EuclideanSpace ℝ ι) {σsq : ℝ} (hσ : 0 < σsq) :
    ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * Real.exp (-‖y - m‖ ^ 2 / (2 * σsq)) =
      (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
        ((Fintype.card ι : ℝ) * σsq + ‖m‖ ^ 2) := by
  classical
  let S : Matrix ι ι ℝ := Matrix.diagonal fun _ ↦ σsq
  have hS : S.PosDef := Matrix.PosDef.diagonal fun _ ↦ hσ
  have hcoord_val : ∀ i : ι,
      ∫ y : EuclideanSpace ℝ ι, (y i) ^ 2 ∂(multivariateGaussian m S) = σsq + (m i) ^ 2 :=
    fun i ↦ by
      have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS.posSemidef (i := i)
      have him := integral_map (μ := multivariateGaussian m S)
        (φ := fun x : EuclideanSpace ℝ ι ↦ x i) (by fun_prop) (f := fun r : ℝ ↦ r ^ 2)
        (by fun_prop)
      rw [hmp.map_eq, integral_sq_gaussianReal] at him
      have hSii : ((S i i).toNNReal : ℝ) = σsq := by simp [S, Real.coe_toNNReal _ hσ.le]
      rw [hSii] at him; exact him.symm
  have hnorm_mu : ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂(multivariateGaussian m S) =
      (Fintype.card ι : ℝ) * σsq + ‖m‖ ^ 2 := by
    have heq : (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) = fun y ↦ ∑ i : ι, (y i) ^ 2 := by
      ext y; simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
    rw [heq, integral_finsetSum Finset.univ fun i _ ↦
      coord_sq_integrable_multivariateGaussian m hσ i,
      Finset.sum_congr rfl fun i _ ↦ hcoord_val i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    congr 1; simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq m).symm
  have hdens : ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂(multivariateGaussian m S) =
      ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * multivariateGaussianPDFReal m S y := by
    rw [multivariateGaussian_eq_withDensity hS m,
      integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF m S)
        (Eventually.of_forall fun y ↦ multivariateGaussianPDF_lt_top m S y)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm])
  calc ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * Real.exp (-‖y - m‖ ^ 2 / (2 * σsq))
    _ = ∫ y : EuclideanSpace ℝ ι, (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
          (‖y‖ ^ 2 * multivariateGaussianPDFReal m S y) :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [← isotropic_gaussian_pdf_eq m hσ y]; ring)
    _ = (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
          ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * multivariateGaussianPDFReal m S y :=
        integral_const_mul _ _
    _ = (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) *
          ((Fintype.card ι : ℝ) * σsq + ‖m‖ ^ 2) := by rw [← hdens, hnorm_mu]

end GaussianMoments

/-! ### 4. Sheu-to-Maurey Conditional Variance Bound -/

section DensityIntegral

/-- Exact density representation `∫ ω, ⟪α, X x T.toNNReal ω⟫_ℝ ∂P = ∫ y, ⟪α, y⟫_ℝ * p x y`. -/
theorem integral_inner_eq_integral_density
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {T : ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    {X : EuclideanSpace ℝ ι → ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    {p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hR : IsControlDiffusionRealization f g T ℱ P W X p) (α x : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪α, X x T.toNNReal ω⟫_ℝ ∂P = ∫ y, ⟪α, y⟫_ℝ * p x y := by
  have hx_meas : Measurable fun ω ↦ X x T.toNNReal ω :=
    hR.joint_measurable.comp (measurable_const.prodMk measurable_id)
  have hlin_cont : Continuous fun y : EuclideanSpace ℝ ι ↦ ⟪α, y⟫_ℝ :=
    continuous_const.inner continuous_id
  have hp_meas : Measurable fun y ↦ ENNReal.ofReal (p x y) :=
    (hR.density_continuous.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  rw [← integral_map hx_meas.aemeasurable hlin_cont.aestronglyMeasurable, hR.map_eq_withDensity x,
    integral_withDensity_eq_integral_toReal_smul hp_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp [smul_eq_mul, ENNReal.toReal_ofReal (hR.density_nonneg x y), mul_comm])

end DensityIntegral

section SheuToMaurey

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {Kf : ℝ≥0} {lam0 lam1 T k2 c2 : ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
  {X : EuclideanSpace ℝ ι → ℝ≥0 → Ω → EuclideanSpace ℝ ι}
  {p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}

section Upper

variable (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
  (hg_meas : Measurable g) (hg_ell : IsUniformlyEllipticDiffCoeff g lam0 lam1)
  (hR : IsControlDiffusionRealization f g T ℱ P W X p)
  (hk2 : 0 < k2) (hc2 : 0 < c2)
  (hp_up : ∀ x y, p x y ≤
    (k2 / Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det)) *
      Real.exp (-c2 * Dynamics.controlAffineAction f
        (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y))
include hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2 hp_up

private lemma density_le_gaussian_envelope (x y : EuclideanSpace ℝ ι) :
    p x y ≤ (k2 / Real.sqrt ((2 * Real.pi * lam0 * T) ^ Fintype.card ι)) *
      Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * (lam1 * ODE.flowSensitivity T f / c2))) := by
  have hT := hR.horizon_pos
  have hS_pos : 0 < ODE.flowSensitivity T f := ODE.flowSensitivity_pos hT hf_smooth hf_lip
  have hlam0 := hg_ell.lam0_pos
  have hlam1 := hg_ell.lam1_pos
  have hprod : (2 * Real.pi * lam0 * T) ^ Fintype.card ι =
      (2 * Real.pi * T) ^ Fintype.card ι * lam0 ^ Fintype.card ι := by
    rw [← mul_pow]; congr 1; ring
  have hrad_le : (2 * Real.pi * lam0 * T) ^ Fintype.card ι ≤
      (2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g y).det := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (hg_ell.pow_card_le_det_diffCovMat y) (by positivity)
  have hdiv_le := div_le_div_of_nonneg_left hk2.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt hrad_le)
  have hact := Dynamics.div_le_controlAffineAction_of_elliptic (x := x) (y := y)
    hf_smooth hf_lip hT hg_meas hlam0 hlam1
    (fun z w ↦ hg_ell.rayleigh_lower z w) (fun z w ↦ hg_ell.rayleigh_upper z w)
  have hexp_arg : -c2 * Dynamics.controlAffineAction f
        (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y ≤
      -‖y - ODE.autFlow f T x‖ ^ 2 / (2 * (lam1 * ODE.flowSensitivity T f / c2)) := by
    refine (mul_le_mul_of_nonpos_left hact (neg_nonpos.mpr hc2.le)).trans_eq ?_
    field_simp [hc2.ne', hlam1.ne', hS_pos.ne']
  exact (hp_up x y).trans (mul_le_mul hdiv_le (Real.exp_le_exp.mpr hexp_arg)
    (Real.exp_pos _).le (by positivity))

/-- Lebesgue integrability of `p x`, `y ↦ ⟪α, y⟫_ℝ * p x y`, and `y ↦ ‖y‖ ^ 2 * p x y` under a
Sheu upper transition-density bound. -/
theorem integrable_density_of_sheuUpper (α x : EuclideanSpace ℝ ι) :
    Integrable (p x) volume ∧
      Integrable (fun y ↦ ⟪α, y⟫_ℝ * p x y) volume ∧
      Integrable (fun y ↦ ‖y‖ ^ 2 * p x y) volume := by
  have hT := hR.horizon_pos
  have hS_pos : 0 < ODE.flowSensitivity T f := ODE.flowSensitivity_pos hT hf_smooth hf_lip
  have hlam0 := hg_ell.lam0_pos
  have hlam1 := hg_ell.lam1_pos
  set σsq : ℝ := lam1 * ODE.flowSensitivity T f / c2
  have hσ_pos : 0 < σsq := by positivity
  set C : ℝ := k2 / Real.sqrt ((2 * Real.pi * lam0 * T) ^ Fintype.card ι)
  have hp_cont : Continuous (p x) :=
    hR.density_continuous.comp (continuous_const.prodMk continuous_id)
  have h_env := density_le_gaussian_envelope hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2 hp_up x
  have hp_int : Integrable (p x) volume :=
    ((integrable_exp_neg_div (ODE.autFlow f T x) hσ_pos).const_mul C).mono'
      hp_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hR.density_nonneg x y)]; exact h_env y)
  have hsq_int : Integrable (fun y ↦ ‖y‖ ^ 2 * p x y) volume :=
    ((integrable_norm_sq_mul_exp_neg (ODE.autFlow f T x) hσ_pos).const_mul C).mono'
      ((continuous_norm.pow 2).mul hp_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hR.density_nonneg x y))]
        calc ‖y‖ ^ 2 * p x y
          _ ≤ ‖y‖ ^ 2 * (C * Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * σsq))) :=
              mul_le_mul_of_nonneg_left (h_env y) (sq_nonneg _)
          _ = C * (‖y‖ ^ 2 * Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * σsq))) := by ring)
  have hlin_int : Integrable (fun y ↦ ⟪α, y⟫_ℝ * p x y) volume :=
    ((hp_int.const_mul ‖α‖).add (hsq_int.const_mul ‖α‖)).mono'
      ((continuous_const.inner continuous_id).mul hp_cont).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR.density_nonneg x y)]
        have hy1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
        calc |⟪α, y⟫_ℝ| * p x y
          _ ≤ (‖α‖ * ‖y‖) * p x y :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm α y) (hR.density_nonneg x y)
          _ ≤ (‖α‖ * (1 + ‖y‖ ^ 2)) * p x y :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy1 (norm_nonneg α))
                (hR.density_nonneg x y)
          _ = ‖α‖ * p x y + ‖α‖ * (‖y‖ ^ 2 * p x y) := by ring)
  exact ⟨hp_int, hlin_int, hsq_int⟩

private lemma section_sq_integral_le_of_sheuUpper (α x : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ ^ 2) P ∧
      ∫ ω, ⟪α, X x T.toNNReal ω⟫_ℝ ^ 2 ∂P ≤
        k2 * ‖α‖ ^ 2 *
          ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) *
          (lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f +
            ‖ODE.autFlow f T x‖ ^ 2) := by
  have hT := hR.horizon_pos
  have hS_pos : 0 < ODE.flowSensitivity T f := ODE.flowSensitivity_pos hT hf_smooth hf_lip
  have hlam0 := hg_ell.lam0_pos
  have hlam1 := hg_ell.lam1_pos
  set σsq : ℝ := lam1 * ODE.flowSensitivity T f / c2
  have hσ_pos : 0 < σsq := by positivity
  set C : ℝ := k2 / Real.sqrt ((2 * Real.pi * lam0 * T) ^ Fintype.card ι)
  have hp_cont : Continuous (p x) :=
    hR.density_continuous.comp (continuous_const.prodMk continuous_id)
  have hp_meas : Measurable fun y ↦ ENNReal.ofReal (p x y) := hp_cont.measurable.ennreal_ofReal
  have hx_meas : Measurable fun ω ↦ X x T.toNNReal ω :=
    hR.joint_measurable.comp (measurable_const.prodMk measurable_id)
  have hsq_cont : Continuous fun y : EuclideanSpace ℝ ι ↦ ⟪α, y⟫_ℝ ^ 2 :=
    (continuous_const.inner continuous_id).pow 2
  have hsq_int_vol : Integrable (fun y ↦ ‖y‖ ^ 2 * p x y) volume :=
    (integrable_density_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2 hp_up α x).2.2
  have hcs_sq : ∀ y : EuclideanSpace ℝ ι, p x y * ⟪α, y⟫_ℝ ^ 2 ≤ ‖α‖ ^ 2 * (‖y‖ ^ 2 * p x y) :=
    fun y ↦ by
      have hcs : ⟪α, y⟫_ℝ ^ 2 ≤ (‖α‖ * ‖y‖) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm α y) 2
      calc p x y * ⟪α, y⟫_ℝ ^ 2
        _ ≤ p x y * (‖α‖ * ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hcs (hR.density_nonneg x y)
        _ = ‖α‖ ^ 2 * (‖y‖ ^ 2 * p x y) := by ring
  have hinner_sq_int_vol : Integrable (fun y ↦ p x y * ⟪α, y⟫_ℝ ^ 2) volume :=
    (hsq_int_vol.const_mul (‖α‖ ^ 2)).mono' (hp_cont.mul hsq_cont).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hR.density_nonneg x y) (sq_nonneg _))]
        exact hcs_sq y)
  have hinner_sq_wd : Integrable (fun y ↦ ⟪α, y⟫_ℝ ^ 2)
      (volume.withDensity fun y ↦ ENNReal.ofReal (p x y)) := by
    rw [integrable_withDensity_iff hp_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hinner_sq_int_vol.congr (Eventually.of_forall fun y ↦ by
      simp [ENNReal.toReal_ofReal (hR.density_nonneg x y), mul_comm])
  have hP_int : Integrable (fun ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ ^ 2) P := by
    rw [← hR.map_eq_withDensity x] at hinner_sq_wd
    exact
      (integrable_map_measure hsq_cont.aestronglyMeasurable hx_meas.aemeasurable).mp hinner_sq_wd
  refine ⟨hP_int, ?_⟩
  have hP_eq : ∫ ω, ⟪α, X x T.toNNReal ω⟫_ℝ ^ 2 ∂P = ∫ y, p x y * ⟪α, y⟫_ℝ ^ 2 := by
    rw [← integral_map hx_meas.aemeasurable hsq_cont.aestronglyMeasurable,
      hR.map_eq_withDensity x, integral_withDensity_eq_integral_toReal_smul hp_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp [ENNReal.toReal_ofReal (hR.density_nonneg x y)])
  have hmono1 : ∫ y, p x y * ⟪α, y⟫_ℝ ^ 2 ≤ ‖α‖ ^ 2 * ∫ y, ‖y‖ ^ 2 * p x y := by
    rw [← integral_const_mul]
    exact integral_mono hinner_sq_int_vol (hsq_int_vol.const_mul (‖α‖ ^ 2)) hcs_sq
  have hmono2 : ∫ y, ‖y‖ ^ 2 * p x y ≤
      C * ∫ y, ‖y‖ ^ 2 * Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * σsq)) := by
    rw [← integral_const_mul]
    refine integral_mono hsq_int_vol
      ((integrable_norm_sq_mul_exp_neg (ODE.autFlow f T x) hσ_pos).const_mul C) fun y ↦ ?_
    calc ‖y‖ ^ 2 * p x y
      _ ≤ ‖y‖ ^ 2 * (C * Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * σsq))) :=
          mul_le_mul_of_nonneg_left
            (density_le_gaussian_envelope hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2 hp_up x y)
            (sq_nonneg _)
      _ = C * (‖y‖ ^ 2 * Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * σsq))) := by ring
  have hpref : ‖α‖ ^ 2 * (C * (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2)) =
      k2 * ‖α‖ ^ 2 *
        ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) := by
    have hden : Real.sqrt ((2 * Real.pi * lam0 * T) ^ Fintype.card ι) =
        (2 * Real.pi * lam0 * T) ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    have hratio : (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2) /
          (2 * Real.pi * lam0 * T) ^ ((Fintype.card ι : ℝ) / 2) =
        ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1; dsimp only [σsq]; field_simp [hlam0.ne', hT.ne', hc2.ne']
    dsimp only [C]; rw [hden, ← hratio]; ring
  calc ∫ ω, ⟪α, X x T.toNNReal ω⟫_ℝ ^ 2 ∂P
    _ = ∫ y, p x y * ⟪α, y⟫_ℝ ^ 2 := hP_eq
    _ ≤ ‖α‖ ^ 2 * ∫ y, ‖y‖ ^ 2 * p x y := hmono1
    _ ≤ ‖α‖ ^ 2 * (C * ∫ y, ‖y‖ ^ 2 * Real.exp (-‖y - ODE.autFlow f T x‖ ^ 2 / (2 * σsq))) :=
        mul_le_mul_of_nonneg_left hmono2 (sq_nonneg _)
    _ = (‖α‖ ^ 2 * (C * (2 * Real.pi * σsq) ^ ((Fintype.card ι : ℝ) / 2))) *
          ((Fintype.card ι : ℝ) * σsq + ‖ODE.autFlow f T x‖ ^ 2) := by
        rw [integral_norm_sq_mul_exp_neg (ODE.autFlow f T x) hσ_pos]; ring
    _ = k2 * ‖α‖ ^ 2 *
          ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) *
          (lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f +
            ‖ODE.autFlow f T x‖ ^ 2) := by
        rw [hpref]; dsimp only [σsq]; ring_nf

/-- Joint `L²(π ⊗ P)` membership of `(x, ω) ↦ ⟪α, X x T.toNNReal ω⟫_ℝ` under a Sheu upper
transition-density bound and `ODE.autFlow f T ∈ L²(π)`. -/
theorem memLp_inner_realization_of_sheuUpper
    (π : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π]
    (hflow_mem : MemLp (ODE.autFlow f T) 2 π) (α : EuclideanSpace ℝ ι) :
    MemLp (Function.uncurry fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ) 2 (π.prod P) := by
  have := hR.isProbabilityMeasure
  let φ : EuclideanSpace ℝ ι → Ω → ℝ := fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ
  have hmeas : Measurable (Function.uncurry φ) :=
    (continuous_const.inner continuous_id).measurable.comp hR.joint_measurable
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr ?_
  have hsq_aesm : AEStronglyMeasurable (fun q : EuclideanSpace ℝ ι × Ω ↦ (Function.uncurry φ q) ^ 2)
      (π.prod P) := (hmeas.pow_const 2).aestronglyMeasurable
  rw [integrable_prod_iff hsq_aesm]
  refine ⟨Eventually.of_forall fun x ↦
    (section_sq_integral_le_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2
      hp_up α x).1, ?_⟩
  have hint_aesm : AEStronglyMeasurable
      (fun x ↦ ∫ ω, ‖(Function.uncurry φ (x, ω)) ^ 2‖ ∂P) π := by
    have heq : (fun x ↦ ∫ ω, ‖(Function.uncurry φ (x, ω)) ^ 2‖ ∂P) =
        fun x ↦ ∫ ω, (Function.uncurry φ (x, ω)) ^ 2 ∂P := by
      ext x; congr 1; funext ω; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [heq]; exact hsq_aesm.integral_prod_right'
  set A : ℝ := k2 * ‖α‖ ^ 2 *
    ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2)
  set B : ℝ := lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f
  have hdom : Integrable (fun x ↦ A * (B + ‖ODE.autFlow f T x‖ ^ 2)) π :=
    ((integrable_const B).add
      ((memLp_two_iff_integrable_sq_norm hflow_mem.aestronglyMeasurable).mp hflow_mem)).const_mul A
  refine hdom.mono' hint_aesm (Eventually.of_forall fun x ↦ ?_)
  have hle := (section_sq_integral_le_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2
    hp_up α x).2
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simpa only [Function.uncurry_apply_pair, φ, Real.norm_of_nonneg (sq_nonneg _)] using hle

/-- **Sheu-to-Maurey variance bound** from the upper Sheu transition-density inequality. -/
theorem maureyVariance_le_of_sheuUpper
    (π : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π]
    (hflow_mem : MemLp (ODE.autFlow f T) 2 π) (α : EuclideanSpace ℝ ι) :
    maureyVariance π P (fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ) ≤
      k2 * ‖α‖ ^ 2 *
        ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) *
        (lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f +
          ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π) := by
  have := hR.isProbabilityMeasure
  let φ : EuclideanSpace ℝ ι → Ω → ℝ := fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ
  have hmem := memLp_inner_realization_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2
    hp_up π hflow_mem α
  have hiter_int : Integrable (fun x ↦ ∫ ω, φ x ω ^ 2 ∂P) π :=
    ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem).integral_prod_left
  set A : ℝ := k2 * ‖α‖ ^ 2 *
    ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2)
  set B : ℝ := lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f
  have hflow_int : Integrable (fun x ↦ ‖ODE.autFlow f T x‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hflow_mem.aestronglyMeasurable).mp hflow_mem
  have hmono : ∫ x, ∫ ω, φ x ω ^ 2 ∂P ∂π ≤ ∫ x, A * (B + ‖ODE.autFlow f T x‖ ^ 2) ∂π :=
    integral_mono hiter_int (((integrable_const B).add hflow_int).const_mul A) fun x ↦
      (section_sq_integral_le_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR hk2 hc2
        hp_up α x).2
  have heval : ∫ x, A * (B + ‖ODE.autFlow f T x‖ ^ 2) ∂π =
      A * (B + ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π) := by
    rw [integral_const_mul, integral_add (integrable_const B) hflow_int,
      integral_const, probReal_univ, one_smul]
  exact (maureyVariance_le_integral_sq hmem).trans (hmono.trans_eq heval)

end Upper

section HasBounds

variable {k1 c1 : ℝ}
  (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
  (hg_meas : Measurable g) (hg_ell : IsUniformlyEllipticDiffCoeff g lam0 lam1)
  (hR : IsControlDiffusionRealization f g T ℱ P W X p)
  (h_sheu : HasSheuTransitionActionBounds f g T p k1 k2 c1 c2)
include hf_smooth hf_lip hg_meas hg_ell hR h_sheu

/-- Lebesgue integrability of `p x`, `y ↦ ⟪α, y⟫_ℝ * p x y`, and `y ↦ ‖y‖ ^ 2 * p x y` from
`ProbabilityTheory.HasSheuTransitionActionBounds`. -/
theorem integrable_density_of_sheuUpperBound (α x : EuclideanSpace ℝ ι) :
    Integrable (p x) volume ∧
      Integrable (fun y ↦ ⟪α, y⟫_ℝ * p x y) volume ∧
      Integrable (fun y ↦ ‖y‖ ^ 2 * p x y) volume :=
  integrable_density_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR h_sheu.k2_pos h_sheu.c2_pos
    h_sheu.le_upper α x

/-- Joint `L²(π ⊗ P)` membership of `(x, ω) ↦ ⟪α, X x T.toNNReal ω⟫_ℝ` from
`ProbabilityTheory.HasSheuTransitionActionBounds`. -/
theorem memLp_inner_realization_of_sheuUpperBound
    (π : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π]
    (hflow_mem : MemLp (ODE.autFlow f T) 2 π) (α : EuclideanSpace ℝ ι) :
    MemLp (Function.uncurry fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ) 2 (π.prod P) :=
  memLp_inner_realization_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR h_sheu.k2_pos
    h_sheu.c2_pos h_sheu.le_upper π hflow_mem α

/-- **Sheu-to-Maurey variance bound** from `ProbabilityTheory.HasSheuTransitionActionBounds`. -/
theorem maureyVariance_le_of_hasSheuBounds
    (π : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π]
    (hflow_mem : MemLp (ODE.autFlow f T) 2 π) (α : EuclideanSpace ℝ ι) :
    maureyVariance π P (fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ) ≤
      k2 * ‖α‖ ^ 2 *
        ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) *
        (lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f +
          ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π) :=
  maureyVariance_le_of_sheuUpper hf_smooth hf_lip hg_meas hg_ell hR h_sheu.k2_pos h_sheu.c2_pos
    h_sheu.le_upper π hflow_mem α

/-- **Exponential logarithmic-norm specialization** of
`ProbabilityTheory.maureyVariance_le_of_hasSheuBounds` via `ODE.flowSensitivity_le_piecewise`
when `∀ z, (fderiv ℝ f z).logNorm ≤ M`. -/
theorem maureyVariance_le_of_hasSheuBounds_exp {M : ℝ}
    (hM : ∀ z : EuclideanSpace ℝ ι, (fderiv ℝ f z).logNorm ≤ M)
    (π : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π]
    (hflow_mem : MemLp (ODE.autFlow f T) 2 π) (α : EuclideanSpace ℝ ι) :
    let S : ℝ := if M = 0 then T else (2 * |M|)⁻¹ * Real.exp (2 * max M 0 * T)
    maureyVariance π P (fun x ω ↦ ⟪α, X x T.toNNReal ω⟫_ℝ) ≤
      k2 * ‖α‖ ^ 2 * ((lam1 / (c2 * lam0)) * (S / T)) ^ ((Fintype.card ι : ℝ) / 2) *
        (lam1 * (Fintype.card ι : ℝ) / c2 * S + ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π) := by
  dsimp only
  set S : ℝ := if M = 0 then T else (2 * |M|)⁻¹ * Real.exp (2 * max M 0 * T)
  have hT := hR.horizon_pos
  have hS_le : ODE.flowSensitivity T f ≤ S :=
    ODE.flowSensitivity_le_piecewise hT.le hf_smooth hf_lip hM
  have hS_nn : 0 ≤ ODE.flowSensitivity T f := ODE.flowSensitivity_nonneg hT.le f
  have hlam0 := hg_ell.lam0_pos
  have hlam1 := hg_ell.lam1_pos
  have hk2 := h_sheu.k2_pos
  have hc2 := h_sheu.c2_pos
  have hpref_le :
      ((lam1 / (c2 * lam0)) * (ODE.flowSensitivity T f / T)) ^ ((Fintype.card ι : ℝ) / 2) ≤
        ((lam1 / (c2 * lam0)) * (S / T)) ^ ((Fintype.card ι : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS_le hT.le) (by positivity))
      (by positivity)
  have htail_le :
      lam1 * (Fintype.card ι : ℝ) / c2 * ODE.flowSensitivity T f +
          ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π ≤
        lam1 * (Fintype.card ι : ℝ) / c2 * S + ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π :=
    add_le_add (mul_le_mul_of_nonneg_left hS_le
      (div_nonneg (mul_nonneg hlam1.le (Nat.cast_nonneg (Fintype.card ι))) hc2.le)) le_rfl
  have hint_nn : 0 ≤ ∫ x, ‖ODE.autFlow f T x‖ ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb := mul_le_mul
    (mul_le_mul_of_nonneg_left hpref_le (mul_nonneg hk2.le (sq_nonneg ‖α‖))) htail_le
    (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hlam1.le (Nat.cast_nonneg _)) hc2.le) hS_nn)
      hint_nn)
    (mul_nonneg (mul_nonneg hk2.le (sq_nonneg ‖α‖)) (Real.rpow_nonneg (by positivity) _))
  exact (maureyVariance_le_of_hasSheuBounds hf_smooth hf_lip hg_meas hg_ell hR h_sheu π
    hflow_mem α).trans hcomb

end HasBounds

end SheuToMaurey

/-! ### 5. Base-Case Witness and Sharpness Counterexamples -/

section Witnesses

private lemma controlAffineAction_zero_drift_eye_any {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (x y : EuclideanSpace ℝ ι) :
    Dynamics.controlAffineAction (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix ι ι ℝ) u) T x y =
      ‖y - x‖ ^ 2 / (2 * T) := by
  have hflow : ODE.autFlow (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) T x = x :=
    (ODE.eq_autFlow_of_hasDerivAt (K := 0)
      (LipschitzWith.const (0 : EuclideanSpace ℝ ι)) (γ := fun _ ↦ x) rfl
      (fun t ↦ by simpa using hasDerivAt_const t x) T).symm
  have hell : ∀ z w : EuclideanSpace ℝ ι,
      1 * ‖w‖ ^ 2 ≤
        ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ) w⟫_ℝ := fun _ w ↦ by simp
  have hell_hi : ∀ z w : EuclideanSpace ℝ ι,
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ) w⟫_ℝ ≤ 1 * ‖w‖ ^ 2 := fun _ w ↦ by simp
  have hup := Dynamics.controlAffineAction_le_of_elliptic hT continuous_zero measurable_const
    one_pos hell (x := x) (y := y)
  have hint : ∫ _t in (0 : ℝ)..T,
      ‖T⁻¹ • (y - x) - (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (Dynamics.linePath T x y _t)‖ ^ 2 = ‖y - x‖ ^ 2 / T := by
    simp only [Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hT), intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hT.ne']
  rw [hint] at hup
  have hM : ∀ z : EuclideanSpace ℝ ι,
      (fderiv ℝ (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) z).logNorm ≤ 0 := fun _ ↦ by simp
  have hlo := Dynamics.div_exp_le_controlAffineAction_of_elliptic (Kf := 0)
    (contDiff_const (c := (0 : EuclideanSpace ℝ ι)))
    (LipschitzWith.const (0 : EuclideanSpace ℝ ι)) hT measurable_const one_pos one_pos
    hell hell_hi hM (x := x) (y := y)
  have hlo' : ‖y - x‖ ^ 2 / (2 * T) ≤
      Dynamics.controlAffineAction (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (fun _ u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix ι ι ℝ) u) T x y := by
    simpa only [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι)) = 0 from rfl,
      hflow, ite_true, mul_one] using hlo
  exact le_antisymm (hup.trans_eq (by ring)) hlo'

private lemma piGluedWienerProcess_map_withDensity {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ ι) :
    Measure.map (fun ω ↦ x + WithLp.toLp 2 (fun i ↦ piGluedWienerProcess ι i T.toNNReal ω))
        (piGluedWienerMeasure ι) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        ((2 * Real.pi * T) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * T)))) := by
  let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hcoord : stdWienerInfinitePi.map (gluedWienerProcess T.toNNReal) =
      (gaussianReal (0 : ℝ) 1).map (Real.sqrt T * ·) := by
    have hlaw := (isPreBrownianReal_gluedWienerProcess.hasLaw_eval T.toNNReal).map_eq
    have hscale := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt T)
    rw [mul_zero, mul_one] at hscale
    have hv : (NNReal.mk (Real.sqrt T ^ 2) (sq_nonneg _) : ℝ≥0) = T.toNNReal := by
      ext; simp [Real.sq_sqrt hT.le, Real.coe_toNNReal T hT.le]
    rw [hv] at hscale
    simpa [Real.coe_toNNReal T hT.le] using hlaw.trans hscale.symm
  have hmap1 : (piGluedWienerMeasure ι).map (fun ω i ↦ piGluedWienerProcess ι i T.toNNReal ω) =
      ν.map (fun v i ↦ Real.sqrt T * v i) := by
    rw [piGluedWienerMeasure_def]; simp_rw [piGluedWienerProcess_apply]
    rw [Measure.pi_map_pi fun _ ↦ (measurable_gluedWienerProcess T.toNNReal).aemeasurable,
      Measure.pi_map_pi fun _ ↦ (measurable_const_mul (Real.sqrt T)).aemeasurable]
    congr 1; funext _; exact hcoord
  let A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ Real.sqrt T • z, invFun := fun z ↦ (Real.sqrt T)⁻¹ • z
      left_inv := fun z ↦ by simp [smul_smul, hsqrt_pos.ne']
      right_inv := fun z ↦ by simp [smul_smul, hsqrt_pos.ne']
      map_add' := fun z w ↦ smul_add _ z w
      map_smul' := fun r z ↦ smul_comm (Real.sqrt T) r z
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hcomp1 : (fun ω ↦ x + WithLp.toLp 2 (fun i ↦ piGluedWienerProcess ι i T.toNNReal ω)) =
      (fun y : ι → ℝ ↦ x + WithLp.toLp 2 y) ∘
        (fun ω i ↦ piGluedWienerProcess ι i T.toNNReal ω) := rfl
  have hcomp2 : ((fun y : ι → ℝ ↦ x + WithLp.toLp 2 y) ∘ fun v i ↦ Real.sqrt T * v i) =
      (fun z : EuclideanSpace ℝ ι ↦ x + A z) ∘ WithLp.toLp 2 := by ext v i; simp [A]
  have hmeas_w : Measurable (fun ω i ↦ piGluedWienerProcess ι i T.toNNReal ω) :=
    Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess T.toNNReal).comp (measurable_pi_apply i)
  have hmeas_y : Measurable (fun y : ι → ℝ ↦ x + WithLp.toLp 2 y) :=
    (continuous_const.add (PiLp.continuous_toLp 2 _)).measurable
  have hmeas_s : Measurable (fun v : ι → ℝ ↦ fun i ↦ Real.sqrt T * v i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hmeas_a : Measurable (fun z : EuclideanSpace ℝ ι ↦ x + A z) :=
    (continuous_const.add A.continuous).measurable
  have hdetA : LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      (Real.sqrt T) ^ Fintype.card ι := by
    have hlin : (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = Real.sqrt T • LinearMap.id := by
      ext z i; simp [A]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace]
  rw [hcomp1, ← Measure.map_map hmeas_y hmeas_w, hmap1, Measure.map_map hmeas_y hmeas_s, hcomp2,
    ← Measure.map_map hmeas_a (PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian,
    stdGaussian_eq_withDensity, Measure.map_affine_withDensity volume A x, hdetA]
  refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hnorm_symm : ‖A.symm (y - x)‖ ^ 2 = ‖y - x‖ ^ 2 / T := by
    have hsymm : A.symm (y - x) = (Real.sqrt T)⁻¹ • (y - x) := rfl
    rw [hsymm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow,
      inv_pow, Real.sq_sqrt hT.le]; ring
  have hjac : |(Real.sqrt T ^ Fintype.card ι)⁻¹| = T ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hsqrt_pos _)), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ (Fintype.card ι), ← Real.rpow_mul hT.le, ← Real.rpow_neg hT.le]
    congr 1; ring
  have h2pi : 0 < 2 * Real.pi := by positivity
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg ((Real.sqrt T ^ Fintype.card ι)⁻¹)), hjac, hnorm_symm]
  congr 1
  rw [show -(‖y - x‖ ^ 2 / T) / 2 = -‖y - x‖ ^ 2 / (2 * T) by ring]
  calc T ^ (-(Fintype.card ι : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * T)))
    _ = ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * T ^ (-(Fintype.card ι : ℝ) / 2)) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * T)) := by ring
    _ = (2 * Real.pi * T) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * T)) := by
        rw [← Real.mul_rpow h2pi.le hT.le]

/-- **Base-case witness (under standard Lean axioms)**: on `EuclideanSpace ℝ ι` (`[Nonempty ι]`) for
  any `0 < T`,
the canonical multidimensional Brownian motion `(piGluedWienerMeasure ι, piGluedWienerProcess ι)`
for `(f, g) = (0, 1)` satisfies `IsUniformlyEllipticDiffCoeff (fun _ ↦ 1) 1 1`,
`IsControlDiffusionRealization`, and exact `HasSheuTransitionActionBounds` with
`k1 = k2 = c1 = c2 = 1`. -/
theorem exists_brownian_controlDiffusionRealization_sheu
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {T : ℝ} (hT : 0 < T) :
    IsUniformlyEllipticDiffCoeff (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) 1 1 ∧
      ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → ℕ → C(unitInterval, ℝ))))
        (X : EuclideanSpace ℝ ι → ℝ≥0 → (ι → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ ι)
        (p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ),
        (∀ x t ω, X x t ω = x + WithLp.toLp 2 (fun i ↦ piGluedWienerProcess ι i t ω)) ∧
        (∀ x y, p x y = (2 * Real.pi * T) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * T))) ∧
        IsControlDiffusionRealization (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
          (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) T ℱ
          (piGluedWienerMeasure ι) (piGluedWienerProcess ι) X p ∧
        HasSheuTransitionActionBounds (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
          (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) T p 1 1 1 1 := by
  have hell : IsUniformlyEllipticDiffCoeff
      (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) 1 1 :=
    (isUniformlyEllipticDiffCoeff_iff_rayleigh _ 1 1).mpr
      ⟨one_pos, le_rfl, fun x w ↦ by simp [diffCovMat_apply]⟩
  have hmeas_nat : ∀ u : ℝ≥0,
      StronglyMeasurable (fun ω (i : ι) ↦ piGluedWienerProcess ι i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : ι) ↦ piGluedWienerProcess ι i u ω) hmeas_nat
  let P := piGluedWienerMeasure ι
  let W := piGluedWienerProcess ι
  let X : EuclideanSpace ℝ ι → ℝ≥0 → (ι → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ ι :=
    fun x t ω ↦ x + WithLp.toLp 2 (fun i ↦ W i t ω)
  let p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun x y ↦ (2 * Real.pi * T) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * T))
  have hW : IsFilteredIndepPreBrownian ℱ W P := isFilteredIndepPreBrownian_piGluedWienerProcess ι
  have hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) := fun j ↦
    Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have hsde : ∀ x i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T.toNNReal →
      (X x t ω).ofLp i = x.ofLp i +
        (∫ s in (0 : ℝ)..(t : ℝ), ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
          (X x s.toNNReal ω)).ofLp i) +
        multiLocalItoIntegral hW (fun j s ω ↦ (1 : Matrix ι ι ℝ) i j) t ω := fun x i ↦ by
    have hcoord : ∀ j : ι, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun _ _ ↦ (1 : Matrix ι ι ℝ) i j) t ω = if j = i then W i t ω else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have heq : (fun (_ : ℝ≥0) (_ : ι → ℕ → C(unitInterval, ℝ)) ↦
            (1 : Matrix ι ι ℝ) j j) = 1 := by ext _ _; simp
        rw [heq]
        filter_upwards [(hW.coord_isFilteredPreBrownianReal j).localItoIntegral_one_indist
          (hWc j)] with ω hω t
        simpa [ite_eq_left rfl] using hω t
      · have heq : (fun (_ : ℝ≥0) (_ : ι → ℕ → C(unitInterval, ℝ)) ↦
            (1 : Matrix ι ι ℝ) i j) = 0 := by ext _ _; simp [Ne.symm hji]
        rw [heq]
        filter_upwards [(hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist
          (hWc j)] with ω hω t
        simpa [ite_eq_right hji] using hω t
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t _
    have hsum : multiLocalItoIntegral hW (fun j s ω ↦ (1 : Matrix ι ι ℝ) i j) t ω = W i t ω := by
      rw [multiLocalItoIntegral_apply]
      calc ∑ j : ι, (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun _ _ ↦ (1 : Matrix ι ι ℝ) i j) t ω
        _ = ∑ j : ι, (if j = i then W i t ω else 0) := Finset.sum_congr rfl fun j _ ↦ hω j t
        _ = W i t ω := by simp
    simp [X, ← hsum]
  have hreal : IsControlDiffusionRealization (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) T ℱ P W X p := by
    refine ⟨hW, hT, hWc, fun _ i t ↦ measurable_const.add (hW.2.2.1 i t),
      fun _ ↦ Eventually.of_forall fun ω ↦ continuous_const.add <|
        (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
          (continuous_pi fun i ↦ continuous_gluedWienerProcess (ω i)),
      fun _ _ _ ↦ (brownianIntegrable_const_iff.mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩).locallyBrownianIntegrable,
      fun _ _ ↦ Eventually.of_forall fun ω ↦ by simp, hsde,
      fun _ _ ↦ by positivity, by fun_prop, ?_, fun x ↦ piGluedWienerProcess_map_withDensity hT x⟩
    dsimp only [X, W]; simp_rw [piGluedWienerProcess_apply]
    exact measurable_fst.add ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess T.toNNReal).comp
          ((measurable_pi_apply i).comp measurable_snd)))
  have hsheu : HasSheuTransitionActionBounds (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) T p 1 1 1 1 := by
    refine ⟨one_pos, one_pos, one_pos, one_pos, fun x y ↦ ?_⟩
    have hdenom : Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι *
        (diffCovMat (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) y).det) =
        (2 * Real.pi * T) ^ ((Fintype.card ι : ℝ) / 2) := by
      simp only [diffCovMat_apply, Function.const_apply, Matrix.transpose_one, Matrix.det_one,
        mul_one]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    have heq : (1 / Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι *
          (diffCovMat (Function.const (EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) y).det)) *
          Real.exp (-1 * Dynamics.controlAffineAction (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
            (fun _ u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix ι ι ℝ) u) T x y) = p x y := by
      rw [hdenom, controlAffineAction_zero_drift_eye_any hT x y, one_div,
        ← Real.rpow_neg (by positivity)]
      simp only [p, neg_one_mul]; ring_nf
    exact ⟨heq.le, heq.ge⟩
  exact ⟨hell, ℱ, X, p, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, hreal, hsheu⟩

/-- **Ellipticity sharpness counterexample**: the identically zero diffusion matrix `g ≡ 0` fails
`IsUniformlyEllipticDiffCoeff` for all spectral bounds `lam0, lam1`. -/
theorem not_isUniformlyEllipticDiffCoeff_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (lam0 lam1 : ℝ) :
    ¬ IsUniformlyEllipticDiffCoeff (fun _ : EuclideanSpace ℝ ι ↦ (0 : Matrix ι ι ℝ)) lam0 lam1 := by
  intro h
  have hdet := h.det_diffCovMat_pos 0
  simp [diffCovMat_apply] at hdet

/-- **Horizon sharpness counterexample**: no `IsControlDiffusionRealization` exists for a
nonpositive horizon `T ≤ 0`. -/
theorem not_isControlDiffusionRealization_nonpos
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {T : ℝ} (hT : T ≤ 0) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} {X : EuclideanSpace ℝ ι → ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    {p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} :
    ¬ IsControlDiffusionRealization f g T ℱ P W X p :=
  fun h ↦ not_lt_of_ge hT h.horizon_pos

/-- **Density positivity sharpness counterexample**: under `0 < T` and uniform ellipticity, the
identically zero density `p ≡ 0` cannot satisfy `HasSheuTransitionActionBounds`. -/
theorem not_hasSheuTransitionActionBounds_zero_density
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam0 lam1 T k1 k2 c1 c2 : ℝ} (hT : 0 < T)
    (hg_ell : IsUniformlyEllipticDiffCoeff g lam0 lam1) :
    ¬ HasSheuTransitionActionBounds f g T (fun _ _ ↦ 0) k1 k2 c1 c2 := by
  intro h
  have hlo := h.lower_le 0 0
  have hdet_pos := hg_ell.det_diffCovMat_pos 0
  have hdenom_pos : 0 < Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g 0).det) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) _) hdet_pos)
  have hpos : 0 <
      (k1 / Real.sqrt ((2 * Real.pi * T) ^ Fintype.card ι * (diffCovMat g 0).det)) *
        Real.exp (-c1 * Dynamics.controlAffineAction f
          (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T 0 0) :=
    mul_pos (div_pos h.k1_pos hdenom_pos) (Real.exp_pos _)
  linarith

end Witnesses

end ProbabilityTheory
