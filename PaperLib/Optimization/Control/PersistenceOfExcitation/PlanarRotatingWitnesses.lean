module

public import PaperLib.Optimization.Control.PersistenceOfExcitation.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Planar Rotating-Regressor Witnesses for Persistence of Excitation

This module constructs two explicit smooth planar (`Fin 2 × Fin 1`) regressor witnesses for
continuous-time persistence of excitation and output-feedback uniform complete observability in
standard Lean axioms:

1. **Positive witness (`PaperLib.Dynamics.rotatingRegressor`)**: `G_rot(t) = [cos t; sin t]`
   satisfies `det (G_rot t * (G_rot t)ᵀ) = 0`, `rank (G_rot t) ≤ 1 < 2`,
   `trace (G_rot t * (G_rot t)ᵀ) = 1`, exact half-period Gramian
   `regressorGramian rotatingRegressor σ₀ (σ₀ + π) = (π / 2) • 1` for every `σ₀ : ℝ`, and global
   asymptotic convergence `Tendsto z atTop (𝓝 0)` along every solution of
   `z'(t) = dampingLtvGen P rotatingRegressor t *ᵥ z(t)` for every `P.PosDef`.
2. **Sharpness counterexample family (`PaperLib.Dynamics.scaledRotatingRegressor`)**: for every
   `M > 0`, `G_M(t) = [M * cos(π * t / 2); M * sin(π * t / 2)]` satisfies
   `regressorGramian (scaledRotatingRegressor M) 0 2 = M ^ 2 • 1` (hence `(≥ (1 / 4) • 1)` for
   `M ≥ 1 / 2`), while
   `λ_min(dampingObsGramian 1 (scaledRotatingRegressor M) 0 2) ≤ π ^ 2 / (2 * M ^ 2)`.
   Consequently, for every `η > 0` there exists a continuous regressor `G` with
   `(regressorGramian G 0 2 - (1 / 4) • 1).PosSemidef` and
   `λ_min(dampingObsGramian 1 G 0 2) < η`, showing that the energy-budget bound `β` in
   `PaperLib.Dynamics.posSemidef_dampingObsGramian_sub_of_regressorGramian_pe` cannot be omitted.

## Main declarations

- `PaperLib.Dynamics.rotatingRegressor`, `PaperLib.Dynamics.rotatingRegressor_def`,
  `PaperLib.Dynamics.rotatingRegressor_apply`, `PaperLib.Dynamics.continuous_rotatingRegressor`,
  `PaperLib.Dynamics.det_rotatingRegressor_mul_transpose`,
  `PaperLib.Dynamics.rank_rotatingRegressor_le_one`,
  `PaperLib.Dynamics.trace_rotatingRegressor_mul_transpose`,
  `PaperLib.Dynamics.regressorGramian_rotatingRegressor_add_pi`,
  `PaperLib.Dynamics.tendsto_zero_rotatingRegressor`.
- `PaperLib.Dynamics.scaledRotatingRegressor`, `PaperLib.Dynamics.scaledRotatingRegressor_def`,
  `PaperLib.Dynamics.scaledRotatingRegressor_apply`,
  `PaperLib.Dynamics.continuous_scaledRotatingRegressor`,
  `PaperLib.Dynamics.regressorGramian_scaledRotatingRegressor_zero_two`,
  `PaperLib.Dynamics.minEigenvalue_dampingObsGramian_scaledRotatingRegressor_le`,
  `PaperLib.Dynamics.exists_regressorGramian_pe_and_minEigenvalue_dampingObsGramian_lt`.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Topology

namespace PaperLib.Dynamics

section PlanarRotatingWitnesses

/-- Smooth pointwise-singular planar rotating regressor `G_rot(t) = [cos t; sin t]`
(`ℝ → Matrix (Fin 2) (Fin 1) ℝ`). -/
noncomputable def rotatingRegressor (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then Real.cos t else Real.sin t

/-- Definitional unfolding of `PaperLib.Dynamics.rotatingRegressor`. -/
theorem rotatingRegressor_def (t : ℝ) :
    rotatingRegressor t = Matrix.of fun i _ ↦ if i = 0 then Real.cos t else Real.sin t := by
  rfl

/-- Coordinatewise evaluation formula for `PaperLib.Dynamics.rotatingRegressor`. -/
@[simp, grind =]
theorem rotatingRegressor_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    rotatingRegressor t i j = if i = 0 then Real.cos t else Real.sin t := by
  rfl

/-- Continuity of `PaperLib.Dynamics.rotatingRegressor`. -/
theorem continuous_rotatingRegressor : Continuous rotatingRegressor := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i
  · change Continuous fun t ↦ Real.cos t
    fun_prop
  · change Continuous fun t ↦ Real.sin t
    fun_prop

/-- Pointwise rank-deficiency determinant witness:
`det (rotatingRegressor t * (rotatingRegressor t)ᵀ) = 0` for all `t : ℝ`. -/
@[simp]
theorem det_rotatingRegressor_mul_transpose (t : ℝ) :
    (rotatingRegressor t * (rotatingRegressor t)ᵀ).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.mul_apply]
  ring

/-- Pointwise rank bound: `(rotatingRegressor t).rank ≤ 1` for all `t : ℝ`. -/
theorem rank_rotatingRegressor_le_one (t : ℝ) : (rotatingRegressor t).rank ≤ 1 := by
  simpa using (rotatingRegressor t).rank_le_card_width

/-- Pointwise unit Frobenius norm squared:
`Matrix.trace (rotatingRegressor t * (rotatingRegressor t)ᵀ) = 1` for all `t : ℝ`. -/
@[simp]
theorem trace_rotatingRegressor_mul_transpose (t : ℝ) :
    Matrix.trace (rotatingRegressor t * (rotatingRegressor t)ᵀ) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    rotatingRegressor_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  simpa only [← sq] using Real.cos_sq_add_sin_sq t

private lemma integral_cos_sq_add_pi (σ₀ : ℝ) :
    (∫ τ in σ₀..(σ₀ + Real.pi), Real.cos τ ^ 2) = Real.pi / 2 := by
  let F : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (τ + Real.sin τ * Real.cos τ)
  have hF : ∀ τ, HasDerivAt F (Real.cos τ ^ 2) τ := fun τ ↦ by
    have hd1 : HasDerivAt (fun x ↦ x + Real.sin x * Real.cos x)
        (1 + (Real.cos τ * Real.cos τ + Real.sin τ * (-Real.sin τ))) τ :=
      (hasDerivAt_id τ).add ((Real.hasDerivAt_sin τ).mul (Real.hasDerivAt_cos τ))
    refine (hd1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have htrig := Real.cos_sq_add_sin_sq τ
    linarith
  have hi : IntervalIntegrable (fun τ ↦ Real.cos τ ^ 2) volume σ₀ (σ₀ + Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ) hi
  rw [hftc]
  dsimp only [F]
  rw [Real.sin_add_pi, Real.cos_add_pi]
  ring

private lemma integral_sin_sq_add_pi (σ₀ : ℝ) :
    (∫ τ in σ₀..(σ₀ + Real.pi), Real.sin τ ^ 2) = Real.pi / 2 := by
  have h1 : (∫ τ in σ₀..(σ₀ + Real.pi), Real.cos τ ^ 2 + Real.sin τ ^ 2) =
      (∫ τ in σ₀..(σ₀ + Real.pi), Real.cos τ ^ 2) +
        (∫ τ in σ₀..(σ₀ + Real.pi), Real.sin τ ^ 2) :=
    intervalIntegral.integral_add
      ((Real.continuous_cos.pow 2).intervalIntegrable _ _)
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
  have hconst : (∫ τ in σ₀..(σ₀ + Real.pi), Real.cos τ ^ 2 + Real.sin τ ^ 2) = Real.pi := by
    simp only [Real.cos_sq_add_sin_sq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  linarith [integral_cos_sq_add_pi σ₀]

private lemma integral_cos_mul_sin_add_pi (σ₀ : ℝ) :
    (∫ τ in σ₀..(σ₀ + Real.pi), Real.cos τ * Real.sin τ) = 0 := by
  let F : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (Real.sin τ ^ 2)
  have hF : ∀ τ, HasDerivAt F (Real.cos τ * Real.sin τ) τ := fun τ ↦ by
    have hd := ((Real.hasDerivAt_sin τ).pow 2).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun τ ↦ Real.cos τ * Real.sin τ) volume σ₀ (σ₀ + Real.pi) :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ) hi]
  dsimp only [F]
  rw [Real.sin_add_pi]
  ring

private lemma matrix_eq_of_dotProduct_mulVec_eq {k : Type*} [Fintype k]
    {A B : Matrix k k ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hquad : ∀ x : k → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  have hdiff : (A - B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hA.eq, hB.eq]
  have htr : (A - B)ᵀ = A - B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiff.eq
  have hq0 : ∀ x : k → ℝ, x ⬝ᵥ ((A - B) *ᵥ x) = 0 := fun x ↦ by
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad x, sub_self]
  have hpol : ∀ u v : k → ℝ, u ⬝ᵥ ((A - B) *ᵥ v) = 0 := fun u v ↦ by
    have h0 := hq0 (u + v)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hq0 u, hq0 v,
      zero_add, add_zero] at h0
    have hsym : v ⬝ᵥ ((A - B) *ᵥ u) = u ⬝ᵥ ((A - B) *ᵥ v) := by
      calc v ⬝ᵥ ((A - B) *ᵥ u) = (v ᵥ* (A - B)) ⬝ᵥ u := Matrix.dotProduct_mulVec v (A - B) u
        _ = ((A - B)ᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
        _ = u ⬝ᵥ ((A - B) *ᵥ v) := by rw [htr, dotProduct_comm]
    linarith
  ext i j
  have hij := hpol (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hdiff_ij : (A - B) i j = 0 := by
    simpa [Matrix.mulVec_single, dotProduct_single] using hij
  exact sub_eq_zero.mp hdiff_ij

/-- **Exact half-period Gramian of `PaperLib.Dynamics.rotatingRegressor`**:
`regressorGramian rotatingRegressor σ₀ (σ₀ + π) = (π / 2) • 1` for every `σ₀ : ℝ`. -/
theorem regressorGramian_rotatingRegressor_add_pi (σ₀ : ℝ) :
    regressorGramian rotatingRegressor σ₀ (σ₀ + Real.pi) =
      (Real.pi / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsmul : ((Real.pi / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine matrix_eq_of_dotProduct_mulVec_eq
    (isHermitian_regressorGramian rotatingRegressor σ₀ (σ₀ + Real.pi)) hsmul fun v ↦ ?_
  rw [dotProduct_regressorGramian_mulVec continuous_rotatingRegressor]
  have heq : (fun τ : ℝ ↦
      ((rotatingRegressor τ)ᵀ *ᵥ v) ⬝ᵥ ((rotatingRegressor τ)ᵀ *ᵥ v)) =
      fun τ ↦ v 0 ^ 2 * Real.cos τ ^ 2 + 2 * (v 0 * v 1) * (Real.cos τ * Real.sin τ) +
        v 1 ^ 2 * Real.sin τ ^ 2 := by
    funext τ
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.transpose_apply, rotatingRegressor_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  rw [heq]
  have hi1 : IntervalIntegrable (fun τ ↦ v 0 ^ 2 * Real.cos τ ^ 2) volume σ₀ (σ₀ + Real.pi) :=
    ((Real.continuous_cos.pow 2).const_mul (v 0 ^ 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun τ ↦ 2 * (v 0 * v 1) * (Real.cos τ * Real.sin τ))
      volume σ₀ (σ₀ + Real.pi) :=
    ((Real.continuous_cos.mul Real.continuous_sin).const_mul (2 * (v 0 * v 1))).intervalIntegrable
      _ _
  have hi3 : IntervalIntegrable (fun τ ↦ v 1 ^ 2 * Real.sin τ ^ 2) volume σ₀ (σ₀ + Real.pi) :=
    ((Real.continuous_sin.pow 2).const_mul (v 1 ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_add_pi, integral_cos_mul_sin_add_pi,
    integral_sin_sq_add_pi]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_two]
  ring

/-- **Global convergence witness for `PaperLib.Dynamics.rotatingRegressor`**: for every positive
definite matrix `P : Matrix (Fin 2) (Fin 2) ℝ`, every global trajectory `z` of
`z'(t) = dampingLtvGen P rotatingRegressor t *ᵥ z(t)` satisfies `Tendsto z atTop (𝓝 0)`. -/
theorem tendsto_zero_rotatingRegressor {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    {z : ℝ → Fin 2 → ℝ}
    (hz : ∀ t, HasDerivAt z (dampingLtvGen P rotatingRegressor t *ᵥ z t) t) :
    Tendsto z atTop (𝓝 0) := by
  refine tendsto_zero_of_regressorGramian_pe hP continuous_rotatingRegressor (t₀ := 0)
    Real.pi_pos (half_pos Real.pi_pos)
    (fun t _ ↦ by rw [trace_rotatingRegressor_mul_transpose])
    (fun σ₀ _ ↦ ?_) hz
  rw [regressorGramian_rotatingRegressor_add_pi σ₀, sub_self]
  exact Matrix.PosSemidef.zero

/-- Scaled planar rotating regressor `G_M(t) = [M * cos(π * t / 2); M * sin(π * t / 2)]` for the
sharpness counterexample showing necessity of the `L²` energy budget `β` in output-feedback UCO
conservation. -/
noncomputable def scaledRotatingRegressor (M : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i = 0 then M * Real.cos ((Real.pi / 2) * t) else M * Real.sin ((Real.pi / 2) * t)

/-- Definitional unfolding of `PaperLib.Dynamics.scaledRotatingRegressor`. -/
theorem scaledRotatingRegressor_def (M t : ℝ) :
    scaledRotatingRegressor M t =
      Matrix.of fun i _ ↦
        if i = 0 then M * Real.cos ((Real.pi / 2) * t) else M * Real.sin ((Real.pi / 2) * t) := by
  rfl

/-- Coordinatewise evaluation formula for `PaperLib.Dynamics.scaledRotatingRegressor`. -/
@[simp, grind =]
theorem scaledRotatingRegressor_apply (M t : ℝ) (i : Fin 2) (j : Fin 1) :
    scaledRotatingRegressor M t i j =
      if i = 0 then M * Real.cos ((Real.pi / 2) * t) else M * Real.sin ((Real.pi / 2) * t) := by
  rfl

/-- Continuity of `PaperLib.Dynamics.scaledRotatingRegressor M` for every `M : ℝ`. -/
theorem continuous_scaledRotatingRegressor (M : ℝ) :
    Continuous (scaledRotatingRegressor M) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i
  · change Continuous fun t ↦ M * Real.cos ((Real.pi / 2) * t)
    fun_prop
  · change Continuous fun t ↦ M * Real.sin ((Real.pi / 2) * t)
    fun_prop

private lemma hasDerivAt_mul_const_left (ω t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by
  have h := (hasDerivAt_const t ω).mul (hasDerivAt_id t)
  refine h.congr_deriv ?_
  ring

private lemma integral_cos_half_pi_sq :
    (∫ τ in (0 : ℝ)..2, Real.cos ((Real.pi / 2) * τ) ^ 2) = 1 := by
  let ω := Real.pi / 2
  have hω : ω ≠ 0 := (half_pos Real.pi_pos).ne'
  let F : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (τ + (Real.sin (ω * τ) * Real.cos (ω * τ)) / ω)
  have hF : ∀ τ, HasDerivAt F (Real.cos (ω * τ) ^ 2) τ := fun τ ↦ by
    have hmul := hasDerivAt_mul_const_left ω τ
    have hsin : HasDerivAt (fun x ↦ Real.sin (ω * x)) (Real.cos (ω * τ) * ω) τ :=
      (Real.hasDerivAt_sin (ω * τ)).comp τ hmul
    have hcos : HasDerivAt (fun x ↦ Real.cos (ω * x)) (-Real.sin (ω * τ) * ω) τ :=
      (Real.hasDerivAt_cos (ω * τ)).comp τ hmul
    have hprod := (hsin.mul hcos).div_const ω
    have hadd := (hasDerivAt_id τ).add hprod
    refine (hadd.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have htrig := Real.cos_sq_add_sin_sq (ω * τ)
    field_simp
    linarith
  have hi : IntervalIntegrable (fun τ ↦ Real.cos (ω * τ) ^ 2) volume 0 2 :=
    (by fun_prop : Continuous fun τ ↦ Real.cos (ω * τ) ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ) hi]
  dsimp only [F, ω]
  have harg0 : (Real.pi / 2) * 0 = 0 := by ring
  have harg2 : (Real.pi / 2) * 2 = Real.pi := by ring
  rw [harg0, harg2, Real.sin_pi, Real.sin_zero]
  norm_num

private lemma integral_sin_half_pi_sq :
    (∫ τ in (0 : ℝ)..2, Real.sin ((Real.pi / 2) * τ) ^ 2) = 1 := by
  have hadd : (∫ τ in (0 : ℝ)..2,
      Real.cos ((Real.pi / 2) * τ) ^ 2 + Real.sin ((Real.pi / 2) * τ) ^ 2) =
      (∫ τ in (0 : ℝ)..2, Real.cos ((Real.pi / 2) * τ) ^ 2) +
        (∫ τ in (0 : ℝ)..2, Real.sin ((Real.pi / 2) * τ) ^ 2) :=
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun τ ↦ Real.cos ((Real.pi / 2) * τ) ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun τ ↦ Real.sin ((Real.pi / 2) * τ) ^ 2).intervalIntegrable _ _)
  have hconst : (∫ τ in (0 : ℝ)..2,
      Real.cos ((Real.pi / 2) * τ) ^ 2 + Real.sin ((Real.pi / 2) * τ) ^ 2) = 2 := by
    simp only [Real.cos_sq_add_sin_sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  linarith [integral_cos_half_pi_sq]

private lemma integral_cos_mul_sin_half_pi :
    (∫ τ in (0 : ℝ)..2, Real.cos ((Real.pi / 2) * τ) * Real.sin ((Real.pi / 2) * τ)) = 0 := by
  let ω := Real.pi / 2
  have hω : ω ≠ 0 := (half_pos Real.pi_pos).ne'
  let F : ℝ → ℝ := fun τ ↦ (1 / (2 * ω)) * (Real.sin (ω * τ) ^ 2)
  have hF : ∀ τ, HasDerivAt F (Real.cos (ω * τ) * Real.sin (ω * τ)) τ := fun τ ↦ by
    have hmul := hasDerivAt_mul_const_left ω τ
    have hsin : HasDerivAt (fun x ↦ Real.sin (ω * x)) (Real.cos (ω * τ) * ω) τ :=
      (Real.hasDerivAt_sin (ω * τ)).comp τ hmul
    have hpow := (hsin.pow 2).const_mul (1 / (2 * ω))
    refine hpow.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have hi : IntervalIntegrable (fun τ ↦ Real.cos (ω * τ) * Real.sin (ω * τ)) volume 0 2 :=
    (by fun_prop : Continuous fun τ ↦ Real.cos (ω * τ) * Real.sin (ω * τ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ) hi]
  dsimp only [F, ω]
  have harg0 : (Real.pi / 2) * 0 = 0 := by ring
  have harg2 : (Real.pi / 2) * 2 = Real.pi := by ring
  rw [harg0, harg2, Real.sin_pi, Real.sin_zero]
  norm_num

/-- **Exact regressor Gramian of `PaperLib.Dynamics.scaledRotatingRegressor M` on `[0, 2]`**:
`regressorGramian (scaledRotatingRegressor M) 0 2 = M ^ 2 • 1`. -/
theorem regressorGramian_scaledRotatingRegressor_zero_two (M : ℝ) :
    regressorGramian (scaledRotatingRegressor M) 0 2 =
      (M ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsmul : ((M ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine matrix_eq_of_dotProduct_mulVec_eq
    (isHermitian_regressorGramian (scaledRotatingRegressor M) 0 2) hsmul fun v ↦ ?_
  rw [dotProduct_regressorGramian_mulVec (continuous_scaledRotatingRegressor M)]
  have heq : (fun τ : ℝ ↦
      ((scaledRotatingRegressor M τ)ᵀ *ᵥ v) ⬝ᵥ ((scaledRotatingRegressor M τ)ᵀ *ᵥ v)) =
      fun τ ↦
        (M ^ 2 * v 0 ^ 2) * Real.cos ((Real.pi / 2) * τ) ^ 2 +
          (2 * M ^ 2 * v 0 * v 1) *
            (Real.cos ((Real.pi / 2) * τ) * Real.sin ((Real.pi / 2) * τ)) +
          (M ^ 2 * v 1 ^ 2) * Real.sin ((Real.pi / 2) * τ) ^ 2 := by
    funext τ
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.transpose_apply, scaledRotatingRegressor_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  rw [heq]
  have hc : Continuous fun τ ↦ Real.cos ((Real.pi / 2) * τ) := by fun_prop
  have hs : Continuous fun τ ↦ Real.sin ((Real.pi / 2) * τ) := by fun_prop
  have hi1 : IntervalIntegrable
      (fun τ ↦ (M ^ 2 * v 0 ^ 2) * Real.cos ((Real.pi / 2) * τ) ^ 2) volume 0 2 :=
    ((hc.pow 2).const_mul (M ^ 2 * v 0 ^ 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun τ ↦ (2 * M ^ 2 * v 0 * v 1) *
        (Real.cos ((Real.pi / 2) * τ) * Real.sin ((Real.pi / 2) * τ))) volume 0 2 :=
    ((hc.mul hs).const_mul (2 * M ^ 2 * v 0 * v 1)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun τ ↦ (M ^ 2 * v 1 ^ 2) * Real.sin ((Real.pi / 2) * τ) ^ 2) volume 0 2 :=
    ((hs.pow 2).const_mul (M ^ 2 * v 1 ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_half_pi_sq, integral_cos_mul_sin_half_pi,
    integral_sin_half_pi_sq]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_two]
  ring

/-- **Sharpness upper bound on closed-loop observability of
`PaperLib.Dynamics.scaledRotatingRegressor M`**: for every `M > 0`,
`(isHermitian_dampingObsGramian 1 (scaledRotatingRegressor M) 0 2).minEigenvalue ≤
π ^ 2 / (2 * M ^ 2)`. -/
theorem minEigenvalue_dampingObsGramian_scaledRotatingRegressor_le {M : ℝ} (hM : 0 < M) :
    (isHermitian_dampingObsGramian 1 (scaledRotatingRegressor M) 0 2).minEigenvalue ≤
      Real.pi ^ 2 / (2 * M ^ 2) := by
  let ω := Real.pi / 2
  let G := scaledRotatingRegressor M
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun w hw ↦ ?_
    rw [star_trivial, Matrix.one_mulVec]
    by_contra hle
    push Not at hle
    have hsum0 : ∑ i : Fin 2, w i * w i = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i))
    have hall : ∀ i ∈ Finset.univ, w i * w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (w i)).mp hsum0
    exact hw (funext fun i ↦ mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))
  have hG : Continuous G := continuous_scaledRotatingRegressor M
  have hA : Continuous (dampingLtvGen P G) := by
    have heq : dampingLtvGen P G = fun t ↦ -(P * G t * (G t)ᵀ) :=
      funext fun t ↦ dampingLtvGen_def P G t
    rw [heq]
    change Continuous (fun t : ℝ ↦ (-(P * G t * (G t)ᵀ) : Matrix (Fin 2) (Fin 2) ℝ))
    refine continuous_pi fun i : Fin 2 ↦ continuous_pi fun j : Fin 2 ↦ ?_
    have hcomp : (fun t ↦ (-(P * G t * (G t)ᵀ)) i j) =
        fun t ↦ -((P * G t) i 0 * (G t)ᵀ 0 j) := by
      funext t
      simp [Matrix.mul_apply]
    rw [hcomp]
    refine (Continuous.mul ?_ ((continuous_apply 0).comp ((continuous_apply j).comp hG))).neg
    have hPG : (fun t ↦ (P * G t) i 0) = fun t ↦ P i 0 * G t 0 0 + P i 1 * G t 1 0 := by
      funext t
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hPG]
    exact (continuous_const.mul ((continuous_apply 0).comp ((continuous_apply 0).comp hG))).add
      (continuous_const.mul ((continuous_apply 0).comp ((continuous_apply 1).comp hG)))
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hv_dot : v ⬝ᵥ v = 1 := by
    simp [v, dotProduct, Fin.sum_univ_two]
  have hv_ray :
      (isHermitian_dampingObsGramian P G 0 2).minEigenvalue ≤
        v ⬝ᵥ (dampingObsGramian P G 0 2 *ᵥ v) := by
    have hle := (isHermitian_dampingObsGramian P G 0 2).minEigenvalue_mul_dotProduct_le v
    simpa [hv_dot] using hle
  let z : ℝ → Fin 2 → ℝ := fun t ↦ ltvStateTransition (dampingLtvGen P G) t 0 *ᵥ v
  have hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t :=
    fun t ↦ hasDerivAt_ltvStateTransition_mulVec hA t 0 v
  have hz0 : z 0 = v := by simp [z, ltvStateTransition_self hA]
  have hPinv : P⁻¹ = 1 := inv_one
  have hV_noninc : ∀ t : ℝ, 0 ≤ t → z t ⬝ᵥ z t ≤ 1 := fun t ht ↦ by
    have hanti := antitone_weightedErrorLyapunov_damping hP hz ht
    change weightedErrorLyapunov P (z t) ≤ weightedErrorLyapunov P (z 0) at hanti
    rw [weightedErrorLyapunov_def, weightedErrorLyapunov_def, hPinv, Matrix.one_mulVec,
      Matrix.one_mulVec, hz0, hv_dot] at hanti
    linarith
  let γ : ℝ → ℝ := fun t ↦ Real.cos (ω * t) * z t 0 + Real.sin (ω * t) * z t 1
  let α : ℝ → ℝ := fun t ↦ -Real.sin (ω * t) * z t 0 + Real.cos (ω * t) * z t 1
  have hα_sq : ∀ t : ℝ, 0 ≤ t → α t ^ 2 ≤ 1 := fun t ht ↦ by
    have hid : α t ^ 2 + γ t ^ 2 = z t ⬝ᵥ z t := by
      have hcs := Real.cos_sq_add_sin_sq (ω * t)
      have hdot : z t ⬝ᵥ z t = z t 0 ^ 2 + z t 1 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two, sq]
      rw [hdot]
      dsimp only [α, γ]
      nlinarith
    linarith [hV_noninc t ht, sq_nonneg (γ t)]
  have hγ0 : γ 0 = 0 := by
    dsimp only [γ]
    rw [hz0]
    simp [v]
  have hγ_deriv : ∀ t, HasDerivAt γ (ω * α t - M ^ 2 * γ t) t := fun t ↦ by
    have hmul := hasDerivAt_mul_const_left ω t
    have hcos_d : HasDerivAt (fun x ↦ Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hmul
    have hsin_d : HasDerivAt (fun x ↦ Real.sin (ω * x)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hmul
    have hz0_d : HasDerivAt (fun x ↦ z x 0) ((dampingLtvGen P G t *ᵥ z t) 0) t :=
      (hasDerivAt_pi.mp (hz t)) 0
    have hz1_d : HasDerivAt (fun x ↦ z x 1) ((dampingLtvGen P G t *ᵥ z t) 1) t :=
      (hasDerivAt_pi.mp (hz t)) 1
    have hsum := (hcos_d.mul hz0_d).add (hsin_d.mul hz1_d)
    refine hsum.congr_deriv ?_
    have hz'0 : (dampingLtvGen P G t *ᵥ z t) 0 = -M ^ 2 * Real.cos (ω * t) * γ t := by
      rw [dampingLtvGen_apply]
      simp only [P, Matrix.one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, G, scaledRotatingRegressor_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, γ, ω]
      ring
    have hz'1 : (dampingLtvGen P G t *ᵥ z t) 1 = -M ^ 2 * Real.sin (ω * t) * γ t := by
      rw [dampingLtvGen_apply]
      simp only [P, Matrix.one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, G, scaledRotatingRegressor_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, γ, ω]
      ring
    rw [hz'0, hz'1]
    have hcs := Real.cos_sq_add_sin_sq (ω * t)
    dsimp only [α, γ]
    calc -Real.sin (ω * t) * ω * z t 0 + Real.cos (ω * t) * (-M ^ 2 * Real.cos (ω * t) *
          (Real.cos (ω * t) * z t 0 + Real.sin (ω * t) * z t 1)) +
          (Real.cos (ω * t) * ω * z t 1 + Real.sin (ω * t) * (-M ^ 2 * Real.sin (ω * t) *
          (Real.cos (ω * t) * z t 0 + Real.sin (ω * t) * z t 1)))
        = ω * (-Real.sin (ω * t) * z t 0 + Real.cos (ω * t) * z t 1) -
            M ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) *
              (Real.cos (ω * t) * z t 0 + Real.sin (ω * t) * z t 1) := by ring
      _ = ω * (-Real.sin (ω * t) * z t 0 + Real.cos (ω * t) * z t 1) -
            M ^ 2 * (Real.cos (ω * t) * z t 0 + Real.sin (ω * t) * z t 1) := by
          rw [hcs, mul_one]
  have hE_deriv : ∀ t,
      HasDerivAt (fun x ↦ (1 / 2 : ℝ) * γ x ^ 2)
        (ω * α t * γ t - M ^ 2 * γ t ^ 2) t := fun t ↦ by
    have hd := ((hγ_deriv t).pow 2).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    ring
  have hE_bound : ∀ t ∈ Icc (0 : ℝ) 2,
      ω * α t * γ t - M ^ 2 * γ t ^ 2 ≤ ω ^ 2 / (2 * M ^ 2) - (M ^ 2 / 2) * γ t ^ 2 := by
    intro t ht
    have hyoung : 0 ≤ (ω / M * α t - M * γ t) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hrew : (ω / M * α t - M * γ t) ^ 2 / 2 =
        ω ^ 2 / (2 * M ^ 2) * α t ^ 2 + (M ^ 2 / 2) * γ t ^ 2 - ω * α t * γ t := by
      field_simp; ring
    have h1 : ω * α t * γ t ≤ ω ^ 2 / (2 * M ^ 2) * α t ^ 2 + (M ^ 2 / 2) * γ t ^ 2 := by
      linarith [hrew ▸ hyoung]
    have h2 : ω ^ 2 / (2 * M ^ 2) * α t ^ 2 ≤ ω ^ 2 / (2 * M ^ 2) :=
      mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by positivity)) (hα_sq t ht.1)
    linarith [h1, h2]
  have hγ_cont : Continuous γ := by
    have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
    have hz0_c : Continuous fun t ↦ z t 0 := (continuous_apply 0).comp hz_cont
    have hz1_c : Continuous fun t ↦ z t 1 := (continuous_apply 1).comp hz_cont
    dsimp only [γ]
    fun_prop
  have hint_E : (∫ t in (0 : ℝ)..2, ω * α t * γ t - M ^ 2 * γ t ^ 2) =
      (1 / 2 : ℝ) * γ 2 ^ 2 := by
    have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
    have hα_cont : Continuous α := by
      have hz0_c : Continuous fun t ↦ z t 0 := (continuous_apply 0).comp hz_cont
      have hz1_c : Continuous fun t ↦ z t 1 := (continuous_apply 1).comp hz_cont
      dsimp only [α]
      fun_prop
    have hi : IntervalIntegrable (fun t ↦ ω * α t * γ t - M ^ 2 * γ t ^ 2) volume 0 2 :=
      (by fun_prop : Continuous fun t ↦ ω * α t * γ t - M ^ 2 * γ t ^ 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_deriv t) hi, hγ0]
    norm_num
  have hint_mono : (∫ t in (0 : ℝ)..2, ω * α t * γ t - M ^ 2 * γ t ^ 2) ≤
      ∫ t in (0 : ℝ)..2, ω ^ 2 / (2 * M ^ 2) - (M ^ 2 / 2) * γ t ^ 2 := by
    have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
    have hα_cont : Continuous α := by
      have hz0_c : Continuous fun t ↦ z t 0 := (continuous_apply 0).comp hz_cont
      have hz1_c : Continuous fun t ↦ z t 1 := (continuous_apply 1).comp hz_cont
      dsimp only [α]
      fun_prop
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun t ↦ ω * α t * γ t - M ^ 2 * γ t ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t ↦ ω ^ 2 / (2 * M ^ 2) - (M ^ 2 / 2) * γ t ^ 2)
        |>.intervalIntegrable _ _) hE_bound
  have hint_rhs : (∫ t in (0 : ℝ)..2, ω ^ 2 / (2 * M ^ 2) - (M ^ 2 / 2) * γ t ^ 2) =
      ω ^ 2 / M ^ 2 - (M ^ 2 / 2) * ∫ t in (0 : ℝ)..2, γ t ^ 2 := by
    have hi_c : IntervalIntegrable (fun _ : ℝ ↦ ω ^ 2 / (2 * M ^ 2)) volume 0 2 :=
      intervalIntegrable_const
    have hi_g : IntervalIntegrable (fun t ↦ (M ^ 2 / 2) * γ t ^ 2) volume 0 2 :=
      ((hγ_cont.pow 2).const_mul (M ^ 2 / 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi_c hi_g, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hγ_int : (M ^ 2 / 2) * (∫ t in (0 : ℝ)..2, γ t ^ 2) ≤ ω ^ 2 / M ^ 2 := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * γ 2 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have hW_eq : v ⬝ᵥ (dampingObsGramian P G 0 2 *ᵥ v) =
      M ^ 2 * ∫ t in (0 : ℝ)..2, γ t ^ 2 := by
    have hGt_cont : Continuous (fun t : ℝ ↦ (G t)ᵀ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (continuous_apply i).comp ((continuous_apply j).comp hG)
    rw [dampingObsGramian_def, dotProduct_ltvObsGramian_mulVec hA hGt_cont]
    have heq : (fun τ ↦
        ((G τ)ᵀ *ᵥ (ltvStateTransition (dampingLtvGen P G) τ 0 *ᵥ v)) ⬝ᵥ
          ((G τ)ᵀ *ᵥ (ltvStateTransition (dampingLtvGen P G) τ 0 *ᵥ v))) =
        fun τ ↦ M ^ 2 * γ τ ^ 2 := by
      funext τ
      change ((G τ)ᵀ *ᵥ z τ) ⬝ᵥ ((G τ)ᵀ *ᵥ z τ) = M ^ 2 * γ τ ^ 2
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mulVec, Fin.sum_univ_two, Matrix.transpose_apply, G, scaledRotatingRegressor_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, γ, ω]
      ring
    rw [heq, intervalIntegral.integral_const_mul]
  calc (isHermitian_dampingObsGramian 1 (scaledRotatingRegressor M) 0 2).minEigenvalue
      ≤ v ⬝ᵥ (dampingObsGramian P G 0 2 *ᵥ v) := hv_ray
    _ = M ^ 2 * ∫ t in (0 : ℝ)..2, γ t ^ 2 := hW_eq
    _ ≤ 2 * (ω ^ 2 / M ^ 2) := by linarith
    _ = Real.pi ^ 2 / (2 * M ^ 2) := by dsimp only [ω]; ring

/-- **Necessity of the energy-budget bound `β` in output-feedback UCO conservation**:
for every `η > 0`, there exists a smooth regressor `G : ℝ → Matrix (Fin 2) (Fin 1) ℝ` satisfying
`(regressorGramian G 0 2 - (1 / 4 : ℝ) • 1).PosSemidef` while
`(isHermitian_dampingObsGramian 1 G 0 2).minEigenvalue < η`. -/
theorem exists_regressorGramian_pe_and_minEigenvalue_dampingObsGramian_lt {η : ℝ} (hη : 0 < η) :
    ∃ G : ℝ → Matrix (Fin 2) (Fin 1) ℝ,
      Continuous G ∧
        (regressorGramian G 0 2 - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        (isHermitian_dampingObsGramian 1 G 0 2).minEigenvalue < η := by
  let M : ℝ := max 1 (Real.pi / Real.sqrt η + 1)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_gt : Real.pi / Real.sqrt η < M := by
    linarith [le_max_right (1 : ℝ) (Real.pi / Real.sqrt η + 1)]
  refine ⟨scaledRotatingRegressor M, continuous_scaledRotatingRegressor M, ?_, ?_⟩
  · rw [regressorGramian_scaledRotatingRegressor_zero_two M, ← sub_smul]
    have hcoeff : 0 ≤ M ^ 2 - 1 / 4 := by nlinarith
    have hsymm : ((M ^ 2 - 1 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun w ↦ ?_⟩
    rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hcoeff (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i))
  · have hle := minEigenvalue_dampingObsGramian_scaledRotatingRegressor_le hM_pos
    have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hpi_lt : Real.pi < M * Real.sqrt η := (div_lt_iff₀ hsqrt_pos).mp hM_gt
    have hsq_lt : Real.pi ^ 2 < M ^ 2 * η := by
      have hsq : Real.pi * Real.pi < (M * Real.sqrt η) * (M * Real.sqrt η) :=
        mul_self_lt_mul_self Real.pi_pos.le hpi_lt
      calc Real.pi ^ 2 = Real.pi * Real.pi := sq Real.pi
        _ < (M * Real.sqrt η) * (M * Real.sqrt η) := hsq
        _ = M ^ 2 * (Real.sqrt η * Real.sqrt η) := by ring
        _ = M ^ 2 * η := by rw [Real.mul_self_sqrt hη.le]
    have hdiv_lt : Real.pi ^ 2 / M ^ 2 < η := (div_lt_iff₀ (sq_pos_of_pos hM_pos)).mpr
      (by linarith)
    have hpos_div : 0 < Real.pi ^ 2 / M ^ 2 :=
      div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hM_pos)
    have hhalf : Real.pi ^ 2 / (2 * M ^ 2) = (1 / 2 : ℝ) * (Real.pi ^ 2 / M ^ 2) := by ring
    linarith [hle, hhalf]

end PlanarRotatingWitnesses

end PaperLib.Dynamics
