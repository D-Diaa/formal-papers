module

public import PaperLib.Optimization.Multiobjective.LocalCriticality

import PaperLib.Optimization.NonlinearProgramming.Continuation.Compactification
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bi-Objective Continuation, $\lambda$-Singularities, and Crossing Formulas

This module formalizes weighted-sum continuation for bi-objective optimization, same-sign gap
obstructions, equal-derivative singularities at infinity, implicit branch differentiation with
angular tangent regularization, and in-situ infinity-crossing asymptotics.

## Main declarations

- `PaperLib.Multiobjective.biobjWeight`, `PaperLib.Multiobjective.biobjScalarized`,
  `PaperLib.Multiobjective.biobjScalarized_eq_weightedObj`,
  `PaperLib.Multiobjective.biobjStationary`,
  `PaperLib.Multiobjective.biobjStationary_iff_gradient`,
  `PaperLib.Multiobjective.biobjCriticalManifold`,
  `PaperLib.Multiobjective.biobjAngularStationary`,
  `PaperLib.Multiobjective.biobjAngularStationary_iff_biobjStationary_tan`,
  `PaperLib.Multiobjective.biobjAngularStationary_iff_fderiv_eq`,
  `PaperLib.Multiobjective.biobjCritical_iff_isParetoCritical`,
  `PaperLib.Multiobjective.IsLocallyWeaklyEfficient.exists_mem_Icc_biobjStationary`,
  `PaperLib.Multiobjective.IsEfficient.exists_mem_Icc_biobjStationary`,
  `PaperLib.Multiobjective.exists_biobjStationary_Icc_not_isEfficient`,
  `PaperLib.Multiobjective.biobjStationary_real_iff`,
  `PaperLib.Multiobjective.biobjStationary_real_collinear`,
  `PaperLib.Multiobjective.biobjStationary_real_eq_div`,
  `PaperLib.Multiobjective.not_mem_Icc_of_mul_pos`,
  `PaperLib.Multiobjective.not_isLocallyWeaklyEfficient_of_deriv_mul_pos`,
  `PaperLib.Multiobjective.not_exists_biobjStationary_of_deriv_eq_ne_zero`,
  `PaperLib.Multiobjective.tendsto_abs_div_sub_atTop`,
  `PaperLib.Multiobjective.exists_implicit_biobjBranch_lambda`,
  `PaperLib.Multiobjective.tendsto_sq_mul_inv_deriv_of_tendsto_cocompact`,
  `PaperLib.Multiobjective.tendsto_angular_cancellation_ratio`,
  `PaperLib.Multiobjective.exists_implicit_biobjBranch_theta`,
  `PaperLib.Multiobjective.exists_implicit_theta_of_deriv_ne_zero`,
  `PaperLib.Multiobjective.exists_contDiffAt_theta_of_deriv_ne_zero`,
  `PaperLib.Multiobjective.singularitySlope`,
  `PaperLib.Multiobjective.tendsto_asymptotic_lambda`,
  `PaperLib.Multiobjective.hasDerivAt_inv_lambda_rescaled`,
  `PaperLib.Multiobjective.reflection_inv_linear`.
-/

public section

open Filter
open scoped Topology ContDiff

namespace PaperLib.Multiobjective

open _root_.Multiobjective

/-! ### 1. Bi-objective critical manifold and angular stationarity -/

section CriticalManifold

/-- Bi-objective affine weight vector `(lam, 1 - lam)` in `Fin 2 → ℝ`. -/
@[expose] def biobjWeight (lam : ℝ) : Fin 2 → ℝ := ![lam, 1 - lam]

theorem biobjWeight_def (lam : ℝ) : biobjWeight lam = ![lam, 1 - lam] := rfl

@[simp, grind =] theorem biobjWeight_zero (lam : ℝ) : biobjWeight lam 0 = lam := rfl

@[simp, grind =] theorem biobjWeight_one (lam : ℝ) : biobjWeight lam 1 = 1 - lam := rfl

theorem biobjWeight_sum (lam : ℝ) : ∑ i, biobjWeight lam i = 1 := by simp [Fin.sum_univ_two]

/-- `biobjWeight lam` has nonnegative entries if and only if `lam ∈ Set.Icc 0 1`. -/
theorem biobjWeight_nonneg_iff {lam : ℝ} :
    (∀ i, 0 ≤ biobjWeight lam i) ↔ lam ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Fin.forall_fin_two, biobjWeight_zero, biobjWeight_one, sub_nonneg, Set.mem_Icc]

/-- Bi-objective weighted-sum scalarization `lam * f₁ x + (1 - lam) * f₂ x`. -/
@[expose] def biobjScalarized {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (x : E) : ℝ :=
  lam * f₁ x + (1 - lam) * f₂ x

theorem biobjScalarized_apply {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (x : E) :
    biobjScalarized f₁ f₂ lam x = lam * f₁ x + (1 - lam) * f₂ x := rfl

/-- `biobjScalarized` agrees with `weightedObj` evaluated at `biobjWeight lam` and
`fun y ↦ ![f₁ y, f₂ y]`. -/
theorem biobjScalarized_eq_weightedObj {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (x : E) :
    biobjScalarized f₁ f₂ lam x = weightedObj (biobjWeight lam) (fun y ↦ ![f₁ y, f₂ y]) x := by
  simp [biobjScalarized_apply]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bi-objective weighted-sum stationarity `lam • fderiv ℝ f₁ x + (1 - lam) • fderiv ℝ f₂ x = 0`
in the continuous dual `E →L[ℝ] ℝ`. -/
@[expose] def biobjStationary (f₁ f₂ : E → ℝ) (x : E) (lam : ℝ) : Prop :=
  lam • fderiv ℝ f₁ x + (1 - lam) • fderiv ℝ f₂ x = 0

theorem biobjStationary_iff {f₁ f₂ : E → ℝ} {x : E} {lam : ℝ} :
    biobjStationary f₁ f₂ x lam ↔ lam • fderiv ℝ f₁ x + (1 - lam) • fderiv ℝ f₂ x = 0 := Iff.rfl

/-- The bi-objective Pareto-critical manifold `{(x, lam) | biobjStationary f₁ f₂ x lam}`. -/
@[expose] def biobjCriticalManifold (f₁ f₂ : E → ℝ) : Set (E × ℝ) :=
  {p : E × ℝ | biobjStationary f₁ f₂ p.1 p.2}

theorem biobjCriticalManifold_def (f₁ f₂ : E → ℝ) :
    biobjCriticalManifold f₁ f₂ = {p : E × ℝ | biobjStationary f₁ f₂ p.1 p.2} := rfl

@[simp, grind =] theorem mem_biobjCriticalManifold_iff {f₁ f₂ : E → ℝ} {p : E × ℝ} :
    p ∈ biobjCriticalManifold f₁ f₂ ↔ biobjStationary f₁ f₂ p.1 p.2 := Iff.rfl

/-- Fréchet derivative of `biobjScalarized f₁ f₂ lam` when `f₁, f₂` are differentiable at `x`. -/
theorem fderiv_biobjScalarized {f₁ f₂ : E → ℝ} {lam : ℝ} {x : E}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    fderiv ℝ (biobjScalarized f₁ f₂ lam) x = lam • fderiv ℝ f₁ x + (1 - lam) • fderiv ℝ f₂ x := by
  have hfun : biobjScalarized f₁ f₂ lam = weightedObj (biobjWeight lam) (fun y ↦ ![f₁ y, f₂ y]) :=
    funext (biobjScalarized_eq_weightedObj f₁ f₂ lam)
  rw [hfun, fderiv_weightedObj (fun i ↦ by fin_cases i <;> assumption), Fin.sum_univ_two]; simp

/-- Angularly compactified bi-objective stationarity
`Real.sin theta • fderiv ℝ f₁ x + (Real.cos theta - Real.sin theta) • fderiv ℝ f₂ x = 0`. -/
@[expose] def biobjAngularStationary (f₁ f₂ : E → ℝ) (x : E) (theta : ℝ) : Prop :=
  Real.sin theta • fderiv ℝ f₁ x + (Real.cos theta - Real.sin theta) • fderiv ℝ f₂ x = 0

theorem biobjAngularStationary_iff {f₁ f₂ : E → ℝ} {x : E} {theta : ℝ} :
    biobjAngularStationary f₁ f₂ x theta ↔
      Real.sin theta • fderiv ℝ f₁ x + (Real.cos theta - Real.sin theta) • fderiv ℝ f₂ x = 0 :=
  Iff.rfl

/-- Away from `Real.cos theta = 0`, angular stationarity at `theta` is equivalent to weighted-sum
stationarity at `lam = Real.tan theta`. -/
theorem biobjAngularStationary_iff_biobjStationary_tan {f₁ f₂ : E → ℝ} {x : E} {theta : ℝ}
    (hcos : Real.cos theta ≠ 0) :
    biobjAngularStationary f₁ f₂ x theta ↔ biobjStationary f₁ f₂ x (Real.tan theta) :=
  (PaperLib.Optimization.tan_smul_add_one_sub_tan_smul_eq_zero_iff hcos
    (fderiv ℝ f₁ x) (fderiv ℝ f₂ x)).symm

/-- At angles where `Real.cos theta = 0`, angular stationarity is equivalent to equality of the
Fréchet derivatives `fderiv ℝ f₁ x = fderiv ℝ f₂ x`. -/
theorem biobjAngularStationary_iff_fderiv_eq {f₁ f₂ : E → ℝ} {x : E} {theta : ℝ}
    (hcos : Real.cos theta = 0) :
    biobjAngularStationary f₁ f₂ x theta ↔ fderiv ℝ f₁ x = fderiv ℝ f₂ x :=
  PaperLib.Optimization.angular_smul_add_eq_zero_iff_of_cos_eq_zero hcos
    (fderiv ℝ f₁ x) (fderiv ℝ f₂ x)

end Normed

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient characterization of `biobjStationary` on a real Hilbert space. -/
theorem biobjStationary_iff_gradient {f₁ f₂ : E → ℝ} {x : E} {lam : ℝ} :
    biobjStationary f₁ f₂ x lam ↔ lam • gradient f₁ x + (1 - lam) • gradient f₂ x = 0 := by
  have hinj := (InnerProductSpace.toDual ℝ E).injective
  rw [biobjStationary_iff, ← hinj.eq_iff, map_add, map_zero, map_smul, map_smul,
    toDual_gradient, toDual_gradient]

/-- Gradient characterization of `biobjAngularStationary` on a real Hilbert space. -/
theorem biobjAngularStationary_iff_gradient {f₁ f₂ : E → ℝ} {x : E} {theta : ℝ} :
    biobjAngularStationary f₁ f₂ x theta ↔
      Real.sin theta • gradient f₁ x + (Real.cos theta - Real.sin theta) • gradient f₂ x = 0 := by
  have hinj := (InnerProductSpace.toDual ℝ E).injective
  rw [biobjAngularStationary_iff, ← hinj.eq_iff, map_add, map_zero, map_smul, map_smul,
    toDual_gradient, toDual_gradient]

end Hilbert

end CriticalManifold

/-! ### 2. Pareto optimality and criticality connection -/

section ParetoConnection

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x : E` is Pareto critical for `(f₁, f₂)` if and only if there exists `lam ∈ [0, 1]`
satisfying `biobjStationary f₁ f₂ x lam`. -/
theorem biobjCritical_iff_isParetoCritical {f₁ f₂ : E → ℝ} {x : E} :
    IsParetoCritical (fun y ↦ ![f₁ y, f₂ y]) x ↔
      ∃ lam ∈ Set.Icc (0 : ℝ) 1, biobjStationary f₁ f₂ x lam := by
  constructor
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    rw [Fin.sum_univ_two] at hw_sum hw_eq
    refine ⟨w 0, ⟨hw_nn 0, by linarith [hw_nn 1]⟩, ?_⟩
    rw [biobjStationary_iff]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, show w 1 = 1 - w 0 by linarith] using
      hw_eq
  · rintro ⟨lam, hlam, hstat⟩
    refine ⟨biobjWeight lam, biobjWeight_nonneg_iff.mpr hlam, biobjWeight_sum lam, ?_⟩
    rw [Fin.sum_univ_two, biobjStationary_iff] at *
    simpa only [biobjWeight_zero, biobjWeight_one, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hstat

/-- Membership in `paretoCriticalSet` for `(f₁, f₂)` corresponds to slicing `biobjCriticalManifold`
over `lam ∈ [0, 1]`. -/
theorem mem_paretoCriticalSet_biobj_iff {f₁ f₂ : E → ℝ} {x : E} :
    x ∈ paretoCriticalSet (fun y ↦ ![f₁ y, f₂ y]) ↔
      ∃ lam ∈ Set.Icc (0 : ℝ) 1, (x, lam) ∈ biobjCriticalManifold f₁ f₂ := by
  simp only [mem_paretoCriticalSet_iff, biobjCritical_iff_isParetoCritical,
    mem_biobjCriticalManifold_iff]

/-- First-order necessity: an unconstrained locally weakly Pareto-efficient point for differentiable
objectives `(f₁, f₂)` lies on the critical manifold for some `lam ∈ [0, 1]`. -/
theorem IsLocallyWeaklyEfficient.exists_mem_Icc_biobjStationary {f₁ f₂ : E → ℝ} {x : E}
    (hloc : IsLocallyWeaklyEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x)
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, biobjStationary f₁ f₂ x lam :=
  biobjCritical_iff_isParetoCritical.mp
    (hloc.isParetoCritical fun i ↦ by fin_cases i <;> assumption)

/-- First-order necessity for unconstrained local Pareto efficiency of `(f₁, f₂)`. -/
theorem IsLocallyEfficient.exists_mem_Icc_biobjStationary {f₁ f₂ : E → ℝ} {x : E}
    (hloc : IsLocallyEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x)
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, biobjStationary f₁ f₂ x lam :=
  IsLocallyWeaklyEfficient.exists_mem_Icc_biobjStationary hloc.isLocallyWeaklyEfficient hf₁ hf₂

/-- First-order necessity for unconstrained global weak Pareto efficiency of `(f₁, f₂)`. -/
theorem IsWeaklyEfficient.exists_mem_Icc_biobjStationary {f₁ f₂ : E → ℝ} {x : E}
    (hW : IsWeaklyEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x)
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, biobjStationary f₁ f₂ x lam :=
  IsLocallyWeaklyEfficient.exists_mem_Icc_biobjStationary hW.isLocallyWeaklyEfficient hf₁ hf₂

/-- First-order necessity for unconstrained global Pareto efficiency of `(f₁, f₂)`. -/
theorem IsEfficient.exists_mem_Icc_biobjStationary {f₁ f₂ : E → ℝ} {x : E}
    (hEff : IsEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x)
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, biobjStationary f₁ f₂ x lam :=
  IsLocallyEfficient.exists_mem_Icc_biobjStationary hEff.isLocallyEfficient hf₁ hf₂

end Normed

/-- Smooth witness on `ℝ` (`f₁ x = -x ^ 2`, `f₂ x = -2 * x ^ 2`, `x = 0`, `lam = 1 / 2`) showing
that `(x, lam) ∈ biobjCriticalManifold f₁ f₂` with `lam ∈ [0, 1]` does not imply local weak Pareto
efficiency or Pareto efficiency. -/
theorem exists_biobjStationary_Icc_not_isEfficient :
    ∃ (f₁ f₂ : ℝ → ℝ) (x lam : ℝ),
      ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ f₂ ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (x, lam) ∈ biobjCriticalManifold f₁ f₂ ∧
      ¬ IsLocallyWeaklyEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x ∧
      ¬ IsEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x := by
  let f₁ : ℝ → ℝ := fun x ↦ -x ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ -2 * x ^ 2
  have hd₁ : HasDerivAt f₁ 0 0 := by
    simpa only [f₁, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, neg_zero] using
      (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
  have hd₂ : HasDerivAt f₂ 0 0 := by
    simpa only [f₂, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero] using
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-2)
  have hnot_loc : ¬ IsLocallyWeaklyEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) 0 := by
    intro hloc
    obtain ⟨_, r, hr, hW⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
    have hmem : r / 2 ∈ Set.univ ∩ Metric.ball (0 : ℝ) r := ⟨Set.mem_univ _, by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr⟩
    refine hW.not_stronglyDominates hmem fun i ↦ ?_
    have hsq : 0 < (r / 2) ^ 2 := sq_pos_of_pos (half_pos hr)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, f₁, f₂] <;> linarith
  refine ⟨f₁, f₂, 0, 1 / 2, by fun_prop, by fun_prop, by norm_num, ?_, hnot_loc,
    fun hEff ↦ hnot_loc hEff.isLocallyEfficient.isLocallyWeaklyEfficient⟩
  rw [mem_biobjCriticalManifold_iff, biobjStationary_iff, hd₁.hasFDerivAt.fderiv,
    hd₂.hasFDerivAt.fderiv]; simp

end ParetoConnection

/-! ### 3. Collinearity, weight formula, same-sign obstruction, and blow-up -/

section OneDimensionalObstructions

private lemma add_smul_fderiv_real_eq_zero_iff {f₁ f₂ : ℝ → ℝ} {x a b : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    a • fderiv ℝ f₁ x + b • fderiv ℝ f₂ x = 0 ↔ a * deriv f₁ x + b * deriv f₂ x = 0 := by
  rw [hf₁.hasDerivAt.hasFDerivAt.fderiv, hf₂.hasDerivAt.hasFDerivAt.fderiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    ext; simp only [add_apply, smul_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; linarith⟩
  have h1 := DFunLike.congr_fun h 1
  simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] at h1
  linarith

/-- For one-dimensional objectives `f₁, f₂ : ℝ → ℝ` differentiable at `x`, `biobjStationary`
reduces to the scalar equation `lam * deriv f₁ x + (1 - lam) * deriv f₂ x = 0`. -/
theorem biobjStationary_real_iff {f₁ f₂ : ℝ → ℝ} {x lam : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    biobjStationary f₁ f₂ x lam ↔ lam * deriv f₁ x + (1 - lam) * deriv f₂ x = 0 :=
  add_smul_fderiv_real_eq_zero_iff hf₁ hf₂

/-- Scalar form of `biobjAngularStationary` for differentiable objectives on `ℝ`. -/
theorem biobjAngularStationary_real_iff {f₁ f₂ : ℝ → ℝ} {x theta : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    biobjAngularStationary f₁ f₂ x theta ↔
      Real.sin theta * deriv f₁ x + (Real.cos theta - Real.sin theta) * deriv f₂ x = 0 :=
  add_smul_fderiv_real_eq_zero_iff hf₁ hf₂

/-- When `lam ≠ 0`, scalar stationarity `lam * d₁ + (1 - lam) * d₂ = 0` is equivalent to
collinearity `d₁ = -((1 - lam) / lam) * d₂`. -/
theorem biobjStationary_real_collinear {d₁ d₂ lam : ℝ} (hlam : lam ≠ 0) :
    lam * d₁ + (1 - lam) * d₂ = 0 ↔ d₁ = -((1 - lam) / lam) * d₂ := by
  constructor
  · intro h
    have hmul : lam * (d₁ + ((1 - lam) / lam) * d₂) = 0 := by
      have h1 : lam * ((1 - lam) / lam) = 1 - lam := mul_div_cancel₀ _ hlam
      linear_combination h + d₂ * h1
    linarith [(mul_eq_zero.mp hmul).resolve_left hlam]
  · rintro rfl
    have hmul : lam * (-((1 - lam) / lam) * d₂) = -(1 - lam) * d₂ := by field_simp [hlam]
    linarith

/-- Whenever `d₂ ≠ d₁`, scalar stationarity `lam * d₁ + (1 - lam) * d₂ = 0` uniquely determines
`lam = d₂ / (d₂ - d₁)`. -/
theorem biobjStationary_real_eq_div {d₁ d₂ lam : ℝ} (hne : d₂ ≠ d₁) :
    lam * d₁ + (1 - lam) * d₂ = 0 ↔ lam = d₂ / (d₂ - d₁) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  constructor <;> intro h <;> linarith

/-- **Same-sign gap obstruction**: if `0 < d₁ * d₂` and `lam * d₁ + (1 - lam) * d₂ = 0`, then
`lam ∉ [0, 1]` and `(1 - lam) / lam < 0`. -/
theorem not_mem_Icc_of_mul_pos {d₁ d₂ lam : ℝ} (hmul : 0 < d₁ * d₂)
    (hstat : lam * d₁ + (1 - lam) * d₂ = 0) :
    lam ∉ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) / lam < 0 := by
  have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hd₂_ne : d₂ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hd₂_ne (by simpa [h0] using hstat)
  have hlam_ne_one : lam ≠ 1 := fun h1 ↦ hd₁_ne (by simpa [h1] using hstat)
  have hnot_mem : lam ∉ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨h0, h1⟩
    have hlam_pos : 0 < lam := lt_of_le_of_ne h0 hlam_ne.symm
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne h1 hlam_ne_one)
    have hsq : 0 < d₁ ^ 2 := sq_pos_of_ne_zero hd₁_ne
    have hcomb : lam * d₁ ^ 2 + (1 - lam) * (d₁ * d₂) = 0 := by linear_combination d₁ * hstat
    nlinarith [mul_pos hlam_pos hsq, mul_pos h1lam_pos hmul]
  refine ⟨hnot_mem, ?_⟩
  rcases not_and_or.mp (mt Set.mem_Icc.mpr hnot_mem) with hlt0 | hgt1
  · push Not at hlt0; exact div_neg_of_pos_of_neg (by linarith) hlt0
  · push Not at hgt1; exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- If `f₁, f₂ : ℝ → ℝ` are differentiable at `x` with `0 < deriv f₁ x * deriv f₂ x`, then `x` is
not Pareto critical for `(f₁, f₂)`. -/
theorem not_isParetoCritical_of_deriv_mul_pos {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hmul : 0 < deriv f₁ x * deriv f₂ x) :
    ¬ IsParetoCritical (fun y ↦ ![f₁ y, f₂ y]) x := by
  rw [biobjCritical_iff_isParetoCritical]
  rintro ⟨lam, hlam, hstat⟩
  rw [biobjStationary_real_iff hf₁ hf₂] at hstat
  exact (not_mem_Icc_of_mul_pos hmul hstat).1 hlam

/-- If `f₁, f₂ : ℝ → ℝ` are differentiable at `x` with `0 < deriv f₁ x * deriv f₂ x`, then `x` is
not unconstrained locally weakly Pareto efficient for `(f₁, f₂)`. -/
theorem not_isLocallyWeaklyEfficient_of_deriv_mul_pos {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hmul : 0 < deriv f₁ x * deriv f₂ x) :
    ¬ IsLocallyWeaklyEfficient Set.univ (fun y ↦ ![f₁ y, f₂ y]) x :=
  fun hloc ↦ not_isParetoCritical_of_deriv_mul_pos hf₁ hf₂ hmul
    (hloc.isParetoCritical fun i ↦ by fin_cases i <;> assumption)

/-- At a point `xStar` where `deriv f₁ xStar = deriv f₂ xStar ≠ 0`, no `lam : ℝ` satisfies
`biobjStationary f₁ f₂ xStar lam`. -/
theorem not_exists_biobjStationary_of_deriv_eq_ne_zero {f₁ f₂ : ℝ → ℝ} {xStar : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ xStar) (hf₂ : DifferentiableAt ℝ f₂ xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) (hne : deriv f₂ xStar ≠ 0) :
    ¬ ∃ lam : ℝ, biobjStationary f₁ f₂ xStar lam := by
  rintro ⟨lam, hstat⟩
  rw [biobjStationary_real_iff hf₁ hf₂, heq] at hstat
  exact hne (by linarith)

/-- **Singularity blow-up**: if `deriv f₁` and `deriv f₂` are continuous at `xStar` with
`deriv f₁ xStar = deriv f₂ xStar ≠ 0`, then `|deriv f₂ x / (deriv f₂ x - deriv f₁ x)| → +∞`
along `𝓝[{x | deriv f₂ x ≠ deriv f₁ x}] xStar`. -/
theorem tendsto_abs_div_sub_atTop {f₁ f₂ : ℝ → ℝ} {xStar : ℝ}
    (hc₁ : ContinuousAt (deriv f₁) xStar) (hc₂ : ContinuousAt (deriv f₂) xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) (hne : deriv f₂ xStar ≠ 0) :
    Filter.Tendsto (fun x ↦ |deriv f₂ x / (deriv f₂ x - deriv f₁ x)|)
      (𝓝[{x | deriv f₂ x ≠ deriv f₁ x}] xStar) Filter.atTop := by
  have hnum : Filter.Tendsto (fun x ↦ |deriv f₂ x|)
      (𝓝[{x | deriv f₂ x ≠ deriv f₁ x}] xStar) (𝓝 |deriv f₂ xStar|) :=
    (hc₂.norm.tendsto).mono_left nhdsWithin_le_nhds
  have hden0 : Filter.Tendsto (fun x ↦ |deriv f₂ x - deriv f₁ x|)
      (𝓝[{x | deriv f₂ x ≠ deriv f₁ x}] xStar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa [heq] using (hc₂.sub hc₁).norm.tendsto :
        Filter.Tendsto (fun x ↦ |deriv f₂ x - deriv f₁ x|) (𝓝 xStar) (𝓝 0)).mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ abs_pos.mpr (sub_ne_zero.mpr hx))
  have hinv := tendsto_inv_nhdsGT_zero.comp hden0
  exact (hnum.pos_mul_atTop (abs_pos.mpr hne) hinv).congr fun x ↦ by
    change |deriv f₂ x| * |deriv f₂ x - deriv f₁ x|⁻¹ = |deriv f₂ x / (deriv f₂ x - deriv f₁ x)|
    rw [← div_eq_mul_inv, abs_div]

end OneDimensionalObstructions

/-! ### 4. Implicit branches, angular crossing, and leading-order cancellation -/

section ImplicitAndAngular

private lemma isInvertible_toSpanSingleton {c : ℝ} (hc : c ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ c).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.toSpanSingleton ℝ c⁻¹)
    (by ext; simp [hc]) (by ext; simp [hc])

private lemma inverse_toSpanSingleton {c : ℝ} (hc : c ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ c).inverse = ContinuousLinearMap.toSpanSingleton ℝ c⁻¹ :=
  ContinuousLinearMap.inverse_eq (by ext; simp [hc]) (by ext; simp [hc])

private lemma continuous_toSpanSingleton :
    Continuous (fun c : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ c) :=
  (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (by norm_num)).differentiableAt one_ne_zero

private lemma continuousAt_deriv_of_contDiffAt_one {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x :=
  (hf.derivWithin (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt

private lemma continuousAt_deriv_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ContinuousAt (deriv (deriv f)) x :=
  continuousAt_deriv_of_contDiffAt_one (hf.derivWithin (by norm_num))

private lemma exists_implicit_scalar_pointwise {F F₁ F₂ : ℝ → ℝ → ℝ} {t₀ x₀ : ℝ}
    (hF0 : F t₀ x₀ = 0)
    (hd₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), HasDerivAt (fun t ↦ F t p.2) (F₁ p.1 p.2) p.1)
    (hd₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), HasDerivAt (fun x ↦ F p.1 x) (F₂ p.1 p.2) p.2)
    (hc₁ : ContinuousAt (Function.uncurry F₁) (t₀, x₀))
    (hc₂ : ContinuousAt (Function.uncurry F₂) (t₀, x₀)) (hne : F₂ t₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ t₀ = x₀ ∧ Filter.Tendsto ψ (𝓝 t₀) (𝓝 x₀) ∧
      (∀ᶠ t in 𝓝 t₀, F t (ψ t) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), F p.1 p.2 = 0 ↔ ψ p.1 = p.2) ∧
      HasStrictDerivAt ψ (-(F₁ t₀ x₀ / F₂ t₀ x₀)) t₀ := by
  let g₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (F₁ t x)
  let g₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (F₂ t x)
  have df₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), HasFDerivAt (F · p.2) (g₁ p.1 p.2) p.1 :=
    hd₁.mono fun _ hp ↦ hp.hasFDerivAt
  have df₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), HasFDerivAt (F p.1 ·) (g₂ p.1 p.2) p.2 :=
    hd₂.mono fun _ hp ↦ hp.hasFDerivAt
  have cf₁ : ContinuousAt (Function.uncurry g₁) (t₀, x₀) :=
    continuous_toSpanSingleton.continuousAt.comp hc₁
  have cf₂ : ContinuousAt (Function.uncurry g₂) (t₀, x₀) :=
    continuous_toSpanSingleton.continuousAt.comp hc₂
  have if₂u : (g₂ t₀ x₀).IsInvertible := isInvertible_toSpanSingleton hne
  let ψ : ℝ → ℝ := implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hiff : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), F p.1 p.2 = 0 ↔ ψ p.1 = p.2 := by
    simpa only [hF0] using eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  refine ⟨ψ, (hiff.self_of_nhds).mp hF0, tendsto_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u,
    by simpa only [hF0] using eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u,
    hiff, (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).hasStrictDerivAt
      |>.congr_deriv ?_⟩
  simp only [g₁, g₂, inverse_toSpanSingleton hne, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, div_eq_mul_inv]

/-- Neighborhood extension of `exists_implicit_scalar_pointwise` giving strict derivatives of `ψ`
at all `t` near `t₀` and `ContDiffAt ℝ 1 ψ t₀` when `F₁` and `F₂` are continuous near `(t₀, x₀)`. -/
private lemma exists_implicit_scalar_nhds {F F₁ F₂ : ℝ → ℝ → ℝ} {t₀ x₀ : ℝ}
    (hF0 : F t₀ x₀ = 0)
    (hd₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), HasDerivAt (fun t ↦ F t p.2) (F₁ p.1 p.2) p.1)
    (hd₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), HasDerivAt (fun x ↦ F p.1 x) (F₂ p.1 p.2) p.2)
    (hc₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), ContinuousAt (Function.uncurry F₁) p)
    (hc₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), ContinuousAt (Function.uncurry F₂) p) (hne : F₂ t₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ t₀ = x₀ ∧ Filter.Tendsto ψ (𝓝 t₀) (𝓝 x₀) ∧
      ContDiffAt ℝ 1 ψ t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F t (ψ t) = 0) ∧
      HasStrictDerivAt ψ (-(F₁ t₀ x₀ / F₂ t₀ x₀)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F₂ t (ψ t) ≠ 0 ∧ HasStrictDerivAt ψ (-(F₁ t (ψ t) / F₂ t (ψ t))) t) := by
  obtain ⟨ψ, hψ0, htend, hev, hiff, hstrict0⟩ :=
    exists_implicit_scalar_pointwise hF0 hd₁ hd₂ hc₁.self_of_nhds hc₂.self_of_nhds hne
  have hall : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀),
      (F p.1 p.2 = 0 ↔ ψ p.1 = p.2) ∧
      HasDerivAt (fun t ↦ F t p.2) (F₁ p.1 p.2) p.1 ∧
      HasDerivAt (fun x ↦ F p.1 x) (F₂ p.1 p.2) p.2 ∧
      ContinuousAt (Function.uncurry F₁) p ∧ ContinuousAt (Function.uncurry F₂) p ∧
      F₂ p.1 p.2 ≠ 0 :=
    hiff.and (hd₁.and (hd₂.and (hc₁.and (hc₂.and (hc₂.self_of_nhds.eventually_ne hne)))))
  obtain ⟨W, hW_prop, hW_open, hW0⟩ := eventually_nhds_iff.mp hall
  have hevW : ∀ᶠ t in 𝓝 t₀, (t, ψ t) ∈ W :=
    (tendsto_id.prodMk_nhds htend).eventually (hW_open.mem_nhds hW0)
  have hev_strict :
      ∀ᶠ t in 𝓝 t₀, F₂ t (ψ t) ≠ 0 ∧ HasStrictDerivAt ψ (-(F₁ t (ψ t) / F₂ t (ψ t))) t := by
    filter_upwards [hevW, hev] with t htW htF0
    have hWt_nhds : W ∈ 𝓝 (t, ψ t) := hW_open.mem_nhds htW
    obtain ⟨ψ_t, -, htend_t, hev_t, -, hstrict_t⟩ := exists_implicit_scalar_pointwise htF0
      (Filter.eventually_of_mem hWt_nhds fun p hp ↦ (hW_prop p hp).2.1)
      (Filter.eventually_of_mem hWt_nhds fun p hp ↦ (hW_prop p hp).2.2.1)
      (hW_prop (t, ψ t) htW).2.2.2.1 (hW_prop (t, ψ t) htW).2.2.2.2.1
      (hW_prop (t, ψ t) htW).2.2.2.2.2
    have heq_ev : ψ_t =ᶠ[𝓝 t] ψ := by
      filter_upwards [(tendsto_id.prodMk_nhds htend_t).eventually hWt_nhds, hev_t] with s hsW hs0
      exact ((hW_prop (s, ψ_t s) hsW).1.mp hs0).symm
    exact ⟨(hW_prop (t, ψ t) htW).2.2.2.2.2, hstrict_t.congr_of_eventuallyEq heq_ev⟩
  let g : ℝ → (ℝ →L[ℝ] ℝ) :=
    fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (-(F₁ t (ψ t) / F₂ t (ψ t)))
  have hcd1 : ContDiffAt ℝ 1 ψ t₀ := by
    have hev_cd : ∀ᶠ t in 𝓝 t₀, ContinuousAt g t ∧ HasFDerivAt ψ (g t) t := by
      filter_upwards [hevW, hev_strict] with t htW ⟨hF2_ne, hst⟩
      have hψ_cont : ContinuousAt ψ t := hst.hasDerivAt.continuousAt
      have hpair : ContinuousAt (fun s : ℝ ↦ (s, ψ s)) t := continuousAt_id.prodMk hψ_cont
      have hcF₁ : ContinuousAt (fun s : ℝ ↦ F₁ s (ψ s)) t :=
        (hW_prop (t, ψ t) htW).2.2.2.1.tendsto.comp hpair.tendsto
      have hcF₂ : ContinuousAt (fun s : ℝ ↦ F₂ s (ψ s)) t :=
        (hW_prop (t, ψ t) htW).2.2.2.2.1.tendsto.comp hpair.tendsto
      exact ⟨continuous_toSpanSingleton.continuousAt.comp (hcF₁.div hcF₂ hF2_ne).neg,
        hst.hasDerivAt.hasFDerivAt⟩
    obtain ⟨u, hu_prop, hu_open, hu0⟩ := eventually_nhds_iff.mp hev_cd
    exact contDiffAt_one_iff.mpr ⟨g, u, hu_open.mem_nhds hu0,
      fun t ht ↦ (hu_prop t ht).1.continuousWithinAt, fun t ht ↦ (hu_prop t ht).2⟩
  exact ⟨ψ, hψ0, htend, hcd1, hev, hstrict0, hev_strict⟩

private lemma eventually_contDiffAt_two_snd {f₁ f₂ : ℝ → ℝ} {t₀ x₀ : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ x₀) (hf₂ : ContDiffAt ℝ 2 f₂ x₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), ContDiffAt ℝ 2 f₁ p.2 ∧ ContDiffAt ℝ 2 f₂ p.2 :=
  (continuousAt_snd : ContinuousAt Prod.snd (t₀, x₀)).eventually
    ((hf₁.eventually (by simp)).and (hf₂.eventually (by simp)))

private lemma angular_ratio_tan_eq {a b₁ b₂ theta : ℝ} (hc_ne : Real.cos theta ≠ 0) :
    a / (Real.sin theta ^ 2 * b₁ + Real.sin theta * (Real.cos theta - Real.sin theta) * b₂) =
      (a * (1 + Real.tan theta ^ 2)) /
        (Real.tan theta ^ 2 * b₁ + Real.tan theta * (1 - Real.tan theta) * b₂) := by
  have hc2_ne : Real.cos theta ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have hnum : Real.cos theta ^ 2 * (a * (1 + Real.tan theta ^ 2)) = a := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc_ne]
    linear_combination a * Real.sin_sq_add_cos_sq theta
  have hden : Real.cos theta ^ 2 *
        (Real.tan theta ^ 2 * b₁ + Real.tan theta * (1 - Real.tan theta) * b₂) =
      Real.sin theta ^ 2 * b₁ + Real.sin theta * (Real.cos theta - Real.sin theta) * b₂ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc_ne]
  calc a / (Real.sin theta ^ 2 * b₁ + Real.sin theta * (Real.cos theta - Real.sin theta) * b₂)
      = (Real.cos theta ^ 2 * (a * (1 + Real.tan theta ^ 2))) / (Real.cos theta ^ 2 *
          (Real.tan theta ^ 2 * b₁ + Real.tan theta * (1 - Real.tan theta) * b₂)) := by
        rw [hnum, hden]
    _ = (a * (1 + Real.tan theta ^ 2)) /
          (Real.tan theta ^ 2 * b₁ + Real.tan theta * (1 - Real.tan theta) * b₂) :=
        mul_div_mul_left _ _ hc2_ne

/-- **Implicit $\lambda$-branch**: around any stationary point `(x₀, lam₀)` where `f₁, f₂ : ℝ → ℝ`
are $C^2$ and `lam₀ * deriv (deriv f₁) x₀ + (1 - lam₀) * deriv (deriv f₂) x₀ ≠ 0`, there exists a
locally $C^1$ branch `xLam` solving the scalarized stationarity equation with explicit strict
derivative at `lam₀` (and its `lam₀ ≠ 0` collinearity rewrite). -/
theorem exists_implicit_biobjBranch_lambda {f₁ f₂ : ℝ → ℝ} {x₀ lam₀ : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ x₀) (hf₂ : ContDiffAt ℝ 2 f₂ x₀)
    (hstat : lam₀ * deriv f₁ x₀ + (1 - lam₀) * deriv f₂ x₀ = 0)
    (hD₀ : lam₀ * deriv (deriv f₁) x₀ + (1 - lam₀) * deriv (deriv f₂) x₀ ≠ 0) :
    ∃ xLam : ℝ → ℝ, xLam lam₀ = x₀ ∧ Filter.Tendsto xLam (𝓝 lam₀) (𝓝 x₀) ∧
      ContDiffAt ℝ 1 xLam lam₀ ∧
      (∀ᶠ lam in 𝓝 lam₀, lam * deriv f₁ (xLam lam) + (1 - lam) * deriv f₂ (xLam lam) = 0) ∧
      HasStrictDerivAt xLam (-(deriv f₁ x₀ - deriv f₂ x₀) /
        (lam₀ * deriv (deriv f₁) x₀ + (1 - lam₀) * deriv (deriv f₂) x₀)) lam₀ ∧
      (lam₀ ≠ 0 → HasStrictDerivAt xLam (deriv f₂ x₀ /
        (lam₀ ^ 2 * deriv (deriv f₁) x₀ + lam₀ * (1 - lam₀) * deriv (deriv f₂) x₀)) lam₀) := by
  let F : ℝ → ℝ → ℝ := fun lam x ↦ lam * deriv f₁ x + (1 - lam) * deriv f₂ x
  let F₁ : ℝ → ℝ → ℝ := fun _ x ↦ deriv f₁ x - deriv f₂ x
  let F₂ : ℝ → ℝ → ℝ := fun lam x ↦ lam * deriv (deriv f₁) x + (1 - lam) * deriv (deriv f₂) x
  have hd₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (lam₀, x₀), HasDerivAt (fun lam ↦ F lam p.2) (F₁ p.1 p.2) p.1 :=
    Filter.Eventually.of_forall fun p ↦ (((hasDerivAt_id p.1).mul_const (deriv f₁ p.2)).add
      (((hasDerivAt_const p.1 (1 : ℝ)).sub (hasDerivAt_id p.1)).mul_const
        (deriv f₂ p.2))).congr_deriv (by dsimp [F₁]; ring)
  have hev_c2 := eventually_contDiffAt_two_snd (t₀ := lam₀) hf₁ hf₂
  have hd₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (lam₀, x₀), HasDerivAt (fun x ↦ F p.1 x) (F₂ p.1 p.2) p.2 :=
    hev_c2.mono fun p ⟨hp₁, hp₂⟩ ↦
      ((differentiableAt_deriv_of_contDiffAt_two hp₁).hasDerivAt.const_mul p.1).add
        ((differentiableAt_deriv_of_contDiffAt_two hp₂).hasDerivAt.const_mul (1 - p.1))
  have hc₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (lam₀, x₀), ContinuousAt (Function.uncurry F₁) p :=
    hev_c2.mono fun _ ⟨hp₁, hp₂⟩ ↦
      ((continuousAt_deriv_of_contDiffAt_one (hp₁.of_le (by norm_num))).comp
        continuousAt_snd).sub
        ((continuousAt_deriv_of_contDiffAt_one (hp₂.of_le (by norm_num))).comp continuousAt_snd)
  have hc₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (lam₀, x₀), ContinuousAt (Function.uncurry F₂) p :=
    hev_c2.mono fun _ ⟨hp₁, hp₂⟩ ↦
      (continuousAt_fst.mul
        ((continuousAt_deriv_deriv_of_contDiffAt_two hp₁).comp continuousAt_snd)).add
        ((continuousAt_const.sub continuousAt_fst).mul
          ((continuousAt_deriv_deriv_of_contDiffAt_two hp₂).comp continuousAt_snd))
  obtain ⟨xLam, hx0, htend, hcd1, hev, hstrict, -⟩ :=
    exists_implicit_scalar_nhds (F := F) (F₁ := F₁) (F₂ := F₂) hstat hd₁ hd₂ hc₁ hc₂ hD₀
  have hstrict' : HasStrictDerivAt xLam (-(deriv f₁ x₀ - deriv f₂ x₀) /
      (lam₀ * deriv (deriv f₁) x₀ + (1 - lam₀) * deriv (deriv f₂) x₀)) lam₀ := by
    simpa only [F₁, F₂, neg_div] using hstrict
  refine ⟨xLam, hx0, htend, hcd1, hev, hstrict', fun hlam₀ ↦ hstrict'.congr_deriv ?_⟩
  have hnum : lam₀ * -(deriv f₁ x₀ - deriv f₂ x₀) = deriv f₂ x₀ := by linarith
  rw [← mul_div_mul_left _ _ hlam₀, hnum]; ring_nf

/-- **Leading-order cocompact asymptotic**: if `xLam lam → xStar` along `Filter.cocompact ℝ` while
eventually satisfying `lam * deriv f₁ (xLam lam) + (1 - lam) * deriv f₂ (xLam lam) = 0`, and
`deriv f₁, deriv f₂, deriv (deriv f₁), deriv (deriv f₂)` are continuous at `xStar` with
`deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar`, then `deriv f₁ xStar = deriv f₂ xStar`, the
implicit derivative tends to `0`, and `lam ^ 2` times the implicit derivative converges to
`deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)` along `Filter.cocompact ℝ`. -/
theorem tendsto_sq_mul_inv_deriv_of_tendsto_cocompact {f₁ f₂ xLam : ℝ → ℝ} {xStar : ℝ}
    (hc₁ : ContinuousAt (deriv f₁) xStar) (hc₂ : ContinuousAt (deriv f₂) xStar)
    (hc₁' : ContinuousAt (deriv (deriv f₁)) xStar) (hc₂' : ContinuousAt (deriv (deriv f₂)) xStar)
    (hx : Filter.Tendsto xLam (Filter.cocompact ℝ) (𝓝 xStar))
    (hstat : ∀ᶠ lam in Filter.cocompact ℝ,
      lam * deriv f₁ (xLam lam) + (1 - lam) * deriv f₂ (xLam lam) = 0)
    (hcurv : deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar) :
    deriv f₁ xStar = deriv f₂ xStar ∧
    Filter.Tendsto (fun lam ↦ deriv f₂ (xLam lam) /
      (lam ^ 2 * deriv (deriv f₁) (xLam lam) + lam * (1 - lam) * deriv (deriv f₂) (xLam lam)))
      (Filter.cocompact ℝ) (𝓝 0) ∧
    Filter.Tendsto (fun lam ↦ lam ^ 2 * (deriv f₂ (xLam lam) /
      (lam ^ 2 * deriv (deriv f₁) (xLam lam) + lam * (1 - lam) * deriv (deriv f₂) (xLam lam))))
      (Filter.cocompact ℝ)
      (𝓝 (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) ∧
    Filter.Tendsto (fun lam ↦ lam ^ 2 * (-(deriv f₁ (xLam lam) - deriv f₂ (xLam lam)) /
      (lam * deriv (deriv f₁) (xLam lam) + (1 - lam) * deriv (deriv f₂) (xLam lam))))
      (Filter.cocompact ℝ)
      (𝓝 (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) := by
  have hinv0 : Filter.Tendsto (fun lam : ℝ ↦ lam⁻¹) (Filter.cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]; exact tendsto_inv_atBot_zero.sup tendsto_inv_atTop_zero
  have hne0 : ∀ᶠ lam : ℝ in Filter.cocompact ℝ, lam ≠ 0 :=
    (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
  have heq_star : deriv f₁ xStar = deriv f₂ xStar := by
    have hzero := (hc₁.tendsto.comp hx).add ((hinv0.sub_const 1).mul (hc₂.tendsto.comp hx))
    have hev0 : (fun lam ↦ deriv f₁ (xLam lam) + (lam⁻¹ - 1) * deriv f₂ (xLam lam))
        =ᶠ[Filter.cocompact ℝ] 0 := by
      filter_upwards [hne0, hstat] with lam hlam hst
      have hmul : lam * (deriv f₁ (xLam lam) + (lam⁻¹ - 1) * deriv f₂ (xLam lam)) = 0 := by
        have h1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
        linear_combination hst + deriv f₂ (xLam lam) * h1
      exact (mul_eq_zero.mp hmul).resolve_left hlam
    linarith [tendsto_nhds_unique hzero ((tendsto_const_nhds (x := (0 : ℝ))).congr' hev0.symm)]
  have hden_lim : Filter.Tendsto
      (fun lam ↦ deriv (deriv f₁) (xLam lam) + (lam⁻¹ - 1) * deriv (deriv f₂) (xLam lam))
      (Filter.cocompact ℝ) (𝓝 (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)) := by
    simpa only [Function.comp_apply, zero_sub, neg_one_mul, ← sub_eq_add_neg] using
      (hc₁'.tendsto.comp hx).add ((hinv0.sub_const 1).mul (hc₂'.tendsto.comp hx))
  have hsq_lim : Filter.Tendsto (fun lam ↦ lam ^ 2 * (deriv f₂ (xLam lam) /
      (lam ^ 2 * deriv (deriv f₁) (xLam lam) + lam * (1 - lam) * deriv (deriv f₂) (xLam lam))))
      (Filter.cocompact ℝ)
      (𝓝 (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) := by
    refine ((hc₂.tendsto.comp hx).div hden_lim (sub_ne_zero.mpr hcurv)).congr' ?_
    filter_upwards [hne0] with lam hlam
    dsimp only [Function.comp_apply, Pi.div_apply]
    have hfac : lam ^ 2 * deriv (deriv f₁) (xLam lam) +
          lam * (1 - lam) * deriv (deriv f₂) (xLam lam) =
        lam ^ 2 * (deriv (deriv f₁) (xLam lam) + (lam⁻¹ - 1) * deriv (deriv f₂) (xLam lam)) := by
      have h1 : lam ^ 2 * lam⁻¹ = lam := by rw [sq, mul_assoc, mul_inv_cancel₀ hlam, mul_one]
      linear_combination -deriv (deriv f₂) (xLam lam) * h1
    rw [hfac, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hlam)]
  have hdx_zero : Filter.Tendsto (fun lam ↦ deriv f₂ (xLam lam) /
      (lam ^ 2 * deriv (deriv f₁) (xLam lam) + lam * (1 - lam) * deriv (deriv f₂) (xLam lam)))
      (Filter.cocompact ℝ) (𝓝 0) := by
    have h0 := (hinv0.pow 2).mul hsq_lim; rw [zero_pow two_ne_zero, zero_mul] at h0
    refine h0.congr' (hne0.mono fun lam hlam ↦ ?_)
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hlam)]
  have hsq_lim' : Filter.Tendsto
      (fun lam ↦ lam ^ 2 * (-(deriv f₁ (xLam lam) - deriv f₂ (xLam lam)) /
        (lam * deriv (deriv f₁) (xLam lam) + (1 - lam) * deriv (deriv f₂) (xLam lam))))
      (Filter.cocompact ℝ)
      (𝓝 (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) := by
    refine hsq_lim.congr' ?_
    filter_upwards [hne0, hstat] with lam hlam hst
    have hnum : lam * -(deriv f₁ (xLam lam) - deriv f₂ (xLam lam)) = deriv f₂ (xLam lam) := by
      linarith
    have hden_eq : lam * (lam * deriv (deriv f₁) (xLam lam) +
          (1 - lam) * deriv (deriv f₂) (xLam lam)) =
        lam ^ 2 * deriv (deriv f₁) (xLam lam) + lam * (1 - lam) * deriv (deriv f₂) (xLam lam) :=
      by ring
    congr 1
    rw [← mul_div_mul_left (-(deriv f₁ (xLam lam) - deriv f₂ (xLam lam))) _ hlam, hnum, hden_eq]
  exact ⟨heq_star, hdx_zero, hsq_lim, hsq_lim'⟩

/-- Helper showing `Real.cos` is eventually nonzero on `𝓝[≠] thetaStar` when
`Real.cos thetaStar = 0`. -/
private lemma eventually_cos_ne_zero_nhdsNE {thetaStar : ℝ} (hcos : Real.cos thetaStar = 0) :
    ∀ᶠ theta in 𝓝[≠] thetaStar, Real.cos theta ≠ 0 := by
  have hsin_ne : Real.sin thetaStar ≠ 0 := by
    intro hsin; have h1 := Real.sin_sq_add_cos_sq thetaStar; rw [hsin, hcos] at h1; norm_num at h1
  have htend : Filter.Tendsto (fun theta ↦ (theta - thetaStar)⁻¹ * Real.cos theta)
      (𝓝[≠] thetaStar) (𝓝 (-Real.sin thetaStar)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos thetaStar)).congr fun theta ↦ ?_
    simp [slope_def_field, hcos, div_eq_inv_mul]
  filter_upwards [htend.eventually_ne (neg_ne_zero.mpr hsin_ne)] with theta hne h0
  exact hne (by simp [h0])

/-- **Angular $\infty/\infty$ cancellation limit**: for any continuous curve `xTheta` tending to
`xStar` at `thetaStar` where `Real.cos thetaStar = 0`, the tangent-parameterized derivative ratio
converges along `𝓝[≠] thetaStar` to the finite crossing slope
`deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)`. -/
theorem tendsto_angular_cancellation_ratio {f₁ f₂ xTheta : ℝ → ℝ} {xStar thetaStar : ℝ}
    (hc₂ : ContinuousAt (deriv f₂) xStar) (hc₁' : ContinuousAt (deriv (deriv f₁)) xStar)
    (hc₂' : ContinuousAt (deriv (deriv f₂)) xStar)
    (hx : Filter.Tendsto xTheta (𝓝 thetaStar) (𝓝 xStar))
    (hcurv : deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar) (hcos : Real.cos thetaStar = 0) :
    Filter.Tendsto (fun theta ↦ (deriv f₂ (xTheta theta) * (1 + Real.tan theta ^ 2)) /
      (Real.tan theta ^ 2 * deriv (deriv f₁) (xTheta theta) +
        Real.tan theta * (1 - Real.tan theta) * deriv (deriv f₂) (xTheta theta)))
      (𝓝[≠] thetaStar)
      (𝓝 (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) := by
  have hsin_sq : Real.sin thetaStar ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq thetaStar; rw [hcos] at h1; linarith
  have hden : Filter.Tendsto (fun theta ↦ Real.sin theta ^ 2 * deriv (deriv f₁) (xTheta theta) +
        Real.sin theta * (Real.cos theta - Real.sin theta) * deriv (deriv f₂) (xTheta theta))
      (𝓝 thetaStar) (𝓝 (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)) := by
    have hraw := ((Real.continuous_sin.continuousAt.pow 2).tendsto.mul (hc₁'.tendsto.comp hx)).add
      (((Real.continuous_sin.continuousAt.tendsto).mul
        (Real.continuous_cos.continuousAt.tendsto.sub Real.continuous_sin.continuousAt.tendsto)).mul
        (hc₂'.tendsto.comp hx))
    rw [show (Real.sin ^ 2) thetaStar * deriv (deriv f₁) xStar +
        Real.sin thetaStar * (Real.cos thetaStar - Real.sin thetaStar) * deriv (deriv f₂) xStar =
        deriv (deriv f₁) xStar - deriv (deriv f₂) xStar by
      simp only [Pi.pow_apply, hcos, zero_sub, mul_neg, ← sq, hsin_sq]; ring] at hraw
    simpa only [Pi.pow_apply, Function.comp_apply] using hraw
  have hclean : Filter.Tendsto (fun theta ↦ deriv f₂ (xTheta theta) /
      (Real.sin theta ^ 2 * deriv (deriv f₁) (xTheta theta) +
        Real.sin theta * (Real.cos theta - Real.sin theta) * deriv (deriv f₂) (xTheta theta)))
      (𝓝[≠] thetaStar) (𝓝 (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) :=
    ((hc₂.tendsto.comp hx).div hden (sub_ne_zero.mpr hcurv)).mono_left nhdsWithin_le_nhds
  exact hclean.congr' ((eventually_cos_ne_zero_nhdsNE hcos).mono fun _ hc_ne ↦
    angular_ratio_tan_eq hc_ne)

/-- **Smooth angular traversal across $\lambda = \pm\infty$**: if `f₁, f₂ : ℝ → ℝ` are $C^2$ near
`xStar` with `deriv f₁ xStar = deriv f₂ xStar`, `deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar`,
and `Real.cos thetaStar = 0`, then there exists a local $C^1$ angular branch `xTheta` solving the
angularly compactified stationarity equation near `thetaStar`, attaining the exact finite crossing
derivative `deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)` at `thetaStar`, and
agreeing on `𝓝[≠] thetaStar` with the $(1 + \tan^2 \theta)$ cancellation formula. -/
theorem exists_implicit_biobjBranch_theta {f₁ f₂ : ℝ → ℝ} {xStar thetaStar : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ xStar) (hf₂ : ContDiffAt ℝ 2 f₂ xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar)
    (hcurv : deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar) (hcos : Real.cos thetaStar = 0) :
    ∃ xTheta : ℝ → ℝ, xTheta thetaStar = xStar ∧ Filter.Tendsto xTheta (𝓝 thetaStar) (𝓝 xStar) ∧
      ContDiffAt ℝ 1 xTheta thetaStar ∧
      (∀ᶠ theta in 𝓝 thetaStar, Real.sin theta * deriv f₁ (xTheta theta) +
        (Real.cos theta - Real.sin theta) * deriv f₂ (xTheta theta) = 0) ∧
      HasStrictDerivAt xTheta
        (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)) thetaStar ∧
      (∀ᶠ theta in 𝓝[≠] thetaStar, deriv xTheta theta =
        (deriv f₂ (xTheta theta) * (1 + Real.tan theta ^ 2)) /
          (Real.tan theta ^ 2 * deriv (deriv f₁) (xTheta theta) +
            Real.tan theta * (1 - Real.tan theta) * deriv (deriv f₂) (xTheta theta))) := by
  let F : ℝ → ℝ → ℝ := fun theta x ↦
    Real.sin theta * deriv f₁ x + (Real.cos theta - Real.sin theta) * deriv f₂ x
  let F₁ : ℝ → ℝ → ℝ := fun theta x ↦
    Real.cos theta * deriv f₁ x + (-Real.sin theta - Real.cos theta) * deriv f₂ x
  let F₂ : ℝ → ℝ → ℝ := fun theta x ↦
    Real.sin theta * deriv (deriv f₁) x + (Real.cos theta - Real.sin theta) * deriv (deriv f₂) x
  have hsin_ne : Real.sin thetaStar ≠ 0 := by
    intro hsin; have h1 := Real.sin_sq_add_cos_sq thetaStar; rw [hsin, hcos] at h1; norm_num at h1
  have hF0 : F thetaStar xStar = 0 := by simp only [F, hcos, heq, zero_sub]; ring
  have hF₂_ne : F₂ thetaStar xStar ≠ 0 := by
    rw [show F₂ thetaStar xStar =
      Real.sin thetaStar * (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar) by
        simp only [F₂, hcos, zero_sub]; ring]
    exact mul_ne_zero hsin_ne (sub_ne_zero.mpr hcurv)
  have hd₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (thetaStar, xStar),
      HasDerivAt (fun theta ↦ F theta p.2) (F₁ p.1 p.2) p.1 := Filter.Eventually.of_forall fun p ↦
    ((Real.hasDerivAt_sin p.1).mul_const (deriv f₁ p.2)).add
      (((Real.hasDerivAt_cos p.1).sub (Real.hasDerivAt_sin p.1)).mul_const (deriv f₂ p.2))
  have hev_c2 := eventually_contDiffAt_two_snd (t₀ := thetaStar) hf₁ hf₂
  have hd₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (thetaStar, xStar),
      HasDerivAt (fun x ↦ F p.1 x) (F₂ p.1 p.2) p.2 := hev_c2.mono fun p ⟨hp₁, hp₂⟩ ↦
    ((differentiableAt_deriv_of_contDiffAt_two hp₁).hasDerivAt.const_mul (Real.sin p.1)).add
      ((differentiableAt_deriv_of_contDiffAt_two hp₂).hasDerivAt.const_mul
        (Real.cos p.1 - Real.sin p.1))
  have hc₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (thetaStar, xStar), ContinuousAt (Function.uncurry F₁) p :=
    hev_c2.mono fun p ⟨hp₁, hp₂⟩ ↦
      ((Real.continuous_cos.continuousAt.comp continuousAt_fst).mul
        ((continuousAt_deriv_of_contDiffAt_one (hp₁.of_le (by norm_num))).comp
          continuousAt_snd)).add
        ((((Real.continuous_sin.continuousAt.comp continuousAt_fst).neg).sub
          (Real.continuous_cos.continuousAt.comp continuousAt_fst)).mul
          ((continuousAt_deriv_of_contDiffAt_one (hp₂.of_le (by norm_num))).comp continuousAt_snd))
  have hc₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (thetaStar, xStar), ContinuousAt (Function.uncurry F₂) p :=
    hev_c2.mono fun p ⟨hp₁, hp₂⟩ ↦
      ((Real.continuous_sin.continuousAt.comp continuousAt_fst).mul
        ((continuousAt_deriv_deriv_of_contDiffAt_two hp₁).comp continuousAt_snd)).add
        (((Real.continuous_cos.continuousAt.comp continuousAt_fst).sub
          (Real.continuous_sin.continuousAt.comp continuousAt_fst)).mul
          ((continuousAt_deriv_deriv_of_contDiffAt_two hp₂).comp continuousAt_snd))
  obtain ⟨xTheta, hx0, htend, hcd1, hevF, hstrict0, hev_strict⟩ :=
    exists_implicit_scalar_nhds hF0 hd₁ hd₂ hc₁ hc₂ hF₂_ne
  have hstrict0' : HasStrictDerivAt xTheta
      (deriv f₂ xStar / (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)) thetaStar := by
    refine hstrict0.congr_deriv ?_
    have hF₁0 : F₁ thetaStar xStar = -Real.sin thetaStar * deriv f₂ xStar := by
      simp only [F₁, hcos]; ring
    have hF₂0 : F₂ thetaStar xStar =
        Real.sin thetaStar * (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar) := by
      simp only [F₂, hcos]; ring
    rw [hF₁0, hF₂0, neg_mul, neg_div, neg_neg, mul_div_mul_left _ _ hsin_ne]
  refine ⟨xTheta, hx0, htend, hcd1, hevF, hstrict0', ?_⟩
  filter_upwards [eventually_cos_ne_zero_nhdsNE hcos,
    (hevF.and ((Real.continuous_sin.continuousAt.eventually_ne hsin_ne).and
      hev_strict)).filter_mono nhdsWithin_le_nhds] with theta hc_ne ⟨hFt, hs_ne, _, hst_t⟩
  rw [hst_t.hasDerivAt.deriv]
  have htan_ne : Real.tan theta ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hs_ne hc_ne
  have hsin_eq : Real.sin theta = Real.tan theta * Real.cos theta := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc_ne]
  have htan_stat : Real.tan theta * deriv f₁ (xTheta theta) +
      (1 - Real.tan theta) * deriv f₂ (xTheta theta) = 0 := by
    have hmul : Real.cos theta * (Real.tan theta * deriv f₁ (xTheta theta) +
        (1 - Real.tan theta) * deriv f₂ (xTheta theta)) = 0 := by
      have h1 : Real.cos theta * Real.tan theta = Real.sin theta := by rw [hsin_eq, mul_comm]
      linear_combination hFt + (deriv f₁ (xTheta theta) - deriv f₂ (xTheta theta)) * h1
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne
  have hnum_id : Real.tan theta * -(F₁ theta (xTheta theta)) =
      Real.cos theta * (deriv f₂ (xTheta theta) * (1 + Real.tan theta ^ 2)) := by
    simp only [F₁, hsin_eq]; linear_combination -Real.cos theta * htan_stat
  have hden_id : Real.tan theta * F₂ theta (xTheta theta) = Real.cos theta *
      (Real.tan theta ^ 2 * deriv (deriv f₁) (xTheta theta) +
        Real.tan theta * (1 - Real.tan theta) * deriv (deriv f₂) (xTheta theta)) := by
    simp only [F₂, hsin_eq]; ring
  rw [← neg_div, ← mul_div_mul_left _ _ htan_ne, hnum_id, hden_id, mul_div_mul_left _ _ hc_ne]

/-- Higher-regularity angular parameterization in `x`: when `f₁, f₂` are `ContDiffAt ℝ (n + 1)`
at `xStar` (`n : ℕ∞`) with `deriv f₁ xStar = deriv f₂ xStar ≠ 0` and `Real.cos thetaStar = 0`,
there exists a `ContDiffAt ℝ n` angular branch `theta` near `xStar` with `theta xStar = thetaStar`
solving `biobjAngularStationary f₁ f₂ x (theta x)`. -/
theorem exists_contDiffAt_theta_of_deriv_ne_zero {n : ℕ∞} {f₁ f₂ : ℝ → ℝ} {xStar thetaStar : ℝ}
    (hf₁ : ContDiffAt ℝ (n + 1 : ℕ∞) f₁ xStar) (hf₂ : ContDiffAt ℝ (n + 1 : ℕ∞) f₂ xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) (hne : deriv f₂ xStar ≠ 0)
    (hcos : Real.cos thetaStar = 0) :
    ∃ theta : ℝ → ℝ, theta xStar = thetaStar ∧ ContDiffAt ℝ n theta xStar ∧
      (∀ᶠ x in 𝓝 xStar, biobjAngularStationary f₁ f₂ x (theta x)) := by
  let theta : ℝ → ℝ := fun x ↦ thetaStar + Real.arctan ((deriv f₁ x - deriv f₂ x) / deriv f₂ x)
  have hd₁ : ContDiffAt ℝ n (deriv f₁) xStar := hf₁.derivWithin le_rfl
  have hd₂ : ContDiffAt ℝ n (deriv f₂) xStar := hf₂.derivWithin le_rfl
  have hcd : ContDiffAt ℝ n theta xStar := contDiffAt_const.add
    ((Real.contDiff_arctan.contDiffAt.of_le le_top).comp xStar ((hd₁.sub hd₂).div hd₂ hne))
  have hle1 : (1 : ℕ∞ω) ≤ (n + 1 : ℕ∞) := by exact_mod_cast le_add_self (a := (1 : ℕ∞)) (b := n)
  refine ⟨theta, by simp [theta, heq], hcd, ?_⟩
  filter_upwards [((hf₁.of_le hle1).eventually (by simp)).mono fun _ hx ↦
      hx.differentiableAt one_ne_zero,
    ((hf₂.of_le hle1).eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero,
    hd₂.continuousAt.eventually_ne hne] with x hx₁ hx₂ hd₂_ne
  rw [biobjAngularStationary_real_iff hx₁ hx₂]
  set α := Real.arctan ((deriv f₁ x - deriv f₂ x) / deriv f₂ x)
  have hsin : Real.sin (theta x) = Real.sin thetaStar * Real.cos α := by
    dsimp [theta]; rw [Real.sin_add, hcos, zero_mul, add_zero]
  have hcos_add : Real.cos (theta x) = -Real.sin thetaStar * Real.sin α := by
    dsimp [theta]; rw [Real.cos_add, hcos, zero_mul, zero_sub, neg_mul]
  have htan : Real.sin α = ((deriv f₁ x - deriv f₂ x) / deriv f₂ x) * Real.cos α := by
    have ht : Real.tan α = (deriv f₁ x - deriv f₂ x) / deriv f₂ x := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at ht
    exact (div_eq_iff (Real.cos_arctan_pos _).ne').mp ht
  have hdiv : ((deriv f₁ x - deriv f₂ x) / deriv f₂ x) * deriv f₂ x = deriv f₁ x - deriv f₂ x :=
    div_mul_cancel₀ _ hd₂_ne
  rw [hsin, hcos_add, htan]; linear_combination -Real.sin thetaStar * Real.cos α * hdiv

/-- **$C^1$ angular parameterization in $x$**: assuming only $C^1$ regularity of `f₁, f₂` near
`xStar` and `deriv f₁ xStar = deriv f₂ xStar ≠ 0`, `theta(x)` exists continuously near `xStar`
with `theta xStar = thetaStar` solving `biobjAngularStationary f₁ f₂ x (theta x)`. -/
theorem exists_implicit_theta_of_deriv_ne_zero {f₁ f₂ : ℝ → ℝ} {xStar thetaStar : ℝ}
    (hf₁ : ContDiffAt ℝ 1 f₁ xStar) (hf₂ : ContDiffAt ℝ 1 f₂ xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) (hne : deriv f₂ xStar ≠ 0)
    (hcos : Real.cos thetaStar = 0) :
    ∃ theta : ℝ → ℝ, theta xStar = thetaStar ∧ ContinuousAt theta xStar ∧
      (∀ᶠ x in 𝓝 xStar, biobjAngularStationary f₁ f₂ x (theta x)) := by
  obtain ⟨theta, h0, hcd, hev⟩ := exists_contDiffAt_theta_of_deriv_ne_zero (n := 0)
    (by simpa using hf₁) (by simpa using hf₂) heq hne hcos
  exact ⟨theta, h0, hcd.continuousAt, hev⟩

end ImplicitAndAngular

/-! ### 5. In-situ infinity crossing via $v = 1 / (c \lambda)$ -/

section InSituCrossing

/-- Asymptotic singularity slope
`(deriv (deriv f₁) xStar - deriv (deriv f₂) xStar) / deriv f₂ xStar` governing the hyperbolic
divergence of `λ(x)` at an equal-derivative singularity `xStar`. -/
@[expose] noncomputable def singularitySlope (f₁ f₂ : ℝ → ℝ) (xStar : ℝ) : ℝ :=
  (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar) / deriv f₂ xStar

theorem singularitySlope_def (f₁ f₂ : ℝ → ℝ) (xStar : ℝ) :
    singularitySlope f₁ f₂ xStar =
      (deriv (deriv f₁) xStar - deriv (deriv f₂) xStar) / deriv f₂ xStar := rfl

/-- `singularitySlope f₁ f₂ xStar` is nonzero whenever `deriv f₂ xStar ≠ 0` and
`deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar`. -/
theorem singularitySlope_ne_zero {f₁ f₂ : ℝ → ℝ} {xStar : ℝ}
    (hne : deriv f₂ xStar ≠ 0) (hcurv : deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar) :
    singularitySlope f₁ f₂ xStar ≠ 0 := div_ne_zero (sub_ne_zero.mpr hcurv) hne

private lemma hasDerivAt_deriv_diff_sub {f₁ f₂ : ℝ → ℝ} {xStar : ℝ}
    (hd₁ : DifferentiableAt ℝ (deriv f₁) xStar) (hd₂ : DifferentiableAt ℝ (deriv f₂) xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) :
    HasDerivAt (fun x ↦ deriv f₂ x - deriv f₁ x)
      (-(deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)) xStar ∧
    Filter.Tendsto (fun x ↦ (x - xStar)⁻¹ * (deriv f₂ x - deriv f₁ x))
      (𝓝[≠] xStar) (𝓝 (-(deriv (deriv f₁) xStar - deriv (deriv f₂) xStar))) := by
  have hd : HasDerivAt (fun x ↦ deriv f₂ x - deriv f₁ x)
      (-(deriv (deriv f₁) xStar - deriv (deriv f₂) xStar)) xStar := by
    simpa only [neg_sub] using hd₂.hasDerivAt.fun_sub hd₁.hasDerivAt
  refine ⟨hd, (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x ↦ ?_⟩
  simp [slope_def_field, heq, div_eq_inv_mul]

/-- **Hyperbolic asymptotic**: when `deriv f₁` and `deriv f₂` are differentiable at `xStar` with
`deriv f₁ xStar = deriv f₂ xStar ≠ 0` and `deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar`,
`singularitySlope f₁ f₂ xStar * (xStar - x) * (deriv f₂ x / (deriv f₂ x - deriv f₁ x)) → 1` along
`𝓝[≠] xStar`. -/
theorem tendsto_asymptotic_lambda {f₁ f₂ : ℝ → ℝ} {xStar : ℝ}
    (hd₁ : DifferentiableAt ℝ (deriv f₁) xStar) (hd₂ : DifferentiableAt ℝ (deriv f₂) xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) (hne : deriv f₂ xStar ≠ 0)
    (hcurv : deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar) :
    Filter.Tendsto (fun x ↦ singularitySlope f₁ f₂ xStar * (xStar - x) *
      (deriv f₂ x / (deriv f₂ x - deriv f₁ x))) (𝓝[≠] xStar) (𝓝 1) := by
  let Δ : ℝ := deriv (deriv f₁) xStar - deriv (deriv f₂) xStar
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hcurv
  have hslope : Filter.Tendsto (fun x ↦ (deriv f₂ x - deriv f₁ x) / (xStar - x))
      (𝓝[≠] xStar) (𝓝 Δ) := by
    have hs_neg : Filter.Tendsto (fun x ↦ -((x - xStar)⁻¹ * (deriv f₂ x - deriv f₁ x)))
        (𝓝[≠] xStar) (𝓝 Δ) := by
      simpa only [neg_neg] using (hasDerivAt_deriv_diff_sub hd₁ hd₂ heq).2.neg
    refine hs_neg.congr fun x ↦ by rw [← div_eq_inv_mul, ← div_neg, neg_sub]
  have hnum : Filter.Tendsto (fun x ↦ singularitySlope f₁ f₂ xStar * deriv f₂ x)
      (𝓝[≠] xStar) (𝓝 Δ) := by
    have hlim : Filter.Tendsto (fun x ↦ singularitySlope f₁ f₂ xStar * deriv f₂ x)
        (𝓝[≠] xStar) (𝓝 (singularitySlope f₁ f₂ xStar * deriv f₂ xStar)) :=
      ((hd₂.continuousAt.tendsto).const_mul _).mono_left nhdsWithin_le_nhds
    rwa [show singularitySlope f₁ f₂ xStar * deriv f₂ xStar = Δ from
      by rw [singularitySlope_def, div_mul_cancel₀ _ hne]] at hlim
  have hquo : Filter.Tendsto (fun x ↦ (singularitySlope f₁ f₂ xStar * deriv f₂ x) /
      ((deriv f₂ x - deriv f₁ x) / (xStar - x))) (𝓝[≠] xStar) (𝓝 1) := by
    simpa only [Pi.div_def, div_self hΔ_ne] using hnum.div hslope hΔ_ne
  refine hquo.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [div_div_eq_mul_div, mul_div_assoc]; ring

/-- **Rescaled reciprocal regularization at $v = 0$**: for
`v x := (deriv f₂ x - deriv f₁ x) / (singularitySlope f₁ f₂ xStar * deriv f₂ x)`, one has
`v xStar = 0`, `HasDerivAt v (-1) xStar`, and on `𝓝[≠] xStar` both `deriv f₂ x ≠ 0` and
`deriv f₂ x ≠ deriv f₁ x` hold with
`v x = (singularitySlope f₁ f₂ xStar * (deriv f₂ x / (deriv f₂ x - deriv f₁ x)))⁻¹`. -/
theorem hasDerivAt_inv_lambda_rescaled {f₁ f₂ : ℝ → ℝ} {xStar : ℝ}
    (hd₁ : DifferentiableAt ℝ (deriv f₁) xStar) (hd₂ : DifferentiableAt ℝ (deriv f₂) xStar)
    (heq : deriv f₁ xStar = deriv f₂ xStar) (hne : deriv f₂ xStar ≠ 0)
    (hcurv : deriv (deriv f₁) xStar ≠ deriv (deriv f₂) xStar) :
    (deriv f₂ xStar - deriv f₁ xStar) / (singularitySlope f₁ f₂ xStar * deriv f₂ xStar) = 0 ∧
    HasDerivAt (fun x ↦ (deriv f₂ x - deriv f₁ x) / (singularitySlope f₁ f₂ xStar * deriv f₂ x))
      (-1) xStar ∧
    (∀ᶠ x in 𝓝[≠] xStar, deriv f₂ x ≠ 0 ∧ deriv f₂ x ≠ deriv f₁ x ∧
      (deriv f₂ x - deriv f₁ x) / (singularitySlope f₁ f₂ xStar * deriv f₂ x) =
        (singularitySlope f₁ f₂ xStar * (deriv f₂ x / (deriv f₂ x - deriv f₁ x)))⁻¹) := by
  let c : ℝ := singularitySlope f₁ f₂ xStar
  let Δ : ℝ := deriv (deriv f₁) xStar - deriv (deriv f₂) xStar
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hcurv
  have hc_mul : c * deriv f₂ xStar = Δ := by
    dsimp [c, Δ]; rw [singularitySlope_def, div_mul_cancel₀ _ hne]
  obtain ⟨hd_num, ht_slope⟩ := hasDerivAt_deriv_diff_sub hd₁ hd₂ heq
  have hd_v : HasDerivAt (fun x ↦ (deriv f₂ x - deriv f₁ x) / (c * deriv f₂ x)) (-1) xStar := by
    refine (hd_num.div (hd₂.hasDerivAt.const_mul c) (hc_mul.symm ▸ hΔ_ne)).congr_deriv ?_
    rw [heq, sub_self, zero_mul, sub_zero, hc_mul, neg_mul, sq, neg_div,
      div_self (mul_ne_zero hΔ_ne hΔ_ne)]
  refine ⟨by rw [heq, sub_self, zero_div], hd_v, ?_⟩
  filter_upwards [(hd₂.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds,
    ht_slope.eventually_ne (neg_ne_zero.mpr hΔ_ne)] with x hd2_x hx
  exact ⟨hd2_x, fun h0 ↦ hx (by rw [h0, sub_self, mul_zero]), by rw [← mul_div_assoc, inv_div]⟩

/-- **Reflection restart identity**: reflecting a sample `xN` across `xStar` via
`x₀ = xStar + (xStar - xN)` negates the linearized weight approximation `(c * (xStar - x))⁻¹`. -/
theorem reflection_inv_linear (c xStar xN : ℝ) :
    (c * (xStar - (xStar + (xStar - xN))))⁻¹ = -(c * (xStar - xN))⁻¹ := by
  rw [show xStar - (xStar + (xStar - xN)) = -(xStar - xN) by ring, mul_neg, inv_neg]

end InSituCrossing

/-! ### 6. Concrete non-degenerate crossing witness -/

section Witnesses

/-- Concrete smooth witness on `f₁ x = x` and `f₂ x = x + x ^ 2 / 2` at `xStar = 0` and
`thetaStar = Real.pi / 2`: weighted-sum stationarity has no solution `lam : ℝ` at `xStar = 0`,
while the angularly regularized branch `xTheta` crosses `xStar = 0` smoothly with
`deriv xTheta (Real.pi / 2) = -1` and `singularitySlope f₁ f₂ 0 = -1`. -/
private theorem exists_biobj_singularity_crossing_witness :
    let f₁ : ℝ → ℝ := fun x ↦ x
    let f₂ : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2
    (¬ ∃ lam : ℝ, biobjStationary f₁ f₂ 0 lam) ∧ singularitySlope f₁ f₂ 0 = -1 ∧
    ∃ xTheta : ℝ → ℝ, xTheta (Real.pi / 2) = 0 ∧
      Filter.Tendsto xTheta (𝓝 (Real.pi / 2)) (𝓝 0) ∧
      (∀ᶠ theta in 𝓝 (Real.pi / 2), biobjAngularStationary f₁ f₂ (xTheta theta) theta) ∧
      HasStrictDerivAt xTheta (-1) (Real.pi / 2) ∧ deriv xTheta (Real.pi / 2) = -1 := by
  dsimp only
  let f₁ : ℝ → ℝ := fun x ↦ x
  let f₂ : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2
  have hdf₁ : deriv f₁ = fun _ ↦ 1 := by ext x; exact (hasDerivAt_id x).deriv
  have hdf₂ : deriv f₂ = fun x ↦ 1 + x := by
    ext x
    exact (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)).deriv
  have hddf₁ : deriv (deriv f₁) 0 = 0 := by rw [hdf₁]; exact (hasDerivAt_const (0 : ℝ) 1).deriv
  have hddf₂ : deriv (deriv f₂) 0 = 1 := by
    rw [hdf₂]
    exact (((hasDerivAt_const (0 : ℝ) 1).add (hasDerivAt_id 0)).congr_deriv (by ring)).deriv
  have hd₂0 : deriv f₂ 0 = 1 := by simp [hdf₂]
  have heq0 : deriv f₁ 0 = deriv f₂ 0 := by simp [hdf₁, hd₂0]
  have hcurv0 : deriv (deriv f₁) 0 ≠ deriv (deriv f₂) 0 := by rw [hddf₁, hddf₂]; norm_num
  obtain ⟨xTheta, hx0, htend, -, hevF, hstrict, -⟩ :=
    exists_implicit_biobjBranch_theta (f₁ := f₁) (f₂ := f₂) (xStar := 0)
      (thetaStar := Real.pi / 2) (by fun_prop) (by fun_prop) heq0 hcurv0 Real.cos_pi_div_two
  have hstrict' : HasStrictDerivAt xTheta (-1) (Real.pi / 2) := by
    refine hstrict.congr_deriv ?_; rw [hd₂0, hddf₁, hddf₂]; norm_num
  exact ⟨not_exists_biobjStationary_of_deriv_eq_ne_zero (by fun_prop) (by fun_prop) heq0
      (by rw [hd₂0]; norm_num),
    by rw [singularitySlope_def, hddf₁, hddf₂, hd₂0]; norm_num,
    xTheta, hx0, htend,
    hevF.mono fun _ hth ↦ (biobjAngularStationary_real_iff (by fun_prop) (by fun_prop)).mpr hth,
    hstrict', hstrict'.hasDerivAt.deriv⟩

end Witnesses

end PaperLib.Multiobjective
