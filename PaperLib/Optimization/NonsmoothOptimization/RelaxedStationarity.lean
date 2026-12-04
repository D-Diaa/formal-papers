/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Relaxed Goldstein Stationarity Seminorm and First-Order Stationarity Reductions

Zhang--Cutkosky--Ahn `(λ, ε)`-relaxed Goldstein stationarity seminorm `regStationarityNorm`,
stationarity distributions `IsStationarityDist`, global Lipschitz continuity and measurability
under bounded gradients, reductions from relaxed stationarity to first-order gradient-norm
stationarity for `L`-Lipschitz gradients and `H`-Lipschitz Hessians, and concrete witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations (`namespace NonsmoothOptimization`)

* **Stationarity distributions**: `IsStationarityDist`, `isStationarityDist_def`,
  `isStationarityDist_iff`, `IsStationarityDist.isProbabilityMeasure`,
  `IsStationarityDist.integrable_id`, `IsStationarityDist.integrable_norm_sq`,
  `IsStationarityDist.integrable_grad`, `IsStationarityDist.integral_id_eq`,
  `isStationarityDist_dirac`.
* **Relaxed stationarity seminorm & predicate**: `regStationarityNorm`, `regStationarityNorm_def`,
  `IsRegStationary`, `isRegStationary_def`, `isRegStationary_iff`.
* **Core bounds & finite convex combinations**: `regStationarityNorm_nonneg`,
  `regStationarityNorm_le_of_isStationarityDist`, `regStationarityNorm_mono_lam`,
  `IsRegStationary.mono`, `regStationarityNorm_le_norm_grad`,
  `regStationarityNorm_le_of_finset_weights`, `regStationarityNorm_le_of_bounded_grad`.
* **Global Lipschitz continuity & measurability**: `abs_regStationarityNorm_sub_le`,
  `lipschitzWith_regStationarityNorm`, `continuous_regStationarityNorm`,
  `measurable_regStationarityNorm`, `stronglyMeasurable_regStationarityNorm`.
* **First-order stationarity reductions**: `norm_grad_le_of_isRegStationary_of_hasLipschitzGrad`,
  `norm_grad_le_of_isRegStationary_of_hasLipschitzHessian`.
* **Witnesses**: `exists_isRegStationary_euclidean2`,
  `exists_isRegStationary_zero_lam_norm_grad_gt`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Stationarity Distributions and Relaxed Goldstein Seminorm -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- A probability measure `p` on `E` is a *stationarity distribution* for `F` at `x` if `id`,
`w ↦ ‖w - x‖ ^ 2`, and `gradient F` are `p`-integrable and `∫ w, w ∂p = x`. -/
def IsStationarityDist (F : E → ℝ) (x : E) (p : Measure E) : Prop :=
  IsProbabilityMeasure p ∧ Integrable id p ∧ Integrable (fun w ↦ ‖w - x‖ ^ 2) p ∧
    Integrable (gradient F) p ∧ ∫ w, w ∂p = x

/-- Defining condition for `IsStationarityDist`. -/
theorem isStationarityDist_def (F : E → ℝ) (x : E) (p : Measure E) :
    IsStationarityDist F x p =
      (IsProbabilityMeasure p ∧ Integrable id p ∧ Integrable (fun w ↦ ‖w - x‖ ^ 2) p ∧
        Integrable (gradient F) p ∧ ∫ w, w ∂p = x) := rfl

/-- Logical characterization of `IsStationarityDist`. -/
@[simp, grind =]
theorem isStationarityDist_iff {F : E → ℝ} {x : E} {p : Measure E} :
    IsStationarityDist F x p ↔
      IsProbabilityMeasure p ∧ Integrable id p ∧ Integrable (fun w ↦ ‖w - x‖ ^ 2) p ∧
        Integrable (gradient F) p ∧ ∫ w, w ∂p = x := Iff.rfl

namespace IsStationarityDist

/-- A stationarity distribution is a probability measure. -/
theorem isProbabilityMeasure {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) : IsProbabilityMeasure p := hp.1

/-- The identity map is integrable with respect to a stationarity distribution. -/
theorem integrable_id {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) : Integrable id p := hp.2.1

/-- The squared distance `w ↦ ‖w - x‖ ^ 2` is integrable with respect to a stationarity
distribution centered at `x`. -/
theorem integrable_norm_sq {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) : Integrable (fun w ↦ ‖w - x‖ ^ 2) p := hp.2.2.1

/-- The gradient `gradient F` is integrable with respect to a stationarity distribution. -/
theorem integrable_grad {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) : Integrable (gradient F) p := hp.2.2.2.1

/-- The mean of a stationarity distribution centered at `x` equals `x`. -/
theorem integral_id_eq {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) : ∫ w, w ∂p = x := hp.2.2.2.2

end IsStationarityDist

/-- The Dirac mass `Measure.dirac x` is a stationarity distribution for `F` at `x`. -/
theorem isStationarityDist_dirac [MeasurableSingletonClass E] (F : E → ℝ) (x : E) :
    IsStationarityDist F x (Measure.dirac x) := by
  refine ⟨inferInstance, integrable_dirac (by simp), integrable_dirac (by simp),
    integrable_dirac (by simp), ?_⟩
  simp

/-- The Zhang--Cutkosky--Ahn `λ`-regularized Goldstein stationarity seminorm of `F` at `x`. -/
def regStationarityNorm (F : E → ℝ) (lam : ℝ) (x : E) : ℝ :=
  sInf ((fun p : Measure E ↦ ‖∫ w, gradient F w ∂p‖ + lam * ∫ w, ‖w - x‖ ^ 2 ∂p) ''
    {p | IsStationarityDist F x p})

/-- Defining formula for `regStationarityNorm`. -/
theorem regStationarityNorm_def (F : E → ℝ) (lam : ℝ) (x : E) :
    regStationarityNorm F lam x =
      sInf ((fun p : Measure E ↦ ‖∫ w, gradient F w ∂p‖ + lam * ∫ w, ‖w - x‖ ^ 2 ∂p) ''
        {p | IsStationarityDist F x p}) := rfl

/-- A point `x : E` is `(λ, ε)`-relaxed stationary for `F` if `regStationarityNorm F lam x ≤ ε`. -/
def IsRegStationary (F : E → ℝ) (lam eps : ℝ) (x : E) : Prop :=
  regStationarityNorm F lam x ≤ eps

/-- Defining condition for `IsRegStationary`. -/
theorem isRegStationary_def (F : E → ℝ) (lam eps : ℝ) (x : E) :
    IsRegStationary F lam eps x = (regStationarityNorm F lam x ≤ eps) := rfl

/-- Logical characterization of `IsRegStationary`. -/
@[simp, grind =]
theorem isRegStationary_iff {F : E → ℝ} {lam eps : ℝ} {x : E} :
    IsRegStationary F lam eps x ↔ regStationarityNorm F lam x ≤ eps := Iff.rfl

private lemma bddBelow_regStationaritySet {F : E → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    BddBelow ((fun p : Measure E ↦
      ‖∫ w, gradient F w ∂p‖ + lam * ∫ w, ‖w - x‖ ^ 2 ∂p) ''
        {p | IsStationarityDist F x p}) :=
  ⟨0, by
    rintro y ⟨p, _, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg hlam (integral_nonneg fun w ↦ sq_nonneg _))⟩

/-- Nonnegativity of `regStationarityNorm F lam x` for `0 ≤ lam`. -/
theorem regStationarityNorm_nonneg {F : E → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    0 ≤ regStationarityNorm F lam x := by
  refine Real.sInf_nonneg ?_
  rintro y ⟨p, _, rfl⟩
  exact add_nonneg (norm_nonneg _) (mul_nonneg hlam (integral_nonneg fun w ↦ sq_nonneg _))

/-- Upper bound on `regStationarityNorm F lam x` from any stationarity distribution `p` at `x`. -/
theorem regStationarityNorm_le_of_isStationarityDist {F : E → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {x : E} {p : Measure E} (hp : IsStationarityDist F x p) :
    regStationarityNorm F lam x ≤ ‖∫ w, gradient F w ∂p‖ + lam * ∫ w, ‖w - x‖ ^ 2 ∂p :=
  csInf_le (bddBelow_regStationaritySet hlam x) (Set.mem_image_of_mem _ hp)

/-- Monotonicity of `regStationarityNorm F lam x` in the regularization parameter `lam`. -/
theorem regStationarityNorm_mono_lam {F : E → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam : lam₁ ≤ lam₂) (x : E) :
    regStationarityNorm F lam₁ x ≤ regStationarityNorm F lam₂ x := by
  by_cases hne : ({p : Measure E | IsStationarityDist F x p}).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine le_csInf ⟨_, Set.mem_image_of_mem _ hp₀⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hle := regStationarityNorm_le_of_isStationarityDist hlam₁ hp
    have hmul : lam₁ * ∫ w, ‖w - x‖ ^ 2 ∂p ≤ lam₂ * ∫ w, ‖w - x‖ ^ 2 ∂p :=
      mul_le_mul_of_nonneg_right hlam (integral_nonneg fun w ↦ sq_nonneg _)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [regStationarityNorm, hne, Set.image_empty, Real.sInf_empty]
    exact regStationarityNorm_nonneg (hlam₁.trans hlam) x

/-- Monotonicity of `IsRegStationary F lam eps x` in `lam` and `eps` (`0 ≤ lam₁ ≤ lam₂`,
`eps₁ ≤ eps₂`). -/
theorem IsRegStationary.mono {F : E → ℝ} {lam₁ lam₂ eps₁ eps₂ : ℝ} {x : E}
    (h : IsRegStationary F lam₂ eps₁ x) (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂)
    (heps : eps₁ ≤ eps₂) :
    IsRegStationary F lam₁ eps₂ x :=
  (regStationarityNorm_mono_lam hlam₁ hlam x).trans (h.trans heps)

/-- The relaxed stationarity seminorm at `x` is bounded above by `‖gradient F x‖`. -/
theorem regStationarityNorm_le_norm_grad [MeasurableSingletonClass E] {F : E → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (x : E) :
    regStationarityNorm F lam x ≤ ‖gradient F x‖ := by
  have hle := regStationarityNorm_le_of_isStationarityDist hlam (isStationarityDist_dirac F x)
  simpa using hle

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma integrable_finsetSum_dirac [MeasurableSingletonClass E] {ι : Type*} (s : Finset ι)
    (q : ι → ℝ) (y : ι → E) {G : Type*} [NormedAddCommGroup G] (f : E → G) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (q i) • Measure.dirac (y i)) :=
  integrable_finsetSum_measure.2 fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma integral_finsetSum_dirac [MeasurableSingletonClass E] {ι : Type*} (s : Finset ι)
    {q : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) (y : ι → E) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (f : E → G) :
    ∫ w, f w ∂(∑ i ∈ s, ENNReal.ofReal (q i) • Measure.dirac (y i)) =
      ∑ i ∈ s, q i • f (y i) := by
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq i hi)]

/-- Upper bound on `regStationarityNorm F lam x` from any finite convex combination
`x = ∑ i ∈ s, q i • y i` with `q i ≥ 0` and `∑ i ∈ s, q i = 1`. -/
theorem regStationarityNorm_le_of_finset_weights [MeasurableSingletonClass E] {F : E → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {x : E} {ι : Type*} (s : Finset ι) (q : ι → ℝ) (y : ι → E)
    (hq_nonneg : ∀ i ∈ s, 0 ≤ q i) (hq_sum : ∑ i ∈ s, q i = 1)
    (hx : x = ∑ i ∈ s, q i • y i) :
    regStationarityNorm F lam x ≤
      ‖∑ i ∈ s, q i • gradient F (y i)‖ + lam * ∑ i ∈ s, q i * ‖y i - x‖ ^ 2 := by
  let p : Measure E := ∑ i ∈ s, ENNReal.ofReal (q i) • Measure.dirac (y i)
  have hp_prob : IsProbabilityMeasure p :=
    ⟨by simp [p, ← ENNReal.ofReal_sum_of_nonneg hq_nonneg, hq_sum]⟩
  have hp_mean : ∫ w, w ∂p = x := by
    dsimp only [p]
    rw [integral_finsetSum_dirac s hq_nonneg y (fun w ↦ w), hx]
  have hp : IsStationarityDist F x p :=
    ⟨hp_prob, integrable_finsetSum_dirac s q y id,
      integrable_finsetSum_dirac s q y (fun w ↦ ‖w - x‖ ^ 2),
      integrable_finsetSum_dirac s q y (gradient F), hp_mean⟩
  have hle := regStationarityNorm_le_of_isStationarityDist hlam hp
  dsimp only [p] at hle
  rw [integral_finsetSum_dirac s hq_nonneg y (gradient F),
    integral_finsetSum_dirac s hq_nonneg y (fun w ↦ ‖w - x‖ ^ 2)] at hle
  simpa only [smul_eq_mul] using hle

/-- If `‖gradient F z‖ ≤ G` everywhere and `0 ≤ lam`, then `regStationarityNorm F lam x ≤ G`. -/
theorem regStationarityNorm_le_of_bounded_grad [MeasurableSingletonClass E] {F : E → ℝ}
    {G lam : ℝ} (hlam : 0 ≤ lam) (hG : ∀ z, ‖gradient F z‖ ≤ G) (x : E) :
    regStationarityNorm F lam x ≤ G :=
  (regStationarityNorm_le_norm_grad hlam x).trans (hG x)

end CoreDefs

/-! ### 2. Global Lipschitz Continuity and Measurability -/

section LipschitzAndMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

omit [CompleteSpace E] [MeasurableSpace E] in
private lemma norm_sub_sq_expansion (x y w : E) :
    ‖w - y‖ ^ 2 = (‖w - x‖ ^ 2 - 2 * ⟪w - x, y - x⟫) + ‖y - x‖ ^ 2 := by
  rw [show w - y = (w - x) - (y - x) by abel, norm_sub_sq_real]

private lemma integrable_norm_sub_sq_of_isStationarityDist {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) (y : E) :
    Integrable (fun w ↦ ‖w - y‖ ^ 2) p := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have hinn : Integrable (fun w ↦ 2 * ⟪w - x, y - x⟫) p :=
    ((hp.integrable_id.sub (integrable_const x)).inner_const (y - x)).const_mul 2
  simp_rw [norm_sub_sq_expansion x y]
  exact (hp.integrable_norm_sq.sub hinn).add (integrable_const _)

private lemma integral_norm_sub_sq_of_isStationarityDist {F : E → ℝ} {x : E} {p : Measure E}
    (hp : IsStationarityDist F x p) (y : E) :
    ∫ w, ‖w - y‖ ^ 2 ∂p = (∫ w, ‖w - x‖ ^ 2 ∂p) + ‖y - x‖ ^ 2 := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have hsub : Integrable (fun w ↦ w - x) p := hp.integrable_id.sub (integrable_const x)
  have hinn : Integrable (fun w ↦ 2 * ⟪w - x, y - x⟫) p :=
    (hsub.inner_const (y - x)).const_mul 2
  simp_rw [norm_sub_sq_expansion x y]
  rw [integral_add (f := fun w ↦ ‖w - x‖ ^ 2 - 2 * ⟪w - x, y - x⟫) (g := fun _ ↦ ‖y - x‖ ^ 2)
      (hp.integrable_norm_sq.sub hinn) (integrable_const _),
    integral_sub (f := fun w ↦ ‖w - x‖ ^ 2) (g := fun w ↦ 2 * ⟪w - x, y - x⟫)
      hp.integrable_norm_sq hinn,
    integral_const_mul,
    show (fun w ↦ ⟪w - x, y - x⟫) = fun w ↦ ⟪y - x, w - x⟫ from
      funext fun w ↦ real_inner_comm _ _,
    integral_inner hsub (y - x),
    integral_sub (f := fun w ↦ w) (g := fun _ ↦ x) hp.integrable_id (integrable_const x),
    hp.integral_id_eq, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right,
    mul_zero, sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma regStationarityNorm_sub_le [MeasurableSingletonClass E] {F : E → ℝ} {G lam : ℝ}
    (hG : 0 ≤ G) (hbound : ∀ z, ‖gradient F z‖ ≤ G) (hlam : 0 ≤ lam) (x y : E) :
    regStationarityNorm F lam y - regStationarityNorm F lam x ≤ (G + lam) * ‖x - y‖ := by
  set θ : ℝ := ‖y - x‖
  rcases (norm_nonneg (y - x)).eq_or_lt with hθ0 | hθ_pos
  · have hxy : x = y := (sub_eq_zero.1 (norm_eq_zero.1 hθ0.symm)).symm
    subst hxy; simp
  · by_cases hθ1 : 1 ≤ θ
    · have hy_le : regStationarityNorm F lam y ≤ G :=
        regStationarityNorm_le_of_bounded_grad hlam hbound y
      have hx_nonneg : 0 ≤ regStationarityNorm F lam x := regStationarityNorm_nonneg hlam x
      have hGlam : G ≤ (G + lam) * ‖x - y‖ := by
        rw [norm_sub_rev x y]
        calc G ≤ G + lam := le_add_of_nonneg_right hlam
          _ = (G + lam) * 1 := (mul_one _).symm
          _ ≤ (G + lam) * θ := mul_le_mul_of_nonneg_left hθ1 (add_nonneg hG hlam)
      linarith
    · push Not at hθ1
      have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.2 hθ1.le
      have hθ_nonneg : 0 ≤ θ := hθ_pos.le
      let z : E := x + θ⁻¹ • (y - x)
      have hle_p : ∀ p : Measure E, IsStationarityDist F x p →
          regStationarityNorm F lam y - (G + lam) * θ ≤
            ‖∫ w, gradient F w ∂p‖ + lam * ∫ w, ‖w - x‖ ^ 2 ∂p := by
        intro p hp
        let p' : Measure E := ENNReal.ofReal (1 - θ) • p + ENNReal.ofReal θ • Measure.dirac z
        have hp'_prob : IsProbabilityMeasure p' :=
          ⟨by
            simp [p', hp.isProbabilityMeasure.measure_univ,
              ← ENNReal.ofReal_add h1θ_nonneg hθ_nonneg]⟩
        have hp'_id : Integrable id p' :=
          (hp.integrable_id.smul_measure ENNReal.ofReal_ne_top).add_measure
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        have hp_norm_y : Integrable (fun w ↦ ‖w - y‖ ^ 2) p :=
          integrable_norm_sub_sq_of_isStationarityDist hp y
        have hp'_norm : Integrable (fun w ↦ ‖w - y‖ ^ 2) p' :=
          (hp_norm_y.smul_measure ENNReal.ofReal_ne_top).add_measure
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        have hp'_grad : Integrable (gradient F) p' :=
          (hp.integrable_grad.smul_measure ENNReal.ofReal_ne_top).add_measure
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        have hp'_mean : ∫ w, w ∂p' = y := by
          dsimp only [p', z]
          rw [integral_add_measure (f := fun w ↦ w)
            (hp.integrable_id.smul_measure ENNReal.ofReal_ne_top)
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal h1θ_nonneg, ENNReal.toReal_ofReal hθ_nonneg,
            hp.integral_id_eq, smul_add, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
          module
        have hp' : IsStationarityDist F y p' :=
          ⟨hp'_prob, hp'_id, hp'_norm, hp'_grad, hp'_mean⟩
        have hnorm_grad : ‖∫ w, gradient F w ∂p'‖ ≤ ‖∫ w, gradient F w ∂p‖ + G * θ := by
          dsimp only [p']
          rw [integral_add_measure (hp.integrable_grad.smul_measure ENNReal.ofReal_ne_top)
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal h1θ_nonneg, ENNReal.toReal_ofReal hθ_nonneg]
          calc ‖(1 - θ) • (∫ w, gradient F w ∂p) + θ • gradient F z‖
              ≤ ‖(1 - θ) • (∫ w, gradient F w ∂p)‖ + ‖θ • gradient F z‖ := norm_add_le _ _
            _ = (1 - θ) * ‖∫ w, gradient F w ∂p‖ + θ * ‖gradient F z‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ_nonneg,
                  Real.norm_of_nonneg hθ_nonneg]
            _ ≤ 1 * ‖∫ w, gradient F w ∂p‖ + θ * G :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (hbound z) hθ_nonneg)
            _ = ‖∫ w, gradient F w ∂p‖ + G * θ := by ring
        have hzy_sq : ‖z - y‖ ^ 2 = (1 - θ) ^ 2 := by
          have hsub : z - y = (θ⁻¹ - 1) • (y - x) := by dsimp only [z]; module
          rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          calc (θ⁻¹ - 1) ^ 2 * θ ^ 2 = (θ * (θ⁻¹ - 1)) ^ 2 := by ring
            _ = (1 - θ) ^ 2 := by rw [mul_sub, mul_inv_cancel₀ hθ_pos.ne', mul_one]
        have hmom : ∫ w, ‖w - y‖ ^ 2 ∂p' ≤ (∫ w, ‖w - x‖ ^ 2 ∂p) + θ := by
          dsimp only [p']
          rw [integral_add_measure (hp_norm_y.smul_measure ENNReal.ofReal_ne_top)
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal h1θ_nonneg, ENNReal.toReal_ofReal hθ_nonneg,
            integral_norm_sub_sq_of_isStationarityDist hp y, hzy_sq]
          simp only [smul_eq_mul]
          have hp_sq_nonneg : 0 ≤ ∫ w, ‖w - x‖ ^ 2 ∂p :=
            integral_nonneg fun w ↦ sq_nonneg _
          have h1 : (1 - θ) * ((∫ w, ‖w - x‖ ^ 2 ∂p) + θ ^ 2) + θ * (1 - θ) ^ 2 =
              (1 - θ) * (∫ w, ‖w - x‖ ^ 2 ∂p) + θ * (1 - θ) := by ring
          have h2 : (1 - θ) * (∫ w, ‖w - x‖ ^ 2 ∂p) ≤ 1 * (∫ w, ‖w - x‖ ^ 2 ∂p) :=
            mul_le_mul_of_nonneg_right (by linarith) hp_sq_nonneg
          have h3 : θ * (1 - θ) ≤ θ * 1 := mul_le_mul_of_nonneg_left (by linarith) hθ_nonneg
          linarith
        have hle' := regStationarityNorm_le_of_isStationarityDist hlam hp'
        have hmul : lam * ∫ w, ‖w - y‖ ^ 2 ∂p' ≤ lam * ((∫ w, ‖w - x‖ ^ 2 ∂p) + θ) :=
          mul_le_mul_of_nonneg_left hmom hlam
        linarith
      have hne : ((fun p : Measure E ↦
          ‖∫ w, gradient F w ∂p‖ + lam * ∫ w, ‖w - x‖ ^ 2 ∂p) ''
            {p | IsStationarityDist F x p}).Nonempty :=
        ⟨_, Set.mem_image_of_mem _ (isStationarityDist_dirac F x)⟩
      have hinf : regStationarityNorm F lam y - (G + lam) * θ ≤
          regStationarityNorm F lam x := by
        refine le_csInf hne ?_
        rintro _ ⟨p, hp, rfl⟩
        exact hle_p p hp
      rw [norm_sub_rev x y]
      linarith

/-- Global `(G + lam)`-Lipschitz inequality for `regStationarityNorm F lam` when `gradient F` is
uniformly bounded by `G`. -/
theorem abs_regStationarityNorm_sub_le [MeasurableSingletonClass E] {F : E → ℝ} {G lam : ℝ}
    (hG : 0 ≤ G) (hbound : ∀ z, ‖gradient F z‖ ≤ G) (hlam : 0 ≤ lam) (x y : E) :
    |regStationarityNorm F lam x - regStationarityNorm F lam y| ≤ (G + lam) * ‖x - y‖ :=
  abs_sub_le_iff.2 ⟨by rw [norm_sub_rev x y]; exact regStationarityNorm_sub_le hG hbound hlam y x,
    regStationarityNorm_sub_le hG hbound hlam x y⟩

/-- Global `LipschitzWith` bound for `regStationarityNorm F lam` when `gradient F` is uniformly
bounded by `G`. -/
theorem lipschitzWith_regStationarityNorm [MeasurableSingletonClass E] {F : E → ℝ} {G lam : ℝ}
    (hG : 0 ≤ G) (hbound : ∀ z, ‖gradient F z‖ ≤ G) (hlam : 0 ≤ lam) :
    LipschitzWith ⟨G + lam, add_nonneg hG hlam⟩ (regStationarityNorm F lam) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_regStationarityNorm_sub_le hG hbound hlam x y

/-- Global continuity of `regStationarityNorm F lam` when `gradient F` is uniformly bounded. -/
theorem continuous_regStationarityNorm [MeasurableSingletonClass E] {F : E → ℝ} {G lam : ℝ}
    (hG : 0 ≤ G) (hbound : ∀ z, ‖gradient F z‖ ≤ G) (hlam : 0 ≤ lam) :
    Continuous (regStationarityNorm F lam) :=
  (lipschitzWith_regStationarityNorm hG hbound hlam).continuous

/-- Borel measurability of `regStationarityNorm F lam` when `gradient F` is uniformly bounded. -/
theorem measurable_regStationarityNorm [BorelSpace E] {F : E → ℝ} {G lam : ℝ}
    (hG : 0 ≤ G) (hbound : ∀ z, ‖gradient F z‖ ≤ G) (hlam : 0 ≤ lam) :
    Measurable (regStationarityNorm F lam) :=
  (continuous_regStationarityNorm hG hbound hlam).measurable

/-- Strong measurability of `regStationarityNorm F lam` when `gradient F` is uniformly bounded. -/
theorem stronglyMeasurable_regStationarityNorm [BorelSpace E] {F : E → ℝ} {G lam : ℝ}
    (hG : 0 ≤ G) (hbound : ∀ z, ‖gradient F z‖ ≤ G) (hlam : 0 ≤ lam) :
    StronglyMeasurable (regStationarityNorm F lam) :=
  (continuous_regStationarityNorm hG hbound hlam).stronglyMeasurable

end LipschitzAndMeasurability

/-! ### 3. Reductions to First-Order Stationarity -/

section Reductions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- First-order stationarity reduction under `L`-Lipschitz gradient: for `0 < eps`, any
`(L ^ 2 * eps⁻¹, eps)`-relaxed stationary point satisfies `‖gradient F x‖ ≤ 2 * eps`. -/
theorem norm_grad_le_of_isRegStationary_of_hasLipschitzGrad [MeasurableSingletonClass E]
    {L eps : ℝ} {F : E → ℝ} {x : E} (hL : HasLipschitzGrad L F (gradient F))
    (heps : 0 < eps) (hstat : IsRegStationary F (L ^ 2 * eps⁻¹) eps x) :
    ‖gradient F x‖ ≤ 2 * eps := by
  have hlam : 0 ≤ L ^ 2 * eps⁻¹ := by positivity
  have hle_p : ∀ p : Measure E, IsStationarityDist F x p →
      ‖gradient F x‖ - eps ≤ ‖∫ w, gradient F w ∂p‖ + (L ^ 2 * eps⁻¹) * ∫ w, ‖w - x‖ ^ 2 ∂p := by
    intro p hp
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have hsub_int : Integrable (fun w ↦ gradient F x - gradient F w) p :=
      (integrable_const _).sub hp.integrable_grad
    have hdiff_eq : gradient F x =
        (∫ w, gradient F w ∂p) + ∫ w, (gradient F x - gradient F w) ∂p := by
      rw [integral_sub (f := fun _ ↦ gradient F x) (g := gradient F)
        (integrable_const _) hp.integrable_grad, integral_const, probReal_univ, one_smul]
      abel
    have hnorm1 : ‖gradient F x‖ ≤
        ‖∫ w, gradient F w ∂p‖ + ∫ w, ‖gradient F x - gradient F w‖ ∂p := by
      have hadd := norm_add_le (∫ w, gradient F w ∂p) (∫ w, (gradient F x - gradient F w) ∂p)
      have hint := norm_integral_le_integral_norm (μ := p) (fun w ↦ gradient F x - gradient F w)
      rw [← hdiff_eq] at hadd
      linarith
    have hwx_int : Integrable (fun w ↦ ‖w - x‖) p :=
      (hp.integrable_id.sub (integrable_const x)).norm
    have hnorm2 : ∫ w, ‖gradient F x - gradient F w‖ ∂p ≤ L * ∫ w, ‖w - x‖ ∂p := by
      rw [← integral_const_mul]
      refine integral_mono hsub_int.norm (hwx_int.const_mul L) fun w ↦ ?_
      rw [norm_sub_rev w x]
      exact hL.lipschitz x w
    set t : ℝ := ∫ w, ‖w - x‖ ∂p
    have ht_nonneg : 0 ≤ t := integral_nonneg fun w ↦ norm_nonneg _
    have ht_sq : t ^ 2 ≤ ∫ w, ‖w - x‖ ^ 2 ∂p := by
      have hvar_nonneg : 0 ≤ ∫ w, ((‖w - x‖ ^ 2 - 2 * t * ‖w - x‖) + t ^ 2) ∂p :=
        integral_nonneg fun w ↦ by
          rw [show (‖w - x‖ ^ 2 - 2 * t * ‖w - x‖) + t ^ 2 = (‖w - x‖ - t) ^ 2 by ring]
          exact sq_nonneg _
      rw [integral_add (f := fun w ↦ ‖w - x‖ ^ 2 - 2 * t * ‖w - x‖) (g := fun _ ↦ t ^ 2)
          (hp.integrable_norm_sq.sub (hwx_int.const_mul (2 * t))) (integrable_const _),
        integral_sub (f := fun w ↦ ‖w - x‖ ^ 2) (g := fun w ↦ 2 * t * ‖w - x‖)
          hp.integrable_norm_sq (hwx_int.const_mul (2 * t)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hvar_nonneg
      change 0 ≤ (∫ w, ‖w - x‖ ^ 2 ∂p) - 2 * t * t + t ^ 2 at hvar_nonneg
      linarith
    have hLt : L * t ≤ eps + (L ^ 2 * eps⁻¹) * ∫ w, ‖w - x‖ ^ 2 ∂p := by
      have h2 : 2 * (eps * (L * t)) ≤ eps ^ 2 + (L * t) ^ 2 := by
        linarith [two_mul_le_add_sq eps (L * t)]
      have h1 : eps * (L * t) ≤ 2 * (eps * (L * t)) :=
        le_mul_of_one_le_left (mul_nonneg heps.le (mul_nonneg hL.nonneg ht_nonneg)) one_le_two
      have h3 : (L * t) ^ 2 ≤ L ^ 2 * ∫ w, ‖w - x‖ ^ 2 ∂p := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left ht_sq (sq_nonneg L)
      have hmul : eps⁻¹ * (eps * (L * t)) ≤
          eps⁻¹ * (eps ^ 2 + L ^ 2 * ∫ w, ‖w - x‖ ^ 2 ∂p) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 heps.le)
      have hleft : eps⁻¹ * (eps * (L * t)) = L * t := by
        rw [← mul_assoc, inv_mul_cancel₀ heps.ne', one_mul]
      have hright : eps⁻¹ * (eps ^ 2 + L ^ 2 * ∫ w, ‖w - x‖ ^ 2 ∂p) =
          eps + (L ^ 2 * eps⁻¹) * ∫ w, ‖w - x‖ ^ 2 ∂p := by
        field_simp [heps.ne']
      linarith
    linarith
  have hne : ((fun p : Measure E ↦
      ‖∫ w, gradient F w ∂p‖ + (L ^ 2 * eps⁻¹) * ∫ w, ‖w - x‖ ^ 2 ∂p) ''
        {p | IsStationarityDist F x p}).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (isStationarityDist_dirac F x)⟩
  have hinf : ‖gradient F x‖ - eps ≤ regStationarityNorm F (L ^ 2 * eps⁻¹) x := by
    refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hle_p p hp
  rw [isRegStationary_iff] at hstat
  linarith

/-- First-order stationarity reduction under `H`-Lipschitz Hessian: for `0 ≤ eps`, any
`(H / 2, eps)`-relaxed stationary point satisfies `‖gradient F x‖ ≤ 2 * eps`. -/
theorem norm_grad_le_of_isRegStationary_of_hasLipschitzHessian [MeasurableSingletonClass E]
    {H eps : ℝ} {F : E → ℝ} {x : E} (hH : PaperLib.Optimization.HasLipschitzHessian H F)
    (heps : 0 ≤ eps) (hstat : IsRegStationary F (H / 2) eps x) :
    ‖gradient F x‖ ≤ 2 * eps := by
  have hle_p : ∀ p : Measure E, IsStationarityDist F x p →
      ‖gradient F x‖ ≤ ‖∫ w, gradient F w ∂p‖ + (H / 2) * ∫ w, ‖w - x‖ ^ 2 ∂p := by
    intro p hp
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have hwx_int : Integrable (fun w ↦ w - x) p := hp.integrable_id.sub (integrable_const x)
    have hhess_int : Integrable (fun w ↦ hessianOperator F x (w - x)) p :=
      (hessianOperator F x).integrable_comp hwx_int
    have hhess_eq : ∫ w, hessianOperator F x (w - x) ∂p = 0 := by
      rw [(hessianOperator F x).integral_comp_comm hwx_int,
        integral_sub (f := fun w ↦ w) (g := fun _ ↦ x) hp.integrable_id (integrable_const x),
        hp.integral_id_eq, integral_const, probReal_univ, one_smul, sub_self, map_zero]
    have hrem_int : Integrable
        (fun w ↦ gradient F w - gradient F x - hessianOperator F x (w - x)) p :=
      (hp.integrable_grad.sub (integrable_const _)).sub hhess_int
    have hgrad_eq : gradient F x = (∫ w, gradient F w ∂p) -
        ∫ w, (gradient F w - gradient F x - hessianOperator F x (w - x)) ∂p := by
      rw [integral_sub (f := fun w ↦ gradient F w - gradient F x)
          (g := fun w ↦ hessianOperator F x (w - x))
          (hp.integrable_grad.sub (integrable_const _)) hhess_int,
        integral_sub (f := gradient F) (g := fun _ ↦ gradient F x)
          hp.integrable_grad (integrable_const _),
        integral_const, probReal_univ, one_smul, hhess_eq, sub_zero]
      abel
    have hnorm1 : ‖gradient F x‖ ≤ ‖∫ w, gradient F w ∂p‖ +
        ∫ w, ‖gradient F w - gradient F x - hessianOperator F x (w - x)‖ ∂p := by
      have hsub := norm_sub_le (∫ w, gradient F w ∂p)
        (∫ w, (gradient F w - gradient F x - hessianOperator F x (w - x)) ∂p)
      have hint := norm_integral_le_integral_norm (μ := p)
        (fun w ↦ gradient F w - gradient F x - hessianOperator F x (w - x))
      rw [← hgrad_eq] at hsub
      linarith
    have hnorm2 : ∫ w, ‖gradient F w - gradient F x - hessianOperator F x (w - x)‖ ∂p ≤
        (H / 2) * ∫ w, ‖w - x‖ ^ 2 ∂p := by
      rw [← integral_const_mul]
      exact integral_mono hrem_int.norm (hp.integrable_norm_sq.const_mul (H / 2))
        fun w ↦ hH.norm_gradient_sub_sub_hessian_le x w
    linarith
  have hne : ((fun p : Measure E ↦
      ‖∫ w, gradient F w ∂p‖ + (H / 2) * ∫ w, ‖w - x‖ ^ 2 ∂p) ''
        {p | IsStationarityDist F x p}).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (isStationarityDist_dirac F x)⟩
  have hinf : ‖gradient F x‖ ≤ regStationarityNorm F (H / 2) x := by
    refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hle_p p hp
  rw [isRegStationary_iff] at hstat
  linarith

end Reductions

/-! ### 4. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for any `eps > 0`, the `1`-smooth quadratic
`F x = (1 / 2) * ‖x‖ ^ 2` at `x = (eps, 0) ≠ 0` is `(1 ^ 2 * eps⁻¹, eps)`-relaxed stationary
and satisfies `‖gradient F x‖ ≤ 2 * eps`. -/
theorem exists_isRegStationary_euclidean2 {eps : ℝ} (heps : 0 < eps) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      x ≠ 0 ∧ HasLipschitzGrad 1 F (gradient F) ∧
        IsRegStationary F (1 ^ 2 * eps⁻¹) eps x ∧ ‖gradient F x‖ ≤ 2 * eps := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![eps, 0]
  have hx_ne : x ≠ 0 := by
    intro h0
    have h00 : x 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h0
    simp [x] at h00
    linarith
  have hF_eq : F = fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2 := funext fun z ↦ by ring
  have hgrad_eq : gradient F = id := funext fun z ↦ by
    rw [hF_eq]
    exact PaperLib.Optimization.gradient_half_norm_sq z
  have hL : HasLipschitzGrad 1 F (gradient F) := by
    rw [hgrad_eq, hF_eq]
    exact hasLipschitzGrad_half_norm_sq
  have hx_norm : ‖x‖ = eps := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x, Real.sqrt_sq heps.le]
  have hstat : IsRegStationary F (1 ^ 2 * eps⁻¹) eps x := by
    rw [isRegStationary_iff]
    refine (regStationarityNorm_le_norm_grad (by positivity) x).trans ?_
    rw [hgrad_eq, id_eq, hx_norm]
  exact ⟨F, x, hx_ne, hL, hstat,
    norm_grad_le_of_isRegStationary_of_hasLipschitzGrad hL heps hstat⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: `F x = Real.sin (x 0)` has `1`-Lipschitz
gradient and is `(0, 1 / 4)`-relaxed stationary at `0` (witnessed by `(1 / 2)(δ_{(π/2, 0)} +
δ_{(-π/2, 0)})`), yet `‖gradient F 0‖ = 1 > 2 * (1 / 4)`. -/
theorem exists_isRegStationary_zero_lam_norm_grad_gt :
    ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasLipschitzGrad 1 F (gradient F) ∧
      IsRegStationary F 0 (1 / 4) 0 ∧
      ‖gradient F 0‖ = 1 ∧ 2 * (1 / 4 : ℝ) < ‖gradient F 0‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [e₀]
  have he₀_inner (z : EuclideanSpace ℝ (Fin 2)) : ⟪e₀, z⟫ = z 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hF_fderiv (z : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0))
        (innerSL ℝ (Real.cos (z 0) • e₀)) z := by
    have hcoord :
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (innerSL ℝ e₀) z := by
      rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) = ⇑(innerSL ℝ e₀) from
        funext fun w ↦ (he₀_inner w).symm]
      exact (innerSL ℝ e₀).hasFDerivAt
    have hcomp := (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt z hcoord
    rw [map_smul (innerSL ℝ) (Real.cos (z 0)) e₀]
    exact hcomp
  have hgrad (z : EuclideanSpace ℝ (Fin 2)) :
      gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) z =
        Real.cos (z 0) • e₀ :=
    (hasGradientAt_iff_hasFDerivAt.2
      ((hF_fderiv z).congr_fderiv (by ext v; simp))).gradient
  have hL : HasLipschitzGrad 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0))
      (gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0))) := by
    refine ⟨zero_le_one, fun z ↦ ?_, fun u v ↦ ?_⟩
    · rw [hgrad z]; exact hF_fderiv z
    · rw [hgrad u, hgrad v, ← sub_smul, norm_smul, he₀_norm, mul_one, one_mul, Real.norm_eq_abs]
      have hcoord : |u 0 - v 0| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
      exact (Real.abs_cos_sub_cos_le (u 0) (v 0)).trans hcoord
  have hgrad0 : ‖gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) 0‖ = 1 := by
    rw [hgrad 0]
    simp [he₀_norm]
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![Real.pi / 2, 0], WithLp.toLp 2 ![-(Real.pi / 2), 0]]
  have hstat : IsRegStationary (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) 0 (1 / 4) 0 := by
    rw [isRegStationary_iff]
    have hle := regStationarityNorm_le_of_finset_weights
      (F := fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0))
      (x := (0 : EuclideanSpace ℝ (Fin 2)))
      le_rfl Finset.univ q y (fun i _ ↦ by fin_cases i <;> norm_num [q])
      (by rw [Fin.sum_univ_two]; norm_num [q])
      (by
        rw [Fin.sum_univ_two]
        ext j
        fin_cases j <;> simp [q, y])
    have hsum_zero :
        (∑ i : Fin 2,
          q i • gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) (y i)) = 0 := by
      rw [Fin.sum_univ_two]
      have hy0 : gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) (y 0) = 0 := by
        rw [hgrad (y 0)]
        simp [y, Real.cos_pi_div_two]
      have hy1 : gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) (y 1) = 0 := by
        rw [hgrad (y 1)]
        simp [y, Real.cos_neg, Real.cos_pi_div_two]
      simp [hy0, hy1]
    rw [hsum_zero, norm_zero, zero_mul, add_zero] at hle
    linarith
  exact ⟨fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0), hL, hstat, hgrad0, by linarith⟩

end Witnesses

end NonsmoothOptimization

end
