/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolyharmonicParabolic.KernelEvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Mild Existence for Semilinear Polyharmonic Parabolic Equations

Develops the Banach fixed-point (Picard contraction) construction for local-in-time mild solutions
of the semilinear polyharmonic Cauchy problem
$$
  \partial_t u + (-\Delta)^m u = f(u), \qquad u(x, 0) = u_0(x),
$$
on a finite-dimensional real inner product space `E`, for locally Lipschitz nonlinearities
`f : ℝ → ℝ` and bounded uniformly continuous initial data `u₀ : E → ℝ`, under standard Lean axioms.

## Main definitions

* `PaperLib.PolyharmonicParabolic.localMildRadius`: the quantitative `L^∞` ball radius
  `(‖K_{m,1}‖_{L¹} + 1) (max B 0 + 1)` depending only on `(E, m, B)`.
* `PaperLib.PolyharmonicParabolic.localMildHorizon`: the positive local existence horizon
  depending only on `(E, m, f, B)` and independent of higher spatial derivatives of `u₀`.

## Main results

* `PaperLib.PolyharmonicParabolic.localMildRadius_pos`: strict positivity of `localMildRadius`.
* `PaperLib.PolyharmonicParabolic.localMildHorizon_pos`: strict positivity of `localMildHorizon`.
* `PaperLib.PolyharmonicParabolic.exists_local_mildPolyharmonicSol`: local existence on
  `E × [0, δ]` of a bounded, jointly continuous, spatially uniformly continuous mild solution to
  the Duhamel integral equation.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapters 4 and 7.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Metric
open scoped BoundedContinuousFunction ContDiff NNReal Topology

/-! ### 1. Quantitative Local Existence Radius and Horizon -/

section RadiusAndHorizon

private noncomputable def localLipConstOn (f : ℝ → ℝ) (R : ℝ) : ℝ := by
  classical
  exact if h : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b| then
    Classical.choose h
  else 0

/-- Quantitative `L^∞` ball radius `(‖K_{m,1}‖_{L¹} + 1) * (max B 0 + 1)` used in the Picard
contraction argument, depending only on `(E, m, B)`. -/
def localMildRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (hm : 1 ≤ m)
    (B : ℝ) : ℝ :=
  ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) + 1) * (max B 0 + 1)

/-- Definitional formula for `localMildRadius`. -/
theorem localMildRadius_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (hm : 1 ≤ m)
    (B : ℝ) :
    localMildRadius E m hm B =
      ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) + 1) * (max B 0 + 1) := by
  rfl

/-- Quantitative local existence time horizon `δ > 0` for the semilinear polyharmonic heat
equation, depending only on `(E, m, f, B)` and not on spatial derivatives of the initial datum. -/
def localMildHorizon (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (B : ℝ) : ℝ :=
  let R := localMildRadius E m hm B
  let Cm := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  let L := localLipConstOn f R
  let M := |f 0| + L * R
  min (1 / (2 * (Cm * L + 1))) (1 / (Cm * M + 1))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma localLipConstOn_nonneg (f : ℝ → ℝ) (R : ℝ) : 0 ≤ localLipConstOn f R := by
  unfold localLipConstOn
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

private lemma localLipConstOn_spec {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ localLipConstOn f R * |a - b| := by
  have hex := hf R hR
  unfold localLipConstOn
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).2

private lemma continuous_of_locallyLipschitz {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨L, hL, hLip⟩ := hf (|x| + 1) (by positivity)
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : |y - x| < 1 := hy.trans_le (min_le_left _ _)
  have hy2 : |y - x| < ε / (L + 1) := hy.trans_le (min_le_right _ _)
  have hax : |x| ≤ |x| + 1 := le_add_of_nonneg_right zero_le_one
  have hay : |y| ≤ |x| + 1 := by
    calc |y| = |(y - x) + x| := by ring_nf
      _ ≤ |y - x| + |x| := abs_add_le _ _
      _ ≤ 1 + |x| := add_le_add hy1.le le_rfl
      _ = |x| + 1 := add_comm _ _
  calc |f y - f x| ≤ L * |y - x| := hLip y x hay hax
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy2.le hL
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < L + 1)]
      nlinarith

/-- The Picard ball radius `localMildRadius E m hm B` is strictly positive. -/
theorem localMildRadius_pos {m : ℕ} (hm : 1 ≤ m) (B : ℝ) :
    0 < localMildRadius E m hm B := by
  rw [localMildRadius_def]
  have hCm : 1 ≤ ∫ z : E, |polyharmonicKernel E hm zero_lt_one z| :=
    one_le_integral_abs_polyharmonicKernel hm zero_lt_one
  positivity

/-- The local existence horizon `localMildHorizon E m hm f B` is strictly positive. -/
theorem localMildHorizon_pos {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (B : ℝ) :
    0 < localMildHorizon E m hm f B := by
  unfold localMildHorizon
  dsimp only
  have hL : 0 ≤ localLipConstOn f (localMildRadius E m hm B) :=
    localLipConstOn_nonneg f _
  have hR : 0 ≤ localMildRadius E m hm B := (localMildRadius_pos hm B).le
  exact lt_min (by positivity) (by positivity)

private lemma localMildHorizon_mul_lip_le {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (B : ℝ) :
    localMildHorizon E m hm f B * (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) *
      localLipConstOn f (localMildRadius E m hm B) ≤ 1 / 2 := by
  set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  set L : ℝ := localLipConstOn f (localMildRadius E m hm B)
  have hCm : 0 ≤ Cm := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  have hL : 0 ≤ L := localLipConstOn_nonneg f _
  have hδ : localMildHorizon E m hm f B ≤ 1 / (2 * (Cm * L + 1)) := min_le_left _ _
  calc localMildHorizon E m hm f B * Cm * L
      = localMildHorizon E m hm f B * (Cm * L) := mul_assoc _ _ _
    _ ≤ (1 / (2 * (Cm * L + 1))) * (Cm * L) :=
        mul_le_mul_of_nonneg_right hδ (mul_nonneg hCm hL)
    _ ≤ (1 / (2 * (Cm * L + 1))) * (Cm * L + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = 1 / 2 := by
        field_simp

private lemma linear_plus_duhamel_le_localMildRadius {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (B : ℝ) :
    (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * max B 0 +
      localMildHorizon E m hm f B * (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) *
        (|f 0| + localLipConstOn f (localMildRadius E m hm B) * localMildRadius E m hm B) ≤
      localMildRadius E m hm B := by
  set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  set R : ℝ := localMildRadius E m hm B
  set L : ℝ := localLipConstOn f R
  set M : ℝ := |f 0| + L * R
  have hCm1 : 1 ≤ Cm := one_le_integral_abs_polyharmonicKernel hm zero_lt_one
  have hCm0 : 0 ≤ Cm := zero_le_one.trans hCm1
  have hM0 : 0 ≤ M := by
    have hL : 0 ≤ L := localLipConstOn_nonneg f R
    have hR : 0 ≤ R := (localMildRadius_pos hm B).le
    positivity
  have hδ : localMildHorizon E m hm f B ≤ 1 / (Cm * M + 1) := min_le_right _ _
  have hduhamel : localMildHorizon E m hm f B * Cm * M ≤ 1 := by
    calc localMildHorizon E m hm f B * Cm * M
        = localMildHorizon E m hm f B * (Cm * M) := mul_assoc _ _ _
      _ ≤ (1 / (Cm * M + 1)) * (Cm * M) :=
          mul_le_mul_of_nonneg_right hδ (mul_nonneg hCm0 hM0)
      _ ≤ (1 / (Cm * M + 1)) * (Cm * M + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 1 := by
          field_simp
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hR_eq : R = (Cm + 1) * (max B 0 + 1) := localMildRadius_def E m hm B
  rw [hR_eq]
  nlinarith

end RadiusAndHorizon

/-! ### 2. Linear Evolution Curve in `BoundedContinuousFunction` -/

section LinearCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def linearFlowAt {m : ℕ} (hm : 1 ≤ m) {B : ℝ} {u₀ : E → ℝ}
    (hu₀_bd : ∀ x : E, |u₀ x| ≤ B) (hu₀_uc : UniformContinuous u₀) {δ : ℝ}
    (t : Set.Icc (0 : ℝ) δ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ polyharmonicFlow m hm u₀ t.1 x)
    ((continuousOn_polyharmonicFlow hm hu₀_bd hu₀_uc).comp_continuous
      (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, t.2.1⟩)
    ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * B)
    (fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_polyharmonicFlow_le hm hu₀_bd t.2.1 x)

private noncomputable def linearFlowCurve {m : ℕ} (hm : 1 ≤ m) {B : ℝ} {u₀ : E → ℝ}
    (hu₀_bd : ∀ x : E, |u₀ x| ≤ B) (hu₀_uc : UniformContinuous u₀) {δ : ℝ} :
    Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ) :=
  let Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  let C : ℝ := Cm * max B 0
  have hB0 : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_bd 0)
  have hcont : Continuous (linearFlowAt hm hu₀_bd hu₀_uc (δ := δ)) := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨η, hη_pos, hη⟩ :=
      uniformContinuousOn_polyharmonicFlow_time hm hu₀_bd hu₀_uc t₀.1 t₀.2.1 (ε / 2)
        (half_pos hε)
    refine ⟨η, hη_pos, fun t ht ↦ ?_⟩
    have hdt : |t.1 - t₀.1| < η := by
      rw [← Real.dist_eq]
      exact ht
    have hle : dist (linearFlowAt hm hu₀_bd hu₀_uc t) (linearFlowAt hm hu₀_bd hu₀_uc t₀) ≤
        ε / 2 := by
      refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x ↦ ?_
      rw [Real.dist_eq]
      exact (hη t.1 t.2.1 hdt x).le
    exact hle.trans_lt (half_lt_self hε)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (linearFlowAt hm hu₀_bd hu₀_uc) hcont C fun t ↦ by
      have hC0 : 0 ≤ C :=
        mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) (le_max_right B 0)
      rw [BoundedContinuousFunction.norm_le hC0]
      intro x
      dsimp only [C, Cm, linearFlowAt, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [Real.norm_eq_abs, max_eq_left hB0]
      exact abs_polyharmonicFlow_le hm hu₀_bd t.2.1 x

private lemma linearFlowCurve_apply {m : ℕ} (hm : 1 ≤ m) {B : ℝ} {u₀ : E → ℝ}
    (hu₀_bd : ∀ x : E, |u₀ x| ≤ B) (hu₀_uc : UniformContinuous u₀) {δ : ℝ}
    (t : Set.Icc (0 : ℝ) δ) (x : E) :
    linearFlowCurve hm hu₀_bd hu₀_uc t x = polyharmonicFlow m hm u₀ t.1 x := by
  dsimp only [linearFlowCurve, linearFlowAt]
  rfl

private lemma norm_linearFlowCurve_le {m : ℕ} (hm : 1 ≤ m) {B : ℝ} {u₀ : E → ℝ}
    (hu₀_bd : ∀ x : E, |u₀ x| ≤ B) (hu₀_uc : UniformContinuous u₀) {δ : ℝ} :
    ‖linearFlowCurve hm hu₀_bd hu₀_uc (δ := δ)‖ ≤
      (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * max B 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_bd 0)
  have hC : 0 ≤ (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * max B 0 :=
    mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) (le_max_right B 0)
  rw [BoundedContinuousFunction.norm_le hC]
  intro t
  rw [BoundedContinuousFunction.norm_le hC]
  intro x
  rw [Real.norm_eq_abs, linearFlowCurve_apply, max_eq_left hB0]
  exact abs_polyharmonicFlow_le hm hu₀_bd t.2.1 x

end LinearCurve

/-! ### 3. Duhamel Integral Operator -/

section DuhamelOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def duhamelInput {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ)
    (v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)) (s : ℝ) (y : E) : ℝ :=
  f (v (Set.projIcc 0 δ hδ s) y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_duhamelInput {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)) :
    Continuous (Function.uncurry (duhamelInput hδ f v)) := by
  have hproj : Continuous (Set.projIcc 0 δ hδ) := (LipschitzWith.projIcc hδ).continuous
  have hv_comp : Continuous (fun p : ℝ × E ↦ (v (Set.projIcc 0 δ hδ p.1), p.2)) :=
    (v.continuous.comp hproj).prodMap continuous_id
  have heval : Continuous (fun q : (E →ᵇ ℝ) × E ↦ q.1 q.2) := continuous_eval
  exact hf_cont.comp (heval.comp hv_comp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_duhamelInput_le {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    (v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s y, |duhamelInput hδ f v s y| ≤ M := by
  obtain ⟨L, hL, hLip⟩ := hf ‖v‖ (norm_nonneg v)
  refine ⟨|f 0| + L * ‖v‖, by positivity, fun s y ↦ ?_⟩
  have hv_le : |v (Set.projIcc 0 δ hδ s) y| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ y).trans
      (BoundedContinuousFunction.norm_coe_le_norm v _)
  have hdiff : |f (v (Set.projIcc 0 δ hδ s) y) - f 0| ≤ L * ‖v‖ := by
    calc |f (v (Set.projIcc 0 δ hδ s) y) - f 0|
        ≤ L * |v (Set.projIcc 0 δ hδ s) y - 0| :=
          hLip _ 0 hv_le (by simp [norm_nonneg])
      _ = L * |v (Set.projIcc 0 δ hδ s) y| := by simp
      _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_left hv_le hL
  calc |duhamelInput hδ f v s y|
      = |f 0 + (f (v (Set.projIcc 0 δ hδ s) y) - f 0)| := by
          dsimp [duhamelInput]
          ring_nf
    _ ≤ |f 0| + |f (v (Set.projIcc 0 δ hδ s) y) - f 0| := abs_add_le _ _
    _ ≤ |f 0| + L * ‖v‖ := by linarith

private lemma polyharmonicFlow_eq_rescaled {m : ℕ} (hm : 1 ≤ m) (g : E → ℝ) {t s : ℝ}
    (hst : s ≤ t) (x : E) :
    polyharmonicFlow m hm g (t - s) x =
      ∫ z : E, polyharmonicKernel E hm zero_lt_one z *
        g (x - (max (t - s) 0) ^ (1 / (2 * m : ℝ)) • z) := by
  rcases hst.eq_or_lt with rfl | hlt
  · have hm0 : (1 / (2 * m : ℝ)) ≠ 0 := by positivity
    simp only [sub_self, max_self, Real.zero_rpow hm0, zero_smul, sub_zero,
      polyharmonicFlow_zero, MeasureTheory.integral_mul_const,
      integral_polyharmonicKernel hm zero_lt_one, one_mul]
  · have hτ : 0 < t - s := sub_pos.mpr hlt
    set r : ℝ := (t - s) ^ (1 / (2 * m : ℝ))
    have hr : 0 < r := Real.rpow_pos_of_pos hτ _
    rw [polyharmonicFlow_of_pos hm g hτ x, schwartzConv_eq_integral_sub]
    have hmax : max (t - s) 0 = t - s := max_eq_left hτ.le
    rw [hmax]
    let H : E → ℝ := fun z ↦ polyharmonicKernel E hm zero_lt_one z * g (x - r • z)
    have hH : (fun y : E ↦ H (r⁻¹ • y)) =
        fun y : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • y) * g (x - y) := by
      ext y
      simp [H, smul_inv_smul₀ hr.ne']
    have hint := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) H hr.le
    rw [hH] at hint
    have hmul :
        (fun y : E ↦ polyharmonicKernel E hm hτ y * g (x - y)) =
          fun y : E ↦ (r ^ Module.finrank ℝ E)⁻¹ *
            (polyharmonicKernel E hm zero_lt_one (r⁻¹ • y) * g (x - y)) := by
      ext y
      rw [polyharmonicKernel_scaling hm hτ y, Real.rpow_neg hr.le, Real.rpow_natCast]
      ring
    rw [hmul, MeasureTheory.integral_const_mul, hint, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

private lemma continuous_rescaledDuhamel {m : ℕ} (hm : 1 ≤ m) {g : ℝ → E → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) {M : ℝ} (hM : ∀ s y, |g s y| ≤ M) :
    Continuous (fun p : ℝ × ℝ × E ↦
      ∫ z : E, polyharmonicKernel E hm zero_lt_one z *
        g p.2.1 (p.2.2 - (max (p.1 - p.2.1) 0) ^ (1 / (2 * m : ℝ)) • z)) := by
  have hker_int : Integrable (fun z : E ↦ |polyharmonicKernel E hm zero_lt_one z| * M) volume :=
    (polyharmonicKernel E hm zero_lt_one).integrable.abs.mul_const M
  refine MeasureTheory.continuous_of_dominated
    (F := fun p : ℝ × ℝ × E ↦ fun z : E ↦
      polyharmonicKernel E hm zero_lt_one z *
        g p.2.1 (p.2.2 - (max (p.1 - p.2.1) 0) ^ (1 / (2 * m : ℝ)) • z))
    (bound := fun z : E ↦ |polyharmonicKernel E hm zero_lt_one z| * M)
    ?_ ?_ hker_int ?_
  · intro p
    have hr : Continuous (fun z : E ↦
        p.2.2 - (max (p.1 - p.2.1) 0) ^ (1 / (2 * m : ℝ)) • z) :=
      continuous_const.sub (continuous_const.smul continuous_id)
    exact ((polyharmonicKernel E hm zero_lt_one).continuous.mul
      (hg_cont.comp (continuous_const.prodMk hr))).aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM p.2.1 _) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    have hmax : Continuous (fun p : ℝ × ℝ × E ↦ max (p.1 - p.2.1) 0) :=
      (continuous_fst.sub (continuous_fst.comp continuous_snd)).max continuous_const
    have hrpow : Continuous (fun p : ℝ × ℝ × E ↦
        (max (p.1 - p.2.1) 0) ^ (1 / (2 * m : ℝ))) :=
      hmax.rpow_const fun _ ↦ Or.inr (by positivity)
    have harg : Continuous (fun p : ℝ × ℝ × E ↦
        (p.2.1, p.2.2 - (max (p.1 - p.2.1) 0) ^ (1 / (2 * m : ℝ)) • z)) :=
      (continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub (hrpow.smul continuous_const))
    exact continuous_const.mul (hg_cont.comp harg)

private lemma intervalIntegrable_duhamel {m : ℕ} (hm : 1 ≤ m) {g : ℝ → E → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) {M : ℝ} (hM : ∀ s y, |g s y| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    IntervalIntegrable (fun s : ℝ ↦ polyharmonicFlow m hm (g s) (t - s) x) volume 0 t := by
  let H : ℝ → ℝ := fun s ↦
    ∫ z : E, polyharmonicKernel E hm zero_lt_one z *
      g s (x - (max (t - s) 0) ^ (1 / (2 * m : ℝ)) • z)
  have hH_cont : Continuous H :=
    (continuous_rescaledDuhamel hm hg_cont hM).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hcongr : ContinuousOn (fun s : ℝ ↦ polyharmonicFlow m hm (g s) (t - s) x)
      (Set.Icc 0 t) :=
    hH_cont.continuousOn.congr fun s hs ↦ polyharmonicFlow_eq_rescaled hm (g s) hs.2 x
  exact hcongr.intervalIntegrable_of_Icc ht

private lemma abs_duhamel_integral_le {m : ℕ} (hm : 1 ≤ m) {g : ℝ → E → ℝ}
    {M : ℝ} (hM : ∀ s y, |g s y| ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    |∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (g s) (t - s) x| ≤
      t * ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M) := by
  have hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖polyharmonicFlow m hm (g s) (t - s) x‖ ≤
        (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    rw [Real.norm_eq_abs]
    exact abs_polyharmonicFlow_le hm (hM s) (sub_nonneg.mpr hs.2) x
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, mul_comm] at hle
  exact hle

private lemma continuous_duhamel_space {m : ℕ} (hm : 1 ≤ m) {g : ℝ → E → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) {M : ℝ} (hM : ∀ s y, |g s y| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x : E ↦ ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (g s) (t - s) x) := by
  let Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    exact ⟨by simp⟩
  have hrescaled := continuous_rescaledDuhamel hm hg_cont hM
  have heq : (fun x : E ↦ ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (g s) (t - s) x) =
      fun x : E ↦ ∫ s : ℝ, polyharmonicFlow m hm (g s) (t - s) x ∂μ := by
    ext x
    exact intervalIntegral.integral_of_le ht
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (F := fun x : E ↦ fun s : ℝ ↦ polyharmonicFlow m hm (g s) (t - s) x)
    (bound := fun _ : ℝ ↦ Cm * M) ?_ ?_ (integrable_const (Cm * M)) ?_
  · intro x
    have hcont_s : ContinuousOn (fun s : ℝ ↦ polyharmonicFlow m hm (g s) (t - s) x)
        (Set.Icc 0 t) := by
      have hH : Continuous (fun s : ℝ ↦
          ∫ z : E, polyharmonicKernel E hm zero_lt_one z *
            g s (x - (max (t - s) 0) ^ (1 / (2 * m : ℝ)) • z)) :=
        hrescaled.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      exact hH.continuousOn.congr fun s hs ↦ polyharmonicFlow_eq_rescaled hm (g s) hs.2 x
    exact (hcont_s.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro x
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_polyharmonicFlow_le hm (hM s) (sub_nonneg.mpr hs.2) x
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hH : Continuous (fun x : E ↦
        ∫ z : E, polyharmonicKernel E hm zero_lt_one z *
          g s (x - (max (t - s) 0) ^ (1 / (2 * m : ℝ)) • z)) :=
      hrescaled.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact hH.congr fun x ↦ (polyharmonicFlow_eq_rescaled hm (g s) hs.2 x).symm

private noncomputable def duhamelAt {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    (v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)) (t : Set.Icc (0 : ℝ) δ) : E →ᵇ ℝ :=
  let g := duhamelInput hδ f v
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_duhamelInput hδ (continuous_of_locallyLipschitz hf) v
  let M : ℝ := Classical.choose (abs_duhamelInput_le hδ hf v)
  have hM : 0 ≤ M ∧ ∀ s y, |g s y| ≤ M := Classical.choose_spec (abs_duhamelInput_le hδ hf v)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E ↦ ∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (g s) (t.1 - s) x)
    (continuous_duhamel_space hm hg_cont hM.2 t.2.1)
    (δ * ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M))
    (fun x ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_duhamel_integral_le hm hM.2 t.2.1 x).trans ?_
      have hCm : 0 ≤ (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M :=
        mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) hM.1
      exact mul_le_mul_of_nonneg_right t.2.2 hCm)

private lemma abs_duhamel_time_diff_split {m : ℕ} (hm : 1 ≤ m) {g : ℝ → E → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) {M : ℝ} (hM : ∀ s y, |g s y| ≤ M)
    {t₁ t₂ η : ℝ} (hη : 0 < η) (hη_lt : η < t₁) (ht₁₂ : t₁ ≤ t₂) (x : E) :
    |(∫ s in (0 : ℝ)..t₂, polyharmonicFlow m hm (g s) (t₂ - s) x) -
        (∫ s in (0 : ℝ)..t₁, polyharmonicFlow m hm (g s) (t₁ - s) x)| ≤
      (t₁ - η) * (M * (∫ z : E, |(-1 : ℝ) ^ m *
          InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|) *
        ((t₂ - t₁) / η)) +
      η * (2 * ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M)) +
      (t₂ - t₁) * ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0 0)).trans (hM 0 0)
  have ht₁_pos : 0 < t₁ := hη.trans hη_lt
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le ht₁₂
  have h0_sub : 0 ≤ t₁ - η := sub_nonneg.mpr hη_lt.le
  let G₂ : ℝ → ℝ := fun s ↦ polyharmonicFlow m hm (g s) (t₂ - s) x
  let G₁ : ℝ → ℝ := fun s ↦ polyharmonicFlow m hm (g s) (t₁ - s) x
  have hI₂_all := intervalIntegrable_duhamel hm hg_cont hM ht₂_pos.le x
  have hI₁_all := intervalIntegrable_duhamel hm hg_cont hM ht₁_pos.le x
  have hI₂_0t : IntervalIntegrable G₂ volume 0 (t₁ - η) :=
    hI₂_all.mono_set (by
      rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le ht₂_pos.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hI₂_ηt₁ : IntervalIntegrable G₂ volume (t₁ - η) t₁ :=
    hI₂_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith : t₁ - η ≤ t₁), Set.uIcc_of_le ht₂_pos.le]
      exact Set.Icc_subset_Icc h0_sub ht₁₂)
  have hI₂_t₁t₂ : IntervalIntegrable G₂ volume t₁ t₂ :=
    hI₂_all.mono_set (by
      rw [Set.uIcc_of_le ht₁₂, Set.uIcc_of_le ht₂_pos.le]
      exact Set.Icc_subset_Icc ht₁_pos.le le_rfl)
  have hI₂_0t₁ : IntervalIntegrable G₂ volume 0 t₁ :=
    hI₂_all.mono_set (by
      rw [Set.uIcc_of_le ht₁_pos.le, Set.uIcc_of_le ht₂_pos.le]
      exact Set.Icc_subset_Icc le_rfl ht₁₂)
  have hI₁_0t : IntervalIntegrable G₁ volume 0 (t₁ - η) :=
    hI₁_all.mono_set (by
      rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le ht₁_pos.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hI₁_ηt₁ : IntervalIntegrable G₁ volume (t₁ - η) t₁ :=
    hI₁_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith : t₁ - η ≤ t₁), Set.uIcc_of_le ht₁_pos.le]
      exact Set.Icc_subset_Icc h0_sub le_rfl)
  have hsplit₂ : ∫ s in (0 : ℝ)..t₂, G₂ s =
      (∫ s in (0 : ℝ)..(t₁ - η), G₂ s) + (∫ s in (t₁ - η)..t₁, G₂ s) +
        (∫ s in t₁..t₂, G₂ s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI₂_0t hI₂_ηt₁,
      intervalIntegral.integral_add_adjacent_intervals hI₂_0t₁ hI₂_t₁t₂]
  have hsplit₁ : ∫ s in (0 : ℝ)..t₁, G₁ s =
      (∫ s in (0 : ℝ)..(t₁ - η), G₁ s) + (∫ s in (t₁ - η)..t₁, G₁ s) :=
    (intervalIntegral.integral_add_adjacent_intervals hI₁_0t hI₁_ηt₁).symm
  have hdiff_eq : (∫ s in (0 : ℝ)..t₂, G₂ s) - (∫ s in (0 : ℝ)..t₁, G₁ s) =
      (∫ s in (0 : ℝ)..(t₁ - η), (G₂ s - G₁ s)) +
        (∫ s in (t₁ - η)..t₁, (G₂ s - G₁ s)) +
        (∫ s in t₁..t₂, G₂ s) := by
    rw [hsplit₂, hsplit₁, intervalIntegral.integral_sub hI₂_0t hI₁_0t,
      intervalIntegral.integral_sub hI₂_ηt₁ hI₁_ηt₁]
    ring
  rw [hdiff_eq]
  set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  set CΔ : ℝ := ∫ z : E, |(-1 : ℝ) ^ m *
    InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|
  have hCΔ0 : 0 ≤ CΔ := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  have hpiece1 : |∫ s in (0 : ℝ)..(t₁ - η), (G₂ s - G₁ s)| ≤
      (t₁ - η) * (M * CΔ * ((t₂ - t₁) / η)) := by
    have hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) (t₁ - η),
        ‖G₂ s - G₁ s‖ ≤ M * CΔ * ((t₂ - t₁) / η) := by
      intro s hs
      rw [Set.uIoc_of_le h0_sub] at hs
      rw [Real.norm_eq_abs]
      have hs_gap : η ≤ t₁ - s := by linarith [hs.2]
      have hts₁ : 0 < t₁ - s := hη.trans_le hs_gap
      have hts₁₂ : t₁ - s ≤ t₂ - s := by linarith
      have hgs : AEStronglyMeasurable (g s) volume :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hlog_bound := abs_polyharmonicFlow_sub_le_log hm hgs (hM s) hts₁ hts₁₂ x
      have hlog_le : Real.log ((t₂ - s) / (t₁ - s)) ≤ (t₂ - t₁) / η := by
        have hratio_pos : 0 < (t₂ - s) / (t₁ - s) := div_pos (hts₁.trans_le hts₁₂) hts₁
        calc Real.log ((t₂ - s) / (t₁ - s))
            ≤ (t₂ - s) / (t₁ - s) - 1 := Real.log_le_sub_one_of_pos hratio_pos
          _ = (t₂ - t₁) / (t₁ - s) := by
              field_simp [hts₁.ne']
              ring
          _ ≤ (t₂ - t₁) / η :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr ht₁₂) hη hs_gap
      calc |G₂ s - G₁ s| ≤ M * CΔ * Real.log ((t₂ - s) / (t₁ - s)) := hlog_bound
        _ ≤ M * CΔ * ((t₂ - t₁) / η) :=
            mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hM0 hCΔ0)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0_sub, mul_comm] at hle
    exact hle
  have hpiece2 : |∫ s in (t₁ - η)..t₁, (G₂ s - G₁ s)| ≤ η * (2 * (Cm * M)) := by
    have hnorm : ∀ s ∈ Set.uIoc (t₁ - η) t₁, ‖G₂ s - G₁ s‖ ≤ 2 * (Cm * M) := by
      intro s hs
      rw [Set.uIoc_of_le (by linarith : t₁ - η ≤ t₁)] at hs
      rw [Real.norm_eq_abs]
      have h1 : |G₁ s| ≤ Cm * M := abs_polyharmonicFlow_le hm (hM s) (sub_nonneg.mpr hs.2) x
      have h2 : |G₂ s| ≤ Cm * M :=
        abs_polyharmonicFlow_le hm (hM s) (sub_nonneg.mpr (hs.2.trans ht₁₂)) x
      have htri := abs_sub_le (G₂ s) 0 (G₁ s)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, show t₁ - (t₁ - η) = η by ring, abs_of_pos hη, mul_comm] at hle
    exact hle
  have hpiece3 : |∫ s in t₁..t₂, G₂ s| ≤ (t₂ - t₁) * (Cm * M) := by
    have hnorm : ∀ s ∈ Set.uIoc t₁ t₂, ‖G₂ s‖ ≤ Cm * M := by
      intro s hs
      rw [Set.uIoc_of_le ht₁₂] at hs
      rw [Real.norm_eq_abs]
      exact abs_polyharmonicFlow_le hm (hM s) (sub_nonneg.mpr hs.2) x
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂), mul_comm] at hle
    exact hle
  have htri1 := abs_add_le
    ((∫ s in (0 : ℝ)..(t₁ - η), (G₂ s - G₁ s)) + (∫ s in (t₁ - η)..t₁, (G₂ s - G₁ s)))
    (∫ s in t₁..t₂, G₂ s)
  have htri2 := abs_add_le
    (∫ s in (0 : ℝ)..(t₁ - η), (G₂ s - G₁ s))
    (∫ s in (t₁ - η)..t₁, (G₂ s - G₁ s))
  linarith

private noncomputable def duhamelCurve {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    (v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)) : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ) :=
  let g := duhamelInput hδ f v
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_duhamelInput hδ (continuous_of_locallyLipschitz hf) v
  let M : ℝ := Classical.choose (abs_duhamelInput_le hδ hf v)
  have hM : 0 ≤ M ∧ ∀ s y, |g s y| ≤ M := Classical.choose_spec (abs_duhamelInput_le hδ hf v)
  have hM0 : 0 ≤ M := hM.1
  let Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  let CΔ : ℝ := ∫ z : E, |(-1 : ℝ) ^ m *
    InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|
  have hCm0 : 0 ≤ Cm := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  have hCΔ0 : 0 ≤ CΔ := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  have hcont : Continuous (duhamelAt hm hδ hf v) := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    rcases t₀.2.1.eq_or_lt with ht₀_zero | ht₀_pos
    · refine ⟨ε / (2 * (Cm * M + 1)), by positivity, fun t ht ↦ ?_⟩
      have hdt : t.1 < ε / (2 * (Cm * M + 1)) := by
        simpa [Subtype.dist_eq, Real.dist_eq, ← ht₀_zero, abs_of_nonneg t.2.1] using ht
      have hle : dist (duhamelAt hm hδ hf v t) (duhamelAt hm hδ hf v t₀) ≤ ε / 2 := by
        refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x ↦ ?_
        rw [Real.dist_eq]
        change |(∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (g s) (t.1 - s) x) -
            (∫ s in (0 : ℝ)..t₀.1, polyharmonicFlow m hm (g s) (t₀.1 - s) x)| ≤ ε / 2
        rw [← ht₀_zero, intervalIntegral.integral_same, sub_zero]
        calc |∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (g s) (t.1 - s) x|
            ≤ t.1 * (Cm * M) := abs_duhamel_integral_le hm hM.2 t.2.1 x
          _ ≤ (ε / (2 * (Cm * M + 1))) * (Cm * M) :=
              mul_le_mul_of_nonneg_right hdt.le (mul_nonneg hCm0 hM0)
          _ ≤ ε / 2 := by
              have hpos : (0 : ℝ) < 2 * (Cm * M + 1) := by positivity
              rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
              nlinarith [mul_nonneg hCm0 hM0]
      exact hle.trans_lt (half_lt_self hε)
    · set η : ℝ := min (t₀.1 / 4) (ε / (8 * (Cm * M + 1)))
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      set ρ : ℝ := min (t₀.1 / 2) (min (ε / (8 * (Cm * M + 1)))
        (ε * η / (8 * (δ * M * CΔ + 1))))
      have hρ_pos : 0 < ρ :=
        lt_min (half_pos ht₀_pos) (lt_min (by positivity) (by positivity))
      refine ⟨ρ, hρ_pos, fun t ht ↦ ?_⟩
      have hdt : |t.1 - t₀.1| < ρ := by
        rw [← Real.dist_eq]
        exact ht
      have hdt1 : |t.1 - t₀.1| < t₀.1 / 2 := hdt.trans_le (min_le_left _ _)
      have hdt2 : |t.1 - t₀.1| < ε / (8 * (Cm * M + 1)) :=
        hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hdt3 : |t.1 - t₀.1| < ε * η / (8 * (δ * M * CΔ + 1)) :=
        hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have ht_gt : t₀.1 / 2 < t.1 := by linarith [(abs_sub_lt_iff.mp hdt1).2]
      set t₁ : ℝ := min t.1 t₀.1
      set t₂ : ℝ := max t.1 t₀.1
      have ht₁_ge : t₀.1 / 2 ≤ t₁ := le_min ht_gt.le (by linarith)
      have hη_lt : η < t₁ := (min_le_left _ _).trans_lt (by linarith)
      have ht₁₂ : t₁ ≤ t₂ := min_le_max
      have ht₂_le : t₂ ≤ δ := max_le t.2.2 t₀.2.2
      have hsub_t : t₂ - t₁ = |t.1 - t₀.1| := by
        dsimp only [t₁, t₂]
        rcases le_total t.1 t₀.1 with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hle : dist (duhamelAt hm hδ hf v t) (duhamelAt hm hδ hf v t₀) ≤ ε / 2 := by
        refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x ↦ ?_
        rw [Real.dist_eq]
        change |(∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (g s) (t.1 - s) x) -
            (∫ s in (0 : ℝ)..t₀.1, polyharmonicFlow m hm (g s) (t₀.1 - s) x)| ≤ ε / 2
        have hswap_abs :
            |(∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (g s) (t.1 - s) x) -
              (∫ s in (0 : ℝ)..t₀.1, polyharmonicFlow m hm (g s) (t₀.1 - s) x)| =
            |(∫ s in (0 : ℝ)..t₂, polyharmonicFlow m hm (g s) (t₂ - s) x) -
              (∫ s in (0 : ℝ)..t₁, polyharmonicFlow m hm (g s) (t₁ - s) x)| := by
          dsimp only [t₁, t₂]
          rcases le_total t.1 t₀.1 with hle_t | hle_t
          · rw [min_eq_left hle_t, max_eq_right hle_t, abs_sub_comm]
          · rw [min_eq_right hle_t, max_eq_left hle_t]
        rw [hswap_abs]
        have hsplit := abs_duhamel_time_diff_split hm hg_cont hM.2 hη_pos hη_lt ht₁₂ x
        have h1 : (t₁ - η) * (M * CΔ * ((t₂ - t₁) / η)) ≤ ε / 8 := by
          have ht₁η : t₁ - η ≤ δ := by linarith [ht₁₂.trans ht₂_le]
          have hsub_le : t₂ - t₁ ≤ ε * η / (8 * (δ * M * CΔ + 1)) := by
            rw [hsub_t]
            exact hdt3.le
          calc (t₁ - η) * (M * CΔ * ((t₂ - t₁) / η))
              ≤ δ * (M * CΔ * ((t₂ - t₁) / η)) :=
                mul_le_mul_of_nonneg_right ht₁η
                  (mul_nonneg (mul_nonneg hM0 hCΔ0) (div_nonneg (sub_nonneg.mpr ht₁₂) hη_pos.le))
            _ = (δ * M * CΔ) * ((t₂ - t₁) / η) := by ring
            _ ≤ (δ * M * CΔ) * ((ε * η / (8 * (δ * M * CΔ + 1))) / η) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_le hη_pos.le)
                  (mul_nonneg (mul_nonneg hδ hM0) hCΔ0)
            _ = (δ * M * CΔ) * (ε / (8 * (δ * M * CΔ + 1))) := by
                field_simp [hη_pos.ne']
            _ ≤ (δ * M * CΔ + 1) * (ε / (8 * (δ * M * CΔ + 1))) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
            _ = ε / 8 := by field_simp
        have h2 : η * (2 * (Cm * M)) ≤ ε / 4 := by
          have hη_le : η ≤ ε / (8 * (Cm * M + 1)) := min_le_right _ _
          calc η * (2 * (Cm * M))
              ≤ (ε / (8 * (Cm * M + 1))) * (2 * (Cm * M)) :=
                mul_le_mul_of_nonneg_right hη_le (by positivity)
            _ ≤ (ε / (8 * (Cm * M + 1))) * (2 * (Cm * M + 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = ε / 4 := by field_simp; ring
        have h3 : (t₂ - t₁) * (Cm * M) ≤ ε / 8 := by
          have hsub_le : t₂ - t₁ ≤ ε / (8 * (Cm * M + 1)) := by
            rw [hsub_t]
            exact hdt2.le
          calc (t₂ - t₁) * (Cm * M)
              ≤ (ε / (8 * (Cm * M + 1))) * (Cm * M) :=
                mul_le_mul_of_nonneg_right hsub_le (mul_nonneg hCm0 hM0)
            _ ≤ (ε / (8 * (Cm * M + 1))) * (Cm * M + 1) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
            _ = ε / 8 := by field_simp
        linarith
      exact hle.trans_lt (half_lt_self hε)
  BoundedContinuousFunction.ofNormedAddCommGroup (duhamelAt hm hδ hf v) hcont
    (δ * (Cm * M)) fun t ↦ (BoundedContinuousFunction.norm_le
      (mul_nonneg hδ (mul_nonneg hCm0 hM0))).2 fun x ↦ by
        rw [Real.norm_eq_abs]
        change |∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (g s) (t.1 - s) x| ≤ δ * (Cm * M)
        exact (abs_duhamel_integral_le hm hM.2 t.2.1 x).trans
          (mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hCm0 hM0))

private lemma duhamelCurve_apply {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    (v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)) (t : Set.Icc (0 : ℝ) δ) (x : E) :
    duhamelCurve hm hδ hf v t x =
      ∫ s in (0 : ℝ)..t.1, polyharmonicFlow m hm (duhamelInput hδ f v s) (t.1 - s) x := by
  dsimp only [duhamelCurve, duhamelAt]
  rfl

private lemma norm_duhamelCurve_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    {v : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) δ), ∀ y : E, |f (v ⟨s, hs⟩ y)| ≤ M) :
    ‖duhamelCurve hm hδ hf v‖ ≤
      δ * ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M) := by
  set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  have hCm0 : 0 ≤ Cm := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hδ (mul_nonneg hCm0 hM0))]
  intro t
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hδ (mul_nonneg hCm0 hM0))]
  intro x
  rw [Real.norm_eq_abs, duhamelCurve_apply]
  have hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
      ‖polyharmonicFlow m hm (duhamelInput hδ f v s) (t.1 - s) x‖ ≤ Cm * M := by
    intro s hs
    rw [Set.uIoc_of_le t.2.1] at hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hbd_s : ∀ y : E, |duhamelInput hδ f v s y| ≤ M := fun y ↦ by
      dsimp [duhamelInput]
      rw [Set.projIcc_of_mem hδ hs_Icc]
      exact hM s hs_Icc y
    rw [Real.norm_eq_abs]
    exact abs_polyharmonicFlow_le hm hbd_s (sub_nonneg.mpr hs.2) x
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1, mul_comm] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hCm0 hM0))

private lemma dist_duhamelCurve_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    {v₁ v₂ : Set.Icc (0 : ℝ) δ →ᵇ (E →ᵇ ℝ)} {R L : ℝ} (_hR : 0 ≤ R) (hL : 0 ≤ L)
    (hv₁ : ‖v₁‖ ≤ R) (hv₂ : ‖v₂‖ ≤ R)
    (hLip : ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|) :
    dist (duhamelCurve hm hδ hf v₁) (duhamelCurve hm hδ hf v₂) ≤
      δ * ((∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * L) * dist v₁ v₂ := by
  set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  have hCm0 : 0 ≤ Cm := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  have hC : 0 ≤ δ * (Cm * L) * dist v₁ v₂ :=
    mul_nonneg (mul_nonneg hδ (mul_nonneg hCm0 hL)) dist_nonneg
  rw [BoundedContinuousFunction.dist_le hC]
  intro t
  rw [BoundedContinuousFunction.dist_le hC]
  intro x
  rw [Real.dist_eq, duhamelCurve_apply, duhamelCurve_apply]
  have hf_cont := continuous_of_locallyLipschitz hf
  have hg₁_cont := continuous_duhamelInput hδ hf_cont v₁
  have hg₂_cont := continuous_duhamelInput hδ hf_cont v₂
  obtain ⟨M₁, _, hM₁⟩ := abs_duhamelInput_le hδ hf v₁
  obtain ⟨M₂, _, hM₂⟩ := abs_duhamelInput_le hδ hf v₂
  have hi₁ := intervalIntegrable_duhamel hm hg₁_cont hM₁ t.2.1 x
  have hi₂ := intervalIntegrable_duhamel hm hg₂_cont hM₂ t.2.1 x
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  have hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
      ‖polyharmonicFlow m hm (duhamelInput hδ f v₁ s) (t.1 - s) x -
        polyharmonicFlow m hm (duhamelInput hδ f v₂ s) (t.1 - s) x‖ ≤
        Cm * (L * dist v₁ v₂) := by
    intro s hs
    rw [Set.uIoc_of_le t.2.1] at hs
    have hdiff_flow :
        polyharmonicFlow m hm (duhamelInput hδ f v₁ s) (t.1 - s) x -
          polyharmonicFlow m hm (duhamelInput hδ f v₂ s) (t.1 - s) x =
        polyharmonicFlow m hm (duhamelInput hδ f v₁ s - duhamelInput hδ f v₂ s) (t.1 - s) x := by
      rcases (sub_nonneg.mpr hs.2).eq_or_lt with h0 | hpos
      · rw [← h0, polyharmonicFlow_zero, polyharmonicFlow_zero, polyharmonicFlow_zero,
          Pi.sub_apply]
      · rw [polyharmonicFlow_of_pos hm _ hpos x, polyharmonicFlow_of_pos hm _ hpos x,
          polyharmonicFlow_of_pos hm _ hpos x]
        have hgs₁ : AEStronglyMeasurable (duhamelInput hδ f v₁ s) volume :=
          (hg₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        have hgs₂ : AEStronglyMeasurable (duhamelInput hδ f v₂ s) volume :=
          (hg₂_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        exact (schwartzConv_sub_of_bdd hgs₁ (hM₁ s) hgs₂ (hM₂ s) x).symm
    rw [Real.norm_eq_abs, hdiff_flow]
    refine abs_polyharmonicFlow_le hm (fun y ↦ ?_) (sub_nonneg.mpr hs.2) x
    have hv₁_y : |v₁ (Set.projIcc 0 δ hδ s) y| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact ((BoundedContinuousFunction.norm_coe_le_norm _ y).trans
        (BoundedContinuousFunction.norm_coe_le_norm v₁ _)).trans hv₁
    have hv₂_y : |v₂ (Set.projIcc 0 δ hδ s) y| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact ((BoundedContinuousFunction.norm_coe_le_norm _ y).trans
        (BoundedContinuousFunction.norm_coe_le_norm v₂ _)).trans hv₂
    have hdist_y : |v₁ (Set.projIcc 0 δ hδ s) y - v₂ (Set.projIcc 0 δ hδ s) y| ≤ dist v₁ v₂ := by
      rw [← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist y).trans
        (BoundedContinuousFunction.dist_coe_le_dist (Set.projIcc 0 δ hδ s))
    calc |(duhamelInput hδ f v₁ s - duhamelInput hδ f v₂ s) y|
        = |f (v₁ (Set.projIcc 0 δ hδ s) y) - f (v₂ (Set.projIcc 0 δ hδ s) y)| := rfl
      _ ≤ L * |v₁ (Set.projIcc 0 δ hδ s) y - v₂ (Set.projIcc 0 δ hδ s) y| :=
          hLip _ _ hv₁_y hv₂_y
      _ ≤ L * dist v₁ v₂ := mul_le_mul_of_nonneg_left hdist_y hL
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1] at hle
  calc |∫ s in (0 : ℝ)..t.1,
          (polyharmonicFlow m hm (duhamelInput hδ f v₁ s) (t.1 - s) x -
            polyharmonicFlow m hm (duhamelInput hδ f v₂ s) (t.1 - s) x)|
      ≤ Cm * (L * dist v₁ v₂) * t.1 := hle
    _ ≤ Cm * (L * dist v₁ v₂) * δ :=
        mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hCm0 (mul_nonneg hL dist_nonneg))
    _ = δ * (Cm * L) * dist v₁ v₂ := by ring

private lemma uniformContinuous_duhamel_space {m : ℕ} (hm : 1 ≤ m) {g : ℝ → E → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) {M : ℝ} (hM : ∀ s y, |g s y| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    UniformContinuous (fun x : E ↦ ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (g s) (t - s) x) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [intervalIntegral.integral_same]
    exact uniformContinuous_const
  · have hM0 : 0 ≤ M := (abs_nonneg (g 0 0)).trans (hM 0 0)
    set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
    set C₁ : ℝ := ∫ z : E, ‖iteratedFDeriv ℝ 1 (polyharmonicKernel E hm zero_lt_one) z‖
    have hCm0 : 0 ≤ Cm := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
    have hC₁0 : 0 ≤ C₁ := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    set η : ℝ := min (t / 2) (ε / (4 * (Cm * M + 1)))
    have hη_pos : 0 < η := lt_min (half_pos ht_pos) (by positivity)
    have hη_le : η ≤ t / 2 := min_le_left _ _
    have h0_sub : 0 ≤ t - η := by linarith
    set K_lip : ℝ := (t - η) * (η ^ (-(1 : ℝ) / (2 * m)) * C₁ * M)
    have hK_lip0 : 0 ≤ K_lip :=
      mul_nonneg h0_sub (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hη_pos _).le hC₁0) hM0)
    refine ⟨ε / (4 * (K_lip + 1)), by positivity, fun x₁ x₂ hx ↦ ?_⟩
    have hsplit (x : E) :
        (∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (g s) (t - s) x) =
          (∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x) +
            (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x) := by
      have hall := intervalIntegrable_duhamel hm hg_cont hM ht_pos.le x
      have hi₁ := hall.mono_set (by
        rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le ht_pos.le]
        exact Set.Icc_subset_Icc le_rfl (by linarith))
      have hi₂ := hall.mono_set (by
        rw [Set.uIcc_of_le (by linarith : t - η ≤ t), Set.uIcc_of_le ht_pos.le]
        exact Set.Icc_subset_Icc h0_sub le_rfl)
      exact (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm
    have hhead :
        |(∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₁) -
            (∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₂)| ≤
          K_lip * ‖x₁ - x₂‖ := by
      have hi1 := (intervalIntegrable_duhamel hm hg_cont hM ht_pos.le x₁).mono_set (by
        rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le ht_pos.le]
        exact Set.Icc_subset_Icc le_rfl (by linarith))
      have hi2 := (intervalIntegrable_duhamel hm hg_cont hM ht_pos.le x₂).mono_set (by
        rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le ht_pos.le]
        exact Set.Icc_subset_Icc le_rfl (by linarith))
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) (t - η),
          ‖polyharmonicFlow m hm (g s) (t - s) x₁ -
            polyharmonicFlow m hm (g s) (t - s) x₂‖ ≤
            (η ^ (-(1 : ℝ) / (2 * m)) * C₁ * M) * ‖x₁ - x₂‖ := by
        intro s hs
        rw [Set.uIoc_of_le h0_sub] at hs
        have hts_ge : η ≤ t - s := by linarith [hs.2]
        have hts_pos : 0 < t - s := hη_pos.trans_le hts_ge
        have hgs : AEStronglyMeasurable (g s) volume :=
          (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        have hdiff : Differentiable ℝ (polyharmonicFlow m hm (g s) (t - s)) :=
          (contDiff_polyharmonicFlow hm hgs (hM s) hts_pos).differentiable (by simp)
        have hfderiv_le : ∀ z : E,
            ‖fderiv ℝ (polyharmonicFlow m hm (g s) (t - s)) z‖ ≤
              η ^ (-(1 : ℝ) / (2 * m)) * C₁ * M := by
          intro z
          rw [← norm_iteratedFDeriv_one]
          have hdec := norm_iteratedFDeriv_polyharmonicFlow_le hm hgs (hM s) hts_pos 1 z
          rw [Nat.cast_one] at hdec
          have hrpow : (t - s) ^ (-(1 : ℝ) / (2 * m)) ≤ η ^ (-(1 : ℝ) / (2 * m)) := by
            have hneg : -(1 : ℝ) / (2 * m) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
            exact Real.rpow_le_rpow_of_nonpos hη_pos hts_ge hneg
          have hC₁M : 0 ≤ C₁ * M := mul_nonneg hC₁0 hM0
          calc ‖iteratedFDeriv ℝ 1 (polyharmonicFlow m hm (g s) (t - s)) z‖
              ≤ (t - s) ^ (-(1 : ℝ) / (2 * m)) * C₁ * M := hdec
            _ = (t - s) ^ (-(1 : ℝ) / (2 * m)) * (C₁ * M) := mul_assoc _ _ _
            _ ≤ η ^ (-(1 : ℝ) / (2 * m)) * (C₁ * M) :=
                mul_le_mul_of_nonneg_right hrpow hC₁M
            _ = η ^ (-(1 : ℝ) / (2 * m)) * C₁ * M := (mul_assoc _ _ _).symm
        have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ (hdiff z).hasFDerivAt.hasFDerivWithinAt)
          (fun z _ ↦ hfderiv_le z) (Set.mem_univ x₂) (Set.mem_univ x₁)
        simpa [Real.norm_eq_abs] using hmvt
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0_sub, mul_comm] at hle
      simpa [K_lip, mul_assoc] using hle
    have htail (x : E) :
        |∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x| ≤ η * (Cm * M) := by
      have hnorm : ∀ s ∈ Set.uIoc (t - η) t,
          ‖polyharmonicFlow m hm (g s) (t - s) x‖ ≤ Cm * M := by
        intro s hs
        rw [Set.uIoc_of_le (by linarith : t - η ≤ t)] at hs
        rw [Real.norm_eq_abs]
        exact abs_polyharmonicFlow_le hm (hM s) (sub_nonneg.mpr hs.2) x
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      rw [Real.norm_eq_abs, show t - (t - η) = η by ring, abs_of_pos hη_pos, mul_comm] at hle
      exact hle
    have hhead_lt : K_lip * ‖x₁ - x₂‖ < ε / 4 := by
      rw [dist_eq_norm] at hx
      calc K_lip * ‖x₁ - x₂‖
          ≤ K_lip * (ε / (4 * (K_lip + 1))) := mul_le_mul_of_nonneg_left hx.le hK_lip0
        _ < ε / 4 := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (K_lip + 1))]
            nlinarith
    have htail_le : η * (Cm * M) ≤ ε / 4 := by
      have hη_bd : η ≤ ε / (4 * (Cm * M + 1)) := min_le_right _ _
      calc η * (Cm * M)
          ≤ (ε / (4 * (Cm * M + 1))) * (Cm * M) :=
            mul_le_mul_of_nonneg_right hη_bd (mul_nonneg hCm0 hM0)
        _ ≤ (ε / (4 * (Cm * M + 1))) * (Cm * M + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = ε / 4 := by field_simp
    rw [Real.dist_eq, hsplit x₁, hsplit x₂]
    have hrearr :
        ((∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₁) +
          (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₁)) -
        ((∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₂) +
          (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₂)) =
        ((∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₁) -
          (∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₂)) +
        ((∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₁) -
          (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₂)) := by ring
    rw [hrearr]
    have htri1 := abs_add_le
      ((∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₁) -
        (∫ s in (0 : ℝ)..(t - η), polyharmonicFlow m hm (g s) (t - s) x₂))
      ((∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₁) -
        (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₂))
    have htri2 := abs_sub_le
      (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₁) 0
      (∫ s in (t - η)..t, polyharmonicFlow m hm (g s) (t - s) x₂)
    simp only [sub_zero, zero_sub, abs_neg] at htri2
    linarith [htail x₁, htail x₂]

end DuhamelOperator

/-! ### 4. Local Mild Solution Existence via Picard Contraction -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local-in-time existence of a mild solution to the semilinear polyharmonic Cauchy problem
`∂_t u + (-Δ)^m u = f(u)` with bounded uniformly continuous initial datum `u₀`. The existence
horizon `δ = localMildHorizon E m hm f B` depends only on `(E, m, f, B)`. -/
theorem exists_local_mildPolyharmonicSol {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b|)
    {B : ℝ} {u₀ : E → ℝ} (hu₀_bd : ∀ x : E, |u₀ x| ≤ B) (hu₀_uc : UniformContinuous u₀) :
    let δ := localMildHorizon E m hm f B
    ∃ u : E → ℝ → ℝ,
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 δ) ∧
      (∀ t ∈ Set.Icc 0 δ, ∃ M : ℝ, ∀ x : E, |u x t| ≤ M) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ x : E, |u x t| ≤ localMildRadius E m hm B) ∧
      (∀ t ∈ Set.Icc 0 δ, UniformContinuous (fun x ↦ u x t)) ∧
      (∀ x : E, u x 0 = u₀ x) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ x : E,
        u x t = polyharmonicFlow m hm u₀ t x +
          ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (fun y ↦ f (u y s)) (t - s) x) := by
  intro δ
  set R : ℝ := localMildRadius E m hm B
  have hR_pos : 0 < R := localMildRadius_pos hm B
  have hδ_pos : 0 < δ := localMildHorizon_pos hm f B
  set Cm : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  set L : ℝ := localLipConstOn f R
  set M : ℝ := |f 0| + L * R
  have hL0 : 0 ≤ L := localLipConstOn_nonneg f R
  have hM0 : 0 ≤ M := by positivity
  have hLip : ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b| :=
    localLipConstOn_spec hf hR_pos.le
  let I := Set.Icc (0 : ℝ) δ
  let X := I →ᵇ (E →ᵇ ℝ)
  let S : Set X := Metric.closedBall (0 : X) R
  let Φ : X → X := fun v ↦ linearFlowCurve hm hu₀_bd hu₀_uc + duhamelCurve hm hδ_pos.le hf v
  have hMaps : Set.MapsTo Φ S S := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    have hv_f : ∀ s (hs : s ∈ I), ∀ y : E, |f (v ⟨s, hs⟩ y)| ≤ M := fun s hs y ↦ by
      have hv_y : |v ⟨s, hs⟩ y| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact ((BoundedContinuousFunction.norm_coe_le_norm _ y).trans
          (BoundedContinuousFunction.norm_coe_le_norm v _)).trans hv
      have hdiff : |f (v ⟨s, hs⟩ y) - f 0| ≤ L * R := by
        calc |f (v ⟨s, hs⟩ y) - f 0|
            ≤ L * |v ⟨s, hs⟩ y - 0| := hLip _ 0 hv_y (by simp [hR_pos.le])
          _ = L * |v ⟨s, hs⟩ y| := by simp
          _ ≤ L * R := mul_le_mul_of_nonneg_left hv_y hL0
      calc |f (v ⟨s, hs⟩ y)| = |f 0 + (f (v ⟨s, hs⟩ y) - f 0)| := by ring_nf
        _ ≤ |f 0| + |f (v ⟨s, hs⟩ y) - f 0| := abs_add_le _ _
        _ ≤ M := by linarith
    calc ‖Φ v‖ ≤ ‖linearFlowCurve hm hu₀_bd hu₀_uc (δ := δ)‖ +
          ‖duhamelCurve hm hδ_pos.le hf v‖ := norm_add_le _ _
      _ ≤ Cm * max B 0 + δ * (Cm * M) :=
          add_le_add (norm_linearFlowCurve_le hm hu₀_bd hu₀_uc)
            (norm_duhamelCurve_le hm hδ_pos.le hf hM0 hv_f)
      _ = Cm * max B 0 + δ * Cm * M := by ring
      _ ≤ R := linear_plus_duhamel_le_localMildRadius hm f B
  have hContract : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict Φ S S) := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num), LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    have hv₁ : ‖v₁.1‖ ≤ R := by
      have h := v₁.2
      change v₁.1 ∈ Metric.closedBall (0 : X) R at h
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hv₂ : ‖v₂.1‖ ≤ R := by
      have h := v₂.2
      change v₂.1 ∈ Metric.closedBall (0 : X) R at h
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hsub : Φ v₁.1 - Φ v₂.1 =
        duhamelCurve hm hδ_pos.le hf v₁.1 - duhamelCurve hm hδ_pos.le hf v₂.1 := by
      dsimp [Φ]
      abel
    have hdist_eq : dist ((hMaps.restrict Φ S S) v₁) ((hMaps.restrict Φ S S) v₂) =
        dist (duhamelCurve hm hδ_pos.le hf v₁.1) (duhamelCurve hm hδ_pos.le hf v₂.1) := by
      change dist (Φ v₁.1) (Φ v₂.1) = _
      rw [dist_eq_norm, hsub, ← dist_eq_norm]
    rw [hdist_eq]
    have hlip := dist_duhamelCurve_le hm hδ_pos.le hf hR_pos.le hL0 hv₁ hv₂ hLip
    have hδL : δ * (Cm * L) ≤ (1 / 2 : ℝ) := by
      simpa [mul_assoc] using localMildHorizon_mul_lip_le hm f B
    have hcoeff : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoeff]
    exact hlip.trans (mul_le_mul_of_nonneg_right hδL dist_nonneg)
  have hS_comp : IsComplete S := Metric.isClosed_closedBall.isComplete
  obtain ⟨v, hv_mem, hv_fix, _⟩ := hContract.exists_fixedPoint' hS_comp hMaps
    (Metric.mem_closedBall_self hR_pos.le) (edist_ne_top _ _)
  have hv_norm : ‖v‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hv_mem
  let u : E → ℝ → ℝ := fun x t ↦ if ht : t ∈ Set.Icc 0 δ then v ⟨t, ht⟩ x else 0
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hproj : Continuous (Set.projIcc 0 δ hδ_pos.le) :=
    (LipschitzWith.projIcc hδ_pos.le).continuous
    have heval : Continuous (fun p : E × ℝ ↦ v (Set.projIcc 0 δ hδ_pos.le p.2) p.1) :=
      continuous_eval.comp ((v.continuous.comp (hproj.comp continuous_snd)).prodMk continuous_fst)
    refine heval.continuousOn.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    dsimp only [Function.uncurry, u]
    rw [dite_eq_left ht, Set.projIcc_of_mem hδ_pos.le ht]
  · intro t ht
    refine ⟨R, fun x ↦ ?_⟩
    dsimp only [u]
    rw [dite_eq_left ht, ← Real.norm_eq_abs]
    exact ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      (BoundedContinuousFunction.norm_coe_le_norm v _)).trans hv_norm
  · intro t ht x
    dsimp only [u]
    rw [dite_eq_left ht, ← Real.norm_eq_abs]
    exact ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      (BoundedContinuousFunction.norm_coe_le_norm v _)).trans hv_norm
  · intro t ht
    have hfv_cont : Continuous (Function.uncurry (duhamelInput hδ_pos.le f v)) :=
      continuous_duhamelInput hδ_pos.le (continuous_of_locallyLipschitz hf) v
    obtain ⟨Mv, _, hMv⟩ := abs_duhamelInput_le hδ_pos.le hf v
    have hlin_uc : UniformContinuous (fun x : E ↦ polyharmonicFlow m hm u₀ t x) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa only [polyharmonicFlow_zero] using hu₀_uc
      · have hflow : (fun x : E ↦ polyharmonicFlow m hm u₀ t x) =
            schwartzConv (polyharmonicKernel E hm ht_pos) u₀ :=
          funext fun x ↦ polyharmonicFlow_of_pos hm u₀ ht_pos x
        rw [hflow]
        exact uniformContinuous_schwartzConv hu₀_uc.continuous.aestronglyMeasurable hu₀_bd
    have hduh_uc : UniformContinuous
        (fun x : E ↦ ∫ s in (0 : ℝ)..t,
          polyharmonicFlow m hm (duhamelInput hδ_pos.le f v s) (t - s) x) :=
      uniformContinuous_duhamel_space hm hfv_cont hMv ht.1
    have heq : (fun x : E ↦ u x t) =
        (fun x : E ↦ polyharmonicFlow m hm u₀ t x) +
          (fun x : E ↦ ∫ s in (0 : ℝ)..t,
            polyharmonicFlow m hm (duhamelInput hδ_pos.le f v s) (t - s) x) := by
      ext x
      have hfix_pt : v ⟨t, ht⟩ x = Φ v ⟨t, ht⟩ x := by rw [hv_fix.eq]
      dsimp only [u, Pi.add_apply]
      rw [dite_eq_left ht, hfix_pt]
      change linearFlowCurve hm hu₀_bd hu₀_uc ⟨t, ht⟩ x +
          duhamelCurve hm hδ_pos.le hf v ⟨t, ht⟩ x = _
      rw [linearFlowCurve_apply, duhamelCurve_apply]
    rw [heq]
    exact hlin_uc.add hduh_uc
  · intro x
    have h0 : (0 : ℝ) ∈ Set.Icc 0 δ := Set.left_mem_Icc.mpr hδ_pos.le
    have hfix_pt : v ⟨0, h0⟩ x = Φ v ⟨0, h0⟩ x := by rw [hv_fix.eq]
    dsimp only [u]
    rw [dite_eq_left h0, hfix_pt]
    change linearFlowCurve hm hu₀_bd hu₀_uc ⟨0, h0⟩ x +
        duhamelCurve hm hδ_pos.le hf v ⟨0, h0⟩ x = u₀ x
    rw [linearFlowCurve_apply, duhamelCurve_apply, polyharmonicFlow_zero,
      intervalIntegral.integral_same, add_zero]
  · intro t ht x
    have hfix_pt : v ⟨t, ht⟩ x = Φ v ⟨t, ht⟩ x := by rw [hv_fix.eq]
    dsimp only [u]
    rw [dite_eq_left ht, hfix_pt]
    change linearFlowCurve hm hu₀_bd hu₀_uc ⟨t, ht⟩ x +
        duhamelCurve hm hδ_pos.le hf v ⟨t, ht⟩ x =
      polyharmonicFlow m hm u₀ t x +
        ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (fun y ↦ f (u y s)) (t - s) x
    rw [linearFlowCurve_apply, duhamelCurve_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1, hs.2.trans ht.2⟩
    have hfun : duhamelInput hδ_pos.le f v s = fun y ↦ f (u y s) := by
      ext y
      dsimp only [duhamelInput, u]
      rw [dite_eq_left hs_Icc, Set.projIcc_of_mem hδ_pos.le hs_Icc]
    rw [hfun]

end MainTheorem

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` with locally Lipschitz nonlinearity
`f r = r ^ 2` and bounded uniformly continuous initial datum `u₀ x = Real.sin (x 0)`. -/
example :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : ℝ → ℝ := fun r ↦ r ^ 2
    let δ := localMildHorizon E 1 (le_refl 1) f 1
    0 < δ ∧
    ∃ u : E → ℝ → ℝ,
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 δ) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ x : E, |u x t| ≤ localMildRadius E 1 (le_refl 1) 1) ∧
      (∀ x : E, u x 0 = Real.sin (x 0)) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ x : E,
        u x t = polyharmonicFlow 1 (le_refl 1) (fun y : E ↦ Real.sin (y 0)) t x +
          ∫ s in (0 : ℝ)..t, polyharmonicFlow 1 (le_refl 1) (fun y ↦ f (u y s)) (t - s) x) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let f : ℝ → ℝ := fun r ↦ r ^ 2
  let u₀ : E → ℝ := fun x ↦ Real.sin (x 0)
  have hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |f a - f b| ≤ L * |a - b| := fun R hR ↦ by
    refine ⟨2 * R, by positivity, fun a b ha hb ↦ ?_⟩
    have hsq : f a - f b = (a + b) * (a - b) := by
      dsimp [f]
      ring
    rw [hsq, abs_mul]
    have hab : |a + b| ≤ 2 * R := by
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ R + R := add_le_add ha hb
        _ = 2 * R := by ring
    exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  have hu₀_bd : ∀ x : E, |u₀ x| ≤ 1 := fun x ↦ Real.abs_sin_le_one (x 0)
  have hu₀_uc : UniformContinuous u₀ := by
    let p : E →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
    have hsin : UniformContinuous Real.sin := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).uniformContinuous
      have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
        (fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u)
        (Set.mem_univ b) (Set.mem_univ a)
      simpa [Real.dist_eq, Real.norm_eq_abs, one_mul] using h
    exact hsin.comp p.uniformContinuous
  obtain ⟨u, hcont, _, hbd, _, h0, heq⟩ :=
    exists_local_mildPolyharmonicSol (le_refl 1) hf hu₀_bd hu₀_uc
  exact ⟨localMildHorizon_pos (le_refl 1) f 1, u, hcont, hbd, h0, heq⟩

end PaperLib.PolyharmonicParabolic
