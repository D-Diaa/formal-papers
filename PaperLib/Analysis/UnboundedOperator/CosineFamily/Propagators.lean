/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Symbols
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers

import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cosine and Sine Propagator Families and Nonpositive Functional Calculus

This module constructs `LinearPMap.cosPropagator` and `LinearPMap.sinPropagator` for an
upper-semibounded self-adjoint operator `A : H →ₗ.[ℂ] H` and develops their operator theory:

1. **Basic operator properties**: independence of the upper bound `μ`, initial values
   (`Cos_A(0) = I`, `Sin_A(0) = 0`), parity (`Cos_A(-t) = Cos_A(t)`, `Sin_A(-t) = -Sin_A(t)`),
   self-adjointness, operator-norm bounds (`‖Cos_A(t)‖ ≤ cosh(|t| √(max μ 0))` and
   `‖Cos_A(t)‖ ≤ 1` when `μ ≤ 0`; `‖Sin_A(t)‖ ≤ |t| cosh(|t| √(max μ 0))`), strong continuity,
   and the integration identity `Sin_A(t) x = ∫₀ᵗ Cos_A(s) x ds`.
2. **Nonpositive functional calculus (`μ ≤ 0`)**: identification with `cos(t (-A)^{1/2})` and
   `t sinc(t (-A)^{1/2})`, together with the `(-A)^{1/2}` range identity and the `(-A)^{-1/2}`
   composition identity when `A.ker = ⊥`.
3. **Bochner/PVM swap utilities**: internal Fubini and polarization helpers shared with
   `CosineFamily.Basic` and `CosineFamily.Regularity`.

## Main declarations

* `LinearPMap.cosPropagator`, `LinearPMap.sinPropagator`, `LinearPMap.cosPropagator_def`,
  `LinearPMap.sinPropagator_def`, `LinearPMap.cosPropagator_congr_bound`,
  `LinearPMap.sinPropagator_congr_bound`, `LinearPMap.cosPropagator_zero`,
  `LinearPMap.sinPropagator_zero`, `LinearPMap.cosPropagator_neg`,
  `LinearPMap.sinPropagator_neg`, `LinearPMap.isSelfAdjoint_cosPropagator`,
  `LinearPMap.isSelfAdjoint_sinPropagator`, `LinearPMap.norm_cosPropagator_le`,
  `LinearPMap.norm_cosPropagator_le_one_of_nonpos`, `LinearPMap.norm_sinPropagator_le`,
  `LinearPMap.continuous_cosPropagator_apply`, `LinearPMap.continuous_sinPropagator_apply`,
  `LinearPMap.sinPropagator_apply_eq_integral_cosPropagator`.
* `LinearPMap.cosPropagator_of_hasUpperBound_zero`,
  `LinearPMap.sinPropagator_of_hasUpperBound_zero`,
  `LinearPMap.sinPropagator_rpow_half_apply`,
  `LinearPMap.sinPropagator_eq_sin_rpow_neg_half_apply`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Interval

namespace LinearPMap

section Propagators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **cosine operator family** `Cos_A(t)` of a self-adjoint operator `A` bounded above by
`μ`, defined via the Borel functional calculus `(A.realSpectralPVM hA).integral (cosSymbol μ t)`. -/
@[expose] def cosPropagator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (_hμ : A.HasUpperBound μ) (t : ℝ) : H →L[ℂ] H :=
  (A.realSpectralPVM hA).integral (cosSymbol μ t)

theorem cosPropagator_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) :
    cosPropagator A hA hμ t = (A.realSpectralPVM hA).integral (cosSymbol μ t) :=
  rfl

/-- The **sine operator family** `Sin_A(t)` of a self-adjoint operator `A` bounded above by `μ`,
defined via the Borel functional calculus `(A.realSpectralPVM hA).integral (sinSymbol μ t)`. -/
@[expose] def sinPropagator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (_hμ : A.HasUpperBound μ) (t : ℝ) : H →L[ℂ] H :=
  (A.realSpectralPVM hA).integral (sinSymbol μ t)

theorem sinPropagator_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) :
    sinPropagator A hA hμ t = (A.realSpectralPVM hA).integral (sinSymbol μ t) :=
  rfl

/-- Independence of `cosPropagator` from the choice of upper bound `μ`. -/
theorem cosPropagator_congr_bound {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ₁ μ₂ : ℝ}
    (hμ₁ : A.HasUpperBound μ₁) (hμ₂ : A.HasUpperBound μ₂) (t : ℝ) :
    cosPropagator A hA hμ₁ t = cosPropagator A hA hμ₂ t := by
  refine (A.realSpectralPVM hA).integral_congr_ae ?_
  filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ₁,
    hA.realSpectralPVM_ae_le_of_hasUpperBound hμ₂] with r hr₁ hr₂
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [cosSymbol_apply_nonpos hr0 hr₁, cosSymbol_apply_nonpos hr0 hr₂]
  · rw [cosSymbol_apply_pos_le hr0 hr₁, cosSymbol_apply_pos_le hr0 hr₂]

/-- Independence of `sinPropagator` from the choice of upper bound `μ`. -/
theorem sinPropagator_congr_bound {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ₁ μ₂ : ℝ}
    (hμ₁ : A.HasUpperBound μ₁) (hμ₂ : A.HasUpperBound μ₂) (t : ℝ) :
    sinPropagator A hA hμ₁ t = sinPropagator A hA hμ₂ t := by
  refine (A.realSpectralPVM hA).integral_congr_ae ?_
  filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ₁,
    hA.realSpectralPVM_ae_le_of_hasUpperBound hμ₂] with r hr₁ hr₂
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [sinSymbol_apply_nonpos hr0 hr₁, sinSymbol_apply_nonpos hr0 hr₂]
  · rw [sinSymbol_apply_pos_le hr0 hr₁, sinSymbol_apply_pos_le hr0 hr₂]

@[simp]
theorem cosPropagator_zero {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) : cosPropagator A hA hμ 0 = 1 := by
  rw [cosPropagator_def, ← map_one (A.realSpectralPVM hA).integral]
  refine (A.realSpectralPVM hA).integral_congr_ae ?_
  filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
  simp [cosSymbol_zero_time_apply hr]

@[simp]
theorem sinPropagator_zero {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) : sinPropagator A hA hμ 0 = 0 := by
  rw [sinPropagator_def, sinSymbol_zero_time, _root_.map_zero]

@[simp]
theorem cosPropagator_neg {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) :
    cosPropagator A hA hμ (-t) = cosPropagator A hA hμ t := by
  rw [cosPropagator_def, cosPropagator_def, cosSymbol_neg_time]

@[simp]
theorem sinPropagator_neg {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) :
    sinPropagator A hA hμ (-t) = -sinPropagator A hA hμ t := by
  rw [sinPropagator_def, sinPropagator_def, sinSymbol_neg_time, _root_.map_neg]

/-- Every operator `cosPropagator A hA hμ t` is bounded self-adjoint. -/
theorem isSelfAdjoint_cosPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) : _root_.IsSelfAdjoint (cosPropagator A hA hμ t) := by
  change star (cosPropagator A hA hμ t) = cosPropagator A hA hμ t
  rw [cosPropagator_def, ← map_star, star_cosSymbol]

/-- Every operator `sinPropagator A hA hμ t` is bounded self-adjoint. -/
theorem isSelfAdjoint_sinPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) : _root_.IsSelfAdjoint (sinPropagator A hA hμ t) := by
  change star (sinPropagator A hA hμ t) = sinPropagator A hA hμ t
  rw [sinPropagator_def, ← map_star, star_sinSymbol]

/-- Operator-norm growth bound `‖Cos_A(t)‖ ≤ cosh(|t| √(max μ 0))`. -/
theorem norm_cosPropagator_le {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) :
    ‖cosPropagator A hA hμ t‖ ≤ Real.cosh (|t| * Real.sqrt (max μ 0)) :=
  (A.realSpectralPVM hA).norm_integral_le (Real.cosh_pos _).le (norm_cosSymbol_apply_le μ t)

/-- When `μ ≤ 0`, `‖Cos_A(t)‖ ≤ 1` for all `t : ℝ`. -/
theorem norm_cosPropagator_le_one_of_nonpos {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (hμ0 : μ ≤ 0) (t : ℝ) :
    ‖cosPropagator A hA hμ t‖ ≤ 1 :=
  (A.realSpectralPVM hA).norm_integral_le zero_le_one
    (norm_cosSymbol_apply_le_one_of_nonpos hμ0 t)

/-- Operator-norm growth bound `‖Sin_A(t)‖ ≤ |t| * cosh(|t| √(max μ 0))`. -/
theorem norm_sinPropagator_le {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (t : ℝ) :
    ‖sinPropagator A hA hμ t‖ ≤ |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) :=
  (A.realSpectralPVM hA).norm_integral_le
    (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le) (norm_sinSymbol_apply_le μ t)

/-- Strong continuity of `t ↦ Cos_A(t) x`. -/
theorem continuous_cosPropagator_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (x : H) : Continuous (fun t ↦ cosPropagator A hA hμ t x) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hM : ∀ᶠ t in 𝓝 t₀, ∀ᶠ r in (A.realSpectralPVM hA).ae,
      ‖cosSymbol μ t r‖ ≤ Real.cosh ((|t₀| + 1) * Real.sqrt (max μ 0)) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    refine Eventually.of_forall fun r ↦ (norm_cosSymbol_apply_le μ t r).trans ?_
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    have htabs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    exact mul_le_mul_of_nonneg_right htabs (Real.sqrt_nonneg _)
  have hlim : ∀ᶠ r in (A.realSpectralPVM hA).ae,
      Tendsto (fun t ↦ cosSymbol μ t r) (𝓝 t₀) (𝓝 (cosSymbol μ t₀ r)) :=
    Eventually.of_forall fun r ↦ (continuous_cosSymbol_time μ r).continuousAt.tendsto
  exact (A.realSpectralPVM hA).tendsto_integral_apply_filter_of_dominated_convergence hM hlim x

/-- Strong continuity of `t ↦ Sin_A(t) x`. -/
theorem continuous_sinPropagator_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) (x : H) : Continuous (fun t ↦ sinPropagator A hA hμ t x) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hM : ∀ᶠ t in 𝓝 t₀, ∀ᶠ r in (A.realSpectralPVM hA).ae,
      ‖sinSymbol μ t r‖ ≤ (|t₀| + 1) * Real.cosh ((|t₀| + 1) * Real.sqrt (max μ 0)) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    refine Eventually.of_forall fun r ↦ (norm_sinSymbol_apply_le μ t r).trans ?_
    have htabs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    refine mul_le_mul htabs ?_ (Real.cosh_pos _).le (by positivity)
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right htabs (Real.sqrt_nonneg _)
  have hlim : ∀ᶠ r in (A.realSpectralPVM hA).ae,
      Tendsto (fun t ↦ sinSymbol μ t r) (𝓝 t₀) (𝓝 (sinSymbol μ t₀ r)) :=
    Eventually.of_forall fun r ↦ (continuous_sinSymbol_time μ r).continuousAt.tendsto
  exact (A.realSpectralPVM hA).tendsto_integral_apply_filter_of_dominated_convergence hM hlim x

lemma integrable_diag_Ioc_swap (P : ProjValMeasure ℝ H) (v : H) {u M : ℝ}
    (F : ℝ → ℝ → ℂ) (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Set.Ioc 0 u, ∀ r : ℝ, ‖F s r‖ ≤ M) :
    Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc 0 u)).prod (P.diag v)) := by
  let μ_s : Measure ℝ := volume.restrict (Set.Ioc 0 u)
  have hconst : Integrable (fun _ : ℝ × ℝ ↦ M) (μ_s.prod (P.diag v)) :=
    ((integrableOn_const (C := M) (s := Set.Ioc 0 u)
      (hs := measure_Ioc_lt_top.ne)).mul_prod (integrable_const (1 : ℝ))).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hprod_eq : μ_s.prod (P.diag v) =
      (volume.prod (P.diag v)).restrict (Set.Ioc 0 u ×ˢ Set.univ) := by
    dsimp only [μ_s]; conv_lhs => rw [← Measure.restrict_univ (μ := P.diag v)]
    rw [Measure.prod_restrict]
  refine hconst.mono' hF_meas.aestronglyMeasurable ?_
  rw [hprod_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  exact hF_bd p.1 hp.1 p.2

lemma integral_diag_Ioi_swap (P : ProjValMeasure ℝ H) (v : H) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioi 0))
    (F : ℝ → ℝ → ℂ) (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Set.Ioi 0, ∀ r : ℝ, ‖F s r‖ ≤ g s) :
    ∫ s in Set.Ioi 0, ∫ r : ℝ, F s r ∂(P.diag v) =
      ∫ r : ℝ, (∫ s in Set.Ioi 0, F s r) ∂(P.diag v) := by
  let μ_s : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hbound : Integrable (fun p : ℝ × ℝ ↦ g p.1) (μ_s.prod (P.diag v)) :=
    (hg_int.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ ↦ by simp)
  have hprod_eq : μ_s.prod (P.diag v) =
      (volume.prod (P.diag v)).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    dsimp only [μ_s]; conv_lhs => rw [← Measure.restrict_univ (μ := P.diag v)]
    rw [Measure.prod_restrict]
  have hint : Integrable (Function.uncurry F) (μ_s.prod (P.diag v)) := by
    refine hbound.mono' hF_meas.aestronglyMeasurable ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact hF_bd p.1 hp.1 p.2
  exact integral_integral_swap hint

lemma clm_eq_of_intervalIntegral_diag_eq {t : ℝ} (ht : 0 ≤ t)
    (F : ℝ → H →L[ℂ] H) (hF_cont : ∀ x : H, Continuous (fun s ↦ F s x))
    {M : ℝ} (hF_bd : ∀ s ∈ Set.Ioc 0 t, ‖F s‖ ≤ M)
    (T : H →L[ℂ] H)
    (hdiag : ∀ v : H, ∫ s in (0 : ℝ)..t, ⟪v, F s v⟫_ℂ = ⟪v, T v⟫_ℂ) (x : H) :
    ∫ s in (0 : ℝ)..t, F s x = T x := by
  let I_lm : H →ₗ[ℂ] H :=
    { toFun := fun z ↦ ∫ s in (0 : ℝ)..t, F s z
      map_add' := fun z₁ z₂ ↦ by
        simp_rw [ContinuousLinearMap.map_add]
        exact intervalIntegral.integral_add ((hF_cont z₁).intervalIntegrable 0 t)
          ((hF_cont z₂).intervalIntegrable 0 t)
      map_smul' := fun c z ↦ by
        simp_rw [ContinuousLinearMap.map_smul, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  let I_op : H →L[ℂ] H := I_lm.mkContinuous (max M 0 * t) fun z ↦ by
    change ‖∫ s in (0 : ℝ)..t, F s z‖ ≤ max M 0 * t * ‖z‖
    rw [intervalIntegral.integral_of_le ht]
    calc ‖∫ s in Set.Ioc 0 t, F s z‖
        ≤ ∫ s in Set.Ioc 0 t, ‖F s z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc 0 t, (max M 0 * ‖z‖) := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (C := max M 0 * ‖z‖) (s := Set.Ioc 0 t) (μ := volume)
              (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s hs ↦ ?_
          · exact ((hF_cont z).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
          · exact ((F s).le_opNorm z).trans (mul_le_mul_of_nonneg_right
              ((hF_bd s hs).trans (le_max_left _ _)) (norm_nonneg z))
      _ = max M 0 * t * ‖z‖ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht]; ring
  have heq : I_op = T := ContinuousLinearMap.eq_of_diagonal I_op T fun v ↦ by
    change ⟪v, ∫ s in (0 : ℝ)..t, F s v⟫_ℂ = ⟪v, T v⟫_ℂ
    rw [← hdiag v]
    have hcomm := (innerSL ℂ v).intervalIntegral_comp_comm
      ((hF_cont v).intervalIntegrable (μ := volume) 0 t)
    simpa [innerSL_apply_apply] using hcomm.symm
  exact DFunLike.congr_fun heq x

lemma clm_eq_of_Ioi_diag_eq
    (F : ℝ → H →L[ℂ] H) {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi 0))
    (hF_cont : ∀ x : H, Continuous (fun s ↦ F s x))
    (hF_bd : ∀ s ∈ Set.Ioi 0, ‖F s‖ ≤ g s)
    (T : H →L[ℂ] H)
    (hdiag : ∀ v : H, ∫ s in Set.Ioi 0, ⟪v, F s v⟫_ℂ = ⟪v, T v⟫_ℂ) (x : H) :
    ∫ s in Set.Ioi 0, F s x = T x := by
  have hF_int (z : H) : IntegrableOn (fun s ↦ F s z) (Set.Ioi 0) := by
    refine (hg_int.mul_const ‖z‖).mono' (hF_cont z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ((F s).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hF_bd s hs) (norm_nonneg z))
  let I_lm : H →ₗ[ℂ] H :=
    { toFun := fun z ↦ ∫ s in Set.Ioi 0, F s z
      map_add' := fun z₁ z₂ ↦ by
        simp_rw [ContinuousLinearMap.map_add]
        exact integral_add (hF_int z₁) (hF_int z₂)
      map_smul' := fun c z ↦ by
        simp_rw [ContinuousLinearMap.map_smul, RingHom.id_apply]
        exact integral_smul c _ }
  let C : ℝ := ∫ s in Set.Ioi 0, g s
  let I_op : H →L[ℂ] H := I_lm.mkContinuous C fun z ↦ by
    change ‖∫ s in Set.Ioi 0, F s z‖ ≤ C * ‖z‖
    calc ‖∫ s in Set.Ioi 0, F s z‖
        ≤ ∫ s in Set.Ioi 0, ‖F s z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi 0, g s * ‖z‖ := by
          refine setIntegral_mono_on (hF_int z).norm (hg_int.mul_const ‖z‖)
            measurableSet_Ioi fun s hs ↦ ?_
          exact ((F s).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hF_bd s hs) (norm_nonneg z))
      _ = C * ‖z‖ := integral_mul_const ‖z‖ g
  have heq : I_op = T := ContinuousLinearMap.eq_of_diagonal I_op T fun v ↦ by
    change ⟪v, ∫ s in Set.Ioi 0, F s v⟫_ℂ = ⟪v, T v⟫_ℂ
    rw [← hdiag v]
    have hcomm := (innerSL ℂ v).integral_comp_comm (hF_int v)
    simpa [innerSL_apply_apply] using hcomm.symm
  exact DFunLike.congr_fun heq x

/-- **Exact integration identity**: `Sin_A(t) x = ∫ s in (0 : ℝ)..t, Cos_A(s) x` for all `t : ℝ`
and `x : H`. -/
theorem sinPropagator_apply_eq_integral_cosPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ : ℝ} (hμ : A.HasUpperBound μ) (t : ℝ) (x : H) :
    sinPropagator A hA hμ t x = ∫ s in (0 : ℝ)..t, cosPropagator A hA hμ s x := by
  have hnonneg (u : ℝ) (hu : 0 ≤ u) (z : H) :
      ∫ s in (0 : ℝ)..u, cosPropagator A hA hμ s z = sinPropagator A hA hμ u z := by
    let P := A.realSpectralPVM hA
    have hbd_u (s : ℝ) (hs : s ∈ Set.Ioc 0 u) :
        |(|s| * Real.sqrt (max μ 0))| ≤ |u * Real.sqrt (max μ 0)| := by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
        abs_of_pos hs.1, abs_of_nonneg (mul_nonneg hu (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)
    refine clm_eq_of_intervalIntegral_diag_eq hu (cosPropagator A hA hμ)
      (continuous_cosPropagator_apply hμ) (M := Real.cosh (u * Real.sqrt (max μ 0)))
      (fun s hs ↦ (norm_cosPropagator_le hμ s).trans (Real.cosh_le_cosh.mpr (hbd_u s hs)))
      (sinPropagator A hA hμ u) (fun v ↦ ?_) z
    rw [sinPropagator_def, ← P.integral_diag_eq_inner_integral, intervalIntegral.integral_of_le hu]
    simp_rw [cosPropagator_def, ← ProjValMeasure.integral_diag_eq_inner_integral]
    rw [integral_integral_swap (integrable_diag_Ioc_swap P v (fun s r ↦ cosSymbol μ s r)
      (measurable_uncurry_cosSymbol μ)
      (fun s hs r ↦ (norm_cosSymbol_apply_le μ s r).trans (Real.cosh_le_cosh.mpr (hbd_u s hs))))]
    refine integral_congr_ae ?_
    filter_upwards [P.ae_diag_of_ae v (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
    rw [← intervalIntegral.integral_of_le hu]
    exact integral_cosSymbol_apply hr u
  rcases le_or_gt 0 t with ht | ht
  · exact (hnonneg t ht x).symm
  · have hneg := hnonneg (-t) (neg_pos.mpr ht).le x
    have hpar_sin : sinPropagator A hA hμ t x = -sinPropagator A hA hμ (-t) x := by
      rw [← _root_.neg_apply, ← sinPropagator_neg, neg_neg]
    rw [hpar_sin]
    have hint : ∫ s in (0 : ℝ)..t, cosPropagator A hA hμ s x =
        -∫ s in (0 : ℝ)..(-t), cosPropagator A hA hμ s x := by
      have hc := intervalIntegral.integral_comp_neg (fun s ↦ cosPropagator A hA hμ s x) (a := 0)
        (b := -t)
      simp only [neg_zero, neg_neg] at hc
      have hpar : ∫ s in (0 : ℝ)..(-t), cosPropagator A hA hμ (-s) x =
          ∫ s in (0 : ℝ)..(-t), cosPropagator A hA hμ s x :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [cosPropagator_neg]
      rw [hpar] at hc
      rw [intervalIntegral.integral_symm, neg_inj]; exact hc.symm
    rw [hint, hneg]

private lemma realSpectralPVM_neg_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    let hneg := isSelfAdjoint_neg hA
    (-A).spectralPVM hneg =
      (A.realSpectralPVM hA).map (fun r : ℝ ↦ (-1 : ℝ) * r)
        (continuous_const.mul continuous_id).measurable := by
  intro hneg
  rw [spectralPVM_eq_realSpectralPVM hneg]
  have hsm : ((-A) : H →ₗ.[ℂ] H) = (((-1 : ℝ) : ℂ) • A) :=
    LinearPMap.ext rfl fun _ _ _ ↦ by
      rw [LinearPMap.smul_apply, LinearPMap.neg_apply, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_smul]
  exact (show ∀ (B : H →ₗ.[ℂ] H) (_ : B = (((-1 : ℝ) : ℂ) • A)) (hB : IsSelfAdjoint B),
      B.realSpectralPVM hB = _ by
    rintro _ rfl hB; exact realSpectralPVM_real_smul hA (by norm_num : (-1 : ℝ) ≠ 0))
    (-A) hsm hneg

private lemma realSpectralPVM_rpow_neg_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (h0 : A.HasUpperBound 0) :
    let hneg := isSelfAdjoint_neg hA
    let hneg_nn := (isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0)
    let S := (-A).rpow hneg hneg_nn (1 / 2)
    S.realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2)) =
      (A.realSpectralPVM hA).map (fun r : ℝ ↦ (max (-r) 0) ^ (1 / 2 : ℝ))
        ((measurable_max_zero_rpow (1 / 2)).comp measurable_neg) := by
  intro hneg hneg_nn S
  rw [← spectralPVM_eq_realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2)),
    spectralPVM_rpow hneg hneg_nn (1 / 2), realSpectralPVM_neg_eq hA, ProjValMeasure.map_map]
  refine ProjValMeasure.ext fun E hE ↦ ?_
  rw [ProjValMeasure.map_proj, ProjValMeasure.map_proj]
  exact (A.realSpectralPVM hA).proj_congr (by ext r; simp [Function.comp_apply]) _ _

/-- In the nonpositive case (`A.HasUpperBound 0`), `Cos_A(t)` equals `cos(t (-A)^{1/2})` in the
functional calculus of `(-A)^{1/2}`. -/
theorem cosPropagator_of_hasUpperBound_zero {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (h0 : A.HasUpperBound 0) (t : ℝ) :
    let hneg := isSelfAdjoint_neg hA
    let hneg_nn := (isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0)
    let S := (-A).rpow hneg hneg_nn (1 / 2)
    cosPropagator A hA h0 t =
      (S.realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2))).integral
        (cosBorelSymbol t) := by
  intro hneg hneg_nn S
  rw [cosPropagator_def, realSpectralPVM_rpow_neg_eq hA h0, ProjValMeasure.integral_map]
  refine (A.realSpectralPVM hA).integral_congr_ae ?_
  filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound h0] with r hr
  rw [cosSymbol_apply_nonpos hr hr, BoundedBorelFunction.compStarAlgHom'_apply,
    cosBorelSymbol_apply, max_eq_left (neg_nonneg.mpr hr), ← Real.sqrt_eq_rpow]

/-- In the nonpositive case (`A.HasUpperBound 0`), `Sin_A(t)` equals `t * sinc(t (-A)^{1/2})` in
the functional calculus of `(-A)^{1/2}`. -/
theorem sinPropagator_of_hasUpperBound_zero {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (h0 : A.HasUpperBound 0) (t : ℝ) :
    let hneg := isSelfAdjoint_neg hA
    let hneg_nn := (isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0)
    let S := (-A).rpow hneg hneg_nn (1 / 2)
    sinPropagator A hA h0 t =
      (S.realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2))).integral
        (sincBorelSymbol t) := by
  intro hneg hneg_nn S
  rw [sinPropagator_def, realSpectralPVM_rpow_neg_eq hA h0, ProjValMeasure.integral_map]
  refine (A.realSpectralPVM hA).integral_congr_ae ?_
  filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound h0] with r hr
  rw [sinSymbol_apply_nonpos hr hr, BoundedBorelFunction.compStarAlgHom'_apply,
    sincBorelSymbol_apply, max_eq_left (neg_nonneg.mpr hr), ← Real.sqrt_eq_rpow]

/-- For nonpositive `A` and any vector `y` in `dom((-A)^{1/2})`,
`Sin_A(t) ((-A)^{1/2} y) = sin(t (-A)^{1/2}) y`. -/
theorem sinPropagator_rpow_half_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (h0 : A.HasUpperBound 0) (t : ℝ)
    (y : ((-A).rpow (isSelfAdjoint_neg hA)
      ((isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0))
      (1 / 2)).domain) :
    let hneg := isSelfAdjoint_neg hA
    let hneg_nn := (isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0)
    let S := (-A).rpow hneg hneg_nn (1 / 2)
    sinPropagator A hA h0 t (S y) =
      (S.realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2))).integral
        (sinBorelSymbol t) (y : H) := by
  intro hneg hneg_nn S
  let P := A.realSpectralPVM hA
  have hlim_S : Tendsto (fun n : ℕ ↦
      P.integral (BoundedBorelFunction.compStarAlgHom' (fun r : ℝ ↦ (-1 : ℝ) * r)
        (continuous_const.mul continuous_id).measurable
        (borelCutSymbol (fun s : ℝ ↦ (max s 0) ^ (1 / 2 : ℝ))
          (measurable_max_zero_rpow (1 / 2)) n)) (y : H)) atTop (𝓝 (S y)) := by
    have h := tendsto_rpow_apply hneg hneg_nn (1 / 2) y
    simpa only [realSpectralPVM_neg_eq hA, ProjValMeasure.integral_map] using h
  have hlim_lhs := ((sinPropagator A hA h0 t).continuous.tendsto (S y)).comp hlim_S
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      P.integral (sinSymbol 0 t * BoundedBorelFunction.compStarAlgHom'
        (fun r : ℝ ↦ (-1 : ℝ) * r) (continuous_const.mul continuous_id).measurable
        (borelCutSymbol (fun s : ℝ ↦ (max s 0) ^ (1 / 2 : ℝ))
          (measurable_max_zero_rpow (1 / 2)) n)) (y : H))
      atTop (𝓝 ((S.realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2))).integral
        (sinBorelSymbol t) (y : H))) := by
    rw [realSpectralPVM_rpow_neg_eq hA h0, ProjValMeasure.integral_map]
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ?_ ?_ (y : H)
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound h0] with r hr
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.compStarAlgHom'_apply,
        borelCutSymbol_apply, sinSymbol_apply_nonpos hr hr, neg_one_mul,
        max_eq_left (neg_nonneg.mpr hr), ← Real.sqrt_eq_rpow]
      split_ifs
      · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
        rcases eq_or_lt_of_le hr with rfl | hr_neg
        · simp
        · have hsq_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr_neg)
          by_cases ht : t = 0
          · simp [ht]
          · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hsq_pos.ne')]
            calc |t * (Real.sin (t * Real.sqrt (-r)) / (t * Real.sqrt (-r))) * Real.sqrt (-r)|
                = |Real.sin (t * Real.sqrt (-r))| := by congr 1; field_simp [ht, hsq_pos.ne']
              _ ≤ 1 := Real.abs_sin_le_one _
      · rw [mul_zero, norm_zero]; exact zero_le_one
    · filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound h0] with r hr
      obtain ⟨N, hN⟩ := exists_nat_ge |Real.sqrt (-r)|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : |Real.sqrt (-r)| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.compStarAlgHom'_apply,
        borelCutSymbol_apply, sinSymbol_apply_nonpos hr hr, neg_one_mul,
        max_eq_left (neg_nonneg.mpr hr), ← Real.sqrt_eq_rpow, hle, ↓reduceIte,
        sinBorelSymbol_apply, BoundedBorelFunction.compStarAlgHom'_apply, ← Complex.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le hr with rfl | hr_neg
      · simp
      · have hsq_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr_neg)
        by_cases ht : t = 0
        · simp [ht]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hsq_pos.ne')]; field_simp [ht, hsq_pos.ne']
  exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ by
    dsimp only [Function.comp_apply]
    rw [sinPropagator_def, ← mul_apply_eq_comp, ← map_mul]) hlim_rhs

private lemma spectralPVM_neg_ae_pos_of_ker_eq_bot {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (h0 : A.HasUpperBound 0) (hker : A.ker = ⊥) :
    let hneg := isSelfAdjoint_neg hA
    ∀ᶠ s in ((-A).spectralPVM hneg).ae, 0 < s := by
  intro hneg
  have hneg_nn := (isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0)
  have hker_neg : (-A).ker = ⊥ := by rw [LinearPMap.ker_neg, hker]
  have hsupp_ker : LinearMap.ker ((-A).supportProj hneg).toLinearMap = ⊥ := by
    rw [← ker_eq_ker_supportProj hneg hneg_nn, hker_neg]
  have hsupp_one : (-A).supportProj hneg = 1 := by
    ext x
    have hid : ((-A).supportProj hneg) (x - ((-A).supportProj hneg) x) = 0 := by
      have hstar := isStarProjection_supportProj hneg
      rw [ContinuousLinearMap.map_sub,
        show ((-A).supportProj hneg) (((-A).supportProj hneg) x) =
          (((-A).supportProj hneg) * ((-A).supportProj hneg)) x from rfl,
        hstar.isIdempotentElem, sub_self]
    have hmem : x - ((-A).supportProj hneg) x ∈
        LinearMap.ker ((-A).supportProj hneg).toLinearMap := hid
    rw [hsupp_ker, Submodule.mem_bot, sub_eq_zero] at hmem
    simpa [one_apply_eq_self] using hmem.symm
  have hproj0 : ((-A).spectralPVM hneg).proj (Set.Ioi 0)ᶜ measurableSet_Ioi.compl = 0 := by
    rw [ProjValMeasure.proj_compl _ _ measurableSet_Ioi, ← supportProj_def, hsupp_one,
      ← ContinuousLinearMap.one_def, sub_self]
  have hmem := (((-A).spectralPVM hneg).proj_eq_zero_iff_compl_mem_ae (Set.Ioi 0)ᶜ
    measurableSet_Ioi.compl).mp hproj0
  rwa [compl_compl] at hmem

/-- When `A` is nonpositive with trivial kernel (`A.ker = ⊥`) and `x ∈ dom((-A)^{-1/2})`,
`Sin_A(t) x = sin(t (-A)^{1/2}) ((-A)^{-1/2} x)`. -/
theorem sinPropagator_eq_sin_rpow_neg_half_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (h0 : A.HasUpperBound 0) (hker : A.ker = ⊥) (t : ℝ)
    (x : ((-A).rpow (isSelfAdjoint_neg hA)
      ((isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0))
      (-(1 / 2))).domain) :
    let hneg := isSelfAdjoint_neg hA
    let hneg_nn := (isNonpositive_iff_neg_isNonnegative A).mp ((isNonpositive_def A).mpr h0)
    let S := (-A).rpow hneg hneg_nn (1 / 2)
    let Sneg := (-A).rpow hneg hneg_nn (-(1 / 2))
    sinPropagator A hA h0 t (x : H) =
      (S.realSpectralPVM (isSelfAdjoint_rpow hneg hneg_nn (1 / 2))).integral
        (sinBorelSymbol t) (Sneg x) := by
  intro hneg hneg_nn S Sneg
  let Pneg := (-A).spectralPVM hneg
  have hpos_ae := spectralPVM_neg_ae_pos_of_ker_eq_bot hA h0 hker
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_rpow hneg hneg_nn (1 / 2)
  have hpair : ∀ v : S.domain, ⟪Sneg x, S v⟫_ℂ = ⟪(x : H), (v : H)⟫_ℂ := fun v ↦ by
    let cutNeg (n : ℕ) := borelCutSymbol (fun s : ℝ ↦ (max s 0) ^ (-(1 / 2 : ℝ)))
      (measurable_max_zero_rpow (-(1 / 2))) n
    let indCut (n : ℕ) : BoundedBorelFunction ℝ := BoundedBorelFunction.ofFunction
      (fun s : ℝ ↦ if 0 < s ∧ |s ^ (-(1 / 2 : ℝ))| ≤ (n : ℝ) then (1 : ℂ) else 0)
      (measurable_const.ite (measurableSet_Ioi.inter (measurableSet_Iic.preimage
        (continuous_abs.measurable.comp (measurable_id.pow_const _)))) measurable_const)
      ⟨1, zero_le_one, fun s ↦ by split_ifs <;> simp⟩
    have hinner_eq (n : ℕ) : ⟪Pneg.integral (cutNeg n) (x : H), S v⟫_ℂ =
        ⟪(x : H), Pneg.integral (cutNeg n) (S v)⟫_ℂ := by
      have hsa : _root_.IsSelfAdjoint (Pneg.integral (cutNeg n)) := by
        change star (Pneg.integral _) = _; rw [← map_star]; congr 1; ext s
        rw [BoundedBorelFunction.star_apply, borelCutSymbol_apply]; split_ifs <;> simp
      exact hsa.isSymmetric (x : H) (S v)
    have hLHS : Tendsto (fun n : ℕ ↦ ⟪Pneg.integral (cutNeg n) (x : H), S v⟫_ℂ)
        atTop (𝓝 ⟪Sneg x, S v⟫_ℂ) :=
      (tendsto_rpow_apply hneg hneg_nn (-(1 / 2)) x).inner tendsto_const_nhds
    have hcut_v (n : ℕ) : Pneg.integral (cutNeg n) (S v) = Pneg.integral (indCut n) (v : H) := by
      have hm_lim := ((Pneg.integral (cutNeg n)).continuous.tendsto (S v)).comp
        (tendsto_rpow_apply hneg hneg_nn (1 / 2) v)
      have hm_lim2 : Tendsto (fun m : ℕ ↦ Pneg.integral (cutNeg n *
          borelCutSymbol (fun s : ℝ ↦ (max s 0) ^ (1 / 2 : ℝ))
            (measurable_max_zero_rpow (1 / 2)) m) (v : H)) atTop
          (𝓝 (Pneg.integral (indCut n) (v : H))) := by
        refine Pneg.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ?_ ?_ (v : H)
        · refine Eventually.of_forall fun m ↦ hpos_ae.mono fun s hs ↦ ?_
          simp only [cutNeg, BoundedBorelFunction.mul_apply, borelCutSymbol_apply,
            max_eq_left hs.le]
          split_ifs
          · rw [← Complex.ofReal_mul, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero,
              Complex.ofReal_one, norm_one]
          all_goals simp
        · refine hpos_ae.mono fun s hs ↦ ?_
          obtain ⟨M, hM⟩ := exists_nat_ge |s ^ (1 / 2 : ℝ)|
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
          have hsm : |s ^ (1 / 2 : ℝ)| ≤ (m : ℝ) := hM.trans (Nat.cast_le.mpr hm)
          simp only [cutNeg, indCut, BoundedBorelFunction.mul_apply, borelCutSymbol_apply,
            BoundedBorelFunction.ofFunction_apply, max_eq_left hs.le, hsm, ↓reduceIte, hs, true_and]
          split_ifs
          · rw [← Complex.ofReal_mul, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero,
              Complex.ofReal_one]
          · rw [zero_mul]
      exact tendsto_nhds_unique (hm_lim.congr fun m ↦ by
        dsimp only [Function.comp_apply]; rw [← mul_apply_eq_comp, ← map_mul]) hm_lim2
    have hRHS_v : Tendsto (fun n : ℕ ↦ Pneg.integral (cutNeg n) (S v)) atTop (𝓝 (v : H)) := by
      simp_rw [hcut_v]
      have h_dom := Pneg.tendsto_integral_apply_filter_of_dominated_convergence (l := atTop)
        (M := 1) (F := indCut) (f := 1)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun s ↦ by
          rw [show indCut n s = if 0 < s ∧ |s ^ (-(1 / 2 : ℝ))| ≤ (n : ℝ) then (1 : ℂ) else 0 from
            BoundedBorelFunction.ofFunction_apply ..]
          split_ifs <;> simp)
        (hpos_ae.mono fun s hs ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge |s ^ (-(1 / 2 : ℝ))|
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hsn : |s ^ (-2⁻¹ : ℝ)| ≤ (n : ℝ) := by
            simpa only [one_div] using hN.trans (Nat.cast_le.mpr hn)
          simp [indCut, hs, hsn]) (v : H)
      simpa only [map_one, one_apply_eq_self] using h_dom
    exact tendsto_nhds_unique (hLHS.congr fun n ↦ hinner_eq n)
      (tendsto_const_nhds.inner hRHS_v)
  have hmem_adj : Sneg x ∈ S†.domain :=
    S.mem_adjoint_domain_of_exists (Sneg x) ⟨(x : H), fun v ↦ (hpair v).symm⟩
  have hmem_S : Sneg x ∈ S.domain := by
    rwa [LinearPMap.isSelfAdjoint_def.mp hS_sa] at hmem_adj
  have hS_eq : S ⟨Sneg x, hmem_S⟩ = (x : H) := by
    have hadj := S.adjoint_apply_eq hS_sa.dense_domain ⟨Sneg x, hmem_adj⟩ fun v ↦ (hpair v).symm
    have heq := (LinearPMap.ext_iff.mp (LinearPMap.isSelfAdjoint_def.mp hS_sa)).2
      (x := (Sneg x : H)) (hf := hmem_adj) (hg := hmem_S)
    exact heq.symm.trans hadj
  conv_lhs => rw [← hS_eq]
  exact sinPropagator_rpow_half_apply h0 t ⟨Sneg x, hmem_S⟩

end Propagators

end LinearPMap

end
