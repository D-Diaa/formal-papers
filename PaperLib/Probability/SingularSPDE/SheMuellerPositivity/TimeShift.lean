/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildKernelBridge
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildUniqueness
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Factorization
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Linearity, Time-Shifted Walsh Calculus, Random-Init Mild SHE, and Markov Restarts

Under standard Lean axioms, stochastic-calculus infrastructure for the 1D whole-line
multiplicative stochastic heat
equation $\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z + \lambda Z\,\xi$ in
`ProbabilityTheory.SheCore`: linearity of whole-line mild SHE solutions, time-shifted filtrations,
space-time white noise, and Walsh integrals, random-initial-data whole-line mild SHE solutions with
$\mathcal{F}_0$-indicator closure, and Markov mild restarts for whole-line and narrow-wedge mild
SHE solutions via the Chapman–Kolmogorov semigroup identity and the stochastic Fubini theorem.

## Main declarations

* Random-init & linearity: `IsWholeLineMildSheSolutionRandomInit`,
  `isWholeLineMildSheSolutionRandomInit_iff`, `IsWholeLineMildSheSolution.toRandomInit`,
  `IsWholeLineMildSheSolutionRandomInit.{add,smul,sub,mul_indicator}`,
  `IsWholeLineMildSheSolution.{add,smul,sub}`, `mildShe_add_ae_eq`, `mildShe_smul_ae_eq`.
* Time-shifted Walsh calculus: `shiftedFiltration`, `shiftSpaceTimeKernel`, `shiftedWhiteNoise`,
  `shiftSpaceTimeIntegrand`, `shiftedWalshIntegral` (with `_def`/`@[simp]`/$L^2$ isometry API),
  `IsLineSpaceTimeWhiteNoise.shift`, `IsLineWalshIntegralFor.{shift,restrict,shift_restrict}`.
* Markov mild restarts: `shiftIccPath`, `shiftIocPath` (with `_def`/`@[simp]`/measurability),
  `IsWholeLineMildSheSolution.markov_restart`, `IsNarrowWedgeMildSheSolution.markov_restart`.
* Witnesses (under standard Lean axioms): `exists_isWholeLineMildSheSolutionRandomInit_nontrivial`,
  `not_isWholeLineMildSheSolutionRandomInit_const_one`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory.SheCore

/-! ### Private Helpers -/

section PrivateHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma measurable_add_C_Icc {T : ℝ} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (h₁ : Measurable Z₁) (h₂ : Measurable Z₂) : Measurable (fun ω ↦ Z₁ ω + Z₂ ω) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (((continuous_eval_const x).comp (continuous_eval_const t)).measurable.comp h₁).add
      (((continuous_eval_const x).comp (continuous_eval_const t)).measurable.comp h₂)

private lemma measurable_smul_C_Icc {T : ℝ} {c : Ω → ℝ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hc : Measurable c) (hZ : Measurable Z) : Measurable (fun ω ↦ c ω • Z ω) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦
    hc.mul (((continuous_eval_const x).comp (continuous_eval_const t)).measurable.comp hZ)

private lemma hasExpGrowthBound_add {μ : Measure Ω} {T : ℝ}
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (h₁ : HasExpGrowthBound μ T Z₁) (h₂ : HasExpGrowthBound μ T Z₂) :
    HasExpGrowthBound μ T (fun ω ↦ Z₁ ω + Z₂ ω) := by
  obtain ⟨C₁, hC₁, a₁, ha₁, hg₁⟩ := h₁; obtain ⟨C₂, hC₂, a₂, ha₂, hg₂⟩ := h₂
  refine ⟨2 * (C₁ + C₂), by positivity, max a₁ a₂, le_max_of_le_left ha₁, fun t x ↦
    ⟨(hg₁ t x).1.add (hg₂ t x).1, ?_⟩⟩
  have hmono : ∫ ω, ((Z₁ ω + Z₂ ω) t x) ^ 2 ∂μ ≤ ∫ ω, 2 * (Z₁ ω t x ^ 2 + Z₂ ω t x ^ 2) ∂μ :=
    integral_mono ((hg₁ t x).1.add (hg₂ t x).1).integrable_sq
      (((hg₁ t x).1.integrable_sq.add (hg₂ t x).1.integrable_sq).const_mul 2) fun ω ↦ by
        change (Z₁ ω t x + Z₂ ω t x) ^ 2 ≤ _; nlinarith [sq_nonneg (Z₁ ω t x - Z₂ ω t x)]
  rw [integral_const_mul, integral_add (hg₁ t x).1.integrable_sq (hg₂ t x).1.integrable_sq] at hmono
  have hb₁ := (hg₁ t x).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a₁ a₂) (abs_nonneg x))) hC₁)
  have hb₂ := (hg₂ t x).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right a₁ a₂) (abs_nonneg x))) hC₂)
  linarith

private lemma hasExpGrowthBound_smul {μ : Measure Ω} {T : ℝ} (c : ℝ)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : HasExpGrowthBound μ T Z) :
    HasExpGrowthBound μ T (fun ω ↦ c • Z ω) := by
  obtain ⟨C, hC, a, ha, hg⟩ := hZ
  refine ⟨c ^ 2 * C, by positivity, a, ha, fun t x ↦ ⟨(hg t x).1.const_mul c, ?_⟩⟩
  rw [show (fun ω ↦ ((c • Z ω) t x) ^ 2) = fun ω ↦ c ^ 2 * (Z ω t x) ^ 2 from
    funext fun ω ↦ by change (c * Z ω t x) ^ 2 = _; ring, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg t x).2 (sq_nonneg c)

private lemma measurable_lineHeatKernel_sub {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    Measurable (fun y : ℝ ↦ lineHeatKernel α t (x - y)) := by
  simp_rw [lineHeatKernel_of_pos hα ht]; fun_prop

private lemma integrable_lineHeatKernel_mul_of_subexp {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {f : C(ℝ, ℝ)} (hf : HasSubexpGrowth f) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * f y) := by
  obtain ⟨C, _, κ, _, hbd⟩ := hf
  refine ((integrable_lineHeatKernel_mul_exp_abs hα ht κ x).const_mul C).mono'
    ((measurable_lineHeatKernel_sub hα ht x).mul f.continuous.measurable).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_left (hbd y) (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)

private lemma lineHeatPropagator_smul_fun (α t c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lineHeatPropagator α t (fun y ↦ c * f y) x = c * lineHeatPropagator α t f x := by
  rw [lineHeatPropagator_def, lineHeatPropagator_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private lemma ae_integrable_lineHeatKernel_mul_slice {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {Y : Ω → C(ℝ, ℝ)} (hYm : Measurable Y)
    {C a : ℝ} (ha : 0 ≤ a)
    (hbd : ∀ y : ℝ, MemLp (fun ω ↦ Y ω y) 2 μ ∧ ∫ ω, (Y ω y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|))
    (x : ℝ) : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Y ω y) := by
  let F : ℝ × Ω → ℝ := fun p ↦ lineHeatKernel α t (x - p.1) * Y p.2 p.1
  have hF_m : Measurable F := ((measurable_lineHeatKernel_sub hα ht x).comp measurable_fst).mul
    (continuous_eval.measurable.comp ((hYm.comp measurable_snd).prodMk measurable_fst))
  refine ((integrable_prod_iff hF_m.aestronglyMeasurable).mpr
    ⟨.of_forall fun y ↦ ((hbd y).1.integrable one_le_two).const_mul (lineHeatKernel α t (x - y)),
      ((integrable_lineHeatKernel_mul_exp_abs hα ht a x).const_mul (C + 1)).mono'
        hF_m.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun y ↦ ?_)⟩).prod_left_ae
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    show ∫ ω, ‖F (y, ω)‖ ∂μ = lineHeatKernel α t (x - y) * ∫ ω, |Y ω y| ∂μ by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by
        simp [F, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)])]
  have h1 : ∫ ω, |Y ω y| ∂μ ≤ ∫ ω, ((Y ω y) ^ 2 + 1) ∂μ :=
    integral_mono ((hbd y).1.integrable one_le_two).abs
      ((hbd y).1.integrable_sq.add (integrable_const 1)) fun ω ↦ by
        nlinarith [sq_abs (Y ω y), sq_nonneg (|Y ω y| - 1)]
  rw [integral_add (hbd y).1.integrable_sq (integrable_const 1), integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h1
  exact (mul_le_mul_of_nonneg_left
    (show ∫ ω, |Y ω y| ∂μ ≤ (C + 1) * Real.exp (a * |y|) by
      linarith [(hbd y).2, Real.one_le_exp (mul_nonneg ha (abs_nonneg y))])
    (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)

private lemma lineHeatKernel_convolution_shift {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) :
    ∫ u : ℝ, lineHeatKernel α s (x - u) * lineHeatKernel α t (u - y) =
      lineHeatKernel α (s + t) (x - y) := by
  rw [(integral_congr_ae (.of_forall fun u ↦ by congr 2; ring)).trans
    (integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun v ↦ lineHeatKernel α s ((x - y) - v) * lineHeatKernel α t v) y),
    lineHeatKernel_convolution hα hs ht (x - y)]

private lemma lineHeatPropagator_comp_subexp {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) (x : ℝ) :
    lineHeatPropagator α s (lineHeatPropagator α t z₀) x = lineHeatPropagator α (s + t) z₀ x := by
  obtain ⟨C, hC, κ, hκ, hbd⟩ := hz₀
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ lineHeatKernel α s (x - p.1) * lineHeatKernel α t (p.1 - p.2) * z₀ p.2
  have hF_m : Measurable F := (((measurable_lineHeatKernel_sub hα hs x).comp measurable_fst).mul
    (by simp_rw [lineHeatKernel_of_pos hα ht]; fun_prop)).mul
      (z₀.continuous.measurable.comp measurable_snd)
  have hF_int : Integrable F ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (integrable_prod_iff hF_m.aestronglyMeasurable).mpr ⟨.of_forall fun u ↦
      ((integrable_lineHeatKernel_mul_of_subexp hα ht ⟨C, hC, κ, hκ, hbd⟩ u).const_mul _).congr
        (.of_forall fun y ↦ by dsimp only [F]; ring),
      ((integrable_lineHeatKernel_mul_exp_abs hα hs κ x).const_mul
        (2 * C * Real.exp (α * κ ^ 2 * t / 2))).mono'
        hF_m.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun u ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hinner : ∫ y, ‖F (u, y)‖ ≤ (lineHeatKernel α s (x - u) * C) *
        ∫ y, lineHeatKernel α t (u - y) * Real.exp (κ * |y|) := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_lineHeatKernel_mul_exp_abs hα ht κ u).const_mul _) (.of_forall fun y ↦ ?_)
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_left (hbd y)
        (mul_nonneg (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_nonneg _ _ _))).trans_eq (by ring)
    exact (hinner.trans (mul_le_mul_of_nonneg_left
      (integral_lineHeatKernel_mul_exp_abs_le hα ht hκ u)
      (mul_nonneg (lineHeatKernel_nonneg _ _ _) hC))).trans_eq (by rw [Real.exp_add]; ring)
  rw [show lineHeatPropagator α s (lineHeatPropagator α t z₀) x = ∫ u, ∫ y, F (u, y) by
      rw [lineHeatPropagator_def]; refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only; rw [lineHeatPropagator_def, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [F]; ring),
    integral_integral_swap hF_int, lineHeatPropagator_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [show (∫ u, F (u, y)) =
        (∫ u, lineHeatKernel α s (x - u) * lineHeatKernel α t (u - y)) * z₀ y from
      integral_mul_const (z₀ y) _, lineHeatKernel_convolution_shift hα hs ht x y])

omit mΩ in
private lemma lineSheMildIntegrand_add_eq {T : ℝ} (α lam : ℝ)
    (Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (t : Icc (0 : ℝ) T) (x : ℝ) :
    lineSheMildIntegrand α lam (fun ω ↦ Z₁ ω + Z₂ ω) t x =
      lineSheMildIntegrand α lam Z₁ t x + lineSheMildIntegrand α lam Z₂ t x := by
  ext sz ω; by_cases h : 0 < sz.1 ∧ sz.1 ≤ t.1
  · simp only [Pi.add_apply, lineSheMildIntegrand_of_mem _ _ _ _ _ h, ContinuousMap.add_apply]; ring
  · simp [lineSheMildIntegrand_def, h]

omit mΩ in
private lemma lineSheMildIntegrand_smul_eq {T : ℝ} (α lam c : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (t : Icc (0 : ℝ) T) (x : ℝ) :
    lineSheMildIntegrand α lam (fun ω ↦ c • Z ω) t x = c • lineSheMildIntegrand α lam Z t x := by
  ext sz ω; by_cases h : 0 < sz.1 ∧ sz.1 ≤ t.1
  · simp only [Pi.smul_apply, smul_eq_mul, lineSheMildIntegrand_of_mem _ _ _ _ _ h,
      ContinuousMap.smul_apply]; ring
  · simp [lineSheMildIntegrand_def, h]

private def shiftSpaceTimeEquiv (t₀ : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1 + t₀, z.2)
  invFun z := (z.1 - t₀, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right z.1 t₀) rfl
  right_inv z := Prod.ext (sub_add_cancel z.1 t₀) rfl
  measurable_toFun := (measurable_fst.add measurable_const).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_const).prodMk measurable_snd

private def shiftProdEquiv (t₀ : ℝ) : ((ℝ × ℝ) × Ω) ≃ᵐ ((ℝ × ℝ) × Ω) :=
  (shiftSpaceTimeEquiv t₀).prodCongr (MeasurableEquiv.refl Ω)

private lemma measurePreserving_shift_posHalfLine {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    MeasurePreserving (shiftSpaceTimeEquiv t₀) posHalfLineSpaceTimeMeasure
      (posHalfLineSpaceTimeMeasure.restrict {z : ℝ × ℝ | t₀ < z.1}) := by
  have h1 : MeasurePreserving (fun s : ℝ ↦ s + t₀) ((volume : Measure ℝ).restrict (Ioi 0))
      (((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ioi t₀)) := by
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi ht₀)]
    have h := (measurePreserving_add_right volume t₀).restrict_preimage (s := Ioi t₀)
      measurableSet_Ioi
    rwa [show (fun s : ℝ ↦ s + t₀) ⁻¹' Ioi t₀ = Ioi 0 by
      ext s; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith] at h
  have hprod := h1.prod (MeasurePreserving.id (volume : Measure ℝ))
  rwa [show ((((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ioi t₀)).prod
        (volume : Measure ℝ)) =
      posHalfLineSpaceTimeMeasure.restrict {z : ℝ × ℝ | t₀ < z.1} by
    rw [posHalfLineSpaceTimeMeasure_def]
    conv_lhs => arg 2; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]; congr 1; ext ⟨s, y⟩; simp [mem_prod, mem_Ioi]] at hprod

private lemma measurePreserving_shift_prod {μ : Measure Ω} [SigmaFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    MeasurePreserving (shiftProdEquiv (Ω := Ω) t₀) (posHalfLineSpaceTimeMeasure.prod μ)
      ((posHalfLineSpaceTimeMeasure.prod μ).restrict {p : (ℝ × ℝ) × Ω | t₀ < p.1.1}) := by
  have hprod := (measurePreserving_shift_posHalfLine ht₀).prod (MeasurePreserving.id μ)
  rwa [show (posHalfLineSpaceTimeMeasure.restrict {z : ℝ × ℝ | t₀ < z.1}).prod μ =
      (posHalfLineSpaceTimeMeasure.prod μ).restrict {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} by
    conv_lhs => arg 2; rw [← Measure.restrict_univ (μ := μ)]
    rw [Measure.prod_restrict]; congr 1; ext ⟨⟨s, y⟩, ω⟩; simp [mem_prod]] at hprod

private lemma shift_Ioc_ite_eq {t₀ a b s v : ℝ} (ha : 0 ≤ a) :
    (if t₀ < s then if a < s - t₀ ∧ s - t₀ ≤ b then v else 0 else 0) =
      if t₀ + a < s ∧ s ≤ t₀ + b then v else 0 := by
  by_cases h1 : t₀ < s <;> by_cases h2 : a < s - t₀ ∧ s - t₀ ≤ b
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨by linarith [h2.1], by linarith [h2.2]⟩]
  · rw [ite_eq_left h1, ite_eq_right h2,
      ite_eq_right fun h ↦ h2 ⟨by linarith [h.1], by linarith [h.2]⟩]
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 (by linarith [h.1])]
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 (by linarith [h.1])]

private lemma isLinePredictableWalshIntegrand_mono {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {τ T : ℝ} (hτT : τ ≤ T) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ τ H) :
    IsLinePredictableWalshIntegrand μ ℱ T H := by
  refine ⟨hH.1, ?_⟩
  have hle : lineWalshPredictableSubspace μ ℱ τ ≤ lineWalshPredictableSubspace μ ℱ T := by
    rw [lineWalshPredictableSubspace_def μ ℱ τ, lineWalshPredictableSubspace_def μ ℱ T]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro u (⟨ψ, hψ, hlp, hs, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbt, hφ, hYm, hYb, rfl⟩)
    · exact Submodule.subset_span
        (Or.inl ⟨ψ, hψ, hlp, fun z hz ↦ hs z fun hm ↦ hz ⟨hm.1, hm.2.trans hτT⟩, rfl⟩)
    · exact Submodule.subset_span
        (Or.inr ⟨a, b, φ, Y, hlp, ha, hab, hbt.trans hτT, hφ, hYm, hYb, rfl⟩)
  exact hle hH.2

end PrivateHelpers

/-! ### Random-Initial-Data Whole-Line Mild SHE Solutions and Linearity -/

section RandomInitAndLinearity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Mild Itô–Walsh solution predicate for $\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z +
\lambda Z\,\xi$ on $[0, T] \times \mathbb{R}$ with random initial datum
$Z_0 : \Omega \to C(\mathbb{R})$. -/
structure IsWholeLineMildSheSolutionRandomInit (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) (Z₀ : Ω → C(ℝ, ℝ))
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Sub-exponential second-moment growth bound. -/
  growth : HasExpGrowthBound μ T Z
  /-- Initial condition $Z(\omega, 0, x) = Z_0(\omega, x)$. -/
  init : ∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), Z om ⟨0, h0⟩ x = Z₀ om x
  /-- Mild Duhamel equation for $t \in (0, T]$ and $x \in \mathbb{R}$. -/
  mild_eq : ∀ (t : Icc (0 : ℝ) T), 0 < t.1 → ∀ x : ℝ,
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
      (fun om ↦ Z om t x) =ᵐ[μ]
        fun om ↦ lineHeatPropagator α t.1 (Z₀ om) x + J (lineSheMildIntegrand α lam Z t x) om

/-- Definitional unpacking characterization of `IsWholeLineMildSheSolutionRandomInit`. -/
@[simp, grind =] lemma isWholeLineMildSheSolutionRandomInit_iff (μ : Measure Ω)
    (ℱ : Filtration ℝ mΩ) (T : ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ)
    (Z₀ : Ω → C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀ Z ↔
      Measurable Z ∧
      (∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
      HasExpGrowthBound μ T Z ∧
      (∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), Z om ⟨0, h0⟩ x = Z₀ om x) ∧
      (∀ (t : Icc (0 : ℝ) T), 0 < t.1 → ∀ x : ℝ,
        IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
          (fun om ↦ Z om t x) =ᵐ[μ]
            fun om ↦ lineHeatPropagator α t.1 (Z₀ om) x +
              J (lineSheMildIntegrand α lam Z t x) om) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every deterministic-initial-data whole-line mild SHE solution is a random-initial-data mild
SHE solution with constant initial field `fun _ ↦ z₀`. -/
theorem IsWholeLineMildSheSolution.toRandomInit {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {z₀ : C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam (fun _ ↦ z₀) Z :=
  ⟨hZ.measurable, hZ.adapted, hZ.growth, hZ.init, hZ.mild_eq⟩

/-- Sum of two random-initial-data whole-line mild SHE solutions is a random-initial-data mild
SHE solution for the summed random initial datum. -/
theorem IsWholeLineMildSheSolutionRandomInit.add {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {Z₀₁ Z₀₂ : Ω → C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀₁ Z₁)
    (hZ₂ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀₂ Z₂) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam
      (fun ω ↦ Z₀₁ ω + Z₀₂ ω) (fun ω ↦ Z₁ ω + Z₂ ω) where
  measurable := measurable_add_C_Icc hZ₁.measurable hZ₂.measurable
  adapted t x := by
    obtain ⟨Y₁, hY₁m, hY₁⟩ := hZ₁.adapted t x; obtain ⟨Y₂, hY₂m, hY₂⟩ := hZ₂.adapted t x
    refine ⟨Y₁ + Y₂, hY₁m.add hY₂m, ?_⟩
    filter_upwards [hY₁, hY₂] with ω h1 h2; change Z₁ ω t x + Z₂ ω t x = _; rw [h1, h2]; rfl
  growth := hasExpGrowthBound_add hZ₁.growth hZ₂.growth
  init h0 ω x := by
    change Z₁ ω ⟨0, h0⟩ x + Z₂ ω ⟨0, h0⟩ x = Z₀₁ ω x + Z₀₂ ω x
    rw [hZ₁.init h0 ω x, hZ₂.init h0 ω x]
  mild_eq t ht x := by
    have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
    obtain ⟨hP₁, hm₁⟩ := hZ₁.mild_eq t ht x; obtain ⟨hP₂, hm₂⟩ := hZ₂.mild_eq t ht x
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, t.2.1.trans t.2.2⟩
    obtain ⟨_, _, a₁, ha₁, hg₁⟩ := hZ₁.growth; obtain ⟨_, _, a₂, ha₂, hg₂⟩ := hZ₂.growth
    have hi₁ : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α t.1 (x - y) * Z₀₁ ω y) := by
      rw [show Z₀₁ = fun ω ↦ Z₁ ω ⟨0, h0⟩ from funext fun ω ↦ ContinuousMap.ext fun y ↦
        (hZ₁.init h0 ω y).symm]
      exact ae_integrable_lineHeatKernel_mul_slice hα ht
        ((continuous_eval_const (⟨0, h0⟩ : Icc (0 : ℝ) T)).measurable.comp hZ₁.measurable)
        ha₁ (fun y ↦ hg₁ ⟨0, h0⟩ y) x
    have hi₂ : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α t.1 (x - y) * Z₀₂ ω y) := by
      rw [show Z₀₂ = fun ω ↦ Z₂ ω ⟨0, h0⟩ from funext fun ω ↦ ContinuousMap.ext fun y ↦
        (hZ₂.init h0 ω y).symm]
      exact ae_integrable_lineHeatKernel_mul_slice hα ht
        ((continuous_eval_const (⟨0, h0⟩ : Icc (0 : ℝ) T)).measurable.comp hZ₂.measurable)
        ha₂ (fun y ↦ hg₂ ⟨0, h0⟩ y) x
    rw [lineSheMildIntegrand_add_eq]
    refine ⟨isLinePredictableWalshIntegrand_add hP₁ hP₂, ?_⟩
    filter_upwards [hm₁, hm₂, hJ.map_add _ _ hP₁ hP₂, hi₁, hi₂] with ω h1 h2 hadd hI₁ hI₂
    have hprop : lineHeatPropagator α t.1 (Z₀₁ ω + Z₀₂ ω : C(ℝ, ℝ)) x =
        lineHeatPropagator α t.1 (Z₀₁ ω) x + lineHeatPropagator α t.1 (Z₀₂ ω) x := by
      rw [lineHeatPropagator_def, lineHeatPropagator_def, lineHeatPropagator_def,
        ← integral_add hI₁ hI₂]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_add])
    change Z₁ ω t x + Z₂ ω t x = _; rw [h1, h2, hprop, hadd, Pi.add_apply]; ring

/-- Scalar multiple of a random-initial-data whole-line mild SHE solution is a random-initial-data
mild SHE solution for the scaled random initial datum. -/
theorem IsWholeLineMildSheSolutionRandomInit.smul {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₀ : Ω → C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (c : ℝ)
    (hZ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀ Z) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam
      (fun ω ↦ c • Z₀ ω) (fun ω ↦ c • Z ω) where
  measurable := measurable_smul_C_Icc measurable_const hZ.measurable
  adapted t x := by
    obtain ⟨Y, hYm, hY⟩ := hZ.adapted t x
    refine ⟨fun ω ↦ c * Y ω, hYm.const_mul c, ?_⟩
    filter_upwards [hY] with ω h; change c * Z ω t x = c * Y ω; rw [h]
  growth := hasExpGrowthBound_smul c hZ.growth
  init h0 ω x := by change c * Z ω ⟨0, h0⟩ x = c * Z₀ ω x; rw [hZ.init h0 ω x]
  mild_eq t ht x := by
    obtain ⟨hP, hm⟩ := hZ.mild_eq t ht x; rw [lineSheMildIntegrand_smul_eq]
    refine ⟨isLinePredictableWalshIntegrand_smul c hP, ?_⟩
    filter_upwards [hm, hJ.map_smul c _ hP] with ω h1 hsm
    change c * Z ω t x = _
    rw [h1, hsm, Pi.smul_apply, smul_eq_mul, show lineHeatPropagator α t.1 (c • Z₀ ω : C(ℝ, ℝ)) x =
      c * lineHeatPropagator α t.1 (Z₀ ω) x from lineHeatPropagator_smul_fun α t.1 c (Z₀ ω) x]
    ring

/-- Difference of two random-initial-data whole-line mild SHE solutions is a random-initial-data
mild SHE solution for the difference of random initial data. -/
theorem IsWholeLineMildSheSolutionRandomInit.sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {Z₀₁ Z₀₂ : Ω → C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀₁ Z₁)
    (hZ₂ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀₂ Z₂) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam
      (fun ω ↦ Z₀₁ ω - Z₀₂ ω) (fun ω ↦ Z₁ ω - Z₂ ω) := by
  have h := hZ₁.add hJ hα (hZ₂.smul hJ (-1 : ℝ))
  rwa [show (fun ω ↦ Z₀₁ ω + (-1 : ℝ) • Z₀₂ ω) = fun ω ↦ Z₀₁ ω - Z₀₂ ω by
      ext ω x; simp [sub_eq_add_neg],
    show (fun ω ↦ Z₁ ω + (-1 : ℝ) • Z₂ ω) = fun ω ↦ Z₁ ω - Z₂ ω by
      ext ω t x; simp [sub_eq_add_neg]] at h

/-- Multiplication of a random-initial-data whole-line mild SHE solution by the indicator of an
$\mathcal{F}_0$-measurable event preserves the random-initial-data mild SHE predicate. -/
theorem IsWholeLineMildSheSolutionRandomInit.mul_indicator {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    {Z₀ : Ω → C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀ Z) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam
      (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω • Z₀ ω)
      (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω • Z ω) where
  measurable :=
    measurable_smul_C_Icc ((measurable_const.indicator hA).mono (ℱ.le 0) le_rfl) hZ.measurable
  adapted t x := by
    obtain ⟨Y, hYm, hY⟩ := hZ.adapted t x
    refine ⟨fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω,
      ((measurable_const.indicator hA).mono (ℱ.mono t.2.1) le_rfl).mul hYm, ?_⟩
    filter_upwards [hY] with ω h; change A.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω t x = _; rw [h]
  growth := by
    obtain ⟨C, hC, a, ha, hg⟩ := hZ.growth
    have hind : MemLp (A.indicator fun _ : Ω ↦ (1 : ℝ)) ⊤ μ :=
      memLp_top_of_bound ((measurable_const.indicator hA).mono (ℱ.le 0) le_rfl).aestronglyMeasurable
        1 (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
    refine ⟨C, hC, a, ha, fun t x ↦ ⟨hind.fun_mul (hg t x).1,
      (integral_mono (hind.fun_mul (hg t x).1).integrable_sq (hg t x).1.integrable_sq fun ω ↦ by
        change (A.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω t x) ^ 2 ≤ (Z ω t x) ^ 2
        by_cases hω : ω ∈ A <;> simp [hω, sq_nonneg]).trans (hg t x).2⟩⟩
  init h0 ω x := by
    change A.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω ⟨0, h0⟩ x =
      A.indicator (fun _ ↦ (1 : ℝ)) ω * Z₀ ω x
    rw [hZ.init h0 ω x]
  mild_eq t ht x := by
    obtain ⟨hP, hm⟩ := hZ.mild_eq t ht x
    have hsupp : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ∀ ω : Ω, lineSheMildIntegrand α lam Z t x z ω = 0 :=
      fun z hz ω ↦ lineSheMildIntegrand_def α lam Z t x z ω ▸
        dite_eq_right fun h ↦ not_lt.mpr hz h.1
    rw [show lineSheMildIntegrand α lam (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω • Z ω) t x =
        fun z ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * lineSheMildIntegrand α lam Z t x z ω by
      ext z ω; by_cases h : 0 < z.1 ∧ z.1 ≤ t.1
      · simp only [lineSheMildIntegrand_of_mem _ _ _ _ _ h, ContinuousMap.smul_apply, smul_eq_mul]
        ring
      · simp [lineSheMildIntegrand_def, h]]
    refine ⟨IsLineWalshIntegralFor.mul_indicator_mem_predictable le_rfl hJ hA hP hsupp, ?_⟩
    filter_upwards [hm, IsLineWalshIntegralFor.mul_indicator_ae_eq le_rfl hJ hA hP hsupp]
      with ω h1 h2
    change A.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω t x = _
    rw [h1, h2, show lineHeatPropagator α t.1
        (A.indicator (fun _ ↦ (1 : ℝ)) ω • Z₀ ω : C(ℝ, ℝ)) x =
        A.indicator (fun _ ↦ (1 : ℝ)) ω * lineHeatPropagator α t.1 (Z₀ ω) x from
      lineHeatPropagator_smul_fun α t.1 _ (Z₀ ω) x]
    ring

/-- Sum of two whole-line mild SHE solutions is a whole-line mild SHE solution for the summed
initial datum. -/
theorem IsWholeLineMildSheSolution.add {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {u₀ v₀ : C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam u₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam v₀ Z₂) :
    IsWholeLineMildSheSolution μ ℱ T J α lam (u₀ + v₀) (fun ω ↦ Z₁ ω + Z₂ ω) :=
  let ⟨h1, h2, h3, h4, h5⟩ := (IsWholeLineMildSheSolution.toRandomInit hZ₁).add hJ hα
    (IsWholeLineMildSheSolution.toRandomInit hZ₂)
  ⟨h1, h2, h3, h4, h5⟩

/-- Scalar multiple of a whole-line mild SHE solution is a whole-line mild SHE solution for the
scaled initial datum. -/
theorem IsWholeLineMildSheSolution.smul {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {u₀ : C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (c : ℝ)
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam u₀ Z) :
    IsWholeLineMildSheSolution μ ℱ T J α lam (c • u₀) (fun ω ↦ c • Z ω) :=
  let ⟨h1, h2, h3, h4, h5⟩ := (IsWholeLineMildSheSolution.toRandomInit hZ).smul hJ c
  ⟨h1, h2, h3, h4, h5⟩

/-- Difference of two whole-line mild SHE solutions is a whole-line mild SHE solution for the
difference of initial data. -/
theorem IsWholeLineMildSheSolution.sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {u₀ v₀ : C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam u₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam v₀ Z₂) :
    IsWholeLineMildSheSolution μ ℱ T J α lam (u₀ - v₀) (fun ω ↦ Z₁ ω - Z₂ ω) :=
  let ⟨h1, h2, h3, h4, h5⟩ := (IsWholeLineMildSheSolution.toRandomInit hZ₁).sub hJ hα
    (IsWholeLineMildSheSolution.toRandomInit hZ₂)
  ⟨h1, h2, h3, h4, h5⟩

/-- Pathwise additivity of whole-line mild SHE solutions via mild uniqueness. -/
theorem mildShe_add_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {u₀ v₀ : C(ℝ, ℝ)} {Z₁ Z₂ Z₃ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam u₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam v₀ Z₂)
    (hZ₃ : IsWholeLineMildSheSolution μ ℱ T J α lam (u₀ + v₀) Z₃) :
    Z₃ =ᵐ[μ] fun ω ↦ Z₁ ω + Z₂ ω :=
  mildShe_ae_eq_of_isWholeLineMildSheSolution hα hJ hZ₃
    (IsWholeLineMildSheSolution.add hJ hα hZ₁ hZ₂)

/-- Pathwise scalar homogeneity of whole-line mild SHE solutions via mild uniqueness. -/
theorem mildShe_smul_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {u₀ : C(ℝ, ℝ)} (c : ℝ) {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam u₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam (c • u₀) Z₂) :
    Z₂ =ᵐ[μ] fun ω ↦ c • Z₁ ω :=
  mildShe_ae_eq_of_isWholeLineMildSheSolution hα hJ hZ₂
    (IsWholeLineMildSheSolution.smul hJ c hZ₁)

end RandomInitAndLinearity

/-! ### Time-Shifted Filtration, Space-Time White Noise, and Walsh Integral -/

section TimeShiftedWalsh

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Time-shifted filtration $\mathcal{F}^{(t_0)}_s = \mathcal{F}_{t_0 + s}$. -/
def shiftedFiltration (ℱ : Filtration ℝ mΩ) (t₀ : ℝ) : Filtration ℝ mΩ where
  seq s := ℱ (t₀ + s)
  mono' _ _ hst := ℱ.mono (add_le_add_right hst t₀)
  le' s := ℱ.le (t₀ + s)

/-- Definitional characterization of `shiftedFiltration`. -/
lemma shiftedFiltration_def (ℱ : Filtration ℝ mΩ) (t₀ s : ℝ) :
    shiftedFiltration ℱ t₀ s = ℱ (t₀ + s) := rfl

/-- Evaluation of `shiftedFiltration` at time $s$. -/
@[simp, grind =] lemma shiftedFiltration_apply (ℱ : Filtration ℝ mΩ) (t₀ s : ℝ) :
    shiftedFiltration ℱ t₀ s = ℱ (t₀ + s) := rfl

/-- Forward time shift of a space-time test kernel:
$(\theta_{t_0} \varphi)(s, y) = \mathbf{1}_{\{t_0 < s\}} \varphi(s - t_0, y)$. -/
noncomputable def shiftSpaceTimeKernel (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if t₀ < z.1 then φ (z.1 - t₀, z.2) else 0

/-- Definitional formula for `shiftSpaceTimeKernel`. -/
lemma shiftSpaceTimeKernel_def (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    shiftSpaceTimeKernel t₀ φ z = if t₀ < z.1 then φ (z.1 - t₀, z.2) else 0 := rfl

/-- Evaluation of `shiftSpaceTimeKernel` for $s > t_0$. -/
@[simp, grind =] lemma shiftSpaceTimeKernel_of_gt {t₀ : ℝ} {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : t₀ < z.1) : shiftSpaceTimeKernel t₀ φ z = φ (z.1 - t₀, z.2) := ite_eq_left hz

/-- Vanishing of `shiftSpaceTimeKernel` for $s \le t_0$. -/
@[simp, grind =] lemma shiftSpaceTimeKernel_of_le {t₀ : ℝ} {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : z.1 ≤ t₀) : shiftSpaceTimeKernel t₀ φ z = 0 := ite_eq_right (not_lt.mpr hz)

/-- Forward time shift preserves $L^2((0, \infty) \times \mathbb{R})$ membership for $t_0 \ge 0$. -/
theorem memLp_shiftSpaceTimeKernel {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) :
    MemLp (shiftSpaceTimeKernel t₀ φ) 2 posHalfLineSpaceTimeMeasure := by
  have hS : MeasurableSet {z : ℝ × ℝ | t₀ < z.1} := measurableSet_lt measurable_const measurable_fst
  rw [show shiftSpaceTimeKernel t₀ φ =
        {z : ℝ × ℝ | t₀ < z.1}.indicator (φ ∘ (shiftSpaceTimeEquiv t₀).symm) by
      ext z; by_cases hz : t₀ < z.1 <;> simp [shiftSpaceTimeKernel, shiftSpaceTimeEquiv, hz],
    memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact hφ.comp_measurePreserving (measurePreserving_shift_posHalfLine ht₀).symm

/-- Forward time shift is an $L^2((0, \infty) \times \mathbb{R})$ inner-product isometry for
$t_0 \ge 0$. -/
theorem integral_shiftSpaceTimeKernel_mul {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (φ₁ φ₂ : ℝ × ℝ → ℝ) :
    ∫ z, shiftSpaceTimeKernel t₀ φ₁ z * shiftSpaceTimeKernel t₀ φ₂ z ∂posHalfLineSpaceTimeMeasure =
      ∫ z, φ₁ z * φ₂ z ∂posHalfLineSpaceTimeMeasure := by
  have hS : MeasurableSet {z : ℝ × ℝ | t₀ < z.1} := measurableSet_lt measurable_const measurable_fst
  rw [show (fun z ↦ shiftSpaceTimeKernel t₀ φ₁ z * shiftSpaceTimeKernel t₀ φ₂ z) =
        {z : ℝ × ℝ | t₀ < z.1}.indicator (fun z ↦
          φ₁ ((shiftSpaceTimeEquiv t₀).symm z) * φ₂ ((shiftSpaceTimeEquiv t₀).symm z)) by
      ext z; by_cases hz : t₀ < z.1 <;> simp [shiftSpaceTimeKernel, shiftSpaceTimeEquiv, hz],
    integral_indicator hS]
  exact (measurePreserving_shift_posHalfLine ht₀).symm.integral_comp
    (shiftSpaceTimeEquiv t₀).symm.measurableEmbedding (fun z ↦ φ₁ z * φ₂ z)

/-- Time-shifted space-time white noise $W^{(t_0)}(\varphi) = W(\theta_{t_0} \varphi)$. -/
noncomputable def shiftedWhiteNoise (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) :
    Ω → ℝ := W (shiftSpaceTimeKernel t₀ φ)

omit mΩ in
/-- Definitional formula for `shiftedWhiteNoise`. -/
lemma shiftedWhiteNoise_def (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) :
    shiftedWhiteNoise W t₀ φ = W (shiftSpaceTimeKernel t₀ φ) := rfl

/-- Forward time shift of a random space-time Walsh integrand:
$(\theta_{t_0} H)(s, y, \omega) = \mathbf{1}_{\{t_0 < s\}} H(s - t_0, y, \omega)$. -/
noncomputable def shiftSpaceTimeIntegrand (t₀ : ℝ) (H : ℝ × ℝ → Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  if t₀ < z.1 then H (z.1 - t₀, z.2) ω else 0

omit mΩ in
/-- Definitional formula for `shiftSpaceTimeIntegrand`. -/
lemma shiftSpaceTimeIntegrand_def (t₀ : ℝ) (H : ℝ × ℝ → Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) :
    shiftSpaceTimeIntegrand t₀ H z ω = if t₀ < z.1 then H (z.1 - t₀, z.2) ω else 0 := rfl

omit mΩ in
/-- Evaluation of `shiftSpaceTimeIntegrand` for $s > t_0$. -/
@[simp, grind =] lemma shiftSpaceTimeIntegrand_of_gt {t₀ : ℝ} {H : ℝ × ℝ → Ω → ℝ} {z : ℝ × ℝ}
    (hz : t₀ < z.1) (ω : Ω) : shiftSpaceTimeIntegrand t₀ H z ω = H (z.1 - t₀, z.2) ω :=
  ite_eq_left hz

omit mΩ in
/-- Vanishing of `shiftSpaceTimeIntegrand` for $s \le t_0$. -/
@[simp, grind =] lemma shiftSpaceTimeIntegrand_of_le {t₀ : ℝ} {H : ℝ × ℝ → Ω → ℝ} {z : ℝ × ℝ}
    (hz : z.1 ≤ t₀) (ω : Ω) : shiftSpaceTimeIntegrand t₀ H z ω = 0 :=
  ite_eq_right (not_lt.mpr hz)

/-- Time-shifted Walsh stochastic integral $J^{(t_0)}(H) = J(\theta_{t_0} H)$. -/
noncomputable def shiftedWalshIntegral (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (t₀ : ℝ)
    (H : ℝ × ℝ → Ω → ℝ) : Ω → ℝ := J (shiftSpaceTimeIntegrand t₀ H)

omit mΩ in
/-- Definitional formula for `shiftedWalshIntegral`. -/
lemma shiftedWalshIntegral_def (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (t₀ : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    shiftedWalshIntegral J t₀ H = J (shiftSpaceTimeIntegrand t₀ H) := rfl

/-- Time-shift invariance of whole-line space-time white noise for $t_0 \ge 0$. -/
theorem IsLineSpaceTimeWhiteNoise.shift {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsLineSpaceTimeWhiteNoise μ (shiftedWhiteNoise W t₀) where
  isGaussianProcess := hW.isGaussianProcess.comp_right (shiftSpaceTimeKernel t₀)
  map_zero := by
    simpa only [shiftedWhiteNoise_def, show shiftSpaceTimeKernel t₀ 0 = 0 by
      ext z; simp [shiftSpaceTimeKernel]] using hW.map_zero
  map_add φ₁ φ₂ h₁ h₂ := by
    simpa only [shiftedWhiteNoise_def, show shiftSpaceTimeKernel t₀ (φ₁ + φ₂) =
        shiftSpaceTimeKernel t₀ φ₁ + shiftSpaceTimeKernel t₀ φ₂ by
      ext z; by_cases hz : t₀ < z.1 <;> simp [shiftSpaceTimeKernel, hz]] using
      hW.map_add _ _ (memLp_shiftSpaceTimeKernel ht₀ h₁) (memLp_shiftSpaceTimeKernel ht₀ h₂)
  map_smul c φ hφ := by
    simpa only [shiftedWhiteNoise_def, show shiftSpaceTimeKernel t₀ (c • φ) =
        c • shiftSpaceTimeKernel t₀ φ by
      ext z; by_cases hz : t₀ < z.1 <;> simp [shiftSpaceTimeKernel, hz]] using
      hW.map_smul c _ (memLp_shiftSpaceTimeKernel ht₀ hφ)
  integral_eq_zero φ hφ := hW.integral_eq_zero _ (memLp_shiftSpaceTimeKernel ht₀ hφ)
  integral_mul_eq φ₁ φ₂ h₁ h₂ :=
    (hW.integral_mul_eq _ _ (memLp_shiftSpaceTimeKernel ht₀ h₁)
      (memLp_shiftSpaceTimeKernel ht₀ h₂)).trans (integral_shiftSpaceTimeKernel_mul ht₀ φ₁ φ₂)

private lemma measurableSet_gt_fst (t₀ : ℝ) : MeasurableSet {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} :=
  measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)

private lemma memLp_shiftSpaceTimeIntegrand {μ : Measure Ω} [SigmaFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {H : ℝ × ℝ → Ω → ℝ} (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    MemLp (Function.uncurry (shiftSpaceTimeIntegrand t₀ H)) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := by
  rw [show Function.uncurry (shiftSpaceTimeIntegrand t₀ H) =
        {p : (ℝ × ℝ) × Ω | t₀ < p.1.1}.indicator
          (Function.uncurry H ∘ (shiftProdEquiv (Ω := Ω) t₀).symm) by
      ext ⟨z, ω⟩; by_cases hz : t₀ < z.1
      · rw [Function.uncurry_apply_pair, shiftSpaceTimeIntegrand_of_gt hz,
          Set.indicator_of_mem (show (z, ω) ∈ {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} from hz)]; rfl
      · rw [Function.uncurry_apply_pair, shiftSpaceTimeIntegrand_of_le (not_lt.mp hz),
          Set.indicator_of_notMem (show (z, ω) ∉ {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} from hz)],
    memLp_indicator_iff_restrict (measurableSet_gt_fst (Ω := Ω) t₀).nullMeasurableSet]
  exact hH.comp_measurePreserving (measurePreserving_shift_prod ht₀).symm

private lemma integral_sq_shiftSpaceTimeIntegrand {μ : Measure Ω} [SigmaFinite μ]
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (H : ℝ × ℝ → Ω → ℝ) :
    ∫ q, (shiftSpaceTimeIntegrand t₀ H q.1 q.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ∫ q, (H q.1 q.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  rw [show (fun q : (ℝ × ℝ) × Ω ↦ (shiftSpaceTimeIntegrand t₀ H q.1 q.2) ^ 2) =
        {p : (ℝ × ℝ) × Ω | t₀ < p.1.1}.indicator
          (fun q ↦ (Function.uncurry H ((shiftProdEquiv (Ω := Ω) t₀).symm q)) ^ 2) by
      ext ⟨z, ω⟩; by_cases hz : t₀ < z.1
      · rw [shiftSpaceTimeIntegrand_of_gt hz,
          Set.indicator_of_mem (show (z, ω) ∈ {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} from hz)]; rfl
      · rw [shiftSpaceTimeIntegrand_of_le (not_lt.mp hz), zero_pow two_ne_zero,
          Set.indicator_of_notMem (show (z, ω) ∉ {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} from hz)],
    integral_indicator (measurableSet_gt_fst (Ω := Ω) t₀)]
  exact (measurePreserving_shift_prod ht₀).symm.integral_comp
    (shiftProdEquiv (Ω := Ω) t₀).symm.measurableEmbedding (fun q ↦ (H q.1 q.2) ^ 2)

private noncomputable def shiftProdCLM {μ : Measure Ω} [SigmaFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) →L[ℝ]
      Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  have hS : MeasurableSet {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} := measurableSet_gt_fst t₀
  have hmem : ∀ u : Lp ℝ 2 ν,
      MemLp (Function.uncurry (shiftSpaceTimeIntegrand t₀ (Function.curry (u : _ → ℝ)))) 2 ν :=
    fun u ↦ memLp_shiftSpaceTimeIntegrand ht₀ (Lp.memLp u)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        have hae := (ae_restrict_iff' hS).mp
          ((measurePreserving_shift_prod (μ := μ) ht₀).symm.quasiMeasurePreserving.ae
            (Lp.coeFn_add u v))
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, hae] with q h0 hadd hu hv hq
        rw [h0, hadd, Pi.add_apply, hu, hv]
        change shiftSpaceTimeIntegrand t₀ _ q.1 q.2 =
          shiftSpaceTimeIntegrand t₀ _ q.1 q.2 + shiftSpaceTimeIntegrand t₀ _ q.1 q.2
        by_cases h : t₀ < q.1.1
        · simp only [shiftSpaceTimeIntegrand_of_gt h]; exact hq h
        · simp [shiftSpaceTimeIntegrand_of_le (not_lt.mp h)]
      map_smul' := fun c u ↦ Lp.ext <| by
        have hae := (ae_restrict_iff' hS).mp
          ((measurePreserving_shift_prod (μ := μ) ht₀).symm.quasiMeasurePreserving.ae
            (Lp.coeFn_smul c u))
        filter_upwards [(hmem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _), (hmem u).coeFn_toLp, hae] with q h0 hsm hu hq
        simp only [RingHom.id_apply]; rw [h0, hsm, Pi.smul_apply, hu]
        change shiftSpaceTimeIntegrand t₀ _ q.1 q.2 = c • shiftSpaceTimeIntegrand t₀ _ q.1 q.2
        by_cases h : t₀ < q.1.1
        · simp only [shiftSpaceTimeIntegrand_of_gt h]; exact hq h
        · simp [shiftSpaceTimeIntegrand_of_le (not_lt.mp h)] }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(hmem u).toLp _‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_sq_toLp_eq_integral_sq (hmem u), ← real_inner_self_eq_norm_sq, L2.inner_def]
        have h2 : (∫ q, inner ℝ ((u : _ → ℝ) q) ((u : _ → ℝ) q) ∂ν) = ∫ q, ((u : _ → ℝ) q) ^ 2 ∂ν :=
          integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
        rw [h2]; exact integral_sq_shiftSpaceTimeIntegrand ht₀ (Function.curry (u : _ → ℝ))
      nlinarith [norm_nonneg ((hmem u).toLp _), norm_nonneg u]

private lemma shiftProdCLM_toLp {μ : Measure Ω} [SigmaFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {F : (ℝ × ℝ) × Ω → ℝ} (hF : MemLp F 2 (posHalfLineSpaceTimeMeasure.prod μ))
    {G : (ℝ × ℝ) × Ω → ℝ} (hG : MemLp G 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (heq : Function.uncurry (shiftSpaceTimeIntegrand t₀ (Function.curry F)) = G) :
    shiftProdCLM ht₀ (hF.toLp F) = hG.toLp G := Lp.ext <| by
  have hae := (ae_restrict_iff' (measurableSet_gt_fst (Ω := Ω) t₀)).mp
    ((measurePreserving_shift_prod (μ := μ) ht₀).symm.quasiMeasurePreserving.ae hF.coeFn_toLp)
  have hmem := memLp_shiftSpaceTimeIntegrand ht₀
    (H := Function.curry (hF.toLp F : _ → ℝ)) (Lp.memLp (hF.toLp F))
  filter_upwards [hmem.coeFn_toLp, hG.coeFn_toLp, hae] with q h1 h2 hq
  change (hmem.toLp _ : _ → ℝ) q = _; rw [h1, h2, ← heq]
  change shiftSpaceTimeIntegrand t₀ _ q.1 q.2 = shiftSpaceTimeIntegrand t₀ _ q.1 q.2
  by_cases h : t₀ < q.1.1
  · simp only [shiftSpaceTimeIntegrand_of_gt h]; exact hq h
  · simp [shiftSpaceTimeIntegrand_of_le (not_lt.mp h)]

private lemma isLinePredictableWalshIntegrand_shift {μ : Measure Ω} [SigmaFinite μ]
    {ℱ : Filtration ℝ mΩ} {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ (shiftedFiltration ℱ t₀) (T - t₀) H) :
    IsLinePredictableWalshIntegrand μ ℱ T (shiftSpaceTimeIntegrand t₀ H) := by
  have hHs := memLp_shiftSpaceTimeIntegrand ht₀ hH.1
  refine ⟨hHs, ?_⟩
  rw [← shiftProdCLM_toLp ht₀ hH.1 hHs rfl]
  have hle : lineWalshPredictableSubspace μ (shiftedFiltration ℱ t₀) (T - t₀) ≤
      (lineWalshPredictableSubspace μ ℱ T).comap (shiftProdCLM ht₀).toLinearMap := by
    rw [lineWalshPredictableSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (shiftProdCLM ht₀).continuous)
    rintro _ (⟨ψ, hψ, hlp, hsupp, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩)
    · have hlps := memLp_shiftSpaceTimeIntegrand ht₀ (H := fun z _ ↦ ψ z) hlp
      change shiftProdCLM ht₀ (hlp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ T
      rw [shiftProdCLM_toLp ht₀ hlp hlps rfl]
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl
        ⟨shiftSpaceTimeKernel t₀ ψ, memLp_shiftSpaceTimeKernel ht₀ hψ, hlps, fun z hz ↦ ?_, rfl⟩))
      by_cases h : t₀ < z.1
      · rw [shiftSpaceTimeKernel_of_gt h]
        exact hsupp _ fun hm ↦ hz ⟨ht₀.trans_lt h, by linarith [hm.2]⟩
      · exact shiftSpaceTimeKernel_of_le (not_lt.mp h)
    · have heq : Function.uncurry (shiftSpaceTimeIntegrand t₀
          (Function.curry fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)) =
          fun p : (ℝ × ℝ) × Ω ↦
            if t₀ + a < p.1.1 ∧ p.1.1 ≤ t₀ + b then φ p.1.2 * Y p.2 else 0 :=
        funext fun ⟨_, _⟩ ↦ shift_Ioc_ite_eq ha
      have hlps : MemLp (fun p : (ℝ × ℝ) × Ω ↦
          if t₀ + a < p.1.1 ∧ p.1.1 ≤ t₀ + b then φ p.1.2 * Y p.2 else 0) 2
          (posHalfLineSpaceTimeMeasure.prod μ) :=
        heq ▸ memLp_shiftSpaceTimeIntegrand ht₀
          (H := fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) hlp
      change shiftProdCLM ht₀ (hlp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ T
      rw [shiftProdCLM_toLp ht₀ hlp hlps heq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
        ⟨t₀ + a, t₀ + b, φ, Y, hlps, add_nonneg ht₀ ha, add_le_add_right hab t₀,
          by linarith, hφ, hYm, hYb, rfl⟩))
  exact hle hH.2

/-- Time-shift invariance of any whole-line Walsh stochastic integral `IsLineWalshIntegralFor`
for any forward shift $t_0 \ge 0$. -/
theorem IsLineWalshIntegralFor.shift {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsLineWalshIntegralFor μ (shiftedFiltration ℱ t₀) (T - t₀)
      (shiftedWhiteNoise W t₀) (shiftedWalshIntegral J t₀) where
  whiteNoise := IsLineSpaceTimeWhiteNoise.shift hJ.whiteNoise ht₀
  causal_past s hs ψ hψ hsupp := by
    refine hJ.causal_past (t₀ + s) (add_nonneg ht₀ hs) (shiftSpaceTimeKernel t₀ ψ)
      (memLp_shiftSpaceTimeKernel ht₀ hψ) fun z hz ↦ ?_
    rw [shiftSpaceTimeKernel_of_gt (by linarith)]; exact hsupp _ (by dsimp; linarith)
  indep_future s hs ψ hψ hsupp A hA := by
    refine hJ.indep_future (t₀ + s) (add_nonneg ht₀ hs) (shiftSpaceTimeKernel t₀ ψ)
      (memLp_shiftSpaceTimeKernel ht₀ hψ) (fun z hz ↦ ?_) A hA
    by_cases h : t₀ < z.1
    · rw [shiftSpaceTimeKernel_of_gt h]; exact hsupp _ (by dsimp; linarith)
    · exact shiftSpaceTimeKernel_of_le (not_lt.mp h)
  det_eq ψ hψ hsupp := by
    refine hJ.det_eq (shiftSpaceTimeKernel t₀ ψ) (memLp_shiftSpaceTimeKernel ht₀ hψ) fun z hz ↦ ?_
    by_cases h : t₀ < z.1
    · rw [shiftSpaceTimeKernel_of_gt h]
      exact hsupp _ fun hm ↦ hz ⟨ht₀.trans_lt h, by linarith [hm.2]⟩
    · exact shiftSpaceTimeKernel_of_le (not_lt.mp h)
  rect_eq a b ha hab hbT φ hφ Y hYm hYb := by
    simpa only [shiftedWalshIntegral_def, shiftedWhiteNoise_def,
      show shiftSpaceTimeIntegrand t₀ (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) =
        fun z ω ↦ if t₀ + a < z.1 ∧ z.1 ≤ t₀ + b then φ z.2 * Y ω else 0 from
        funext fun _ ↦ funext fun _ ↦ shift_Ioc_ite_eq ha,
      show shiftSpaceTimeKernel t₀ (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) =
        fun z ↦ if t₀ + a < z.1 ∧ z.1 ≤ t₀ + b then φ z.2 else 0 from
        funext fun _ ↦ shift_Ioc_ite_eq ha] using
      hJ.rect_eq (t₀ + a) (t₀ + b) (add_nonneg ht₀ ha) (add_le_add_right hab t₀) (by linarith)
        φ hφ Y hYm hYb
  map_add H₁ H₂ hH₁ hH₂ := by
    have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
    simpa only [shiftedWalshIntegral_def, show shiftSpaceTimeIntegrand t₀ (H₁ + H₂) =
        shiftSpaceTimeIntegrand t₀ H₁ + shiftSpaceTimeIntegrand t₀ H₂ by
      ext z ω; by_cases h : t₀ < z.1 <;> simp [shiftSpaceTimeIntegrand, h]] using
      hJ.map_add _ _ (isLinePredictableWalshIntegrand_shift ht₀ hH₁)
        (isLinePredictableWalshIntegrand_shift ht₀ hH₂)
  map_smul c H hH := by
    have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
    simpa only [shiftedWalshIntegral_def, show shiftSpaceTimeIntegrand t₀ (c • H) =
        c • shiftSpaceTimeIntegrand t₀ H by
      ext z ω; by_cases h : t₀ < z.1 <;> simp [shiftSpaceTimeIntegrand, h]] using
      hJ.map_smul c _ (isLinePredictableWalshIntegrand_shift ht₀ hH)
  isometry H hH := by
    have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
    obtain ⟨h1, h2, h3⟩ := hJ.isometry _ (isLinePredictableWalshIntegrand_shift ht₀ hH)
    exact ⟨h1, h2, h3.trans (integral_sq_shiftSpaceTimeIntegrand ht₀ H)⟩

/-- Horizon restriction of any whole-line Walsh stochastic integral `IsLineWalshIntegralFor` from
horizon $T$ to any smaller horizon $\tau \le T$. -/
theorem IsLineWalshIntegralFor.restrict {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T τ : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hτT : τ ≤ T) :
    IsLineWalshIntegralFor μ ℱ τ W J where
  whiteNoise := hJ.whiteNoise
  causal_past := hJ.causal_past
  indep_future := hJ.indep_future
  det_eq ψ hψ hsupp := hJ.det_eq ψ hψ fun z hz ↦ hsupp z fun hm ↦ hz ⟨hm.1, hm.2.trans hτT⟩
  rect_eq a b ha hab hbτ := hJ.rect_eq a b ha hab (hbτ.trans hτT)
  map_add H₁ H₂ hH₁ hH₂ :=
    hJ.map_add H₁ H₂ (isLinePredictableWalshIntegrand_mono hτT hH₁)
      (isLinePredictableWalshIntegrand_mono hτT hH₂)
  map_smul c H hH := hJ.map_smul c H (isLinePredictableWalshIntegrand_mono hτT hH)
  isometry H hH := hJ.isometry H (isLinePredictableWalshIntegrand_mono hτT hH)

/-- Combined time-shift and horizon restriction for `IsLineWalshIntegralFor`: for $t_0 \ge 0$ and
$t_0 + \tau \le T$, `shiftedWalshIntegral J t₀` is a whole-line Walsh integral on $(0, \tau]$ with
respect to `shiftedFiltration ℱ t₀` and `shiftedWhiteNoise W t₀`. -/
theorem IsLineWalshIntegralFor.shift_restrict {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T t₀ τ : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) :
    IsLineWalshIntegralFor μ (shiftedFiltration ℱ t₀) τ
      (shiftedWhiteNoise W t₀) (shiftedWalshIntegral J t₀) :=
  IsLineWalshIntegralFor.restrict (IsLineWalshIntegralFor.shift hJ ht₀) (by linarith)

end TimeShiftedWalsh

/-! ### Path Time-Shift Maps and Markov Mild Restarts -/

section MarkovRestarts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Forward time-shift map on closed-interval paths
$C([0, T], C(\mathbb{R})) \to C([0, \tau], C(\mathbb{R}))$, $(S_{t_0} F)(s) = F(t_0 + s)$. -/
def shiftIccPath {T t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T)
    (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) :=
  F.comp ⟨fun s : Icc (0 : ℝ) τ ↦ ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩,
    by fun_prop⟩

/-- Definitional formula for `shiftIccPath`. -/
lemma shiftIccPath_def {T t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T)
    (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    shiftIccPath ht₀ hτ F =
      F.comp ⟨fun s : Icc (0 : ℝ) τ ↦ ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩,
        by fun_prop⟩ := rfl

/-- Pointwise evaluation of `shiftIccPath`. -/
@[simp, grind =] lemma shiftIccPath_apply {T t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T)
    (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (s : Icc (0 : ℝ) τ) :
    shiftIccPath ht₀ hτ F s = F ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ := rfl

/-- Borel measurability of the path time-shift map `shiftIccPath ht₀ hτ`. -/
lemma measurable_shiftIccPath {T t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) :
    Measurable (shiftIccPath ht₀ hτ) :=
  ContinuousMap.measurable_iff_eval.mpr fun s ↦
    (continuous_eval_const
      (⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ : Icc (0 : ℝ) T)).measurable

/-- Forward time-shift map on half-open-interval paths
$C((0, T], C(\mathbb{R})) \to C([0, \tau], C(\mathbb{R}))$, $(S_{t_1} F)(s) = F(t_1 + s)$
for $t_1 > 0$. -/
def shiftIocPath {T t₁ τ : ℝ} (ht₁ : 0 < t₁) (hτ : t₁ + τ ≤ T)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) :=
  F.comp ⟨fun s : Icc (0 : ℝ) τ ↦ ⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩,
    by fun_prop⟩

/-- Definitional formula for `shiftIocPath`. -/
lemma shiftIocPath_def {T t₁ τ : ℝ} (ht₁ : 0 < t₁) (hτ : t₁ + τ ≤ T)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    shiftIocPath ht₁ hτ F =
      F.comp ⟨fun s : Icc (0 : ℝ) τ ↦ ⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩,
        by fun_prop⟩ := rfl

/-- Pointwise evaluation of `shiftIocPath`. -/
@[simp, grind =] lemma shiftIocPath_apply {T t₁ τ : ℝ} (ht₁ : 0 < t₁) (hτ : t₁ + τ ≤ T)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (s : Icc (0 : ℝ) τ) :
    shiftIocPath ht₁ hτ F s = F ⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ := rfl

/-- Borel measurability of the path time-shift map `shiftIocPath ht₁ hτ`. -/
lemma measurable_shiftIocPath {T t₁ τ : ℝ} (ht₁ : 0 < t₁) (hτ : t₁ + τ ≤ T) :
    Measurable (shiftIocPath ht₁ hτ) :=
  ContinuousMap.measurable_iff_eval.mpr fun s ↦
    (continuous_eval_const
      (⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ : Ioc (0 : ℝ) T)).measurable

private lemma continuous_toLp_sheKernelIntegrand_slice {μ : Measure Ω}
    {T α : ℝ} (lam : ℝ) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {t₀ : ℝ}
    (hMem1 : ∀ u : ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u))) 2
      (posHalfLineSpaceTimeMeasure.prod μ))
    (hcut : ∀ (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
      ∃ hMem : ∀ p : ℝ × ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ),
        Continuous (fun u : ℝ ↦
          (hMem (t₀, u)).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ (t₀, u))))) :
    Continuous (fun u : ℝ ↦
      (hMem1 u).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u)))) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  let R : ℝ := |u₀| + 2; let ψ : ℝ → ℝ := fun u ↦ max 0 (min 1 (R + 1 - |u|))
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1))
      fun u hu ↦ by
        simp only [Function.mem_support, ne_eq, ψ] at hu
        exact abs_le.mp (by
          by_contra hlt; push Not at hlt
          have hle : R + 1 - |u| ≤ 0 := by linarith
          exact hu (by rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]))
  obtain ⟨hMemψ, hcontψ⟩ := hcut ψ (by dsimp only [ψ]; fun_prop) hψ_supp
  refine hcontψ.continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (show |u₀| < R by dsimp only [R]; linarith)] with u hu
  have hψ1 : ψ u = 1 := by
    change |u| < R at hu; dsimp only [ψ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  refine Lp.ext ?_
  filter_upwards [(hMemψ (t₀, u)).coeFn_toLp, (hMem1 u).coeFn_toLp] with q h1 h2
  rw [h1, h2]
  change sheKernelIntegrand α lam Z ψ (t₀, u) q.1 q.2 =
    sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u) q.1 q.2
  by_cases h : t₀ ∈ Ioc (0 : ℝ) T ∧ 0 < q.1.1 ∧ q.1.1 ≤ t₀
  · rw [sheKernelIntegrand_of_mem _ _ _ _ (p := (t₀, u)) (sz := q.1) h,
      sheKernelIntegrand_of_mem _ _ _ _ (p := (t₀, u)) (sz := q.1) h, hψ1]
  · rw [sheKernelIntegrand_of_not_mem _ _ _ _ (p := (t₀, u)) (sz := q.1) h,
      sheKernelIntegrand_of_not_mem _ _ _ _ (p := (t₀, u)) (sz := q.1) h]

private lemma integrable_heatKernel_mul_sqrt_sq_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {Y : Ω → C(ℝ, ℝ)} (hYm : Measurable Y)
    {d : ℝ → ℝ} (hd_cont : Continuous d) {B A : ℝ} (hB : 0 ≤ B)
    (hsq_bd : ∀ u : ℝ, ∫ ω, (Y ω u - d u) ^ 2 ∂μ ≤ B * Real.exp (A * |u|)) (x : ℝ) :
    Integrable (fun u : ℝ ↦ lineHeatKernel α s (x - u) *
      Real.sqrt (∫ ω, (Y ω u - d u) ^ 2 ∂μ)) := by
  have hmY : Measurable (fun p : ℝ × Ω ↦ Y p.2 p.1) :=
    continuous_eval.measurable.comp ((hYm.comp measurable_snd).prodMk measurable_fst)
  have hsq_m : Measurable (fun u : ℝ ↦ ∫ ω, (Y ω u - d u) ^ 2 ∂μ) :=
    ((hmY.sub (hd_cont.measurable.comp measurable_fst)).pow_const
      2).stronglyMeasurable.integral_prod_right'.measurable
  refine ((integrable_lineHeatKernel_mul_exp_abs hα hs (A / 2) x).const_mul (Real.sqrt B)).mono'
    ((measurable_lineHeatKernel_sub hα hs x).mul
      (Real.continuous_sqrt.measurable.comp hsq_m)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.sqrt_nonneg _))]
  have hrt : Real.sqrt (∫ ω, (Y ω u - d u) ^ 2 ∂μ) ≤ Real.sqrt B * Real.exp ((A / 2) * |u|) :=
    (Real.sqrt_le_sqrt (hsq_bd u)).trans_eq (by
      rw [Real.sqrt_mul hB, ← Real.exp_half]; congr 2; ring)
  exact (mul_le_mul_of_nonneg_left hrt (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)

private lemma integral_sq_sub_const_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 2 ∂μ ≤ 2 * (∫ ω, f ω ^ 2 ∂μ) + 2 * c ^ 2 := by
  have h1 : Integrable (fun ω ↦ (f ω - c) ^ 2) μ := (hf.sub (memLp_const c)).integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * f ω ^ 2 + 2 * c ^ 2) μ :=
    (hf.integrable_sq.const_mul 2).add (integrable_const (2 * c ^ 2))
  have h := integral_mono h1 h2 fun ω ↦ by nlinarith [sq_nonneg (f ω + c)]
  rwa [integral_add (hf.integrable_sq.const_mul 2) (integrable_const (2 * c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h

omit mΩ in
private lemma shift_sheKernelIntegrand_fut_eq {T α lam t₀ τ : ℝ} (ht₀ : 0 < t₀) (hτ : t₀ + τ ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (s : Icc (0 : ℝ) τ) (x : ℝ) :
    (fun z ω ↦ if t₀ < z.1 then
        sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀ + s.1, x) z ω else 0) =
      shiftSpaceTimeIntegrand t₀
        (lineSheMildIntegrand α lam (fun ω ↦ shiftIocPath ht₀ hτ (Z ω)) s x) := by
  ext z ω
  by_cases h1 : t₀ < z.1
  · by_cases h2 : z.1 ≤ t₀ + s.1
    · rw [ite_eq_left h1, shiftSpaceTimeIntegrand_of_gt h1,
        sheKernelIntegrand_of_mem _ _ _ _ (p := (t₀ + s.1, x)) (sz := z)
          ⟨⟨by linarith [s.2.1], by linarith [s.2.2]⟩, ht₀.trans h1, h2⟩,
        lineSheMildIntegrand_of_mem _ _ _ _ _ (sz := (z.1 - t₀, z.2)) ⟨by linarith, by linarith⟩]
      simp only [shiftIocPath_apply, mul_one]
      rw [show t₀ + s.1 - z.1 = s.1 - (z.1 - t₀) by ring,
        show (⟨z.1, ⟨ht₀.trans h1, h2.trans (by linarith [s.2.2])⟩⟩ : Ioc (0 : ℝ) T) =
          ⟨t₀ + (z.1 - t₀), ⟨by linarith, by linarith [s.2.2]⟩⟩ from Subtype.ext (by ring)]
    · rw [ite_eq_left h1, shiftSpaceTimeIntegrand_of_gt h1,
        sheKernelIntegrand_of_not_mem _ _ _ _ (p := (t₀ + s.1, x)) (sz := z) (fun hm ↦ h2 hm.2.2),
        lineSheMildIntegrand_def, dite_eq_right (fun hm ↦ h2 (by linarith [hm.2]))]
  · rw [ite_eq_right h1, shiftSpaceTimeIntegrand_of_le (not_lt.mp h1)]

private lemma markov_restart_fubini_core {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam t₀ s : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀) (hs : 0 < s) (ht₀s : t₀ + s ≤ T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    {d : ℝ → ℝ} (hd_cont : Continuous d) {d_next : ℝ} (x : ℝ)
    (hd_int : Integrable (fun u : ℝ ↦ lineHeatKernel α s (x - u) * d u))
    (hd_conv : lineHeatPropagator α s d x = d_next) {C a : ℝ} (ha : 0 ≤ a)
    (hZ_slice_bd : ∀ u : ℝ, MemLp (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ u) 2 μ ∧
      ∫ ω, (Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ u) ^ 2 ∂μ ≤ C * Real.exp (a * |u|))
    (hH_int_bd : Integrable (fun u : ℝ ↦ lineHeatKernel α s (x - u) *
      Real.sqrt (∫ ω, (Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ u - d u) ^ 2 ∂μ)))
    (hH_pred : ∀ u : ℝ, IsLinePredictableWalshIntegrand μ ℱ T
      (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u)))
    (hZ_t₀_eq : ∀ u : ℝ, (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ u) =ᵐ[μ]
      fun ω ↦ d u + J (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u)) ω)
    (hH_cont : Continuous (fun u : ℝ ↦ (hH_pred u).1.toLp
      (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u)))))
    (hH_full_pred : IsLinePredictableWalshIntegrand μ ℱ T
      (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀ + s, x)))
    (hZ_full_eq : (fun ω ↦ Z ω ⟨t₀ + s, ⟨by linarith, ht₀s⟩⟩ x) =ᵐ[μ]
      fun ω ↦ d_next + J (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀ + s, x)) ω) :
    (fun ω ↦ Z ω ⟨t₀ + s, ⟨by linarith, ht₀s⟩⟩ x) =ᵐ[μ]
      fun ω ↦ lineHeatPropagator α s (Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩) x +
        J (fun z ω ↦ if t₀ < z.1 then
          sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀ + s, x) z ω else 0) ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ht₀_mem : t₀ ∈ Ioc (0 : ℝ) T := ⟨ht₀, by linarith⟩
  let ht₀s_mem : t₀ + s ∈ Ioc (0 : ℝ) T := ⟨by linarith, ht₀s⟩
  let ρ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (lineHeatKernel α s (x - u))
  have hρ_m : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_lineHeatKernel_sub hα hs x)
  let ν : Measure ℝ := (volume : Measure ℝ).withDensity ρ
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_lineHeatKernel hα hs).comp_sub_left x)
        (.of_forall fun _ ↦ lineHeatKernel_nonneg _ _ _),
      integral_sub_left_eq_self (lineHeatKernel α s) volume x,
      integral_lineHeatKernel hα hs, ENNReal.ofReal_one]⟩
  have hρ_fin : ∀ᵐ u ∂(volume : Measure ℝ), ρ u < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_ν : ∀ f : ℝ → ℝ, ∫ u, f u ∂ν = ∫ u, lineHeatKernel α s (x - u) * f u := fun f ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hρ_m hρ_fin]
    exact integral_congr_ae (.of_forall fun u ↦ by
      dsimp only [ρ]; rw [ENNReal.toReal_ofReal (lineHeatKernel_nonneg _ _ _), smul_eq_mul])
  let H : ℝ → ℝ × ℝ → Ω → ℝ := fun u ↦ sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀, u)
  let g : ℝ → Ω → ℝ := fun u ω ↦ Z ω ⟨t₀, ht₀_mem⟩ u - d u
  have hg_eq : ∀ u : ℝ, g u =ᵐ[μ] J (H u) := fun u ↦ (hZ_t₀_eq u).mono fun ω hω ↦ by
    have hω' : Z ω ⟨t₀, ht₀_mem⟩ u = d u + J (H u) ω := hω; dsimp only [g]; rw [hω']; ring
  have hH_meas : AEStronglyMeasurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)) :=
    ((measurable_sheKernelIntegrand α lam hZm measurable_const).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  have hH_int : Integrable (fun u : ℝ ↦
      Real.sqrt (∫ q, H u q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hρ_m hρ_fin]
    refine hH_int_bd.congr (.of_forall fun u ↦ ?_)
    dsimp only [ρ]; rw [ENNReal.toReal_ofReal (lineHeatKernel_nonneg _ _ _), smul_eq_mul,
      ← (hJ.isometry (H u) (hH_pred u)).2.2]
    congr 2; exact integral_congr_ae ((hg_eq u).mono fun ω hω ↦ by
      have hω' : Z ω ⟨t₀, ht₀_mem⟩ u - d u = J (H u) ω := hω; dsimp only; rw [hω'])
  have hJH_asm : AEStronglyMeasurable
      (fun u : ℝ ↦ (hJ.isometry (H u) (hH_pred u)).1.toLp (J (H u))) ν := by
    rw [show (fun u : ℝ ↦ (hJ.isometry (H u) (hH_pred u)).1.toLp (J (H u))) =
        fun u ↦ (IsLineWalshIntegralFor.toLinearIsometry hJ)
          ⟨(hH_pred u).1.toLp (Function.uncurry (H u)), (hH_pred u).2⟩
      from funext fun u ↦ Lp.ext ((hJ.isometry (H u) (hH_pred u)).1.coeFn_toLp.trans
        (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ (hH_pred u)).symm)]
    exact ((IsLineWalshIntegralFor.toLinearIsometry hJ).continuous.comp
      (hH_cont.subtype_mk _)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g q.1 q.2) (ν.prod μ) :=
    ((continuous_eval.measurable.comp
      ((((continuous_eval_const (⟨t₀, ht₀_mem⟩ : Ioc (0 : ℝ) T)).measurable.comp hZm).comp
        measurable_snd).prodMk measurable_fst)).sub
      (hd_cont.measurable.comp measurable_fst)).aestronglyMeasurable
  obtain ⟨hpred_int, hae_fub⟩ := stochastic_fubini_of_ae_eq_of_aestronglyMeasurable hJ
    hH_pred hH_meas hH_int hJH_asm hg_meas (.of_forall hg_eq)
  let H_full := sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₀ + s, x)
  let H_past : ℝ × ℝ → Ω → ℝ := fun z ω ↦ if z.1 ≤ t₀ then H_full z ω else 0
  let H_fut : ℝ × ℝ → Ω → ℝ := fun z ω ↦ if t₀ < z.1 then H_full z ω else 0
  have hae_past : Function.uncurry (fun z ω ↦ ∫ u, H u z ω ∂ν) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H_past := by
    have hne : ∀ᵐ q ∂(posHalfLineSpaceTimeMeasure.prod μ), q.1.1 ≠ t₀ := by
      rw [posHalfLineSpaceTimeMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t₀))))
    filter_upwards [hne] with ⟨⟨r, y⟩, ω⟩ hr_ne
    change (∫ u, H u (r, y) ω ∂ν) = H_past (r, y) ω; rw [hint_ν]
    by_cases hr : 0 < r ∧ r ≤ t₀
    · rw [show (fun u : ℝ ↦ lineHeatKernel α s (x - u) * H u (r, y) ω) =
          fun u ↦ (lam * Z ω ⟨r, ⟨hr.1, hr.2.trans ht₀_mem.2⟩⟩ y) *
            (lineHeatKernel α s (x - u) * lineHeatKernel α (t₀ - r) (u - y)) from funext fun u ↦ by
              dsimp only [H]; rw [sheKernelIntegrand_of_mem _ _ _ _ (p := (t₀, u)) (sz := (r, y))
                ⟨ht₀_mem, hr.1, hr.2⟩]; ring,
        integral_const_mul,
        lineHeatKernel_convolution_shift hα hs (sub_pos.mpr (lt_of_le_of_ne hr.2 hr_ne)) x y,
        show s + (t₀ - r) = (t₀ + s) - r by ring]
      dsimp only [H_past, H_full]
      rw [ite_eq_left hr.2, sheKernelIntegrand_of_mem _ _ _ _ (p := (t₀ + s, x)) (sz := (r, y))
        ⟨ht₀s_mem, hr.1, by linarith⟩]; ring
    · have h0L : ∀ u : ℝ, lineHeatKernel α s (x - u) * H u (r, y) ω = 0 := fun u ↦ by
        dsimp only [H]; rw [sheKernelIntegrand_of_not_mem _ _ _ _ (p := (t₀, u)) (sz := (r, y))
          (fun h ↦ hr ⟨h.2.1, h.2.2⟩), mul_zero]
      have h0R : H_past (r, y) ω = 0 := by
        dsimp only [H_past, H_full]; by_cases hle : r ≤ t₀
        · rw [ite_eq_left hle, sheKernelIntegrand_of_not_mem _ _ _ _ (p := (t₀ + s, x))
            (sz := (r, y)) (fun h ↦ hr ⟨h.2.1, hle⟩)]
        · exact ite_eq_right hle
      simp [h0L, h0R]
  have hJ_split : J H_full =ᵐ[μ] J H_past + J H_fut := by
    rw [show H_full = H_past + H_fut from by
      ext z ω; by_cases h : z.1 ≤ t₀ <;> simp [H_past, H_fut, h, not_lt]]
    exact hJ.map_add H_past H_fut (isLinePredictableWalshIntegrand_ite_fst_le hH_full_pred)
      (isLinePredictableWalshIntegrand_ite_fst_gt hH_full_pred)
  filter_upwards [hZ_full_eq, hJ_split,
    hae_fub.trans (IsLineWalshIntegralFor.congr_ae hJ hpred_int hae_past),
    ae_integrable_lineHeatKernel_mul_slice (Y := fun ω ↦ Z ω ⟨t₀, ht₀_mem⟩) hα hs
      ((continuous_eval_const (⟨t₀, ht₀_mem⟩ : Ioc (0 : ℝ) T)).measurable.comp hZm) ha hZ_slice_bd
      x] with ω hfull hsp hpast hZi
  have hsub_int : ∫ u, g u ω ∂ν = lineHeatPropagator α s (Z ω ⟨t₀, ht₀_mem⟩) x - d_next := by
    rw [hint_ν, ← hd_conv, lineHeatPropagator_def, lineHeatPropagator_def,
      ← integral_sub hZi hd_int]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp only [g]; ring)
  rw [hfull, hsp, Pi.add_apply, ← hpast, hsub_int]; ring

private lemma lineHeatKernel_sq_le_inv {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    lineHeatKernel α t x ^ 2 ≤ (2 * Real.pi * α * t)⁻¹ := by
  rw [lineHeatKernel_of_pos hα ht, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), show -(1 / 2 : ℝ) * ↑(2 : ℕ) = -1 by norm_num,
    Real.rpow_neg_one]
  have h1 : Real.exp (-(x ^ 2) / (2 * α * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-(x ^ 2) / (2 * α * t))])
    (by positivity)).trans_eq (mul_one _)

/-- **Markov mild restart for whole-line mild SHE solutions**: shifting a whole-line mild SHE
solution $Z$ forward by $t_0 \ge 0$ yields a random-initial-data whole-line mild SHE solution on
$[0, \tau]$ (for $t_0 + \tau \le T$) with initial profile $Z(t_0, \cdot)$, driven by
`shiftedFiltration ℱ t₀` and `shiftedWalshIntegral J t₀`. -/
theorem IsWholeLineMildSheSolution.markov_restart {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam t₀ τ : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    (ht₀ : 0 ≤ t₀) (hτ0 : 0 ≤ τ) (hτ : t₀ + τ ≤ T) :
    IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₀) τ (shiftedWalshIntegral J t₀)
      α lam (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩) (fun ω ↦ shiftIccPath ht₀ hτ (Z ω)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Zs : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) := fun ω ↦ shiftIccPath ht₀ hτ (Z ω)
  have hZs_m : Measurable Zs := (measurable_shiftIccPath ht₀ hτ).comp hZ.measurable
  have hZs_ad : ∀ (s : Icc (0 : ℝ) τ) (x : ℝ),
      ∃ Y, Measurable[shiftedFiltration ℱ t₀ s.1] Y ∧ (fun ω ↦ Zs ω s x) =ᵐ[μ] Y :=
    fun s x ↦ hZ.adapted ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x
  have hZs_gr : HasExpGrowthBound μ τ Zs := by
    obtain ⟨C, hC, a, ha, hg⟩ := hZ.growth
    exact ⟨C, hC, a, ha, fun s x ↦ hg ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x⟩
  refine ⟨hZs_m, hZs_ad, hZs_gr, fun h0 ω x ↦ by
      change Z ω ⟨t₀ + 0, _⟩ x = Z ω ⟨t₀, _⟩ x; simp only [add_zero],
    fun s hs x ↦ ⟨isPredictable_mildIntegrand (IsLineWalshIntegralFor.shift_restrict hJ ht₀ hτ)
      hα lam hZs_m hZs_ad hZs_gr s x, ?_⟩⟩
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · have ht_mem : s.1 ∈ Icc (0 : ℝ) T := ⟨s.2.1, by linarith [s.2.2]⟩
    have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, by linarith⟩
    have heq_int : lineSheMildIntegrand α lam Z ⟨s.1, ht_mem⟩ x =
        shiftSpaceTimeIntegrand 0 (lineSheMildIntegrand α lam Zs s x) := by
      ext z ω; by_cases h1 : 0 < z.1
      · by_cases h2 : z.1 ≤ s.1
        · rw [shiftSpaceTimeIntegrand_of_gt h1,
            lineSheMildIntegrand_of_mem _ _ _ ⟨s.1, ht_mem⟩ _ (sz := z) ⟨h1, h2⟩,
            lineSheMildIntegrand_of_mem _ _ _ s _ (sz := (z.1 - 0, z.2))
              ⟨by linarith, by linarith⟩]
          simp only [sub_zero, Zs, shiftIccPath_apply, zero_add]
        · rw [shiftSpaceTimeIntegrand_of_gt h1, lineSheMildIntegrand_def,
            lineSheMildIntegrand_def, dite_eq_right (fun h ↦ h2 h.2),
            dite_eq_right (fun h ↦ h2 (by linarith [h.2]))]
      · rw [shiftSpaceTimeIntegrand_of_le (not_lt.mp h1), lineSheMildIntegrand_def,
          dite_eq_right fun h ↦ h1 h.1]
    filter_upwards [(hZ.mild_eq ⟨s.1, ht_mem⟩ hs x).2] with ω hω
    rw [show Zs ω s x = Z ω ⟨s.1, ht_mem⟩ x by change Z ω ⟨0 + s.1, _⟩ x = _; simp only [zero_add],
      hω, ContinuousMap.ext (hZ.init h0T ω), heq_int]; rfl
  · let Zpos : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ restrictContinuousToPos T (Z ω)
    have hZpos_m : Measurable Zpos := (measurable_restrictContinuousToPos T).comp hZ.measurable
    obtain ⟨C, hC, a, ha, hg⟩ := hZ.growth
    have hZpos_bd : ∀ (r : Ioc (0 : ℝ) T) (y : ℝ),
        MemLp (fun ω ↦ Zpos ω r y) 2 μ ∧ ∫ ω, (Zpos ω r y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|) :=
      fun r y ↦ hg ⟨r.1, ⟨r.2.1.le, r.2.2⟩⟩ y
    have hH_eq : ∀ (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) (y : ℝ),
        sheKernelIntegrand α lam Zpos (fun _ ↦ 1) (r, y) =
          lineSheMildIntegrand α lam Z ⟨r, ⟨hr.1.le, hr.2⟩⟩ y := fun r hr y ↦ by
      ext z ω; by_cases h : 0 < z.1 ∧ z.1 ≤ r
      · rw [sheKernelIntegrand_of_mem _ _ _ _ (p := (r, y)) (sz := z) ⟨hr, h.1, h.2⟩,
          lineSheMildIntegrand_of_mem _ _ _ _ _ (sz := z) h]; simp [Zpos]
      · rw [sheKernelIntegrand_of_not_mem _ _ _ _ (p := (r, y)) (sz := z)
            (fun hm ↦ h ⟨hm.2.1, hm.2.2⟩), lineSheMildIntegrand_def, dite_eq_right h]
    have ht₀_mem : t₀ ∈ Ioc (0 : ℝ) T := ⟨ht₀_pos, by linarith⟩
    have ht₀s_mem : t₀ + s.1 ∈ Ioc (0 : ℝ) T := ⟨by linarith, by linarith [s.2.2]⟩
    have hH_pred : ∀ u : ℝ, IsLinePredictableWalshIntegrand μ ℱ T
        (sheKernelIntegrand α lam Zpos (fun _ ↦ 1) (t₀, u)) := fun u ↦
      (hH_eq t₀ ht₀_mem u).symm ▸ (hZ.mild_eq ⟨t₀, ⟨ht₀_pos.le, by linarith⟩⟩ ht₀_pos u).1
    have hH_cont := continuous_toLp_sheKernelIntegrand_slice lam (fun u ↦ (hH_pred u).1)
      fun ψ hψ hsupp ↦ by
        obtain ⟨hMem, _, hcont⟩ :=
          continuousOn_toLp_sheKernelIntegrand_subexp hα lam hZpos_m hC ha hZpos_bd hψ hsupp
        exact ⟨hMem, hcont.comp_continuous (continuous_const.prodMk continuous_id)
          fun u ↦ ⟨⟨ht₀_pos.le, by linarith⟩, mem_univ u⟩⟩
    have hd_cont : Continuous (lineHeatPropagator α t₀ z₀) :=
      ((continuousOn_caloricFlow hα hz₀).comp_continuous
        (continuous_const.prodMk continuous_id) fun u ↦ ⟨ht₀_pos.le, mem_univ u⟩).congr
        fun u ↦ caloricFlow_of_pos ht₀_pos α z₀ u
    obtain ⟨Cz, hCz, κ, hκ, hz₀_bd⟩ := hz₀
    let D : ℝ := 2 * Cz * Real.exp (α * κ ^ 2 * t₀ / 2)
    have hd_abs : ∀ u : ℝ, |lineHeatPropagator α t₀ z₀ u| ≤ D * Real.exp (κ * |u|) := fun u ↦ by
      have hcal := abs_caloricFlow_le hα hCz hκ hz₀_bd ht₀_pos.le u
      rw [caloricFlow_of_pos ht₀_pos α z₀ u] at hcal
      exact hcal.trans_eq (by dsimp only [D]; rw [Real.exp_add]; ring)
    have hH_int_bd := integrable_heatKernel_mul_sqrt_sq_sub (μ := μ)
      (Y := fun ω ↦ Zpos ω ⟨t₀, ht₀_mem⟩) hα hs
      ((continuous_eval_const (⟨t₀, ht₀_mem⟩ : Ioc (0 : ℝ) T)).measurable.comp hZpos_m)
      hd_cont (B := 2 * C + 2 * D ^ 2) (A := max a (2 * κ)) (by positivity) (fun u ↦ by
        have hmono := integral_sq_sub_const_le (hZpos_bd ⟨t₀, ht₀_mem⟩ u).1
          (lineHeatPropagator α t₀ z₀ u)
        have hd_sq : lineHeatPropagator α t₀ z₀ u ^ 2 ≤ D ^ 2 * Real.exp (2 * κ * |u|) := by
          have h := pow_le_pow_left₀ (abs_nonneg _) (hd_abs u) 2
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h
          exact h.trans_eq (by congr 2; push_cast; ring)
        have hb1 := (hZpos_bd ⟨t₀, ht₀_mem⟩ u).2.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a (2 * κ)) (abs_nonneg u)))
          hC)
        have hb2 := hd_sq.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right a (2 * κ)) (abs_nonneg u)))
          (sq_nonneg D))
        linarith) x
    have hcore := markov_restart_fubini_core hα ht₀_pos hs (by linarith [s.2.2]) hJ hZpos_m
      hd_cont x (integrable_lineHeatKernel_mul_of_subexp hα hs
        (f := ⟨lineHeatPropagator α t₀ z₀, hd_cont⟩) ⟨D, by positivity, κ, hκ, hd_abs⟩ x)
      ((lineHeatPropagator_comp_subexp hα hs ht₀_pos ⟨Cz, hCz, κ, hκ, hz₀_bd⟩ x).trans
        (by rw [add_comm]))
      ha (hZpos_bd ⟨t₀, ht₀_mem⟩) hH_int_bd hH_pred
      (fun u ↦ by
        rw [hH_eq t₀ ht₀_mem u]; exact (hZ.mild_eq ⟨t₀, ⟨ht₀_pos.le, by linarith⟩⟩ ht₀_pos u).2)
      hH_cont
      ((hH_eq (t₀ + s.1) ht₀s_mem x).symm ▸
        (hZ.mild_eq ⟨t₀ + s.1, ⟨by linarith, by linarith [s.2.2]⟩⟩ (by linarith) x).1)
      ((hH_eq (t₀ + s.1) ht₀s_mem x).symm ▸
        (hZ.mild_eq ⟨t₀ + s.1, ⟨by linarith, by linarith [s.2.2]⟩⟩ (by linarith) x).2)
    have hZs_eq : (fun ω ↦ shiftIocPath ht₀_pos hτ (Zpos ω)) = Zs := by ext ω r y; rfl
    rw [shift_sheKernelIntegrand_fut_eq ht₀_pos hτ Zpos s x, hZs_eq] at hcore; exact hcore

/-- **Markov mild restart for narrow-wedge mild SHE solutions**: shifting a narrow-wedge mild SHE
solution $Z$ forward by $t_1 > 0$ yields a random-initial-data whole-line mild SHE solution on
$[0, \tau]$ (for $t_1 + \tau \le T$) with initial profile $Z(t_1, \cdot)$, driven by
`shiftedFiltration ℱ t₁` and `shiftedWalshIntegral J t₁`. -/
theorem IsNarrowWedgeMildSheSolution.markov_restart {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam t₁ τ : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hα : 0 < α)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    (ht₁ : 0 < t₁) (hτ0 : 0 ≤ τ) (hτ : t₁ + τ ≤ T) :
    IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₁) τ (shiftedWalshIntegral J t₁)
      α lam (fun ω ↦ Z ω ⟨t₁, ⟨ht₁, by linarith⟩⟩) (fun ω ↦ shiftIocPath ht₁ hτ (Z ω)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Zs : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) := fun ω ↦ shiftIocPath ht₁ hτ (Z ω)
  have hZs_m : Measurable Zs := (measurable_shiftIocPath ht₁ hτ).comp hZ.measurable
  have hZs_ad : ∀ (s : Icc (0 : ℝ) τ) (x : ℝ),
      ∃ Y, Measurable[shiftedFiltration ℱ t₁ s.1] Y ∧ (fun ω ↦ Zs ω s x) =ᵐ[μ] Y :=
    fun s x ↦ hZ.adapted ⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x
  obtain ⟨M, hM, hg⟩ := hZ.growth
  have hZs_gr : HasExpGrowthBound μ τ Zs := by
    refine ⟨M * (2 * Real.pi * α * t₁)⁻¹, by positivity, 0, le_rfl, fun s x ↦
      ⟨(hg ⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x).1, by
        rw [zero_mul, Real.exp_zero, mul_one]
        exact (hg ⟨t₁ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x).2.trans
          (mul_le_mul_of_nonneg_left ((lineHeatKernel_sq_le_inv hα (by linarith [s.2.1]) x).trans
            (inv_anti₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith [s.2.1]) (by positivity)))) hM)⟩⟩
  refine ⟨hZs_m, hZs_ad, hZs_gr, fun h0 ω x ↦ by
      change Z ω ⟨t₁ + 0, _⟩ x = Z ω ⟨t₁, _⟩ x; simp only [add_zero],
    fun s hs x ↦ ⟨isPredictable_mildIntegrand (IsLineWalshIntegralFor.shift_restrict hJ ht₁.le hτ)
      hα lam hZs_m hZs_ad hZs_gr s x, ?_⟩⟩
  have ht₁_mem : t₁ ∈ Ioc (0 : ℝ) T := ⟨ht₁, by linarith⟩
  have ht₁s_mem : t₁ + s.1 ∈ Ioc (0 : ℝ) T := ⟨by linarith, by linarith [s.2.2]⟩
  have hH_ae : ∀ (r : Ioc (0 : ℝ) T) (y : ℝ),
      Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z r y) =ᵐ[
        posHalfLineSpaceTimeMeasure.prod μ]
        Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (r.1, y)) := fun r y ↦ by
    have hne : ∀ᵐ q ∂(posHalfLineSpaceTimeMeasure.prod μ), q.1.1 ≠ r.1 := by
      rw [posHalfLineSpaceTimeMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton r.1))))
    filter_upwards [hne] with ⟨⟨u, v⟩, ω⟩ hu_ne
    change lineNarrowWedgeMildIntegrand α lam Z r y (u, v) ω =
      sheKernelIntegrand α lam Z (fun _ ↦ 1) (r.1, y) (u, v) ω
    by_cases h : 0 < u ∧ u ≤ r.1
    · rw [lineNarrowWedgeMildIntegrand_of_mem _ _ _ _ _ (sz := (u, v))
          ⟨h.1, lt_of_le_of_ne h.2 hu_ne⟩,
        sheKernelIntegrand_of_mem _ _ _ _ (p := (r.1, y)) (sz := (u, v)) ⟨r.2, h.1, h.2⟩, mul_one]
    · rw [lineNarrowWedgeMildIntegrand_def,
        dite_eq_right (fun hm : 0 < u ∧ u < r.1 ↦ h ⟨hm.1, hm.2.le⟩),
        sheKernelIntegrand_of_not_mem _ _ _ _ (p := (r.1, y)) (sz := (u, v))
          (fun hm ↦ h ⟨hm.2.1, hm.2.2⟩)]
  have hH_pred : ∀ u : ℝ, IsLinePredictableWalshIntegrand μ ℱ T
      (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t₁, u)) := fun u ↦
    isLinePredictableWalshIntegrand_congr_ae (hZ.mild_eq ⟨t₁, ht₁_mem⟩ u).1 (hH_ae ⟨t₁, ht₁_mem⟩ u)
  have hH_cont := continuous_toLp_sheKernelIntegrand_slice lam (fun u ↦ (hH_pred u).1)
    fun ψ hψ hsupp ↦ by
      obtain ⟨hMem, _, hcont⟩ := continuousOn_toLp_sheKernelIntegrand_narrowWedge hα ht₁ ht₁_mem.2
        lam hZ.measurable hM hg hψ hsupp
      exact ⟨hMem, hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun u ↦ ⟨⟨le_rfl, ht₁_mem.2⟩, mem_univ u⟩⟩
  have hd_cont : Continuous (lineHeatKernel α t₁) := by
    rw [show lineHeatKernel α t₁ = fun u ↦
      (2 * Real.pi * α * t₁) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2) / (2 * α * t₁)) from
      funext (lineHeatKernel_of_pos hα ht₁)]; fun_prop
  have hd_int : Integrable (fun u : ℝ ↦ lineHeatKernel α s.1 (x - u) * lineHeatKernel α t₁ u) :=
    integrable_lineHeatKernel_mul_of_subexp hα hs (f := ⟨lineHeatKernel α t₁, hd_cont⟩)
      ⟨(2 * Real.pi * α * t₁) ^ (-(1 / 2 : ℝ)), by positivity, 0, le_rfl, fun u ↦ by
        change |lineHeatKernel α t₁ u| ≤ _
        rw [abs_of_nonneg (lineHeatKernel_nonneg _ _ _), zero_mul, Real.exp_zero, mul_one,
          lineHeatKernel_of_pos hα ht₁]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))⟩ x
  have hH_int_bd := integrable_heatKernel_mul_sqrt_sq_sub (μ := μ)
    (Y := fun ω ↦ Z ω ⟨t₁, ht₁_mem⟩) hα hs
    ((continuous_eval_const (⟨t₁, ht₁_mem⟩ : Ioc (0 : ℝ) T)).measurable.comp hZ.measurable)
    hd_cont (B := 2 * (M + 1) * (2 * Real.pi * α * t₁)⁻¹) (A := 0) (by positivity) (fun u ↦ by
      have hmono := integral_sq_sub_const_le (hg ⟨t₁, ht₁_mem⟩ u).1 (lineHeatKernel α t₁ u)
      have hk := lineHeatKernel_sq_le_inv hα ht₁ u
      have hz := (hg ⟨t₁, ht₁_mem⟩ u).2.trans (mul_le_mul_of_nonneg_left hk hM)
      rw [zero_mul, Real.exp_zero, mul_one]; linarith) x
  have hcore := markov_restart_fubini_core hα ht₁ hs (by linarith [s.2.2]) hJ hZ.measurable
    hd_cont x hd_int ((lineHeatPropagator_lineHeatKernel hα hs ht₁ x).trans (by rw [add_comm]))
    (C := M * (2 * Real.pi * α * t₁)⁻¹) (a := 0) le_rfl (fun u ↦ ⟨(hg ⟨t₁, ht₁_mem⟩ u).1, by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact (hg ⟨t₁, ht₁_mem⟩ u).2.trans
        (mul_le_mul_of_nonneg_left (lineHeatKernel_sq_le_inv hα ht₁ u) hM)⟩)
    hH_int_bd hH_pred
    (fun u ↦ ((hZ.mild_eq ⟨t₁, ht₁_mem⟩ u).2.and
      (IsLineWalshIntegralFor.congr_ae hJ (hZ.mild_eq ⟨t₁, ht₁_mem⟩ u).1
        (hH_ae ⟨t₁, ht₁_mem⟩ u))).mono
      fun _ ⟨h1, h2⟩ ↦ by dsimp only at h1 ⊢; rw [h1, h2])
    hH_cont
    (isLinePredictableWalshIntegrand_congr_ae (hZ.mild_eq ⟨t₁ + s.1, ht₁s_mem⟩ x).1
      (hH_ae ⟨t₁ + s.1, ht₁s_mem⟩ x))
    (((hZ.mild_eq ⟨t₁ + s.1, ht₁s_mem⟩ x).2.and
      (IsLineWalshIntegralFor.congr_ae hJ (hZ.mild_eq ⟨t₁ + s.1, ht₁s_mem⟩ x).1
        (hH_ae ⟨t₁ + s.1, ht₁s_mem⟩ x))).mono
      fun _ ⟨h1, h2⟩ ↦ by dsimp only at h1 ⊢; rw [h1, h2])
  rw [shift_sheKernelIntegrand_fut_eq ht₁ hτ Z s x] at hcore; exact hcore

end MarkovRestarts

/-! ### standard Lean axioms Non-Vacuity and Non-Tautology Witnesses -/

section StandardAxiomsWitnesses

/-- Positive `[Nontrivial]` witness for `IsWholeLineMildSheSolutionRandomInit`: on the canonical
space-time white-noise probability space, the caloric exponential path solves the zero-coupling
random-initial-data mild SHE. -/
theorem exists_isWholeLineMildSheSolutionRandomInit_nontrivial {T α : ℝ} (hT : 0 < T)
    (hα : 0 < α) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z₀ : Ω → C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧
      IsWholeLineMildSheSolutionRandomInit μ ℱ T J α 0 Z₀ Z := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, _, hJ, _, _⟩ := exists_canonical_isLineWalshIntegralFor_pos_var hT
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, fun _ ↦ ⟨Real.exp, Real.continuous_exp⟩,
    fun _ ↦ lineCaloricExpPath α T, hJ,
    IsWholeLineMildSheSolution.toRandomInit (isWholeLineMildSheSolution_zero_coupling_exp hα hJ)⟩

/-- Non-tautology witness for `IsWholeLineMildSheSolutionRandomInit`: the constant-$1$ trajectory
fails the zero-initial-data mild SHE predicate on any nonempty probability space for $T \ge 0$. -/
theorem not_isWholeLineMildSheSolutionRandomInit_const_one {Ω : Type*} [Nonempty Ω]
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 ≤ T)
    (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) :
    ¬ IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam 0
      (fun _ ↦ ContinuousMap.const _ (ContinuousMap.const _ (1 : ℝ))) := by
  intro hZ
  have h1 := hZ.init (left_mem_Icc.mpr hT) (Classical.arbitrary Ω) 0
  simp at h1

end StandardAxiomsWitnesses

end ProbabilityTheory.SheCore
