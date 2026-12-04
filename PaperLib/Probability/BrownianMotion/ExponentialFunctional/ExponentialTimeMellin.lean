module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.ExponentialTimeODE

import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Recurrence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exponential-Time Laplace ODE, Beta–Gamma Identification, and Mellin–Laplace Formula

Establishes the exponential-time Laplace ODE (`IsBrownianReal.expTimeLaplace_ode`), Beta–Gamma
Bessel identification (`IsBrownianReal.laplace_expBrownianFunctional_expTime`), and Mellin–Laplace
negative-moment identity (`IsBrownianReal.integrableOn_exp_mul_rpow_expBrownianFunctional`,
`IsBrownianReal.laplace_exp_mul_rpow_expBrownianFunctional`) for Yor's exponential functional
under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Markov-Shift Splitting and Functional Equation for `expTimeLaplaceDeriv 0` -/

section MarkovShift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private def leftRiemannSum (μ : ℝ) (t : ℝ≥0) (n : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) *
    Real.exp (2 * (f ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) +
      μ * (((i : ℝ≥0) * t / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)))

private def pathExpFunc (μ : ℝ) (t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ :=
  (limsup (fun n : ℕ ↦ ENNReal.ofReal (leftRiemannSum μ t n f)) atTop).toReal

private lemma measurable_pathExpFunc (μ : ℝ) (t : ℝ≥0) : Measurable (pathExpFunc μ t) :=
  ENNReal.measurable_toReal.comp <| Measurable.limsup fun n ↦ ENNReal.measurable_ofReal.comp <|
    Finset.measurable_sum _ fun i _ ↦ by
      have : Measurable (fun f : ℝ≥0 → ℝ ↦ f ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))) :=
        measurable_pi_apply _
      fun_prop

omit [MeasurableSpace Ω] in
private lemma pathExpFunc_eq_of_continuous (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    {ω : Ω} (hcont : Continuous (B · ω)) :
    pathExpFunc μ t (B · ω) = expBrownianFunctional μ B t ω := by
  have htend : Tendsto (fun n : ℕ ↦ leftRiemannSum μ t n (B · ω)) atTop
      (𝓝 (expBrownianFunctional μ B t ω)) := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · simp [leftRiemannSum]
    have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
    have hg : Continuous g := Real.continuous_exp.comp (continuous_const.mul
      ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hg.continuousOn)
      (ε / (2 * (t : ℝ))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ); refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let a (i : ℕ) : ℝ := (i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
    have hstep (i : ℕ) : a (i + 1) - a i = (t : ℝ) / ((n : ℝ) + 1) := by
      simp only [a, Nat.cast_add, Nat.cast_one]; ring
    have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
      linarith [(div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hN
        (by exact_mod_cast (hn.trans (Nat.le_succ n)) : (N : ℝ) ≤ (n : ℝ) + 1))]
    rw [Real.dist_eq, show leftRiemannSum μ t n (B · ω) =
        ∑ i ∈ Finset.range (n + 1), ∫ _ in a i..a (i + 1), g (a i) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul, hstep i]
        have hcoe : ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) = (a i).toNNReal :=
          NNReal.eq (by rw [Real.coe_toNNReal _ (by dsimp [a]; positivity)]; simp [a])
        dsimp only [g]; rw [hcoe, Real.coe_toNNReal (a i) (by dsimp [a]; positivity)],
      show expBrownianFunctional μ B t ω = ∑ i ∈ Finset.range (n + 1), ∫ s in a i..a (i + 1), g s by
        rw [expBrownianFunctional_apply, show (0 : ℝ) = a 0 by simp [a],
          show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
        exact (intervalIntegral.sum_integral_adjacent_intervals
          fun i _ ↦ hg.intervalIntegrable _ _).symm, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.range (n + 1),
            ((∫ _ in a i..a (i + 1), g (a i)) - ∫ s in a i..a (i + 1), g s)|
        ≤ ∑ _i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi ↦ by
            rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
              (hg.intervalIntegrable _ _)]
            have hle : a i ≤ a (i + 1) := by linarith [hstep i, div_nonneg htR.le hn1.le]
            have hi_lt : i < n + 1 := Finset.mem_range.mp hi
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := a i) (b := a (i + 1)) (f := fun s ↦ g (a i) - g s) (C := ε / (2 * t))
              fun s hs ↦ by
                rw [uIoc_of_le hle] at hs
                have hai : a i ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity, by
                  dsimp [a]; rw [div_le_iff₀ hn1]
                  nlinarith [(by exact_mod_cast hi_lt.le : (i : ℝ) ≤ (n : ℝ) + 1)]⟩
                have hs_m : s ∈ Icc (0 : ℝ) t := ⟨hai.1.trans hs.1.le, hs.2.trans (by
                  dsimp [a]; rw [div_le_iff₀ hn1]
                  nlinarith [(by exact_mod_cast hi_lt : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1)])⟩
                rw [Real.norm_eq_abs, ← Real.dist_eq]
                exact (hδ (a i) hai s hs_m (by
                  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
                  linarith [hs.2, hstep i, hstep_lt])).le
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hstep i] at hnorm; linarith
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp
      _ < ε := half_lt_self hε
  have hE : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (leftRiemannSum μ t n (B · ω))) atTop
      (𝓝 (ENNReal.ofReal (expBrownianFunctional μ B t ω))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend
  rw [pathExpFunc, hE.limsup_eq, ENNReal.toReal_ofReal (expBrownianFunctional_nonneg μ B t ω)]

private lemma indepFun_shift_expFunctional (hB : IsBrownianReal B P) (μ : ℝ) (h₀ t₀ : ℝ≥0) :
    IndepFun (expBrownianFunctional μ (fun v ω ↦ B (h₀ + v) ω - B h₀ ω) t₀)
      (fun ω ↦ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
  let extIic : (Set.Iic h₀ → ℝ) → (ℝ≥0 → ℝ) := fun g t ↦ g ⟨min t h₀, min_le_right t h₀⟩
  let Ψ : (Set.Iic h₀ → ℝ) → ℝ × ℝ := fun g ↦ (g ⟨h₀, le_rfl⟩, pathExpFunc μ h₀ (extIic g))
  have hΨ : Measurable Ψ := (measurable_pi_apply (⟨h₀, le_rfl⟩ : Set.Iic h₀)).prodMk
    ((measurable_pathExpFunc μ h₀).comp <| measurable_pi_iff.mpr fun t ↦
      measurable_pi_apply (⟨min t h₀, min_le_right t h₀⟩ : Set.Iic h₀))
  refine ((hB.toIsPreBrownianReal.indepFun_shift h₀).comp (measurable_pathExpFunc μ t₀) hΨ).congr
    ((hB.shift h₀).cont.mono fun ω hc ↦ pathExpFunc_eq_of_continuous μ _ t₀ hc)
    (hB.cont.mono fun ω hcont ↦ Prod.ext rfl ?_)
  dsimp only [Ψ, Function.comp_apply]
  have h1 := pathExpFunc_eq_of_continuous μ (fun t _ ↦ extIic (fun s : Set.Iic h₀ ↦ B s ω) t)
    h₀ (ω := ω) (hcont.comp (continuous_id.min continuous_const))
  change pathExpFunc μ h₀ (extIic fun s : Set.Iic h₀ ↦ B s ω) = _
  rw [h1, expBrownianFunctional_apply, expBrownianFunctional_apply]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le (NNReal.coe_nonneg h₀)] at hs
    simp [extIic, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

omit [MeasurableSpace Ω] in
private lemma expBrownianFunctional_add_split (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (h₀ t₀ : ℝ≥0) {ω : Ω}
    (hcont : Continuous (B · ω)) :
    expBrownianFunctional μ B (h₀ + t₀) ω =
      expBrownianFunctional μ B h₀ ω + Real.exp (2 * (B h₀ ω + μ * (h₀ : ℝ))) *
        expBrownianFunctional μ (fun v ω' ↦ B (h₀ + v) ω' - B h₀ ω') t₀ ω := by
  let g (s : ℝ) := Real.exp (2 * (B s.toNNReal ω + μ * s))
  have hg : Continuous g := Real.continuous_exp.comp (continuous_const.mul
    ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
  rw [expBrownianFunctional_apply, NNReal.coe_add,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 h₀) (hg.intervalIntegrable h₀ ((h₀ : ℝ) + (t₀ : ℝ)))]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right g (h₀ : ℝ) (a := (0 : ℝ)) (b := (t₀ : ℝ))
  rw [zero_add, add_comm (t₀ : ℝ) (h₀ : ℝ)] at hshift
  rw [← hshift, expBrownianFunctional_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (NNReal.coe_nonneg t₀)] at hu
  have htime : (u + (h₀ : ℝ)).toNNReal = h₀ + u.toNNReal := NNReal.eq <| by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg hu.1 (NNReal.coe_nonneg h₀)),
      Real.coe_toNNReal _ hu.1, add_comm]
  dsimp only [g]; rw [htime, ← Real.exp_add]; congr 1; ring

private lemma exp_neg_two_mul_le_one {lam A : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) :
    Real.exp (-(2 * lam * A)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

private lemma abs_expFunctionalLaplace_zero_le_one (hB : IsBrownianReal B P) (μ t : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : |expFunctionalLaplaceDeriv 0 μ B P t lam| ≤ 1 := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  rw [expFunctionalLaplaceDeriv_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const 1) <| Eventually.of_forall
    fun ω ↦ by simp only [pow_zero, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
               exact exp_neg_two_mul_le_one hlam (expBrownianFunctional_nonneg μ B _ ω)).trans_eq
    (by simp)

private lemma expFunctionalLaplaceDeriv_zero_add (hB : IsBrownianReal B P) (μ : ℝ)
    {h s lam : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hlam : 0 < lam) :
    expFunctionalLaplaceDeriv 0 μ B P (h + s) lam =
      ∫ ω, Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) *
        expFunctionalLaplaceDeriv 0 μ B P s
          (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) ∂P := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  set h₀ : ℝ≥0 := h.toNNReal; set s₀ : ℝ≥0 := s.toNNReal
  let X : Ω → ℝ := expBrownianFunctional μ (fun v ω ↦ B (h₀ + v) ω - B h₀ ω) s₀
  let Y : Ω → ℝ × ℝ := fun ω ↦ (B h₀ ω, expBrownianFunctional μ B h₀ ω)
  have hX_m : AEMeasurable X P := (hB.shift h₀).aemeasurable_expBrownianFunctional μ s₀
  have hY_m : AEMeasurable Y P :=
    (hB.toIsPreBrownianReal.aemeasurable h₀).prodMk (hB.aemeasurable_expBrownianFunctional μ h₀)
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX_m).mpr ‹_›
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY_m).mpr ‹_›
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ Real.exp (-(2 * lam * max p.2.2 0)) *
    Real.exp (-(2 * (lam * Real.exp (2 * (p.2.1 + μ * h))) * max p.1 0))
  have hF_int : Integrable F ((P.map X).prod (P.map Y)) :=
    Integrable.of_bound (by fun_prop : Continuous F).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        exact (mul_le_of_le_one_left (Real.exp_pos _).le
          (exp_neg_two_mul_le_one hlam.le (le_max_right p.2.2 0))).trans
          (exp_neg_two_mul_le_one (mul_nonneg hlam.le (Real.exp_pos _).le) (le_max_right p.1 0)))
  have hinner (y : ℝ × ℝ) : ∫ x, F (x, y) ∂(P.map X) = Real.exp (-(2 * lam * max y.2 0)) *
      expFunctionalLaplaceDeriv 0 μ B P s (lam * Real.exp (2 * (y.1 + μ * h))) := by
    dsimp only [F]; rw [integral_const_mul, ← hB.map_expBrownianFunctional_eq (hB.shift h₀) μ s₀]
    congr 1; rw [integral_map (hB.aemeasurable_expBrownianFunctional μ s₀)
      (by fun_prop : Continuous fun x : ℝ ↦ _).aestronglyMeasurable, expFunctionalLaplaceDeriv_def]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp [max_eq_left (expBrownianFunctional_nonneg μ B s₀ ω), s₀])
  have hG_m : AEStronglyMeasurable (fun y : ℝ × ℝ ↦ Real.exp (-(2 * lam * max y.2 0)) *
      expFunctionalLaplaceDeriv 0 μ B P s (lam * Real.exp (2 * (y.1 + μ * h)))) (P.map Y) :=
    ((by fun_prop : Continuous fun y : ℝ × ℝ ↦ Real.exp (-(2 * lam * max y.2 0))).mul
      ((continuousOn_expFunctionalLaplace_prod hB μ).comp_continuous
        (continuous_const.prodMk (by fun_prop))
        fun _ ↦ ⟨trivial, mul_nonneg hlam.le (Real.exp_pos _).le⟩)).aestronglyMeasurable
  rw [show expFunctionalLaplaceDeriv 0 μ B P (h + s) lam = ∫ ω, F (X ω, Y ω) ∂P by
      rw [expFunctionalLaplaceDeriv_def]; refine integral_congr_ae (hB.cont.mono fun ω hcont ↦ ?_)
      simp only [pow_zero, one_mul, Real.toNNReal_add hh hs, F, X, Y]
      rw [expBrownianFunctional_add_split μ B h₀ s₀ hcont, Real.coe_toNNReal h hh,
        max_eq_left (expBrownianFunctional_nonneg μ B h₀ ω),
        max_eq_left (expBrownianFunctional_nonneg μ _ s₀ ω), ← Real.exp_add]; congr 1; ring,
    ← integral_map (hX_m.prodMk hY_m) (by fun_prop : Continuous F).aestronglyMeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hX_m hY_m).mp (indepFun_shift_expFunctional hB μ h₀ s₀),
    integral_prod_symm F hF_int]
  simp_rw [hinner]; rw [integral_map hY_m hG_m]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    simp [Y, h₀, max_eq_left (expBrownianFunctional_nonneg μ B h₀ ω)])

private lemma expTimeLaplace_markov_identity (hB : IsBrownianReal B P) (μ : ℝ)
    {α lam h : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hh : 0 < h) :
    expTimeLaplaceDeriv 0 μ B P α lam =
      α * (∫ t in Ioc (0 : ℝ) h,
          Real.exp (-(α * t)) * expFunctionalLaplaceDeriv 0 μ B P t lam) +
        Real.exp (-(α * h)) * ∫ ω,
          Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) *
            expTimeLaplaceDeriv 0 μ B P α
              (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) ∂P := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let A (ω : Ω) := expBrownianFunctional μ B h.toNNReal ω
  let L (ω : Ω) := lam * Real.exp (2 * (B h.toNNReal ω + μ * h))
  let u₀ (t x : ℝ) := expFunctionalLaplaceDeriv 0 μ B P t x
  have hint := integrableOn_exp_mul_expFunctionalLaplaceDeriv hB 0 μ hα hlam
  have htail : ∫ t in Ioi h, Real.exp (-(α * t)) * u₀ t lam =
      Real.exp (-(α * h)) * ∫ s in Ioi (0 : ℝ), Real.exp (-(α * s)) * u₀ (h + s) lam := by
    rw [show ∫ t in Ioi h, Real.exp (-(α * t)) * u₀ t lam =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(α * (h + s))) * u₀ (h + s) lam by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (fun t ↦ (Ioi h).indicator _ t) h]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_); dsimp only
      by_cases hs : 0 < s
      · rw [indicator_of_mem (show h < h + s by linarith), indicator_of_mem hs]
      · rw [indicator_of_notMem (show ¬h < h + s by linarith), indicator_of_notMem hs],
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  let G : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (-(α * s)) * (Real.exp (-(2 * lam * A ω)) * u₀ s (L ω))
  have hG_int : Integrable (Function.uncurry G) ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have hcu : Continuous (fun q : ℝ × ℝ ↦ u₀ q.1 (max q.2 0)) :=
      (continuousOn_expFunctionalLaplace_prod hB μ).comp_continuous
        (continuous_fst.prodMk (continuous_snd.max continuous_const))
        fun _ ↦ ⟨trivial, le_max_right _ 0⟩
    have hmL : AEMeasurable (fun p : ℝ × Ω ↦ L p.2) ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((((hB.toIsPreBrownianReal.aemeasurable h.toNNReal).comp_snd).add_const (μ * h)).const_mul
          2)).const_mul lam
    have hm_u : AEMeasurable (fun p : ℝ × Ω ↦ u₀ p.1 (L p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
      (hcu.measurable.comp_aemeasurable (measurable_fst.aemeasurable.prodMk hmL)).congr <|
        Eventually.of_forall fun p ↦ by
          simp [L, max_eq_left (mul_nonneg hlam.le (Real.exp_pos _).le)]
    refine ((by simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -α) (by linarith) (0 : ℝ) :
        IntegrableOn (fun s : ℝ ↦ Real.exp (-(α * s))) (Ioi 0) volume).comp_fst P).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable
          ((measurable_fst.aemeasurable.const_mul α).neg)).mul
        ((Real.continuous_exp.measurable.comp_aemeasurable
          ((((hB.aemeasurable_expBrownianFunctional μ h.toNNReal).comp_snd).const_mul
            (2 * lam)).neg)).mul hm_u)).aestronglyMeasurable <| Eventually.of_forall fun p ↦ by
      dsimp only [Function.uncurry, G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le <|
        (mul_le_of_le_one_left (abs_nonneg _)
          (exp_neg_two_mul_le_one hlam.le (expBrownianFunctional_nonneg μ B _ p.2))).trans
          (abs_expFunctionalLaplace_zero_le_one hB μ p.1 (mul_nonneg hlam.le (Real.exp_pos _).le))
  have hswap : ∫ s in Ioi (0 : ℝ), Real.exp (-(α * s)) * u₀ (h + s) lam =
      ∫ ω, Real.exp (-(2 * lam * A ω)) * (∫ s in Ioi (0 : ℝ), Real.exp (-(α * s)) * u₀ s (L ω))
        ∂P := by
    rw [show (∫ s in Ioi (0 : ℝ), Real.exp (-(α * s)) * u₀ (h + s) lam) =
        ∫ s in Ioi (0 : ℝ), ∫ ω, G s ω ∂P from setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          dsimp only [u₀]; rw [expFunctionalLaplaceDeriv_zero_add hB μ hh.le (le_of_lt hs) hlam,
            ← integral_const_mul], integral_integral_swap hG_int]
    exact integral_congr_ae <| Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp only [G]; ring
  rw [expTimeLaplaceDeriv_def]; change α * ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * u₀ t lam = _
  rw [(Ioc_union_Ioi_eq_Ioi hh.le).symm, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hh.le)), htail, hswap,
    mul_add]; congr 1
  rw [← mul_assoc, mul_comm α, mul_assoc, ← integral_const_mul]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [expTimeLaplaceDeriv_def]; dsimp only [A, L, u₀]; ring)

end MarkovShift

/-! ### 2. Short-Time Asymptotics and the Inhomogeneous ODE -/

section ShortTimeODE
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma abs_expTimeLaplace_zero_le_one (hB : IsBrownianReal B P) (μ : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : |expTimeLaplaceDeriv 0 μ B P α lam| ≤ 1 := by
  simpa using abs_pow_mul_expTimeLaplaceDeriv_le hB 0 μ hα hlam

private lemma aem_expTimeLaplace_shift (hB : IsBrownianReal B P) (μ : ℝ) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (h : ℝ) :
    AEMeasurable (fun ω ↦ expTimeLaplaceDeriv 0 μ B P α
        (lam * Real.exp (2 * (B h.toNNReal ω + μ * h)))) P :=
  (ContinuousOn.comp_continuous (s := Ioi 0)
    (fun _ hx ↦ (hasDerivAt_expTimeLaplaceDeriv hB 0 μ hα hx).continuousAt.continuousWithinAt)
    (continuous_const.mul Real.continuous_exp) fun x ↦ mul_pos hlam (Real.exp_pos x)).measurable
    |>.comp_aemeasurable
      (((hB.toIsPreBrownianReal.aemeasurable h.toNNReal).add_const (μ * h)).const_mul 2)

private lemma ae_tendsto_expTimeLaplace_shift (hB : IsBrownianReal B P) (μ : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, Tendsto (fun h : ℝ ↦ expTimeLaplaceDeriv 0 μ B P α
        (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))))
      (𝓝[>] 0) (𝓝 (expTimeLaplaceDeriv 0 μ B P α lam)) := by
  filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcont hB0
  have hL : Continuous (fun h : ℝ ↦ lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id))))
  exact ((hasDerivAt_expTimeLaplaceDeriv hB 0 μ hα hlam).continuousAt.tendsto.comp
    ((hL.tendsto 0).trans (by simp [hB0]))).mono_left nhdsWithin_le_nhds

private lemma norm_exp_mul_expTimeLaplace_le_one (hB : IsBrownianReal B P) (μ : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (h : ℝ) (ω : Ω) :
    ‖Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) *
      expTimeLaplaceDeriv 0 μ B P α (lam * Real.exp (2 * (B h.toNNReal ω + μ * h)))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (exp_neg_two_mul_le_one hlam.le (expBrownianFunctional_nonneg μ B _ ω))).trans
    (abs_expTimeLaplace_zero_le_one hB μ hα (mul_pos hlam (Real.exp_pos _)))

private lemma integral_expBrownianFunctional_le_exp (hB : IsBrownianReal B P) (ν : ℝ) (T : ℝ≥0) :
    ∫ ω, expBrownianFunctional ν B T ω ∂P ≤ (T : ℝ) * Real.exp (|2 * ν + 2| * (T : ℝ)) := by
  by_cases hν : ν = -1
  · subst hν; rw [hB.integral_expBrownianFunctional_neg_one T]
    exact le_mul_of_one_le_right (NNReal.coe_nonneg T) (Real.one_le_exp (by positivity))
  · rw [hB.integral_expBrownianFunctional_of_ne_neg_one hν T]; set c : ℝ := 2 * ν + 2
    rcases lt_or_gt_of_ne (fun h ↦ hν (by dsimp [c] at h; linarith) : c ≠ 0) with hc | hc
    · refine (show (Real.exp (c * T) - 1) / c ≤ T by
        rw [show (Real.exp (c * T) - 1) / c = (1 - Real.exp (c * T)) / (-c) by field_simp; ring,
          div_le_iff₀ (neg_pos.mpr hc)]; linarith [Real.add_one_le_exp (c * T)]).trans
        (le_mul_of_one_le_right (NNReal.coe_nonneg T) (Real.one_le_exp (by positivity)))
    · have hm := mul_le_mul_of_nonneg_right
        (show 1 - Real.exp (-(c * T)) ≤ c * T by linarith [Real.add_one_le_exp (-(c * T))])
        (Real.exp_pos (c * T)).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      rw [div_le_iff₀ hc, abs_of_pos hc]; linarith

private lemma integrable_and_integral_div_sq_le (hB : IsBrownianReal B P) (μ : ℝ)
    {h₀ : ℝ≥0} (hh₀ : 0 < h₀) :
    Integrable (fun ω ↦ (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2) P ∧
      ∫ ω, (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2 ∂P ≤
        Real.exp (|4 * μ + 8| * (h₀ : ℝ)) := by
  have hhR : 0 < (h₀ : ℝ) := NNReal.coe_pos.mpr hh₀; have hc2 : (2 : ℝ) ≠ 0 := by norm_num
  let B₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦ 2 * B (((2 : ℝ)⁻¹ ^ 2).toNNReal * u) ω
  have hB₂ : IsBrownianReal B₂ P := hB.scale hc2; let T₂ : ℝ≥0 := ((2 : ℝ) ^ 2).toNNReal * h₀
  have hpt : ∀ᵐ ω ∂P, (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2 ≤
      (1 / (4 * (h₀ : ℝ))) * expBrownianFunctional ((2 * μ) / 2 ^ 2) B₂ T₂ ω := by
    filter_upwards [hB.cont] with ω hcont
    let q : ℝ := expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)
    let u : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
    have hu : Continuous u := Real.continuous_exp.comp (continuous_const.mul
      ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
    have hle : ∫ s in (0 : ℝ)..h₀, (q ^ 2 + 2 * q * (u s - q)) ≤ ∫ s in (0 : ℝ)..h₀, (u s) ^ 2 :=
      intervalIntegral.integral_mono_on hhR.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun s _ ↦ by nlinarith [sq_nonneg (u s - q)]
    have hlhs : ∫ s in (0 : ℝ)..h₀, (q ^ 2 + 2 * q * (u s - q)) = (h₀ : ℝ) * q ^ 2 := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          (hu.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]
      change (h₀ : ℝ) * q ^ 2 + 2 * q * (expBrownianFunctional μ B h₀ ω - (h₀ : ℝ) * q) = _
      dsimp only [q]; rw [mul_div_cancel₀ _ hhR.ne', sub_self, mul_zero, add_zero]
    have hrhs : ∫ s in (0 : ℝ)..h₀, (u s) ^ 2 =
        (1 / 4 : ℝ) * expBrownianFunctional ((2 * μ) / 2 ^ 2) B₂ T₂ ω := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (2 * (2 * B s.toNNReal ω +
          (2 * μ) * s))) fun s _ ↦ by dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring,
        integral_exp_two_mul_eq_expBrownianFunctional hc2 (2 * μ) B h₀ ω]
      exact congrArg (· * _) (by norm_num)
    rw [hlhs, hrhs] at hle
    have hq : q ^ 2 ≤ ((1 / 4 : ℝ) * expBrownianFunctional ((2 * μ) / 2 ^ 2) B₂ T₂ ω) / h₀ :=
      (le_div_iff₀ hhR).mpr (by linarith)
    exact hq.trans_eq (by ring)
  have hmaj := (hB₂.integrable_expBrownianFunctional ((2 * μ) / 2 ^ 2) T₂).const_mul
    (1 / (4 * (h₀ : ℝ)))
  have hint : Integrable (fun ω ↦ (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2) P :=
    hmaj.mono' (((hB.aemeasurable_expBrownianFunctional μ h₀).div_const _).pow_const
      2).aestronglyMeasurable (hpt.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hint, (integral_mono_ae hint hmaj hpt).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (integral_expBrownianFunctional_le_exp hB₂ ((2 * μ) / 2 ^ 2) T₂) (by positivity)).trans_eq ?_
  rw [show (T₂ : ℝ) = 4 * h₀ by simp [T₂]; norm_num,
    show |2 * (2 * μ / 2 ^ 2) + 2| * (4 * (h₀ : ℝ)) = |4 * μ + 8| * h₀ by
      rw [show |2 * (2 * μ / 2 ^ 2) + 2| * (4 * (h₀ : ℝ)) =
        (|2 * (2 * μ / 2 ^ 2) + 2| * |(4 : ℝ)|) * h₀ by norm_num; ring, ← abs_mul]; congr 2; ring]
  field_simp [hhR.ne']

private lemma nonneg_of_hasDerivAt_nonneg {u u' : ℝ → ℝ} (hd : ∀ x, HasDerivAt u (u' x) x)
    (h0 : u 0 = 0) (hnn : ∀ x ≥ 0, 0 ≤ u' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by
  simpa [h0] using monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x).deriv]; exact hnn x (interior_subset hx)) (mem_Ici.mpr le_rfl) ht ht

private lemma taylor_cubic_bound {f f₁ f₂ f₃ : ℝ → ℝ} {C : ℝ}
    (hf : ∀ z, HasDerivAt f (f₁ z) z) (hf₁ : ∀ z, HasDerivAt f₁ (f₂ z) z)
    (hf₂ : ∀ z, HasDerivAt f₂ (f₃ z) z) (hbd : ∀ z, |f₃ z| ≤ C) (z : ℝ) :
    |f z - f 0 - f₁ 0 * z - f₂ 0 * z ^ 2 / 2| ≤ C / 6 * |z| ^ 3 := by
  have hup {g g₁ g₂ g₃ : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g₁ t) t)
      (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t)
      (hu : ∀ t, g₃ t ≤ C) {t : ℝ} (ht : 0 ≤ t) :
      g t - g 0 - g₁ 0 * t - g₂ 0 * t ^ 2 / 2 ≤ C / 6 * t ^ 3 := by
    have hr₂ {x : ℝ} (hx : 0 ≤ x) : 0 ≤ C * x - (g₂ x - g₂ 0) :=
      nonneg_of_hasDerivAt_nonneg (u' := fun u ↦ C - g₃ u)
        (fun u ↦ (((hasDerivAt_id u).const_mul C).sub ((hg₂ u).sub_const _)).congr_deriv (by ring))
        (by simp) (fun u _ ↦ by linarith [hu u]) hx
    have hr₁ {x : ℝ} (hx : 0 ≤ x) : 0 ≤ C / 2 * x ^ 2 - (g₁ x - g₁ 0 - g₂ 0 * x) :=
      nonneg_of_hasDerivAt_nonneg (u' := fun u ↦ C * u - (g₂ u - g₂ 0))
        (fun u ↦ ((((hasDerivAt_pow 2 u).const_mul (C / 2)).sub
          (((hg₁ u).sub_const _).sub ((hasDerivAt_id u).const_mul (g₂ 0))))).congr_deriv (by ring))
        (by simp) (fun u hu ↦ hr₂ hu) hx
    have hr₀ : 0 ≤ C / 6 * t ^ 3 - (g t - g 0 - g₁ 0 * t - g₂ 0 * t ^ 2 / 2) :=
      nonneg_of_hasDerivAt_nonneg (u' := fun u ↦ C / 2 * u ^ 2 - (g₁ u - g₁ 0 - g₂ 0 * u))
        (fun u ↦ ((((hasDerivAt_pow 3 u).const_mul (C / 6)).sub
          ((((hg u).sub_const _).sub ((hasDerivAt_id u).const_mul (g₁ 0))).sub
            (((hasDerivAt_pow 2 u).const_mul (g₂ 0)).div_const 2)))).congr_deriv (by ring))
        (by simp) (fun u hu ↦ hr₁ hu) ht
    linarith
  have hpos {g g₁ g₂ g₃ : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g₁ t) t)
      (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t)
      (hgb : ∀ t, |g₃ t| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
      |g t - g 0 - g₁ 0 * t - g₂ 0 * t ^ 2 / 2| ≤ C / 6 * t ^ 3 := by
    refine abs_le.mpr ⟨?_, hup hg hg₁ hg₂ (fun u ↦ (le_abs_self _).trans (hgb u)) ht⟩
    linarith [hup (g := fun u ↦ -g u) (g₁ := fun u ↦ -g₁ u) (g₂ := fun u ↦ -g₂ u)
      (g₃ := fun u ↦ -g₃ u) (fun u ↦ (hg u).neg) (fun u ↦ (hg₁ u).neg) (fun u ↦ (hg₂ u).neg)
      (fun u ↦ (neg_le_abs _).trans (hgb u)) ht]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]; exact hpos hf hf₁ hf₂ hbd hz
  · rw [abs_of_neg hz]
    convert hpos (g := fun u ↦ f (-u)) (g₁ := fun u ↦ -f₁ (-u)) (g₂ := fun u ↦ f₂ (-u))
      (g₃ := fun u ↦ -f₃ (-u))
      (fun u ↦ ((hf (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring))
      (fun u ↦ (((hf₁ (-u)).comp u (hasDerivAt_neg u)).neg).congr_deriv (by ring))
      (fun u ↦ ((hf₂ (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring))
      (fun u ↦ by rw [abs_neg]; exact hbd (-u)) (neg_nonneg.mpr hz.le) using 2
    simp only [neg_neg, neg_zero]; ring

private lemma abs_exp_neg_sub_one_add_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-x)])]
  linarith [nonneg_of_hasDerivAt_nonneg (u := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t))
    (u' := fun t ↦ t + Real.exp (-t) - 1)
    (fun t ↦ (((hasDerivAt_pow 2 t).div_const 2).sub
      ((((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub_const 1).add
        (hasDerivAt_id t))).congr_deriv (by ring))
    (by simp) (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]) hx]

private lemma abs_two_mul_add_cube_le {h : ℝ} (hh : 0 < h) (μ x : ℝ) :
    |2 * (x + μ * h)| ^ 3 ≤
      16 * Real.sqrt h * x ^ 2 + (16 / Real.sqrt h) * x ^ 4 + 32 * |μ| ^ 3 * h ^ 3 := by
  have hsqh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hB3 : |x| ^ 3 ≤ (Real.sqrt h * x ^ 2 + x ^ 4 / Real.sqrt h) / 2 := by
    have h2 : (Real.sqrt h * |x|) ^ 2 = h * x ^ 2 := by rw [mul_pow, Real.sq_sqrt hh.le, sq_abs]
    have h3 : (Real.sqrt h * |x|) * x ^ 2 = Real.sqrt h * |x| ^ 3 := by rw [← sq_abs x]; ring
    have h5 : 2 * |x| ^ 3 ≤ (h * x ^ 2 + x ^ 4) / Real.sqrt h :=
      (le_div_iff₀ hsqh).mpr (by nlinarith [sq_nonneg (Real.sqrt h * |x| - x ^ 2), h2, h3])
    rw [add_div, mul_div_right_comm, show h / Real.sqrt h = Real.sqrt h by
      rw [div_eq_iff hsqh.ne', Real.mul_self_sqrt hh.le]] at h5; linarith
  have htri : |x + μ * h| ^ 3 ≤ 4 * (|x| ^ 3 + |μ| ^ 3 * h ^ 3) := by
    rw [← show |μ * h| ^ 3 = |μ| ^ 3 * h ^ 3 by rw [abs_mul, abs_of_pos hh, mul_pow]]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x (μ * h)) 3,
      sq_nonneg (|x| - |μ * h|), abs_nonneg x, abs_nonneg (μ * h)]
  rw [show |2 * (x + μ * h)| ^ 3 = 8 * |x + μ * h| ^ 3 by
        rw [abs_mul, abs_of_pos two_pos, mul_pow]; norm_num,
      show 16 / Real.sqrt h * x ^ 4 = 16 * (x ^ 4 / Real.sqrt h) by ring]; linarith

private lemma tendsto_exp_mul_sub_one_div (c : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (c * h) - 1) / h) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (c * h)) c 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (c * 0)).comp 0
      (((hasDerivAt_id (0 : ℝ)).const_mul c).congr_deriv (by ring))
  exact (hd.tendsto_slope.mono_left (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ)
    fun _ hx ↦ ne_of_gt hx)).congr fun h ↦ by simp [slope_def_field, div_eq_inv_mul]

private lemma tendsto_term1_short_time (hB : IsBrownianReal B P) (μ α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun h : ℝ ↦ (α / h) * ∫ t in Ioc (0 : ℝ) h,
        Real.exp (-(α * t)) * expFunctionalLaplaceDeriv 0 μ B P t lam) (𝓝[>] 0) (𝓝 α) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let ψ (t : ℝ) := Real.exp (-(α * t)) * expFunctionalLaplaceDeriv 0 μ B P t lam
  have hψ : Continuous ψ := (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
    (continuous_expFunctionalLaplaceDeriv hB 0 μ hlam)
  have hd : HasDerivAt (fun h : ℝ ↦ ∫ t in (0 : ℝ)..h, ψ t) 1 0 := by
    rw [← show ψ 0 = 1 by simp [ψ, expFunctionalLaplaceDeriv_def]]
    exact intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 0)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt
  have hsl : Tendsto (fun h : ℝ ↦ (∫ t in (0 : ℝ)..h, ψ t) / h) (𝓝[>] 0) (𝓝 1) :=
    (hd.tendsto_slope.mono_left (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ)
      fun _ hx ↦ ne_of_gt hx)).congr fun h ↦ by simp [slope_def_field, div_eq_inv_mul]
  refine (by simpa using hsl.const_mul α :
      Tendsto (fun h : ℝ ↦ α * ((∫ t in (0 : ℝ)..h, ψ t) / h)) (𝓝[>] 0) (𝓝 α)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [intervalIntegral.integral_of_le hh.le]; ring

private lemma tendsto_term2_short_time (hB : IsBrownianReal B P) (μ : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun h : ℝ ↦ ((Real.exp (-(α * h)) - 1) / h) *
        ∫ ω, Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) *
          expTimeLaplaceDeriv 0 μ B P α
            (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) ∂P)
      (𝓝[>] 0) (𝓝 (-α * expTimeLaplaceDeriv 0 μ B P α lam)) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  refine ((tendsto_exp_mul_sub_one_div (-α)).congr fun h ↦ by rw [neg_mul]).mul ?_
  rw [show expTimeLaplaceDeriv 0 μ B P α lam = ∫ _ω, expTimeLaplaceDeriv 0 μ B P α lam ∂P by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    (Eventually.of_forall fun h ↦ ((Real.continuous_exp.measurable.comp_aemeasurable
      (((hB.aemeasurable_expBrownianFunctional μ h.toNNReal).const_mul (2 * lam)).neg)).mul
      (aem_expTimeLaplace_shift hB μ hα hlam h)).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ Eventually.of_forall
      (norm_exp_mul_expTimeLaplace_le_one hB μ hα hlam h)) (integrable_const 1) ?_
  filter_upwards [hB.cont, ae_tendsto_expTimeLaplace_shift hB μ hα hlam] with ω hcont hU_lim
  have hcA : Continuous (fun h : ℝ ↦
      Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_expBrownianFunctional hcont).comp continuous_real_toNNReal)).neg
  simpa using ((hcA.tendsto 0).mono_left nhdsWithin_le_nhds).mul hU_lim

private lemma tendsto_term3_short_time (hB : IsBrownianReal B P) (μ : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun h : ℝ ↦ ∫ ω,
        ((Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) - 1) / h) *
          expTimeLaplaceDeriv 0 μ B P α
            (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) ∂P)
      (𝓝[>] 0) (𝓝 (-2 * lam * expTimeLaplaceDeriv 0 μ B P α lam)) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let U := expTimeLaplaceDeriv 0 μ B P α; let M := Real.exp |4 * μ + 8|
  let A (h : ℝ) (ω : Ω) := expBrownianFunctional μ B h.toNNReal ω
  let L (h : ℝ) (ω : Ω) := lam * Real.exp (2 * (B h.toNNReal ω + μ * h))
  let Y (h : ℝ) (ω : Ω) := (A h ω / h) * U (L h ω)
  have hL2 {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
      Integrable (fun ω ↦ (A h ω / h) ^ 2) P ∧ ∫ ω, (A h ω / h) ^ 2 ∂P ≤ M := by
    have hp := integrable_and_integral_div_sq_le hB μ (Real.toNNReal_pos.mpr hh0)
    rw [Real.coe_toNNReal h hh0.le] at hp
    exact ⟨hp.1, hp.2.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) hh1))⟩
  have hY_int {h : ℝ} (hh0 : 0 < h) : Integrable (Y h) P :=
    ((hB.integrable_expBrownianFunctional μ h.toNNReal).div_const h).mono'
      (((hB.aemeasurable_expBrownianFunctional μ h.toNNReal).div_const h).mul
        (aem_expTimeLaplace_shift hB μ hα hlam h)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hnn := div_nonneg (expBrownianFunctional_nonneg μ B h.toNNReal ω) hh0.le
        dsimp only [Y, A]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn
          (abs_expTimeLaplace_zero_le_one hB μ hα (mul_pos hlam (Real.exp_pos _))))
  have hA_mean : Tendsto (fun h : ℝ ↦ ∫ ω, A h ω / h ∂P) (𝓝[>] 0) (𝓝 1) := by
    by_cases hμ : μ = -1
    · subst hμ; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [A, integral_div, hB.integral_expBrownianFunctional_neg_one,
        Real.coe_toNNReal h hh.le, div_self hh.ne']
    · set c := 2 * μ + 2; have hc : c ≠ 0 := fun h0 ↦ hμ (by dsimp [c] at h0; linarith)
      refine (by simpa [div_self hc] using (tendsto_exp_mul_sub_one_div c).div_const c :
        Tendsto (fun h : ℝ ↦ (Real.exp (c * h) - 1) / h / c) (𝓝[>] 0) (𝓝 1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp only [A]; rw [integral_div, hB.integral_expBrownianFunctional_of_ne_neg_one hμ,
        Real.coe_toNNReal h hh.le]; dsimp only [c]; ring
  have hU2_m (h : ℝ) : AEStronglyMeasurable (fun ω ↦ (U (L h ω) - U lam) ^ 2) P :=
    (((aem_expTimeLaplace_shift hB μ hα hlam h).sub aemeasurable_const).pow_const
      2).aestronglyMeasurable
  have hU2_bd (h : ℝ) (ω : Ω) : ‖(U (L h ω) - U lam) ^ 2‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := abs_expTimeLaplace_zero_le_one hB μ hα
      (mul_pos hlam (Real.exp_pos (2 * (B h.toNNReal ω + μ * h))))
    have h2 := abs_expTimeLaplace_zero_le_one hB μ hα hlam
    have habs : |U (L h ω) - U lam| ≤ 2 := (abs_sub _ _).trans (by dsimp [U, L]; linarith)
    nlinarith [sq_abs (U (L h ω) - U lam), abs_nonneg (U (L h ω) - U lam)]
  have hsq_lim : Tendsto (fun h : ℝ ↦ ∫ ω, (U (L h ω) - U lam) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (4 : ℝ))
      (Eventually.of_forall hU2_m) (Eventually.of_forall fun h ↦ Eventually.of_forall (hU2_bd h))
      (integrable_const 4) <| (ae_tendsto_expTimeLaplace_shift hB μ hα hlam).mono fun ω hU_lim ↦ by
        simpa [U, L] using (hU_lim.sub (tendsto_const_nhds (x := U lam))).pow 2
  have hdiff_lim : Tendsto (fun h : ℝ ↦ ∫ ω, (A h ω / h) * (U (L h ω) - U lam) ∂P)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; have hM : 0 < M := Real.exp_pos _
    set δ := ε / (2 * M); have hδ : 0 < δ := by positivity
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hsq_lim.eventually (gt_mem_nhds (mul_pos hδ hε))] with h hh hsq_lt
    obtain ⟨hA2_i, hA2_le⟩ := hL2 hh.1 hh.2.le
    have hU2_i := Integrable.of_bound (hU2_m h) 4 (Eventually.of_forall (hU2_bd h))
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have hbd : ‖∫ ω, (A h ω / h) * (U (L h ω) - U lam) ∂P‖ ≤ (δ / 2) * (∫ ω, (A h ω / h) ^ 2 ∂P) +
        (1 / (2 * δ)) * (∫ ω, (U (L h ω) - U lam) ^ 2 ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA2_i.const_mul _)
        (hU2_i.const_mul _)]
      refine (norm_integral_le_integral_norm _).trans <| integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ((hA2_i.const_mul _).add (hU2_i.const_mul _))
        (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          have hsq := sq_nonneg (δ * |A h ω / h| - |U (L h ω) - U lam|)
          rw [sub_sq, mul_pow, sq_abs, sq_abs] at hsq
          have hle : |A h ω / h| * |U (L h ω) - U lam| ≤
              (δ ^ 2 * (A h ω / h) ^ 2 + (U (L h ω) - U lam) ^ 2) / (2 * δ) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          exact hle.trans_eq (by field_simp [hδ.ne']))
    have h34 : (δ / 2) * M + (1 / (2 * δ)) * (δ * ε) = 3 / 4 * ε := by
      dsimp [δ]; field_simp [hM.ne', hε.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hA2_le (by positivity : 0 ≤ δ / 2),
      mul_lt_mul_of_pos_left hsq_lt (by positivity : 0 < 1 / (2 * δ))]
  have hY_lim : Tendsto (fun h : ℝ ↦ ∫ ω, Y h ω ∂P) (𝓝[>] 0) (𝓝 (U lam)) := by
    refine (by simpa using hdiff_lim.add (hA_mean.mul_const (U lam)) :
        Tendsto (fun h : ℝ ↦ (∫ ω, (A h ω / h) * (U (L h ω) - U lam) ∂P) +
          (∫ ω, A h ω / h ∂P) * U lam) (𝓝[>] 0) (𝓝 (U lam))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hAU := ((hB.integrable_expBrownianFunctional μ h.toNNReal).div_const h).mul_const (U lam)
    rw [← integral_mul_const, ← integral_add
      (((hY_int hh).sub hAU).congr (Eventually.of_forall fun ω ↦ by dsimp [Y, A]; ring)) hAU]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [Y, A]; ring)
  let R (h : ℝ) (ω : Ω) := ((Real.exp (-(2 * lam * A h ω)) - 1 + 2 * lam * A h ω) / h) * U (L h ω)
  have hR_le {h : ℝ} (hh : 0 < h) (ω : Ω) : ‖R h ω‖ ≤ 2 * lam ^ 2 * h * (A h ω / h) ^ 2 := by
    dsimp only [R]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hh]
    have hdiv := div_le_div_of_nonneg_right
      (abs_exp_neg_sub_one_add_le_half_sq (x := 2 * lam * A h ω) (by
        have := expBrownianFunctional_nonneg μ B h.toNNReal ω; dsimp [A]; positivity)) hh.le
    exact (mul_le_mul hdiv (abs_expTimeLaplace_zero_le_one hB μ hα
      (mul_pos hlam (Real.exp_pos _))) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hh.ne'])
  have hR_lim : Tendsto (fun h : ℝ ↦ ∫ ω, R h ω ∂P) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ 2 * lam ^ 2 * M * h) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      obtain ⟨hA2_i, hA2_le⟩ := hL2 hh.1 hh.2.le; have hh0 : 0 < h := hh.1
      refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hA2_i.const_mul _)
        (Eventually.of_forall (hR_le hh0))).trans ?_
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hA2_le (by positivity)).trans_eq (by ring)
    · simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul (2 * lam ^ 2 * M)).mono_left
        nhdsWithin_le_nhds
  refine (by simpa using (hY_lim.const_mul (-2 * lam)).add hR_lim :
      Tendsto (fun h : ℝ ↦ (-2 * lam) * (∫ ω, Y h ω ∂P) + ∫ ω, R h ω ∂P)
        (𝓝[>] 0) (𝓝 (-2 * lam * U lam))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have hmA := hB.aemeasurable_expBrownianFunctional μ h.toNNReal
  have hR_i : Integrable (R h) P := ((hL2 hh.1 hh.2.le).1.const_mul _).mono'
    ((((((Real.continuous_exp.measurable.comp_aemeasurable ((hmA.const_mul (2 * lam)).neg)).sub
      aemeasurable_const).add (hmA.const_mul (2 * lam))).div_const h).mul
      (aem_expTimeLaplace_shift hB μ hα hlam h)).aestronglyMeasurable)
    (Eventually.of_forall (hR_le hh.1))
  rw [← integral_const_mul, ← integral_add ((hY_int hh.1).const_mul (-2 * lam)) hR_i]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [Y, R, A]; ring)

private lemma integrable_and_integral_poly4_gaussianReal (v : ℝ≥0) (a b c d : ℝ) :
    Integrable (fun x : ℝ ↦ a * x ^ 4 + b * x ^ 2 + c * x + d) (gaussianReal 0 v) ∧
      ∫ x : ℝ, (a * x ^ 4 + b * x ^ 2 + c * x + d) ∂(gaussianReal 0 v) =
        3 * a * (v : ℝ) ^ 2 + b * (v : ℝ) + d := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)).congr (Eventually.of_forall
      fun x ↦ by dsimp only [id_eq]; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        sq_abs, ← pow_mul])
  refine ⟨(((h4.const_mul a).add (h2.const_mul b)).add (h1.const_mul c)).add (integrable_const d),
    ?_⟩
  rw [integral_add (f := fun x ↦ a * x ^ 4 + b * x ^ 2 + c * x)
      (((h4.const_mul a).add (h2.const_mul b)).add (h1.const_mul c)) (integrable_const d),
    integral_add (f := fun x ↦ a * x ^ 4 + b * x ^ 2)
      ((h4.const_mul a).add (h2.const_mul b)) (h1.const_mul c),
    integral_add (f := fun x ↦ a * x ^ 4) (h4.const_mul a) (h2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    integral_id_gaussianReal, show ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = v by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v,
    show ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v]
  simp; ring

private lemma tendsto_term4_short_time (hB : IsBrownianReal B P) (μ : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun h : ℝ ↦ ∫ ω,
        (expTimeLaplaceDeriv 0 μ B P α (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) -
          expTimeLaplaceDeriv 0 μ B P α lam) / h ∂P)
      (𝓝[>] 0)
      (𝓝 (2 * lam ^ 2 * expTimeLaplaceDeriv 2 μ B P α lam +
        2 * (μ + 1) * lam * expTimeLaplaceDeriv 1 μ B P α lam)) := by
  let U (k : ℕ) (x : ℝ) := expTimeLaplaceDeriv k μ B P α x
  let lx (z : ℝ) := lam * Real.exp z; let g (z : ℝ) := U 0 (lx z)
  let g₁ (z : ℝ) := lx z * U 1 (lx z); let g₂ (z : ℝ) := g₁ z + (lx z) ^ 2 * U 2 (lx z)
  let g₃ (z : ℝ) := g₁ z + 3 * (lx z) ^ 2 * U 2 (lx z) + (lx z) ^ 3 * U 3 (lx z)
  have hlexp (z : ℝ) : HasDerivAt lx (lx z) z := (Real.hasDerivAt_exp z).const_mul lam
  have hU_c (k : ℕ) (z : ℝ) : HasDerivAt (fun u : ℝ ↦ U k (lx u)) (U (k + 1) (lx z) * lx z) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_expTimeLaplaceDeriv hB k μ hα (mul_pos hlam (Real.exp_pos z))).comp z (hlexp z)
  have hg_d (z : ℝ) : HasDerivAt g (g₁ z) z := (hU_c 0 z).congr_deriv (by dsimp [g₁]; ring)
  have hg₁_d (z : ℝ) : HasDerivAt g₁ (g₂ z) z :=
    ((hlexp z).mul (hU_c 1 z)).congr_deriv (by dsimp [g₁, g₂]; ring)
  have hg₂_d (z : ℝ) : HasDerivAt g₂ (g₃ z) z :=
    ((hg₁_d z).add ((((hlexp z).pow 2).congr_deriv (by ring) :
      HasDerivAt (fun u : ℝ ↦ (lx u) ^ 2) (2 * (lx z) ^ 2) z).mul
      (hU_c 2 z))).congr_deriv (by dsimp [g₁, g₂, g₃]; ring)
  have hg₃_bd (z : ℝ) : |g₃ z| ≤ 13 := by
    set x := lx z; have hx : 0 < x := mul_pos hlam (Real.exp_pos z)
    have h1 : |x * U 1 x| ≤ 1 := by simpa using abs_pow_mul_expTimeLaplaceDeriv_le hB 1 μ hα hx
    have h2 : |x ^ 2 * U 2 x| ≤ 2 := by
      simpa [Nat.factorial] using abs_pow_mul_expTimeLaplaceDeriv_le hB 2 μ hα hx
    have h3 : |x ^ 3 * U 3 x| ≤ 6 := by
      simpa [Nat.factorial] using abs_pow_mul_expTimeLaplaceDeriv_le hB 3 μ hα hx
    have h32 : |3 * x ^ 2 * U 2 x| = 3 * |x ^ 2 * U 2 x| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    dsimp only [g₃, g₁]
    linarith [abs_add_le (x * U 1 x + 3 * x ^ 2 * U 2 x) (x ^ 3 * U 3 x),
      abs_add_le (x * U 1 x) (3 * x ^ 2 * U 2 x)]
  have hmain_lim : Tendsto (fun h : ℝ ↦
      g₁ 0 * (2 * μ) + (g₂ 0 / 2) * (4 + 4 * μ ^ 2 * h)) (𝓝[>] 0)
      (𝓝 (2 * lam ^ 2 * U 2 lam + 2 * (μ + 1) * lam * U 1 lam)) := by
    rw [← show g₁ 0 * (2 * μ) + (g₂ 0 / 2) * (4 + 4 * μ ^ 2 * 0) =
        2 * lam ^ 2 * U 2 lam + 2 * (μ + 1) * lam * U 1 lam by simp [g₁, g₂, lx]; ring]
    exact ((by fun_prop : Continuous fun h : ℝ ↦
      g₁ 0 * (2 * μ) + (g₂ 0 / 2) * (4 + 4 * μ ^ 2 * h)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hrem_lim : Tendsto (fun h : ℝ ↦
      (∫ ω, (g (2 * (B h.toNNReal ω + μ * h)) - g 0) / h ∂P) -
        (g₁ 0 * (2 * μ) + (g₂ 0 / 2) * (4 + 4 * μ ^ 2 * h))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun h : ℝ ↦ (13 / 6 : ℝ) * (64 * Real.sqrt h + 32 * |μ| ^ 3 * h ^ 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh_pos : 0 < h)
      set h₀ : ℝ≥0 := h.toNNReal; have hh_coe : (h₀ : ℝ) = h := Real.coe_toNNReal h hh_pos.le
      have hg_c : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (hg_d z).continuousAt
      let Z (x : ℝ) := 2 * (x + μ * h)
      have hpush : (∫ ω, (g (2 * (B h₀ ω + μ * h)) - g 0) / h ∂P) =
          ∫ x, (g (Z x) - g 0) / h ∂(gaussianReal 0 h₀) := by
        have hm : AEStronglyMeasurable (fun x : ℝ ↦ (g (Z x) - g 0) / h) (gaussianReal 0 h₀) :=
          (by fun_prop : Continuous fun x : ℝ ↦ (g (Z x) - g 0) / h).aestronglyMeasurable
        rw [← (hB.toIsPreBrownianReal.hasLaw_eval h₀).map_eq] at hm ⊢
        exact (integral_map (hB.toIsPreBrownianReal.aemeasurable h₀) hm).symm
      have hpoly_rw : (fun x : ℝ ↦ (g₁ 0 * Z x + g₂ 0 * (Z x) ^ 2 / 2) / h) =
          fun x ↦ 0 * x ^ 4 + (2 * g₂ 0 / h) * x ^ 2 + (2 * g₁ 0 / h + 4 * g₂ 0 * μ) * x +
            (2 * g₁ 0 * μ + 2 * g₂ 0 * μ ^ 2 * h) := funext fun x ↦ by
        dsimp [Z]; field_simp [hh_pos.ne']; ring
      obtain ⟨hpoly_i', hpoly_eq'⟩ := integrable_and_integral_poly4_gaussianReal h₀ 0
        (2 * g₂ 0 / h) (2 * g₁ 0 / h + 4 * g₂ 0 * μ) (2 * g₁ 0 * μ + 2 * g₂ 0 * μ ^ 2 * h)
      have hpoly_eq : ∫ x, (g₁ 0 * Z x + g₂ 0 * (Z x) ^ 2 / 2) / h ∂(gaussianReal 0 h₀) =
          g₁ 0 * (2 * μ) + (g₂ 0 / 2) * (4 + 4 * μ ^ 2 * h) := by
        rw [hpoly_rw, hpoly_eq', hh_coe]; field_simp [hh_pos.ne']; ring
      have hg_i : Integrable (fun x ↦ (g (Z x) - g 0) / h) (gaussianReal 0 h₀) :=
        Integrable.of_bound
          ((by fun_prop : Continuous fun x ↦ (g (Z x) - g 0) / h).aestronglyMeasurable) (2 / h)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hh_pos]
            have h1 := abs_expTimeLaplace_zero_le_one hB μ hα (mul_pos hlam (Real.exp_pos (Z x)))
            have h2 := abs_expTimeLaplace_zero_le_one hB μ hα hlam
            exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
              dsimp [g, U, lx]; simp only [Real.exp_zero, mul_one]; linarith)) hh_pos.le)
      obtain ⟨hdom_i, hdom_eq⟩ := integrable_and_integral_poly4_gaussianReal h₀
        ((13 / 6 : ℝ) * (16 / Real.sqrt h) / h) ((13 / 6 : ℝ) * (16 * Real.sqrt h) / h) 0
        ((13 / 6 : ℝ) * (32 * |μ| ^ 3 * h ^ 3) / h)
      rw [hpush, ← hpoly_eq, ← integral_sub hg_i (hpoly_rw ▸ hpoly_i'),
        show (fun x ↦ (g (Z x) - g 0) / h - (g₁ 0 * Z x + g₂ 0 * (Z x) ^ 2 / 2) / h) =
          fun x ↦ (g (Z x) - g 0 - g₁ 0 * Z x - g₂ 0 * (Z x) ^ 2 / 2) / h by ext x; ring]
      refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_i <| Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos hh_pos]
          have htb := (taylor_cubic_bound hg_d hg₁_d hg₂_d hg₃_bd (Z x)).trans
            (mul_le_mul_of_nonneg_left (abs_two_mul_add_cube_le hh_pos μ x) (by positivity))
          exact (div_le_div_of_nonneg_right htb hh_pos.le).trans_eq (by ring)).trans_eq ?_
      rw [hdom_eq, hh_coe]; have hsqh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
      field_simp [hh_pos.ne', hsqh.ne']; nlinarith [Real.mul_self_sqrt hh_pos.le]
    · have hc : Continuous fun h : ℝ ↦ (13 / 6 : ℝ) * (64 * Real.sqrt h + 32 * |μ| ^ 3 * h ^ 2) :=
        by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [g, U, lx] using hmain_lim.add hrem_lim

end ShortTimeODE

/-- **Exponential-time Laplace ODE**: for `α, lam > 0`, `U(lam) = expTimeLaplaceDeriv 0 μ B P α lam`
satisfies `2 λ² U''(λ) + 2 (μ + 1) λ U'(λ) - (α + 2 λ) U(λ) = -α`. -/
theorem IsBrownianReal.expTimeLaplace_ode
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    2 * lam ^ 2 * expTimeLaplaceDeriv 2 μ B P α lam +
      2 * (μ + 1) * lam * expTimeLaplaceDeriv 1 μ B P α lam -
      (α + 2 * lam) * expTimeLaplaceDeriv 0 μ B P α lam = -α := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let U := expTimeLaplaceDeriv 0 μ B P α
  have hsum_lim := (((tendsto_term1_short_time hB μ α hlam).add
    (tendsto_term2_short_time hB μ hα hlam)).add
    (tendsto_term3_short_time hB μ hα hlam)).add (tendsto_term4_short_time hB μ hα hlam)
  have hzero_lim : Tendsto (fun h : ℝ ↦
      (((α / h) * ∫ t in Ioc (0 : ℝ) h,
          Real.exp (-(α * t)) * expFunctionalLaplaceDeriv 0 μ B P t lam) +
        ((Real.exp (-(α * h)) - 1) / h) * ∫ ω,
          Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) *
            U (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) ∂P) +
        (∫ ω, ((Real.exp (-(2 * lam * expBrownianFunctional μ B h.toNNReal ω)) - 1) / h) *
            U (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) ∂P) +
        (∫ ω, (U (lam * Real.exp (2 * (B h.toNNReal ω + μ * h))) - U lam) / h ∂P))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh_pos : 0 < h)
    let A (ω : Ω) := expBrownianFunctional μ B h.toNNReal ω
    let L (ω : Ω) := lam * Real.exp (2 * (B h.toNNReal ω + μ * h))
    have hU_i : Integrable (fun ω ↦ U (L ω)) P :=
      Integrable.of_bound (aem_expTimeLaplace_shift hB μ hα hlam h).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_expTimeLaplace_zero_le_one hB μ hα (mul_pos hlam (Real.exp_pos _)))
    have hEU_i : Integrable (fun ω ↦ Real.exp (-(2 * lam * A ω)) * U (L ω)) P :=
      Integrable.of_bound ((Real.continuous_exp.measurable.comp_aemeasurable
        (((hB.aemeasurable_expBrownianFunctional μ h.toNNReal).const_mul (2 * lam)).neg)).mul
        (aem_expTimeLaplace_shift hB μ hα hlam h)).aestronglyMeasurable 1
        (Eventually.of_forall (norm_exp_mul_expTimeLaplace_le_one hB μ hα hlam h))
    have hK : (∫ ω, ((Real.exp (-(2 * lam * A ω)) - 1) / h) * U (L ω) ∂P) =
        ((∫ ω, Real.exp (-(2 * lam * A ω)) * U (L ω) ∂P) - (∫ ω, U (L ω) ∂P)) / h := by
      rw [← integral_sub hEU_i hU_i,
        ← integral_div]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hL : (∫ ω, (U (L ω) - U lam) / h ∂P) = ((∫ ω, U (L ω) ∂P) - U lam) / h := by
      rw [integral_div, integral_sub hU_i (integrable_const (U lam)), integral_const]; simp
    have hM := expTimeLaplace_markov_identity hB μ hα hlam hh_pos
    change 0 = _; rw [hK, hL]; dsimp only [U, A, L]; rw [hM]; field_simp [hh_pos.ne']; ring
  linarith [tendsto_nhds_unique hzero_lim hsum_lim]

/-! ### 3. Beta–Gamma Identification and Mellin–Laplace Formula -/

section MellinLaplace

/-- **Exponential-time Laplace identification**: for `|μ| < γ` and `lam > 0`, the exponential-time
Laplace transform of `2 * expBrownianFunctional μ B` at rate `(γ² - μ²) / 2` equals the Beta–Gamma
Bessel mixture `betaGammaLaplaceDeriv 0 ((γ - μ) / 2) ((γ + μ) / 2) lam`. -/
theorem IsBrownianReal.laplace_expBrownianFunctional_expTime
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {γ lam : ℝ} (hγ : |μ| < γ) (hlam : 0 < lam) :
    expTimeLaplaceDeriv 0 μ B P ((γ ^ 2 - μ ^ 2) / 2) lam =
      betaGammaLaplaceDeriv 0 ((γ - μ) / 2) ((γ + μ) / 2) lam := by
  set a := (γ - μ) / 2; set b := (γ + μ) / 2; set α := (γ ^ 2 - μ ^ 2) / 2
  obtain ⟨hμ1, hμ2⟩ := abs_lt.mp hγ
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hα : 0 < α := by rw [show α = 2 * a * b by dsimp [α, a, b]; ring]; positivity
  have hdiff := expTimeODE_eq_zero (μ := μ) hα
    (D := fun x ↦ expTimeLaplaceDeriv 0 μ B P α x - betaGammaLaplaceDeriv 0 a b x)
    (D₁ := fun x ↦ expTimeLaplaceDeriv 1 μ B P α x - betaGammaLaplaceDeriv 1 a b x)
    (D₂ := fun x ↦ expTimeLaplaceDeriv 2 μ B P α x - betaGammaLaplaceDeriv 2 a b x)
    (fun x hx ↦ (hasDerivAt_expTimeLaplaceDeriv hB 0 μ hα hx).sub
      (hasDerivAt_betaGammaLaplaceDeriv 0 ha hb hx))
    (fun x hx ↦ (hasDerivAt_expTimeLaplaceDeriv hB 1 μ hα hx).sub
      (hasDerivAt_betaGammaLaplaceDeriv 1 ha hb hx))
    (fun x hx ↦ by
      have h1 := IsBrownianReal.expTimeLaplace_ode hB μ hα hx; have h2 := betaGammaLaplace_ode hγ hx
      dsimp only [a, b, α] at h1 h2 ⊢; linarith)
    (by simpa using (tendsto_expTimeLaplace_zero hB μ hα).sub (tendsto_betaGammaLaplace_zero ha hb))
    (by
      have h1 := tendsto_expTimeLaplace_atTop hB μ hα
      simpa using h1.sub (tendsto_betaGammaLaplace_atTop ha hb)) lam hlam
  linarith

private lemma lintegral_rpow_mul_exp_neg_mul {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (q - 1) * Real.exp (-(c * x))) =
      ENNReal.ofReal (Real.Gamma q * c ^ (-q)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (q - 1) * Real.exp (-(c * x))) (Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := q - 1) (b := c) (by linarith) zero_lt_one hc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi hq hc]
  congr 1; rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, mul_comm]

private lemma lintegral_expTimeLaplace_lhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (q - 1) * expTimeLaplaceDeriv 0 μ B P α lam) =
      ENNReal.ofReal (α * Real.Gamma q) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.exp (-(α * t)) * ∫ ω, (2 * expBrownianFunctional μ B t.toNNReal ω) ^ (-q) ∂P) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let A (t : ℝ) (ω : Ω) := expBrownianFunctional μ B t.toNNReal ω
  let u₀ (t x : ℝ) := expFunctionalLaplaceDeriv 0 μ B P t x
  have hinner (t lam : ℝ) (hlam : 0 < lam) :
      ENNReal.ofReal (u₀ t lam) = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(2 * lam * A t ω))) ∂P := by
    dsimp only [u₀]; rw [expFunctionalLaplaceDeriv_def]
    have hint : Integrable (fun ω ↦ Real.exp (-(2 * lam * A t ω))) P :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp_aemeasurable
        (((hB.aemeasurable_expBrownianFunctional μ t.toNNReal).const_mul (2 * lam)).neg)
        |>.aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact exp_neg_two_mul_le_one hlam.le (expBrownianFunctional_nonneg μ B _ ω))
    simpa only [pow_zero, one_mul] using
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have houter (lam : ℝ) (hlam : 0 < lam) :
      ENNReal.ofReal (lam ^ (q - 1) * expTimeLaplaceDeriv 0 μ B P α lam) = ENNReal.ofReal α *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(α * t)) * u₀ t lam) := by
    rw [expTimeLaplaceDeriv_def, show lam ^ (q - 1) * (α * ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) *
        u₀ t lam) = α * (lam ^ (q - 1) * ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * u₀ t lam) by
        ring, ENNReal.ofReal_mul hα.le, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_expFunctionalLaplaceDeriv hB 0 μ hα hlam).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        mul_nonneg (Real.rpow_nonneg hlam.le _) (mul_nonneg (Real.exp_pos _).le (by
          rw [expFunctionalLaplaceDeriv_def]
          exact integral_nonneg fun _ ↦ by
            simp only [pow_zero, one_mul]; exact (Real.exp_pos _).le)))]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_assoc]
  have hm_prod : AEMeasurable (Function.uncurry fun lam t : ℝ ↦
      ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(α * t)) * u₀ t lam))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hcu : Continuous (fun p : ℝ × ℝ ↦ u₀ p.2 (max p.1 0)) :=
      (continuousOn_expFunctionalLaplace_prod hB μ).comp_continuous
        (continuous_snd.prodMk (continuous_fst.max continuous_const))
        fun _ ↦ ⟨trivial, le_max_right _ 0⟩
    exact (ENNReal.measurable_ofReal.comp (((measurable_fst.pow_const (q - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.const_mul α).neg)).mul
      hcu.measurable)).aemeasurable.congr <| (QuasiMeasurePreserving.ae
        Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioi)).mono
        fun p (hp : 0 < p.1) ↦ by simp [Function.uncurry, max_eq_left hp.le]
  calc ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (q - 1) * expTimeLaplaceDeriv 0 μ B P α lam)
      = ENNReal.ofReal α * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ lam in Ioi (0 : ℝ),
          ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(α * t)) * u₀ t lam) := by
        rw [← lintegral_lintegral_swap hm_prod, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioi houter
    _ = ENNReal.ofReal α * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.Gamma q) *
          ENNReal.ofReal (Real.exp (-(α * t)) * ∫ ω, (2 * A t ω) ^ (-q) ∂P) := by
        congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
        have hstep1 : ∫⁻ lam in Ioi (0 : ℝ),
              ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(α * t)) * u₀ t lam) =
            ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ ω,
              ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(2 * lam * A t ω))) ∂P := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
          rw [show lam ^ (q - 1) * Real.exp (-(α * t)) * u₀ t lam =
              Real.exp (-(α * t)) * (lam ^ (q - 1) * u₀ t lam) by ring,
            ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
            hinner t lam hlam, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)).symm
        have hm_t : AEMeasurable (Function.uncurry fun lam ω ↦
            ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(2 * lam * A t ω))))
            ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            (((measurable_fst.pow_const (q - 1)).aemeasurable).mul
              (Real.continuous_exp.measurable.comp_aemeasurable
                (((measurable_fst.aemeasurable.const_mul 2).mul
                  ((hB.aemeasurable_expBrownianFunctional μ t.toNNReal).comp_snd)).neg)))
        have hstep2 : ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ ω,
              ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(2 * lam * A t ω))) ∂P =
            ENNReal.ofReal (Real.Gamma q) * ENNReal.ofReal (∫ ω, (2 * A t ω) ^ (-q) ∂P) := by
          rw [lintegral_lintegral_swap hm_t, show (∫⁻ ω, (∫⁻ lam in Ioi (0 : ℝ),
              ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(2 * lam * A t ω)))) ∂P) =
              ∫⁻ ω, ENNReal.ofReal (Real.Gamma q) * ENNReal.ofReal ((2 * A t ω) ^ (-q)) ∂P from
            lintegral_congr_ae <| (hB.ae_pos_expBrownianFunctional μ ht_nn).mono fun ω hA ↦ by
              have hev := lintegral_rpow_mul_exp_neg_mul hq (by positivity : 0 < 2 * A t ω)
              rw [ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hq).le] at hev; dsimp only; rw [← hev]
              exact setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by congr 3; ring,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; exact (ofReal_integral_eq_lintegral_ofReal
            (((hB.integrable_rpow_expBrownianFunctional μ ht_nn (-q)).const_mul _).congr
              (Eventually.of_forall fun ω ↦ (Real.mul_rpow zero_le_two
                (expBrownianFunctional_nonneg μ B _ ω)).symm))
            (Eventually.of_forall fun ω ↦ Real.rpow_nonneg
              (mul_nonneg zero_le_two (expBrownianFunctional_nonneg μ B _ ω)) _)).symm
        rw [hstep1, hstep2, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ = ENNReal.ofReal (α * Real.Gamma q) * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(α * t)) * ∫ ω, (2 * A t ω) ^ (-q) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ENNReal.ofReal_mul hα.le]

private lemma lintegral_betaGamma_rhs {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (q - 1) * betaGammaLaplaceDeriv 0 a b lam) =
      ENNReal.ofReal (b / Real.Gamma a * Real.Gamma q * Real.Gamma (a + q) *
        (Real.Gamma (1 - q) * Real.Gamma b / Real.Gamma (1 - q + b))) := by
  let K (s : ℝ) := besselLaplaceKernel 0 a s
  have hK_def (s : ℝ) : K s = ∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g) := by
    simp [K, besselLaplaceKernel_def]
  have hint_g (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun g : ℝ ↦ g ^ (a - 1) * Real.exp (-g - s / g)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent ha).mono' (by fun_prop : Measurable _).aestronglyMeasurable <|
      (ae_restrict_mem measurableSet_Ioi).mono fun g (hg : 0 < g) ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (Real.exp (-g))]
        gcongr; linarith [div_nonneg hs.le hg.le]
  let F (lam x g : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    (lam ^ (q - 1) * (1 - x) ^ (b - 1) * g ^ (a - 1) * Real.exp (-g) * Real.exp (-(x / g * lam)))
  have hV_eq (lam : ℝ) (hlam : 0 < lam) :
      ENNReal.ofReal (lam ^ (q - 1) * betaGammaLaplaceDeriv 0 a b lam) =
        ENNReal.ofReal (b / Real.Gamma a) *
          ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ g in Ioi (0 : ℝ), F lam x g := by
    rw [betaGammaLaplaceDeriv_def, show lam ^ (q - 1) * ((b / Real.Gamma a) *
        ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (b - 1) * (x ^ 0 * K (lam * x))) = (b / Real.Gamma a) *
        (lam ^ (q - 1) * ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (b - 1) * K (lam * x)) by simp; ring,
      ENNReal.ofReal_mul (div_nonneg hb.le (Real.Gamma_pos_of_pos ha).le)]; congr 1
    have hK_nn (x : ℝ) : 0 ≤ K (lam * x) := by
      rw [hK_def]; exact setIntegral_nonneg measurableSet_Ioi fun g (hg : 0 < g) ↦ by positivity
    have hint_x : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (b - 1) * K (lam * x)) (Ioo 0 1) volume := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (b - 1)) (Ioo 0 1) volume := by
        simpa using (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := b)).mpr
          ⟨zero_lt_one, hb⟩
      have hmK : StronglyMeasurable (fun x : ℝ ↦ K (lam * x)) := by
        simp_rw [hK_def]
        exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦
          p.2 ^ (a - 1) * Real.exp (-p.2 - lam * p.1 / p.2)).stronglyMeasurable.integral_prod_right'
      refine (h1.const_mul (Real.Gamma a)).mono' (((by fun_prop : Measurable fun x : ℝ ↦
        (1 - x) ^ (b - 1)).stronglyMeasurable.mul hmK).aestronglyMeasurable) <|
        (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hK_nn x),
        mul_comm (Real.Gamma a)]
      gcongr; rw [hK_def, Real.Gamma_eq_integral ha]
      refine setIntegral_mono_on (hint_g (lam * x) (mul_pos hlam hx.1))
        (Real.GammaIntegral_convergent ha) measurableSet_Ioi fun g (hg : 0 < g) ↦ ?_
      rw [mul_comm (Real.exp (-g))]; gcongr; linarith [div_nonneg (mul_pos hlam hx.1).le hg.le]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      ofReal_integral_eq_lintegral_ofReal hint_x (ae_restrict_of_forall_mem measurableSet_Ioo
        fun x hx ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (hK_nn x)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg h1x.le _), hK_def,
      ofReal_integral_eq_lintegral_ofReal (hint_g (lam * x) (mul_pos hlam hx.1))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun g (hg : 0 < g) ↦ by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun g _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1x.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]; dsimp only [F]; congr 1
    rw [show Real.exp (-g - lam * x / g) = Real.exp (-g) * Real.exp (-(x / g * lam)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  have hm_lx : AEMeasurable (Function.uncurry fun lam x : ℝ ↦ ∫⁻ g in Ioi (0 : ℝ), F lam x g)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (Measurable.lintegral_prod_right' (by dsimp only [F]; fun_prop :
      Measurable fun p : (ℝ × ℝ) × ℝ ↦ F p.1.1 p.1.2 p.2)).aemeasurable
  calc ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (q - 1) * betaGammaLaplaceDeriv 0 a b lam)
      = ENNReal.ofReal (b / Real.Gamma a) *
          ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ g in Ioi (0 : ℝ), F lam x g := by
        rw [← lintegral_lintegral_swap hm_lx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioi hV_eq
    _ = ENNReal.ofReal (b / Real.Gamma a) * ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.Gamma q * Real.Gamma (a + q)) *
            ENNReal.ofReal (x ^ ((1 - q) - 1) * (1 - x) ^ (b - 1)) := by
        congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hx0 := hx.1; have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have haq := add_pos ha hq0
        rw [lintegral_lintegral_swap (by dsimp only [Function.uncurry, F]; fun_prop :
          Measurable (Function.uncurry fun lam g : ℝ ↦ F lam x g)).aemeasurable]
        have hinner_g : ∫⁻ g in Ioi (0 : ℝ), ∫⁻ lam in Ioi (0 : ℝ), F lam x g =
            ENNReal.ofReal (Real.Gamma q * (x ^ ((1 - q) - 1) * (1 - x) ^ (b - 1))) *
              ∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal (g ^ ((a + q) - 1) * Real.exp (-g)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun g (hg_pos : 0 < g) ↦ ?_
          rw [show ∫⁻ lam in Ioi (0 : ℝ), F lam x g =
              ENNReal.ofReal ((1 - x) ^ (b - 1) * g ^ (a - 1) * Real.exp (-g)) *
                ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(x / g * lam))) by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by
                rw [← ENNReal.ofReal_mul (by positivity)]; dsimp only [F]; congr 1; ring,
            lintegral_rpow_mul_exp_neg_mul hq0 (div_pos hx0 hg_pos),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos hq0).le
              (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg h1x.le _)))]
          congr 1; rw [show (x / g) ^ (-q) = x ^ (-q) * g ^ q by
            rw [Real.div_rpow hx0.le hg_pos.le, Real.rpow_neg hg_pos.le, div_inv_eq_mul],
            show (1 - q) - 1 = -q by ring]
          calc _ = Real.Gamma q * (x ^ (-q) * (1 - x) ^ (b - 1)) *
                  ((g ^ (a - 1) * g ^ q) * Real.exp (-g)) := by ring
            _ = _ := by rw [← Real.rpow_add hg_pos]; congr 3; ring
        have hGam_aq : ∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal (g ^ ((a + q) - 1) * Real.exp (-g)) =
            ENNReal.ofReal (Real.Gamma (a + q)) := by
          rw [Real.Gamma_eq_integral haq, ofReal_integral_eq_lintegral_ofReal
            (Real.GammaIntegral_convergent haq)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun g (hg : 0 < g) ↦ by positivity)]
          exact setLIntegral_congr_fun measurableSet_Ioi fun g _ ↦ by rw [mul_comm]
        rw [hinner_g, hGam_aq, ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hq0).le,
          ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hq0).le]; ring
    _ = ENNReal.ofReal (b / Real.Gamma a * Real.Gamma q * Real.Gamma (a + q) *
          (Real.Gamma (1 - q) * Real.Gamma b / Real.Gamma (1 - q + b))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; have h1q : 0 < 1 - q := by linarith
        have hval := TauCeti.integral_rpow_mul_one_sub_rpow h1q hb
        rw [intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hval
        rw [← ofReal_integral_eq_lintegral_ofReal
            ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - q) (b := b)).mpr ⟨h1q, hb⟩)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)),
          hval, ProbabilityTheory.beta,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos hq0).le
            (Real.Gamma_pos_of_pos (by linarith)).le),
          ← ENNReal.ofReal_mul (div_nonneg hb.le (Real.Gamma_pos_of_pos ha).le)]; congr 1; ring

private lemma lintegral_exp_mul_rpow_expBrownianFunctional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {r : ℝ}
    (hr1 : -1 < r) (hr0 : r < 0) {γ : ℝ} (hγ : |μ| < γ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(γ ^ 2 * t / 2)) *
        (Real.exp (μ ^ 2 * t / 2) *
          ∫ ω, (2 * expBrownianFunctional μ B t.toNNReal ω) ^ r ∂P)) =
      ENNReal.ofReal (Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
        Real.Gamma ((γ - μ) / 2 - r) /
        (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2))) := by
  set q := -r; set a := (γ - μ) / 2; set b := (γ + μ) / 2; set α := (γ ^ 2 - μ ^ 2) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  obtain ⟨_, _⟩ := abs_lt.mp hγ; have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hα_eq : α = 2 * a * b := by dsimp [α, a, b]; ring
  have hα : 0 < α := by rw [hα_eq]; positivity
  have hlhs_eq_rhs := setLIntegral_congr_fun (μ := volume) measurableSet_Ioi
    fun lam (hlam : 0 < lam) ↦ congrArg (fun u ↦ ENNReal.ofReal (lam ^ (q - 1) * u))
      (IsBrownianReal.laplace_expBrownianFunctional_expTime hB μ hγ hlam)
  rw [lintegral_expTimeLaplace_lhs hB μ hα hq0,
    lintegral_betaGamma_rhs ha hb hq0 hq1] at hlhs_eq_rhs
  have hconst_eq : b / Real.Gamma a * Real.Gamma q * Real.Gamma (a + q) *
        (Real.Gamma (1 - q) * Real.Gamma b / Real.Gamma (1 - q + b)) =
      (α * Real.Gamma q) * (Real.Gamma (1 + r) * Real.Gamma b * Real.Gamma (a - r) /
        (2 * Real.Gamma (1 + a) * Real.Gamma (1 + r + b))) := by
    have hGa := (Real.Gamma_pos_of_pos ha).ne'; have hGq := (Real.Gamma_pos_of_pos hq0).ne'
    have hGrb := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + r + b)).ne'
    rw [show Real.Gamma (1 + a) = a * Real.Gamma a by rw [add_comm, Real.Gamma_add_one ha.ne'],
      hα_eq, show (1 - q : ℝ) = 1 + r by dsimp [q]; ring, show a + q = a - r by dsimp [q]; ring]
    field_simp [ha.ne', hb.ne', hGa, hGq, hGrb]
  have hαG : 0 ≤ α * Real.Gamma q := mul_nonneg hα.le (Real.Gamma_pos_of_pos hq0).le
  rw [hconst_eq, ENNReal.ofReal_mul hαG] at hlhs_eq_rhs
  rw [← (ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (mul_pos hα (Real.Gamma_pos_of_pos hq0))).ne'
    ENNReal.ofReal_ne_top).mp hlhs_eq_rhs]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    congr 1; rw [show -q = r by dsimp [q]; ring, ← mul_assoc, ← Real.exp_add]
    congr 2; dsimp [α]; ring

private lemma exp_mul_rpow_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (μ r γ t : ℝ) :
    0 ≤ Real.exp (-(γ ^ 2 * t / 2)) * (Real.exp (μ ^ 2 * t / 2) *
      ∫ ω, (2 * expBrownianFunctional μ B t.toNNReal ω) ^ r ∂P) :=
  mul_nonneg (Real.exp_pos _).le <| mul_nonneg (Real.exp_pos _).le <| integral_nonneg fun ω ↦
    Real.rpow_nonneg (mul_nonneg zero_le_two (expBrownianFunctional_nonneg μ B _ ω)) r

/-- **Integrability of the exponentially weighted negative moment** for `-1 < r < 0`, `|μ| < γ`. -/
theorem IsBrownianReal.integrableOn_exp_mul_rpow_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {r : ℝ} (hr1 : -1 < r) (hr0 : r < 0)
    {γ : ℝ} (hγ : |μ| < γ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        (Real.exp (μ ^ 2 * t / 2) *
          ∫ ω, (2 * expBrownianFunctional μ B t.toNNReal ω) ^ r ∂P))
      (Ioi 0) volume := by
  have hm : ContinuousOn (fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
      (Real.exp (μ ^ 2 * t / 2) * ∫ ω, (2 * expBrownianFunctional μ B t.toNNReal ω) ^ r ∂P))
      (Ioi 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2))).continuousOn.mul <|
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (μ ^ 2 * t / 2)).continuousOn.mul <|
        (continuousOn_const (c := (2 : ℝ) ^ r).mul
          (hB.continuousOn_negMomentExpBrownianFunctional μ (neg_pos.mpr hr0))).congr fun t _ ↦ by
            change _ = (2 : ℝ) ^ r * negMomentExpBrownianFunctional μ B P (-r) t
            rw [negMomentExpBrownianFunctional_apply, neg_neg, ← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun ω ↦
              Real.mul_rpow zero_le_two (expBrownianFunctional_nonneg μ B _ ω))
  refine ⟨hm.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      Real.eNorm_eq_ofReal (exp_mul_rpow_nonneg (P := P) (B := B) μ r γ t),
    lintegral_exp_mul_rpow_expBrownianFunctional hB μ hr1 hr0 hγ]
  exact ENNReal.ofReal_lt_top

/-- **Mellin–Laplace formula for negative moments of Yor's exponential functional** (`-1 < r < 0`,
`|μ| < γ`). -/
theorem IsBrownianReal.laplace_exp_mul_rpow_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {r : ℝ} (hr1 : -1 < r) (hr0 : r < 0)
    {γ : ℝ} (hγ : |μ| < γ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(γ ^ 2 * t / 2)) *
        (Real.exp (μ ^ 2 * t / 2) *
          ∫ ω, (2 * expBrownianFunctional μ B t.toNNReal ω) ^ r ∂P)) =
      Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
        Real.Gamma ((γ - μ) / 2 - r) /
        (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
  have heq := ofReal_integral_eq_lintegral_ofReal
    (IsBrownianReal.integrableOn_exp_mul_rpow_expBrownianFunctional hB μ hr1 hr0 hγ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
      exp_mul_rpow_nonneg (P := P) (B := B) μ r γ t)
  rw [lintegral_exp_mul_rpow_expBrownianFunctional hB μ hr1 hr0 hγ] at heq
  obtain ⟨_, _⟩ := abs_lt.mp hγ; have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + r)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (γ + μ) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (γ - μ) / 2 - r)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + (γ - μ) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + r + (γ + μ) / 2)
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    exp_mul_rpow_nonneg (P := P) (B := B) μ r γ t) (by positivity)).mp heq

end MellinLaplace
end PaperLib.ProbabilityTheory
