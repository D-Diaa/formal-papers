module

public import PaperLib.Probability.StochasticAiry.LocalTimeConvergence
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Occupation-Time Identity and Midpoint `h`-Transform `L²` Inequality

Establishes the two reflected-local-time identities and moment comparison inequalities needed
for the Feynman–Kac covariance analysis of the stochastic Airy operator (origin boundary
local-time exponential moments are developed in `BoundaryLocalTime`):

1. **Occupation-time identity**: `halfLineInner_pathReflectedLocalTime_airyPotential_of_tendsto`
   and `ae_halfLineInner_reflectedLocalTime_airyPotential`, proving that for diagonal reflected
   Brownian bridges `X_t^{x,x}`, `⟨L_t(X_t^{x,x}), V⟩_{L²((0, ∞))} = ∫₀ᵗ X_t^{x,x}(s) ds`
   almost surely, where `V(a) = a` is `airyPotential`.
2. **Midpoint `h`-transform `L²` inequality**:
   `lintegral_halfLineL2NormSq_reflectedLocalTime_le_of_lowerSemicontinuous` and
   `lintegral_halfLineL2NormSq_reflectedLocalTime_le`, dominating `𝔼[Φ(‖L_t(X_t^{x,x})‖₂²)]` for
   monotone lower semicontinuous (or continuous) `Φ : ℝ → ℝ≥0∞` by
   `4√2 · 𝔼[Φ(8 (t / 2)^{3/2} L₀)]` via midpoint Markov factorization, spatial unconditioning,
   Brownian scaling, and heat-kernel `L²` contraction.

## Main declarations

* `ProbabilityTheory.halfLineInner_pathReflectedLocalTime_airyPotential_of_tendsto`,
  `ProbabilityTheory.ae_halfLineInner_reflectedLocalTime_airyPotential`.
* `ProbabilityTheory.lintegral_halfLineL2NormSq_reflectedLocalTime_le_of_lowerSemicontinuous`,
  `ProbabilityTheory.lintegral_halfLineL2NormSq_reflectedLocalTime_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Shared Finite-Interval Riemann Sum and Heat-Kernel Helpers -/

section SharedHelpers

private lemma isFiniteMeasure_Ioc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private def pathRiemannAvg (t : ℝ) (φ : ℝ → ℝ) (N : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1),
    φ (f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t).toNNReal)

private def pathLimIoc (t : ℝ) (φ : ℝ → ℝ) (f : ℝ≥0 → ℝ) : ℝ :=
  (Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (pathRiemannAvg t φ N f)) atTop).toReal

private lemma measurable_pathRiemannAvg_param (t : ℝ) {ψ : ℝ → ℝ → ℝ}
    (hψ : Measurable (Function.uncurry ψ)) (N : ℕ) :
    Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦ pathRiemannAvg t (fun z ↦ ψ z p.2) N p.1) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ by
    let s : ℝ≥0 := (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t).toNNReal
    change Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦ Function.uncurry ψ (p.1 s, p.2))
    exact hψ.comp (((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd))

private lemma measurable_pathLimIoc (t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (pathLimIoc t φ) := by
  have hm (N : ℕ) : Measurable (fun f ↦ ENNReal.ofReal (pathRiemannAvg t φ N f)) :=
    ((measurable_pathRiemannAvg_param t (ψ := fun z (_ : ℝ) ↦ φ z)
      (hφ.comp measurable_fst) N).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).ennreal_ofReal
  exact (Measurable.liminf hm).ennreal_toReal

private lemma pathRiemannAvg_le {t M : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℝ}
    (hφ : ∀ z, φ z ≤ M) (N : ℕ) (f : ℝ≥0 → ℝ) : pathRiemannAvg t φ N f ≤ t * M := by
  dsimp [pathRiemannAvg]
  calc (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1), φ _
      ≤ (t / ((N : ℝ) + 1)) * ∑ _j : Fin (N + 1), M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφ _) (by positivity)
    _ = t * M := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast
        field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]

private lemma pathLimIoc_le {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) {φ : ℝ → ℝ}
    (hφ : ∀ z, φ z ≤ M) (f : ℝ≥0 → ℝ) : pathLimIoc t φ f ≤ t * M := by
  rw [pathLimIoc]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ht hM)
    (Filter.liminf_le_of_frequently_le'
      (Frequently.of_forall fun N ↦ ENNReal.ofReal_le_ofReal (pathRiemannAvg_le ht hφ N f)))

private lemma tendsto_riemannSum_Ioc {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    Tendsto (fun N : ℕ ↦ (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1),
        f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t))
      atTop (𝓝 (∫ s in Set.Ioc (0 : ℝ) t, f s)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * t)) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ_pos ht)
  filter_upwards [eventually_ge_atTop M] with N hN
  let h := t / ((N : ℝ) + 1); have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
    calc h = t * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ t * (1 / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 ht.le
      _ < t * (δ / t) := mul_lt_mul_of_pos_left hM ht
      _ = δ := mul_div_cancel₀ _ ht.ne'
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have haN : a (N + 1) = t := by
    dsimp [a, h]; push_cast; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
  have hfull : (∫ s in Set.Ioc 0 t, f s) =
      ∑ j : Fin (N + 1), ∫ s in Set.Ioc (a j) (a (j + 1)), f s := by
    have hadj : ∑ j ∈ Finset.range (N + 1), ∫ s in a j..a (j + 1), f s =
        ∫ s in Set.Ioc 0 t, f s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_,
        show a 0 = 0 by simp [a], haN, intervalIntegral.integral_of_le ht.le]
      refine (hf.mono fun s hs ↦ ?_).intervalIntegrable
      have hk' : a (k + 1) ≤ t := by
        rw [← haN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
      rw [Set.uIcc_of_le (by dsimp [a]; push_cast; linarith : a k ≤ a (k + 1))] at hs
      exact ⟨(mul_nonneg (Nat.cast_nonneg k) hh_pos.le).trans hs.1, hs.2.trans hk'⟩
    rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by dsimp [a]; push_cast; linarith)]
  have hriem : (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1),
        f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t) =
      ∑ j : Fin (N + 1), ∫ _ in Set.Ioc (a j) (a (j + 1)), f (a (j + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      show a (j + 1) - a j = h by dsimp [a]; push_cast; ring, ENNReal.toReal_ofReal hh_pos.le,
      smul_eq_mul, show (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t) = a (j + 1) by
        dsimp [a, h]; push_cast; ring]
  have hterm (j : Fin (N + 1)) :
      ‖(∫ _ in Set.Ioc (a j) (a (j + 1)), f (a (j + 1))) -
        (∫ s in Set.Ioc (a j) (a (j + 1)), f s)‖ ≤ h * (ε / (2 * t)) := by
    have hj_le : a (j + 1) ≤ t := by
      rw [← haN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hh_pos.le
    have hdiff : a (j + 1) - a j = h := by dsimp [a]; push_cast; ring
    have hsub : Set.Ioc (a j) (a (j + 1)) ⊆ Set.Icc 0 t := fun s hs ↦
      ⟨(mul_nonneg (Nat.cast_nonneg _) hh_pos.le).trans hs.1.le, hs.2.trans hj_le⟩
    rw [← integral_sub (integrable_const _) (hf.integrableOn_Icc.mono_set hsub)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm1 : (∫ s in Set.Ioc (a j) (a (j + 1)), ‖f (a (j + 1)) - f s‖) ≤
        ∫ _ in Set.Ioc (a j) (a (j + 1)), (ε / (2 * t)) :=
      setIntegral_mono_on ((integrable_const _).sub (hf.integrableOn_Icc.mono_set hsub)).norm
        (integrable_const _) measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ _ ⟨by positivity, hj_le⟩ _ (hsub hs)
            (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1])).le
    rwa [setIntegral_const, Measure.real_def, Real.volume_Ioc, hdiff,
      ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul] at hm1
  rw [Real.dist_eq, hriem, hfull, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin (N + 1), _‖ ≤ ∑ j : Fin (N + 1), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (N + 1), (h * (ε / (2 * t))) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; dsimp [h]
                    field_simp [(by positivity : t ≠ 0)]
    _ < ε := half_lt_self hε

private lemma pathLimIoc_eq_integral {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_nn : ∀ z, 0 ≤ φ z) {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    pathLimIoc t φ f = ∫ s in Set.Ioc (0 : ℝ) t, φ (f s.toNNReal) := by
  have htend : Tendsto (fun N ↦ ENNReal.ofReal (pathRiemannAvg t φ N f)) atTop
      (𝓝 (ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) t, φ (f s.toNNReal)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_riemannSum_Ioc ht (hφ.comp (hf.comp continuous_real_toNNReal)).continuousOn)
  rw [pathLimIoc, htend.liminf_eq,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hφ_nn _)]

private lemma integrable_brownianHeatKernel_mul_abs {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    Integrable (fun a : ℝ ↦ brownianHeatKernel ε (z - a) * |a|) := by
  have hε_nn : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε
  have hmul_int : Integrable (fun w : ℝ ↦ |z + w|) (gaussianReal 0 ε.toNNReal) :=
    ((integrable_const |z|).add (IsGaussian.integrable_id (μ := gaussianReal 0 ε.toNNReal)).norm
      ).mono (continuous_abs.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; dsimp only [Pi.add_apply, id_eq]
        rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)), Real.norm_eq_abs]
        exact abs_add_le z w)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    hε_nn.ne'] at hmul_int
  have h1 : Integrable (fun w : ℝ ↦ brownianHeatKernel ε w * |z + w|) :=
    hmul_int.congr (Eventually.of_forall fun w ↦ by
      dsimp only; rw [smul_eq_mul, ← brownianHeatKernel_eq_gaussianPDFReal hε_nn,
        Real.coe_toNNReal ε hε.le])
  exact ((volume.measurePreserving_sub_left z).integrable_comp_emb
    (measurableEmbedding_subLeft z)).mp
    ((((Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1).congr (Eventually.of_forall fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [sub_sub_cancel, brownianHeatKernel_neg, sub_eq_add_neg]))

private lemma map_eq_of_isPreBrownianReal {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → ℝ} {X₂ : ℝ≥0 → Ω₂ → ℝ}
    (h₁ : IsPreBrownianReal X₁ P₁) (h₂ : IsPreBrownianReal X₂ P₂)
    (hm₁ : ∀ s : ℝ≥0, Measurable (X₁ s)) (hm₂ : ∀ s : ℝ≥0, Measurable (X₂ s)) :
    P₁.map (fun ω s ↦ X₁ s ω) = P₂.map (fun ω s ↦ X₂ s ω) :=
  IsProjectiveLimit.unique
    (fun I ↦ (isProjectiveLimit_map (P := P₁) (X := X₁)
      (measurable_pi_iff.mpr hm₁).aemeasurable I).trans (h₁.hasLaw I).map_eq)
    (fun I ↦ (isProjectiveLimit_map (P := P₂) (X := X₂)
      (measurable_pi_iff.mpr hm₂).aemeasurable I).trans (h₂.hasLaw I).map_eq)

private lemma integral_Ioi_add_neg_eq {g : ℝ → ℝ} (hg : Integrable g volume) :
    (∫ a in Set.Ioi (0 : ℝ), g a) + (∫ a in Set.Ioi (0 : ℝ), g (-a)) = ∫ a : ℝ, g a := by
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Ioi (0 : ℝ)))
      (volume.restrict (Set.Iio (0 : ℝ))) := ⟨measurable_neg, by
    ext s hs; rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs, show Neg.neg ⁻¹' s ∩ Set.Ioi (0 : ℝ) =
        Neg.neg ⁻¹' (s ∩ Set.Iio (0 : ℝ)) from by ext w; simp,
      ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio), Measure.map_neg_eq_self]⟩
  have h2 : (∫ a in Set.Ioi (0 : ℝ), g (-a)) = ∫ a in Set.Iio (0 : ℝ), g a := by
    rw [← hmp.integral_comp (measurable_neg.measurableEmbedding neg_involutive.injective)]
  have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    rw [ae_eq_univ, show (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) from by
      ext w; simp [le_antisymm_iff], Real.volume_singleton]
  rw [h2, add_comm, ← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : 0 < _) ↦
    h1.not_gt h2) measurableSet_Ioi hg.integrableOn hg.integrableOn,
    setIntegral_congr_set hunion, setIntegral_univ]

private lemma integral_Ioc_split_half {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioc (0 : ℝ) t, φ (X s.toNNReal) =
      (∫ s in Set.Ioc (0 : ℝ) (t / 2), φ (X (min s.toNNReal (t / 2).toNNReal))) +
      (∫ s in Set.Ioc (0 : ℝ) (t / 2), φ (X (t.toNNReal - min s.toNNReal (t / 2).toNNReal))) := by
  have ht2 : 0 < t / 2 := half_pos ht; let f : ℝ → ℝ := fun s ↦ φ (X s.toNNReal)
  have hint (c d : ℝ) : IntegrableOn f (Set.Ioc c d) volume :=
    (hφ.comp (hX.comp continuous_real_toNNReal)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc ht2.le (by linarith), setIntegral_union
    (disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioc _ _) ↦ h1.2.not_gt h2.1)
    measurableSet_Ioc (hint 0 (t / 2)) (hint (t / 2) t)]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp [f]; rw [min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
  · rw [← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      ← intervalIntegral.integral_of_le ht2.le]
    have hcomp := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t / 2)
    rw [sub_zero, show t - t / 2 = t / 2 by ring] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht2.le] at hu; dsimp [f]; congr 2; apply NNReal.eq
    rw [Real.coe_toNNReal _ (by linarith [hu.2]), NNReal.coe_sub ((min_le_right _ _).trans
        (Real.toNNReal_le_toNNReal (by linarith [hu.2]))),
      min_eq_left (Real.toNNReal_le_toNNReal hu.2), Real.coe_toNNReal _ ht.le,
      Real.coe_toNNReal _ hu.1]

private lemma lintegral_midpoint_symm_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (c : ℝ≥0∞) {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, c * (F (fun s ↦ reflectedBrownianBridge t x B (min s (t / 2).toNNReal) ω) +
        F (fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s (t / 2).toNNReal) ω))
      ∂(reflectedBridgeMeasure P_B)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) * (2 * c) *
        ∫⁻ ω_B, F (fun s ↦ if s ≤ (t / 2).toNNReal then |x + B s ω_B|
          else |x + B (t / 2).toNNReal ω_B|) ∂P_B := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let τ := t / 2; have hτ : 0 < τ := half_pos ht
  let G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p ↦ c * (F p.1 + F p.2)
  have hG_meas : Measurable G :=
    measurable_const.mul ((hF.comp measurable_fst).add (hF.comp measurable_snd))
  have hm_rhs : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel τ x y) *
      ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
        ∂(reflectedBridgeMeasure P_B)) :=
    ((measurable_uncurry_reflectedHeatKernel.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal).mul
      ((hF.comp (measurable_pi_iff.mpr fun s ↦
        (measurable_uncurry_reflectedBrownianBridgeEndpoints hB_meas).comp
          (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk
            (measurable_const.prodMk measurable_snd)))))).lintegral_prod_right')
  rw [show (fun ω ↦ c * (F (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω) +
        F (fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω))) =
      fun ω ↦ G (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω,
        fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω) from rfl,
    lintegral_reflectedBrownianBridge_midpoint hB hB_meas ht hx hG_meas,
    ← lintegral_Ioi_reflectedHeatKernel_mul_reflectedBrownianBridgeEndpoints
      hB hB_meas hτ x hF, mul_assoc, ← lintegral_const_mul _ hm_rhs,
    ← lintegral_const_mul _ (hm_rhs.const_mul _)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (_ : 0 < y)
  have hm_ep := measurable_path_reflectedBrownianBridgeEndpoints hB_meas τ x y
  let f1 : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ :=
    fun p ↦ F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.1)
  let f2 : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ :=
    fun p ↦ F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.2)
  have hm1 : Measurable f1 := hF.comp (hm_ep.comp measurable_fst)
  have hm2 : Measurable f2 := hF.comp (hm_ep.comp measurable_snd)
  have h1 : (∫⁻ p, f1 p ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
      ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
        ∂(reflectedBridgeMeasure P_B) := by rw [lintegral_prod f1 hm1.aemeasurable]; simp [f1]
  have h2 : (∫⁻ p, f2 p ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
      ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
        ∂(reflectedBridgeMeasure P_B) := by rw [lintegral_prod_symm f2 hm2.aemeasurable]; simp [f2]
  have hG_eq : (∫⁻ p, G (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.1,
        fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.2)
      ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
      (2 * c) * ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
        ∂(reflectedBridgeMeasure P_B) := by
    change (∫⁻ p, c * ((f1 + f2) p) ∂_) = _; rw [lintegral_const_mul _ (hm1.add hm2)]
    simp only [Pi.add_apply]; rw [lintegral_add_left hm1, h1, h2, ← two_mul]; ring
  rw [hG_eq]
  have hker_le : ENNReal.ofReal (reflectedHeatKernel τ x y * reflectedHeatKernel τ y x /
        reflectedHeatKernel t x x) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) * ENNReal.ofReal (reflectedHeatKernel τ x y) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left
      (reflectedHeatKernel_half_div_diag_le ht x y) (reflectedHeatKernel_nonneg _ _ _)).trans_eq
      (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right hker_le zero_le).trans_eq (by ring)

end SharedHelpers

/-! ### 2. Occupation-Time Identity Against `airyPotential` -/

section AiryOccupation

private lemma brownianHeatKernel_tail_le {ε y : ℝ} (hε : 0 < ε) (hy : 1 ≤ |y|) :
    brownianHeatKernel ε y ≤
      Real.sqrt 2 * Real.exp (-1 / (4 * ε)) * brownianHeatKernel (2 * ε) y := by
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * ε)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi * ε) := by
    rw [show 2 * Real.pi * (2 * ε) = 2 * (2 * Real.pi * ε) by ring, Real.sqrt_mul two_pos.le]
  have h1 : 1 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have hexp : -y ^ 2 / (2 * ε) ≤ -1 / (4 * ε) + (-y ^ 2 / (2 * (2 * ε))) := by
    linarith [div_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ 4 * ε),
      show (-1 / (4 * ε) + -y ^ 2 / (2 * (2 * ε))) - (-y ^ 2 / (2 * ε)) =
        (y ^ 2 - 1) / (4 * ε) by field_simp [hε.ne']; ring]
  rw [brownianHeatKernel_eq_of_pos hε, brownianHeatKernel_eq_of_pos (by positivity : 0 < 2 * ε),
    hsqrt, show Real.sqrt 2 * Real.exp (-1 / (4 * ε)) *
      ((Real.sqrt 2 * Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-y ^ 2 / (2 * (2 * ε)))) =
      (Real.sqrt (2 * Real.pi * ε))⁻¹ *
        (Real.exp (-1 / (4 * ε)) * Real.exp (-y ^ 2 / (2 * (2 * ε)))) by
      have := (Real.sqrt_pos.mpr two_pos).ne'
      have := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * ε)).ne'; field_simp,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

private lemma integrable_brownianHeatKernel_add_mul_abs {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    Integrable (fun a : ℝ ↦ brownianHeatKernel ε (z + a) * |a|) :=
  (((Measure.measurePreserving_neg volume).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
    (integrable_brownianHeatKernel_mul_abs hε z)).congr
    (Eventually.of_forall fun a ↦ by dsimp only [Function.comp_apply]; rw [sub_neg_eq_add, abs_neg])

private lemma integrableOn_Ioi_reflectedHeatKernel_mul_self {ε z c : ℝ} (hε : 0 < ε)
    (hc : 0 ≤ c) : IntegrableOn (fun a : ℝ ↦ reflectedHeatKernel ε z a * a) (Set.Ioi c) volume :=
  ((integrable_brownianHeatKernel_mul_abs hε z).add
    (integrable_brownianHeatKernel_add_mul_abs hε z)).integrableOn.congr_fun
    (fun a ha ↦ by
      rw [Pi.add_apply, reflectedHeatKernel_def, add_mul, abs_of_pos (lt_of_le_of_lt hc ha)])
    measurableSet_Ioi

private lemma integral_Ioi_reflectedHeatKernel_mul_self {ε z : ℝ} (hε : 0 < ε) :
    ∫ a in Set.Ioi (0 : ℝ), reflectedHeatKernel ε z a * a =
      ∫ a : ℝ, brownianHeatKernel ε (z - a) * |a| := by
  let g : ℝ → ℝ := fun a ↦ brownianHeatKernel ε (z - a) * |a|
  have hint := integrable_brownianHeatKernel_mul_abs hε z
  have hi1 : IntegrableOn (fun a ↦ brownianHeatKernel ε (z - a) * a) (Set.Ioi 0) volume :=
    hint.integrableOn.congr_fun (fun a ha ↦ by dsimp only [g]; rw [abs_of_pos ha]) measurableSet_Ioi
  have hi2 : IntegrableOn (fun a ↦ brownianHeatKernel ε (z + a) * a) (Set.Ioi 0) volume :=
    (integrable_brownianHeatKernel_add_mul_abs hε z).integrableOn.congr_fun
      (fun a ha ↦ show brownianHeatKernel ε (z + a) * |a| = _ from by rw [abs_of_pos ha])
      measurableSet_Ioi
  have h1 : (∫ a in Set.Ioi (0 : ℝ), brownianHeatKernel ε (z - a) * a) =
      ∫ a in Set.Ioi (0 : ℝ), g a :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by dsimp [g]; rw [abs_of_pos ha]
  have h2 : (∫ a in Set.Ioi (0 : ℝ), brownianHeatKernel ε (z + a) * a) =
      ∫ a in Set.Ioi (0 : ℝ), g (-a) :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by
      dsimp [g]; rw [sub_neg_eq_add, abs_neg, abs_of_pos ha]
  rw [show (fun a ↦ reflectedHeatKernel ε z a * a) =
      fun a ↦ brownianHeatKernel ε (z - a) * a + brownianHeatKernel ε (z + a) * a from
    funext fun a ↦ by rw [reflectedHeatKernel_def, add_mul], integral_add hi1 hi2, h1, h2]
  exact integral_Ioi_add_neg_eq hint

private lemma abs_integral_Ioi_reflectedHeatKernel_mul_self_sub_le {ε z : ℝ} (hε : 0 < ε)
    (hz : 0 ≤ z) :
    |(∫ a in Set.Ioi (0 : ℝ), reflectedHeatKernel ε z a * a) - z| ≤ Real.sqrt ε := by
  have hint_abs := integrable_brownianHeatKernel_mul_abs hε z
  have hint_z : Integrable (fun a : ℝ ↦ brownianHeatKernel ε (z - a) * z) :=
    ((integrable_brownianHeatKernel hε).comp_sub_left z).mul_const z
  have hz_eq : z = ∫ a : ℝ, brownianHeatKernel ε (z - a) * z := by
    rw [integral_mul_const, integral_sub_left_eq_self (brownianHeatKernel ε) volume z,
      integral_brownianHeatKernel hε, one_mul]
  have hint_sub : Integrable (fun a : ℝ ↦ brownianHeatKernel ε (z - a) * |a - z|) :=
    ((volume.measurePreserving_sub_left z).integrable_comp_emb (measurableEmbedding_subLeft z)).mp
      ((integrable_brownianHeatKernel_mul_abs hε 0).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [zero_sub, brownianHeatKernel_neg, sub_sub_cancel, sub_sub_cancel_left, abs_neg]))
  have hint_diff : Integrable (fun a : ℝ ↦ brownianHeatKernel ε (z - a) * (|a| - z)) :=
    (hint_abs.sub hint_z).congr (Eventually.of_forall fun a ↦ by simp only [Pi.sub_apply]; ring)
  have hbd : |∫ a : ℝ, brownianHeatKernel ε (z - a) * (|a| - z)| ≤
      ∫ w : ℝ, brownianHeatKernel ε w * |w| := calc
    |∫ a : ℝ, brownianHeatKernel ε (z - a) * (|a| - z)|
        ≤ ∫ a : ℝ, |brownianHeatKernel ε (z - a) * (|a| - z)| := abs_integral_le_integral_abs
    _ ≤ ∫ a : ℝ, brownianHeatKernel ε (z - a) * |a - z| :=
        integral_mono hint_diff.abs hint_sub fun a ↦ by
          rw [abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [abs_of_nonneg hz] using abs_abs_sub_abs_le_abs_sub a z)
            (brownianHeatKernel_nonneg _ _)
    _ = ∫ w : ℝ, brownianHeatKernel ε w * |w| := by
        rw [← integral_sub_left_eq_self (fun a ↦ brownianHeatKernel ε (z - a) * |a - z|) volume z]
        exact integral_congr_ae (Eventually.of_forall fun w ↦ by
          dsimp only; rw [sub_sub_cancel, sub_sub_cancel_left, abs_neg])
  have hgauss : ∫ w : ℝ, brownianHeatKernel ε w * |w| ≤ Real.sqrt ε := by
    have hε_nn : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε; let μg := gaussianReal 0 ε.toNNReal
    have hsq_int : Integrable (fun w : ℝ ↦ w ^ 2) μg :=
      (IsGaussian.memLp_two_id (μ := μg)).integrable_sq
    have hvar : ∫ w : ℝ, w ^ 2 ∂μg = ε := by
      have hv := variance_id_gaussianReal (μ := 0) (v := ε.toNNReal)
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [μg, integral_id_gaussianReal, Real.coe_toNNReal ε hε.le] using hv
    have hint_le : 2 * Real.sqrt ε * ∫ w : ℝ, |w| ∂μg ≤ 2 * ε := by
      rw [← integral_const_mul]
      calc ∫ w : ℝ, 2 * Real.sqrt ε * |w| ∂μg ≤ ∫ w : ℝ, (w ^ 2 + ε) ∂μg :=
            integral_mono ((IsGaussian.integrable_id (μ := μg)).norm.const_mul _)
              (hsq_int.add (integrable_const ε)) fun w ↦ by
                have hsq := sq_nonneg (|w| - Real.sqrt ε)
                rw [sub_sq, sq_abs, Real.sq_sqrt hε.le] at hsq; linarith
        _ = 2 * ε := by rw [integral_add hsq_int (integrable_const ε), hvar, integral_const,
            measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
    rw [show ∫ w : ℝ, brownianHeatKernel ε w * |w| = ∫ w : ℝ, |w| ∂μg from by
      dsimp [μg]; rw [integral_gaussianReal_eq_integral_smul hε_nn.ne']
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by
        dsimp only; rw [smul_eq_mul, ← brownianHeatKernel_eq_gaussianPDFReal hε_nn,
          Real.coe_toNNReal ε hε.le])]
    exact le_of_mul_le_mul_left (hint_le.trans_eq (by rw [mul_assoc, Real.mul_self_sqrt hε.le]))
      (mul_pos two_pos (Real.sqrt_pos.mpr hε))
  rw [integral_Ioi_reflectedHeatKernel_mul_self hε]; nth_rw 2 [hz_eq]
  rw [← integral_sub hint_abs hint_z, show (fun a : ℝ ↦
      brownianHeatKernel ε (z - a) * |a| - brownianHeatKernel ε (z - a) * z) =
      fun a ↦ brownianHeatKernel ε (z - a) * (|a| - z) from funext fun _ ↦ by ring]
  exact hbd.trans hgauss

/-- **Deterministic occupation-time identity against `airyPotential`**: whenever `0 < t`,
`Continuous X`, `∀ s, 0 ≤ X s`, and the mollified reflected occupation densities converge to
`pathReflectedLocalTime X t` in `SAOHalfLineL2`, one has
`halfLineInner (pathReflectedLocalTime X t) airyPotential =
  ∫ s in Set.Icc (0 : ℝ) t, X s.toNNReal`. -/
theorem halfLineInner_pathReflectedLocalTime_airyPotential_of_tendsto
    {X : ℝ≥0 → ℝ} {t : ℝ} (ht : 0 < t) (hX_cont : Continuous X)
    (hX_nn : ∀ s, 0 ≤ X s)
    (htend : Tendsto (fun n : ℕ ↦
      (memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp
        (reflectedMollifiedOcc X t n))
      atTop (𝓝 ((memLp_pathReflectedLocalTime X t).toLp (pathReflectedLocalTime X t)))) :
    halfLineInner (pathReflectedLocalTime X t) airyPotential =
      ∫ s in Set.Icc (0 : ℝ) t, X s.toNNReal := by
  let S_im : Set ℝ := (fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t
  have hS_comp : IsCompact S_im := isCompact_Icc.image (hX_cont.comp continuous_real_toNNReal)
  let R : ℝ := 1 + sSup S_im
  have hX_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) : X s.toNNReal ≤ R - 1 := by
    dsimp [R]; linarith [le_csSup hS_comp.bddAbove ⟨s, hs, rfl⟩]
  have hR_pos : 0 < R := by
    have h0 : X (0 : ℝ).toNNReal ≤ sSup S_im :=
      le_csSup hS_comp.bddAbove ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩
    rw [Real.toNNReal_zero] at h0; dsimp [R]; linarith [hX_nn 0]
  let ψ : ℝ → ℝ := (Set.Ioc (0 : ℝ) R).indicator airyPotential
  have hψ_meas : Measurable ψ := by
    rw [show ψ = (Set.Ioc (0 : ℝ) R).indicator id from
      funext fun a ↦ by simp only [ψ, Set.indicator_apply, airyPotential_apply, id_eq]]
    exact continuous_id.measurable.indicator measurableSet_Ioc
  have hψ_lp : MemLp ψ 2 saoHalfLineMeasure := (memLp_two_iff_integrable_sq
    hψ_meas.aestronglyMeasurable).mpr <| (((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := by rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Ioc_subset_Ioi_self, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      : Integrable ((Set.Ioc (0 : ℝ) R).indicator fun _ : ℝ ↦ R ^ 2) saoHalfLineMeasure).mono'
      (hψ_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases ha : a ∈ Set.Ioc (0 : ℝ) R
        · simp only [ψ, Set.indicator_of_mem ha, airyPotential_apply]
          exact pow_le_pow_left₀ ha.1.le ha.2 2
        · simp [ψ, Set.indicator_of_notMem ha]))
  have hinner_eq : halfLineInner (pathReflectedLocalTime X t) airyPotential =
      ⟪(memLp_pathReflectedLocalTime X t).toLp (pathReflectedLocalTime X t), hψ_lp.toLp ψ⟫_ℝ := by
    rw [inner_toLp_eq_halfLineInner (memLp_pathReflectedLocalTime X t) hψ_lp,
      halfLineInner_def, halfLineInner_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    by_cases haR : a ≤ R
    · dsimp [ψ]; rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ha, haR⟩)]
    · have h0 : pathReflectedLocalTime X t a = 0 := by
        rw [pathReflectedLocalTime_def]; split_ifs with h
        · exact absurd h.2.2.2.2.1 fun hmem ↦ by linarith [hmem.2, not_le.mp haR]
        · rfl
      rw [h0, zero_mul, zero_mul]
  let g (n : ℕ) (s : ℝ) : ℝ :=
    ∫ a in Set.Ioc (0 : ℝ) R, reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a * a
  have hterm_eq (n : ℕ) :
      ⟪(memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp (reflectedMollifiedOcc X t n),
          hψ_lp.toLp ψ⟫_ℝ = ∫ s in Set.Ioc (0 : ℝ) t, g n s := by
    rw [inner_toLp_eq_halfLineInner (memLp_reflectedMollifiedOcc hX_cont.measurable t n) hψ_lp,
      halfLineInner_def]
    have h_lhs : (∫ a in Set.Ioi (0 : ℝ), reflectedMollifiedOcc X t n a * ψ a) =
        ∫ a in Set.Ioc (0 : ℝ) R, reflectedMollifiedOcc X t n a * a := by
      rw [show (fun a ↦ reflectedMollifiedOcc X t n a * ψ a) =
          (Set.Ioc (0 : ℝ) R).indicator (fun a ↦ reflectedMollifiedOcc X t n a * a) from
        funext fun a ↦ by by_cases ha : a ∈ Set.Ioc (0 : ℝ) R <;> simp [ψ, ha],
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Ioc_subset_Ioi_self]
    let μt := volume.restrict (Set.Ioc (0 : ℝ) t); let μR := volume.restrict (Set.Ioc (0 : ℝ) R)
    have _ := isFiniteMeasure_Ioc 0 t; have _ := isFiniteMeasure_Ioc 0 R
    let F (s a : ℝ) : ℝ := reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a * a
    have hm_joint : Measurable (Function.uncurry F) :=
      (measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
        ((hX_cont.measurable.comp (measurable_real_toNNReal.comp measurable_fst)).prodMk
          measurable_snd))).mul measurable_snd
    have hint_joint : Integrable (Function.uncurry F) (μt.prod μR) := by
      refine Integrable.of_bound hm_joint.aestronglyMeasurable
        ((2 / Real.sqrt (2 * Real.pi * localTimeScale n)) * R) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      change ‖F p.1 p.2‖ ≤ _; dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (reflectedHeatKernel_nonneg _ _ _) hp.2.1.le)]
      exact mul_le_mul (reflectedHeatKernel_le (localTimeScale_pos n) _ _)
        hp.2.2 hp.2.1.le (by positivity)
    have h_swap := (integral_integral_swap hint_joint).symm
    simp_rw [show ∀ a, (∫ s : ℝ, F s a ∂μt) = reflectedMollifiedOcc X t n a * a from fun a ↦ by
      dsimp only [F]; rw [integral_mul_const, reflectedMollifiedOcc_def]] at h_swap
    exact h_lhs.trans h_swap
  have hm_g (n : ℕ) : Measurable (g n) :=
    ((measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
      ((hX_cont.measurable.comp (measurable_real_toNNReal.comp measurable_snd)).prodMk
        measurable_fst))).mul measurable_fst).stronglyMeasurable.integral_prod_left'.measurable
  have hbd_g (n : ℕ) : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), ‖g n s‖ ≤ R :=
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun a ha ↦
        mul_nonneg (reflectedHeatKernel_nonneg _ _ _) ha.1.le)]
      calc g n s ≤ ∫ a in Set.Ioc (0 : ℝ) R,
            reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a * R :=
            setIntegral_mono_on ((integrableOn_Ioi_reflectedHeatKernel_mul_self
              (localTimeScale_pos n) le_rfl).mono_set Ioc_subset_Ioi_self)
              ((integrable_reflectedHeatKernel (localTimeScale_pos n) _).integrableOn.mul_const R)
              measurableSet_Ioc fun a ha ↦
                mul_le_mul_of_nonneg_left ha.2 (reflectedHeatKernel_nonneg _ _ _)
        _ ≤ ∫ a in Set.Ioi (0 : ℝ),
              reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a * R := by
            rw [integral_mul_const, integral_mul_const]
            exact mul_le_mul_of_nonneg_right (setIntegral_mono_set
              (integrable_reflectedHeatKernel (localTimeScale_pos n) _).integrableOn
              (Eventually.of_forall fun _ ↦ reflectedHeatKernel_nonneg _ _ _)
              (Eventually.of_forall fun _ ha ↦ ha.1)) hR_pos.le
        _ = R := by rw [integral_mul_const,
            integral_Ioi_reflectedHeatKernel_eq_one (localTimeScale_pos n), one_mul]
  have hpt_g : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t)),
      Tendsto (fun n ↦ g n s) atTop (𝓝 (X s.toNNReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let z : ℝ := X s.toNNReal
    have hz_nn : 0 ≤ z := hX_nn s.toNNReal
    have hz_le : z ≤ R - 1 := hX_le s (Ioc_subset_Icc_self hs)
    have hsplit_g (n : ℕ) :
        g n s = (∫ a in Set.Ioi (0 : ℝ), reflectedHeatKernel (localTimeScale n) z a * a) -
          ∫ a in Set.Ioi R, reflectedHeatKernel (localTimeScale n) z a * a := by
      have hi := integrableOn_Ioi_reflectedHeatKernel_mul_self
        (z := z) (localTimeScale_pos n) le_rfl
      have h_eq := setIntegral_union (disjoint_left.mpr fun a (h1 : a ∈ Set.Ioc 0 R)
          (h2 : a ∈ Set.Ioi R) ↦ h1.2.not_gt h2) measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hR_pos.le))
      rw [Ioc_union_Ioi_eq_Ioi hR_pos.le] at h_eq; dsimp [g, z]; linarith
    have h_main : Tendsto (fun n ↦ ∫ a in Set.Ioi (0 : ℝ),
        reflectedHeatKernel (localTimeScale n) z a * a) atTop (𝓝 z) := by
      rw [Metric.tendsto_nhds]; intro δ hδ
      have hsq : Tendsto (fun n ↦ Real.sqrt (localTimeScale n)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_localTimeScale
      filter_upwards [hsq.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
      exact (abs_integral_Ioi_reflectedHeatKernel_mul_self_sub_le
        (localTimeScale_pos n) hz_nn).trans_lt hn
    have h_tail : Tendsto (fun n ↦ ∫ a in Set.Ioi R,
        reflectedHeatKernel (localTimeScale n) z a * a) atTop (𝓝 0) := by
      have h_tail_le (n : ℕ) : (∫ a in Set.Ioi R, reflectedHeatKernel (localTimeScale n) z a * a) ≤
          Real.sqrt 2 * Real.exp (-1 / (4 * localTimeScale n)) *
            (z + Real.sqrt (2 * localTimeScale n)) := by
        have hε := localTimeScale_pos n; have h2ε : 0 < 2 * localTimeScale n := by positivity
        have hmono1 : (∫ a in Set.Ioi R, reflectedHeatKernel (localTimeScale n) z a * a) ≤
            Real.sqrt 2 * Real.exp (-1 / (4 * localTimeScale n)) *
              ∫ a in Set.Ioi R, reflectedHeatKernel (2 * localTimeScale n) z a * a := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (integrableOn_Ioi_reflectedHeatKernel_mul_self hε hR_pos.le)
            ((integrableOn_Ioi_reflectedHeatKernel_mul_self h2ε hR_pos.le).const_mul _)
            measurableSet_Ioi fun a (ha : R < a) ↦ ?_
          rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (lt_trans hR_pos ha).le
          rw [reflectedHeatKernel_def, reflectedHeatKernel_def, mul_add]
          exact add_le_add (brownianHeatKernel_tail_le hε
              (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith))
            (brownianHeatKernel_tail_le hε (by rw [abs_of_nonneg (by linarith)]; linarith))
        have hsub_le : (∫ a in Set.Ioi R, reflectedHeatKernel (2 * localTimeScale n) z a * a) ≤
            ∫ a in Set.Ioi (0 : ℝ), reflectedHeatKernel (2 * localTimeScale n) z a * a :=
          setIntegral_mono_set (integrableOn_Ioi_reflectedHeatKernel_mul_self h2ε le_rfl)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
                exact mul_nonneg (reflectedHeatKernel_nonneg _ _ _) ha.le)
            (Eventually.of_forall fun a (ha : R < a) ↦ lt_trans hR_pos ha)
        have hmono2 : (∫ a in Set.Ioi R, reflectedHeatKernel (2 * localTimeScale n) z a * a) ≤
            z + Real.sqrt (2 * localTimeScale n) := by
          linarith [(abs_le.mp (abs_integral_Ioi_reflectedHeatKernel_mul_self_sub_le h2ε hz_nn)).2]
        exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-1 / (4 * localTimeScale n))) atTop (𝓝 0) := by
        have hinv := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)).comp
          (tendsto_add_atTop_nat 1)).atTop_div_const (by norm_num : (0 : ℝ) < 4)
        rw [show (fun n ↦ Real.exp (-1 / (4 * localTimeScale n))) =
            fun n ↦ Real.exp (-((16 : ℝ) ^ (n + 1) / 4)) from funext fun n ↦ by
          rw [localTimeScale_eq_inv_pow n, div_eq_mul_inv, mul_inv, inv_inv]; ring]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hinv)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ((tendsto_const_nhds.mul hexp).mul (tendsto_const_nhds.add
          (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_localTimeScale.const_mul 2)))))
        (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun a ha ↦
          mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (lt_trans hR_pos ha).le) h_tail_le
    simp_rw [hsplit_g]; simpa only [sub_zero] using h_main.sub h_tail
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) t, g n s) atTop
      (𝓝 (halfLineInner (pathReflectedLocalTime X t) airyPotential)) := by
    simpa only [hterm_eq, ← hinner_eq] using
      (htend.inner (tendsto_const_nhds (x := hψ_lp.toLp ψ)) : Tendsto (fun n : ℕ ↦
        ⟪(memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp (reflectedMollifiedOcc X t n),
          hψ_lp.toLp ψ⟫_ℝ) atTop _)
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) t, g n s) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) t, X s.toNNReal)) := by
    have _ := isFiniteMeasure_Ioc 0 t
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ R)
      (fun n ↦ (hm_g n).aestronglyMeasurable) (integrable_const R) hbd_g hpt_g
  rw [tendsto_nhds_unique hlim1 hlim2, integral_Icc_eq_integral_Ioc]

/-- **Almost-sure occupation-time identity against `airyPotential`**: for `IsBrownianReal B P_B`
with measurable coordinates and `t > 0`, `x > 0`, almost surely under `reflectedBridgeMeasure P_B`,
`halfLineInner (reflectedLocalTime t x B ω) airyPotential =
  ∫ s in Set.Icc (0 : ℝ) t, reflectedBrownianBridge t x B s.toNNReal ω`. -/
theorem ae_halfLineInner_reflectedLocalTime_airyPotential
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂(reflectedBridgeMeasure P_B),
      halfLineInner (reflectedLocalTime t x B ω) airyPotential =
        ∫ s in Set.Icc (0 : ℝ) t, reflectedBrownianBridge t x B s.toNNReal ω := by
  filter_upwards [tendsto_reflectedMollifiedOcc_L2_ae hB hB_meas ht hx] with ω htend
  have hL : reflectedLocalTime t x B ω =
      pathReflectedLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t := by
    ext a; exact reflectedLocalTime_def t x B ω a
  rw [hL]
  exact halfLineInner_pathReflectedLocalTime_airyPotential_of_tendsto ht
    (continuous_reflectedBrownianBridge t x B ω)
    (fun s ↦ reflectedBrownianBridge_nonneg t x B s ω) (by simpa [hL] using htend)

end AiryOccupation

/-! ### 3. Midpoint `h`-Transform `L²` Inequality -/

section MidpointL2Bound

private def riemannReflOcc (t : ℝ) (n N : ℕ) (f : ℝ≥0 → ℝ) (a : ℝ) : ℝ :=
  pathRiemannAvg t (fun z ↦ reflectedHeatKernel (localTimeScale n) z a) N f

private def riemannReflNormSq (t : ℝ) (n N : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), riemannReflOcc t n N f a ^ 2

private def reflFinNormSq (t : ℝ) (n : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  (Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (riemannReflNormSq t n N f)) atTop).toReal

private lemma measurable_riemannReflOcc (t : ℝ) (n N : ℕ) :
    Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦ riemannReflOcc t n N p.1 p.2) :=
  measurable_pathRiemannAvg_param t (ψ := fun z a ↦ reflectedHeatKernel (localTimeScale n) z a)
    (measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk measurable_id)) N

private lemma riemannReflOcc_nonneg {t : ℝ} (ht : 0 ≤ t) (n N : ℕ) (f : ℝ≥0 → ℝ) (a : ℝ) :
    0 ≤ riemannReflOcc t n N f a :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ reflectedHeatKernel_nonneg _ _ _)

private lemma riemannReflOcc_le {t : ℝ} (ht : 0 ≤ t) (n N : ℕ) (f : ℝ≥0 → ℝ) (a : ℝ) :
    riemannReflOcc t n N f a ≤ t * (2 / Real.sqrt (2 * Real.pi * localTimeScale n)) :=
  pathRiemannAvg_le ht (fun z ↦ reflectedHeatKernel_le (localTimeScale_pos n) z a) N f

private lemma integrableOn_riemannReflOcc_sq {t : ℝ} (ht : 0 ≤ t) (n N : ℕ) (f : ℝ≥0 → ℝ) :
    IntegrableOn (fun a ↦ riemannReflOcc t n N f a ^ 2) (Set.Ioi 0) volume := by
  have hint_sum : IntegrableOn (fun a ↦ riemannReflOcc t n N f a) (Set.Ioi 0) volume := by
    have hsum : IntegrableOn (∑ j : Fin (N + 1), fun a ↦ reflectedHeatKernel (localTimeScale n)
        (f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t).toNNReal) a) (Set.Ioi 0) volume :=
      integrable_finsetSum' (Finset.univ : Finset (Fin (N + 1))) fun j _ ↦
        (integrable_reflectedHeatKernel (localTimeScale_pos n) _).integrableOn
    exact (hsum.const_mul (t / ((N : ℝ) + 1))).congr (Eventually.of_forall fun a ↦ by
      dsimp only [riemannReflOcc, pathRiemannAvg]; simp only [Finset.sum_apply])
  have hm : AEStronglyMeasurable (fun a ↦ riemannReflOcc t n N f a)
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_riemannReflOcc t n N).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (hint_sum.bdd_mul hm (c := t * (2 / Real.sqrt (2 * Real.pi * localTimeScale n)))
    (Eventually.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (riemannReflOcc_nonneg ht n N f a)]
      exact riemannReflOcc_le ht n N f a)).congr (Eventually.of_forall fun a ↦ (sq _).symm)

private lemma measurable_reflFinNormSq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Measurable (reflFinNormSq t n) := by
  have hm_n (N : ℕ) : Measurable (fun f ↦ ENNReal.ofReal (riemannReflNormSq t n N f)) := by
    have heq : (fun f ↦ ENNReal.ofReal (riemannReflNormSq t n N f)) = fun f ↦
        ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (riemannReflOcc t n N f a ^ 2) := by
      ext f; rw [riemannReflNormSq, ofReal_integral_eq_lintegral_ofReal
        (integrableOn_riemannReflOcc_sq ht n N f) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    rw [heq]
    exact (((measurable_riemannReflOcc t n N).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  exact (Measurable.liminf hm_n).ennreal_toReal

private lemma continuous_reflectedHeatKernel_left (n : ℕ) (a : ℝ) :
    Continuous (reflectedHeatKernel (localTimeScale n) · a) := by
  rw [show (reflectedHeatKernel (localTimeScale n) · a) = fun z ↦
      (Real.exp (-(z - a) ^ 2 / (2 * localTimeScale n)) +
        Real.exp (-(z + a) ^ 2 / (2 * localTimeScale n))) /
          Real.sqrt (2 * Real.pi * localTimeScale n) from
    funext fun _ ↦ reflectedHeatKernel_eq_div_sqrt_of_pos (localTimeScale_pos n) _ _]
  fun_prop

private lemma reflFinNormSq_eq_halfLineL2NormSq_of_continuous {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    reflFinNormSq t n f = halfLineL2NormSq (reflectedMollifiedOcc f t n) := by
  let S_im : Set ℝ := (fun s : ℝ ↦ |f s.toNNReal|) '' Set.Icc 0 t
  have hS_comp : IsCompact S_im :=
    isCompact_Icc.image (continuous_abs.comp (hf.comp continuous_real_toNNReal))
  let M_f : ℝ := max 0 (sSup S_im)
  let C := t * (2 / Real.sqrt (2 * Real.pi * localTimeScale n))
  let maj : ℝ → ℝ := fun a ↦ C * ((Set.Ioc (0 : ℝ) (M_f + 1)).indicator (fun _ ↦ C) a +
    2 * t * brownianHeatKernel (localTimeScale n) (a - M_f))
  have hmaj_int : IntegrableOn maj (Set.Ioi 0) volume :=
    (((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).integrableOn.add
      ((((integrable_brownianHeatKernel (localTimeScale_pos n)).comp_sub_right M_f).const_mul
        (2 * t)).integrableOn)).const_mul C
  have hbd (N : ℕ) : ∀ᵐ a ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖riemannReflOcc t n N f a ^ 2‖ ≤ maj a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha_pos
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    refine mul_le_mul (riemannReflOcc_le ht.le n N f a) ?_
      (riemannReflOcc_nonneg ht.le n N f a) (by positivity)
    by_cases haM : a ≤ M_f + 1
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ha_pos, haM⟩)]
      exact (riemannReflOcc_le ht.le n N f a).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (brownianHeatKernel_nonneg _ _)))
    · have hM_lt : M_f + 1 < a := lt_of_not_ge haM
      have hker_bd {z : ℝ} (hz : |z| ≤ M_f) :
          brownianHeatKernel (localTimeScale n) (z - a) ≤
            brownianHeatKernel (localTimeScale n) (a - M_f) := by
        have hε := localTimeScale_pos n
        rw [brownianHeatKernel_eq_of_pos hε, brownianHeatKernel_eq_of_pos hε]
        have hz2 := abs_le.mp hz
        have hsq : (a - M_f) ^ 2 ≤ (z - a) ^ 2 := by
          rw [← sq_abs (z - a)]
          refine pow_le_pow_left₀ (by linarith [le_max_left 0 (sSup S_im)]) ?_ 2
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        gcongr
      have hterm (z : ℝ) (hz : |z| ≤ M_f) : reflectedHeatKernel (localTimeScale n) z a ≤
          2 * brownianHeatKernel (localTimeScale n) (a - M_f) := by
        rw [reflectedHeatKernel_def]
        have hneg := hker_bd (by rwa [abs_neg])
        rw [show -z - a = -(z + a) by ring, brownianHeatKernel_neg] at hneg
        linarith [hker_bd hz]
      have hsum_le : riemannReflOcc t n N f a ≤
          2 * t * brownianHeatKernel (localTimeScale n) (a - M_f) := by
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm _ ?_)
          (by positivity)) ((pathRiemannAvg_le ht.le (φ := fun _ ↦
            2 * brownianHeatKernel (localTimeScale n) (a - M_f)) (fun _ ↦ le_rfl) N f).trans_eq
            (by ring))
        exact (le_csSup hS_comp.bddAbove ⟨_, ⟨by positivity, by
          nlinarith [(div_le_one (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr
            (by exact_mod_cast Nat.succ_le_of_lt j.isLt : ((j : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1),
            ht.le]⟩, rfl⟩).trans (le_max_right _ _)
      rw [Set.indicator_of_notMem fun (h : a ∈ Set.Ioc 0 (M_f + 1)) ↦ hM_lt.not_ge h.2, zero_add]
      exact hsum_le
  have hpt : ∀ᵐ a ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun N ↦ riemannReflOcc t n N f a ^ 2) atTop
        (𝓝 (reflectedMollifiedOcc f t n a ^ 2)) := Eventually.of_forall fun a ↦ by
    have hg_cont : Continuous (fun s : ℝ ↦ reflectedHeatKernel (localTimeScale n)
        (f s.toNNReal) a) :=
      (continuous_reflectedHeatKernel_left n a).comp (hf.comp continuous_real_toNNReal)
    exact (by rw [reflectedMollifiedOcc_def]
              exact tendsto_riemannSum_Ioc ht hg_cont.continuousOn :
      Tendsto (fun N ↦ riemannReflOcc t n N f a) atTop
        (𝓝 (reflectedMollifiedOcc f t n a))).pow 2
  have hdct : Tendsto (fun N ↦ riemannReflNormSq t n N f) atTop
      (𝓝 (halfLineL2NormSq (reflectedMollifiedOcc f t n))) := by
    simp_rw [riemannReflNormSq, halfLineL2NormSq_def]
    exact tendsto_integral_of_dominated_convergence maj (fun N ↦
      (((measurable_riemannReflOcc t n N).comp (measurable_const.prodMk measurable_id)).pow_const
        2).aestronglyMeasurable) hmaj_int hbd hpt
  have hlim_e : Tendsto (fun N ↦ ENNReal.ofReal (riemannReflNormSq t n N f)) atTop
      (𝓝 (ENNReal.ofReal (halfLineL2NormSq (reflectedMollifiedOcc f t n)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hdct
  rw [reflFinNormSq, hlim_e.liminf_eq, ENNReal.toReal_ofReal (halfLineL2NormSq_nonneg _)]

private lemma reflectedMollifiedOcc_split_half {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (a : ℝ) :
    reflectedMollifiedOcc X t n a =
      reflectedMollifiedOcc (fun s ↦ X (min s (t / 2).toNNReal)) (t / 2) n a +
      reflectedMollifiedOcc (fun s ↦ X (t.toNNReal - min s (t / 2).toNNReal)) (t / 2) n a := by
  simp_rw [reflectedMollifiedOcc_def]
  exact integral_Ioc_split_half hX (continuous_reflectedHeatKernel_left n a) ht

private lemma halfLineL2NormSq_reflectedMollifiedOcc_split_le {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    halfLineL2NormSq (reflectedMollifiedOcc X t n) ≤
      2 * halfLineL2NormSq (reflectedMollifiedOcc (fun s ↦ X (min s (t / 2).toNNReal)) (t / 2) n) +
      2 * halfLineL2NormSq
        (reflectedMollifiedOcc (fun s ↦ X (t.toNNReal - min s (t / 2).toNNReal)) (t / 2) n) := by
  let γ₁ (s : ℝ≥0) := X (min s (t / 2).toNNReal)
  let γ₂ (s : ℝ≥0) := X (t.toNNReal - min s (t / 2).toNNReal)
  have hγ₁ : Continuous γ₁ := hX.comp (continuous_id.min continuous_const)
  have hγ₂ : Continuous γ₂ := hX.comp (continuous_const.sub (continuous_id.min continuous_const))
  have hi1 := (memLp_reflectedMollifiedOcc hγ₁.measurable (t / 2) n).integrable_sq
  have hi2 := (memLp_reflectedMollifiedOcc hγ₂.measurable (t / 2) n).integrable_sq
  rw [halfLineL2NormSq_def, halfLineL2NormSq_def, halfLineL2NormSq_def, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
  refine setIntegral_mono_on (memLp_reflectedMollifiedOcc hX.measurable t n).integrable_sq
    ((hi1.const_mul 2).add (hi2.const_mul 2)) measurableSet_Ioi fun a _ ↦ ?_
  rw [reflectedMollifiedOcc_split_half hX ht n a]
  nlinarith [sq_nonneg
    (reflectedMollifiedOcc γ₁ (t / 2) n a - reflectedMollifiedOcc γ₂ (t / 2) n a)]

private lemma halfLineL2NormSq_reflectedMollifiedOcc_abs_add_le {Y : ℝ≥0 → ℝ} (hY : Continuous Y)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (x : ℝ) :
    halfLineL2NormSq (reflectedMollifiedOcc (fun s ↦ |x + Y s|) τ n) ≤
      2 * ∫ b : ℝ, unrefrMollifiedOcc Y τ n b ^ 2 := by
  have hxY : Continuous (fun s ↦ x + Y s) := continuous_const.add hY
  let h : ℝ → ℝ := unrefrMollifiedOcc (fun s ↦ x + Y s) τ n
  have hh_lp : MemLp h 2 volume := memLp_unrefrMollifiedOcc hxY.measurable τ n
  have hh_sq_int : Integrable (fun b : ℝ ↦ h b ^ 2) volume := hh_lp.integrable_sq
  have hh_neg_int : Integrable (fun a : ℝ ↦ h (-a) ^ 2) volume :=
    (hh_lp.comp_measurePreserving (Measure.measurePreserving_neg volume)).integrable_sq
  have h1 : halfLineL2NormSq (reflectedMollifiedOcc (fun s ↦ |x + Y s|) τ n) ≤
      2 * ((∫ a in Set.Ioi (0 : ℝ), h a ^ 2) + ∫ a in Set.Ioi (0 : ℝ), h (-a) ^ 2) := by
    rw [halfLineL2NormSq_def, ← integral_add hh_sq_int.integrableOn hh_neg_int.integrableOn,
      ← integral_const_mul]
    refine setIntegral_mono_on
      (memLp_reflectedMollifiedOcc (continuous_abs.comp hxY).measurable τ n).integrable_sq
      ((hh_sq_int.integrableOn.add hh_neg_int.integrableOn).const_mul 2) measurableSet_Ioi
      fun a _ ↦ ?_
    rw [reflectedMollifiedOcc_abs_eq hxY.measurable τ n a]; nlinarith [sq_nonneg (h a - h (-a))]
  have h3 : (∫ b : ℝ, h b ^ 2) = ∫ b : ℝ, unrefrMollifiedOcc Y τ n b ^ 2 := by
    simp_rw [show ∀ b : ℝ, h b = unrefrMollifiedOcc Y τ n (b - x) from fun b ↦ by
      dsimp [h]; rw [unrefrMollifiedOcc_def, unrefrMollifiedOcc_def]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by congr 1; ring]
    exact integral_sub_right_eq_self (fun b ↦ unrefrMollifiedOcc Y τ n b ^ 2) x
  have _ := hτ; linarith [integral_Ioi_add_neg_eq hh_sq_int]

private lemma integral_unrefr_kernel_sq_le {Y : ℝ≥0 → ℝ} (hY : Continuous Y)
    (htend : Tendsto (fun m : ℕ ↦
      (memLp_unrefrMollifiedOcc hY.measurable 1 m).toLp (unrefrMollifiedOcc Y 1 m))
      atTop (𝓝 ((memLp_pathUnrefrLocalTime Y 1).toLp (pathUnrefrLocalTime Y 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ∫ a : ℝ, (∫ r in Set.Ioc (0 : ℝ) 1, brownianHeatKernel ε (Y r.toNNReal - a)) ^ 2 ≤
      ∫ b : ℝ, pathUnrefrLocalTime Y 1 b ^ 2 := by
  let g : ℝ → ℝ := pathUnrefrLocalTime Y 1
  have hg_lp : MemLp g 2 volume := memLp_pathUnrefrLocalTime Y 1
  let g' : ℝ → ℝ := hg_lp.aestronglyMeasurable.mk g
  have hm_g' : Measurable g' := hg_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] g' := hg_lp.aestronglyMeasurable.ae_eq_mk
  have hg'_lp : MemLp g' 2 volume := hg_lp.ae_eq hg_ae
  let F : ℝ → ℝ := fun a ↦ ∫ r in Set.Ioc (0 : ℝ) 1, brownianHeatKernel ε (Y r.toNNReal - a)
  have hm_F : Measurable F :=
    (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
      ((hY.measurable.comp (measurable_real_toNNReal.comp measurable_snd)).sub
        measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
  have hker_bd (y : ℝ) : ‖brownianHeatKernel ε y‖ ≤ (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
    rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
    exact brownianHeatKernel_le_of_pos hε y
  have hm_k_left (a : ℝ) : Measurable (fun b ↦ brownianHeatKernel ε (a - b)) :=
    measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))
  have hk_lp (a : ℝ) : MemLp (fun b ↦ brownianHeatKernel ε (a - b)) 2 volume :=
    memLp_two_iff_integrable_sq (hm_k_left a).aestronglyMeasurable |>.mpr
      ((((integrable_brownianHeatKernel hε).comp_sub_left a).bdd_mul
        (hm_k_left a).aestronglyMeasurable (Eventually.of_forall fun b ↦ hker_bd (a - b))).congr
        (Eventually.of_forall fun b ↦ (sq _).symm))
  have hF_eq (a : ℝ) : F a = ∫ b : ℝ, g' b * brownianHeatKernel ε (a - b) := by
    let k_a : ℝ → ℝ := fun b ↦ brownianHeatKernel ε (a - b)
    have h_inner_lim : Tendsto (fun m : ℕ ↦ ⟪(memLp_unrefrMollifiedOcc hY.measurable 1 m).toLp
          (unrefrMollifiedOcc Y 1 m), (hk_lp a).toLp k_a⟫_ℝ)
        atTop (𝓝 (⟪hg_lp.toLp g, (hk_lp a).toLp k_a⟫_ℝ)) :=
      htend.inner (tendsto_const_nhds (x := (hk_lp a).toLp k_a))
    have h_rhs : ⟪hg_lp.toLp g, (hk_lp a).toLp k_a⟫_ℝ = ∫ b : ℝ, g' b * k_a b := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hg_lp.coeFn_toLp, hg_ae, (hk_lp a).coeFn_toLp] with b hgb hgae hkb
      rw [RCLike.inner_apply, conj_trivial, hgb, hgae, hkb, mul_comm]
    have h_term (m : ℕ) :
        ⟪(memLp_unrefrMollifiedOcc hY.measurable 1 m).toLp (unrefrMollifiedOcc Y 1 m),
            (hk_lp a).toLp k_a⟫_ℝ =
          ∫ r in Set.Ioc (0 : ℝ) 1,
            brownianHeatKernel (localTimeScale m + ε) (Y r.toNNReal - a) := by
      rw [L2.inner_def]
      have h_eq1 : (∫ b : ℝ, ⟪((memLp_unrefrMollifiedOcc hY.measurable 1 m).toLp
            (unrefrMollifiedOcc Y 1 m) : ℝ → ℝ) b, ((hk_lp a).toLp k_a : ℝ → ℝ) b⟫_ℝ) =
          ∫ b : ℝ, unrefrMollifiedOcc Y 1 m b * k_a b := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_unrefrMollifiedOcc hY.measurable 1 m).coeFn_toLp,
          (hk_lp a).coeFn_toLp] with b h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      let μ1 := volume.restrict (Set.Ioc (0 : ℝ) 1); have _ := isFiniteMeasure_Ioc 0 1
      let K (b r : ℝ) := brownianHeatKernel (localTimeScale m) (Y r.toNNReal - b) * k_a b
      have hm_K : Measurable (Function.uncurry K) :=
        (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
          ((hY.measurable.comp (measurable_real_toNNReal.comp measurable_snd)).sub
            measurable_fst))).mul ((hm_k_left a).comp measurable_fst)
      have hint_K : Integrable (Function.uncurry K) (volume.prod μ1) := by
        let cm := (Real.sqrt (2 * Real.pi * localTimeScale m))⁻¹
        have hint_dom : Integrable (fun p : ℝ × ℝ ↦ cm * k_a p.1) (volume.prod μ1) :=
          ((((integrable_brownianHeatKernel hε).comp_sub_left a).mul_prod
            (integrable_const (1 : ℝ))).const_mul cm).congr
            (Eventually.of_forall fun p ↦ by dsimp only; rw [mul_one])
        refine hint_dom.mono hm_K.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
        change ‖K p.1 p.2‖ ≤ ‖cm * k_a p.1‖; dsimp only [K]
        rw [Real.norm_of_nonneg (mul_nonneg (brownianHeatKernel_nonneg _ _)
            (brownianHeatKernel_nonneg _ _)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (brownianHeatKernel_nonneg _ _))]
        exact mul_le_mul_of_nonneg_right (brownianHeatKernel_le_of_pos (localTimeScale_pos m) _)
          (brownianHeatKernel_nonneg _ _)
      have hswap := integral_integral_swap hint_K
      simp_rw [show ∀ b, (∫ r : ℝ, K b r ∂μ1) = unrefrMollifiedOcc Y 1 m b * k_a b from fun b ↦ by
        dsimp only [K]; rw [integral_mul_const, unrefrMollifiedOcc_def],
        show ∀ r, (∫ b : ℝ, K b r) = brownianHeatKernel (localTimeScale m + ε) (Y r.toNNReal - a)
          from fun r ↦ integral_brownianHeatKernel_mul_eq (localTimeScale_pos m) hε
            (Y r.toNNReal) a] at hswap
      exact h_eq1.trans hswap
    have h_dct : Tendsto (fun m : ℕ ↦ ∫ r in Set.Ioc (0 : ℝ) 1,
          brownianHeatKernel (localTimeScale m + ε) (Y r.toNNReal - a)) atTop (𝓝 (F a)) := by
      have _ := isFiniteMeasure_Ioc 0 1
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹)
        (fun m ↦ (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
          ((hY.measurable.comp measurable_real_toNNReal).sub
            measurable_const))).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun r ↦ ?_)
        (Eventually.of_forall fun r ↦ ?_)
      · rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
        refine (brownianHeatKernel_le_of_pos (add_pos (localTimeScale_pos m) hε) _).trans ?_
        have : 2 * Real.pi * ε ≤ 2 * Real.pi * (localTimeScale m + ε) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (localTimeScale_nonneg m)) (by positivity)
        gcongr
      · have hcont : ContinuousAt (fun p : ℝ ↦ (Real.sqrt (2 * Real.pi * p))⁻¹ *
              Real.exp (-(Y r.toNNReal - a) ^ 2 / (2 * p))) ε :=
          ((Real.continuous_sqrt.continuousAt.comp
            (continuousAt_const.mul continuousAt_id)).inv₀
            (Real.sqrt_pos.mpr (mul_pos (by positivity) hε)).ne').mul
            (ContinuousAt.rexp (ContinuousAt.div continuousAt_const
              (continuousAt_const.mul continuousAt_id) (by positivity)))
        simp_rw [fun m ↦ brownianHeatKernel_eq_of_pos (add_pos (localTimeScale_pos m) hε)
          (Y r.toNNReal - a), brownianHeatKernel_eq_of_pos hε]
        exact hcont.tendsto.comp (by simpa using tendsto_localTimeScale.add_const ε)
    simp_rw [h_term] at h_inner_lim; rw [← h_rhs]
    exact (tendsto_nhds_unique h_inner_lim h_dct).symm
  have hpt_cs (a : ℝ) : F a ^ 2 ≤ ∫ b : ℝ, g' b ^ 2 * brownianHeatKernel ε (a - b) := by
    let k_a : ℝ → ℝ := fun b ↦ brownianHeatKernel ε (a - b)
    have hk_int : Integrable k_a volume := (integrable_brownianHeatKernel hε).comp_sub_left a
    have hgk_int : Integrable (fun b ↦ g' b * k_a b) volume := hg'_lp.integrable_mul (hk_lp a)
    have hg2k_int : Integrable (fun b ↦ g' b ^ 2 * k_a b) volume :=
      (hg'_lp.integrable_sq.bdd_mul (hm_k_left a).aestronglyMeasurable
        (Eventually.of_forall fun b ↦ hker_bd (a - b))).congr
        (Eventually.of_forall fun b ↦ by dsimp only; ring)
    have hlin_int : Integrable (fun b ↦ F a ^ 2 * k_a b - 2 * F a * (g' b * k_a b)) volume :=
      (hk_int.const_mul (F a ^ 2)).sub (hgk_int.const_mul (2 * F a))
    have hnon : 0 ≤ ∫ b : ℝ, (F a - g' b) ^ 2 * k_a b :=
      integral_nonneg fun b ↦ mul_nonneg (sq_nonneg _) (brownianHeatKernel_nonneg _ _)
    have hexp : ∫ b : ℝ, (F a - g' b) ^ 2 * k_a b = (∫ b : ℝ, F a ^ 2 * k_a b) -
        (∫ b : ℝ, 2 * F a * (g' b * k_a b)) + ∫ b : ℝ, g' b ^ 2 * k_a b := by
      rw [← integral_sub (hk_int.const_mul _) (hgk_int.const_mul _),
        ← integral_add hlin_int hg2k_int]
      exact integral_congr_ae (Eventually.of_forall fun b ↦ by dsimp only; ring)
    have h_k1 : ∫ b : ℝ, k_a b = 1 := by
      dsimp [k_a]; rw [integral_sub_left_eq_self (brownianHeatKernel ε) volume a,
        integral_brownianHeatKernel hε]
    rw [hexp, integral_const_mul, h_k1, mul_one, integral_const_mul, ← hF_eq a] at hnon; linarith
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (g' p.2 ^ 2 * brownianHeatKernel ε (p.1 - p.2))) :=
    ((hm_g'.comp measurable_snd).pow_const 2 |>.mul (measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_fst.sub measurable_snd)))).ennreal_ofReal
  have hlint_le : (∫⁻ a : ℝ, ENNReal.ofReal (F a ^ 2)) ≤ ENNReal.ofReal (∫ b : ℝ, g' b ^ 2) :=
    calc (∫⁻ a : ℝ, ENNReal.ofReal (F a ^ 2))
        ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (g' b ^ 2 * brownianHeatKernel ε (a - b)) :=
          lintegral_mono fun a ↦ (ENNReal.ofReal_le_ofReal (hpt_cs a)).trans_eq
            (ofReal_integral_eq_lintegral_ofReal ((hg'_lp.integrable_sq.bdd_mul
              (hm_k_left a).aestronglyMeasurable
              (Eventually.of_forall fun b ↦ hker_bd (a - b))).congr
              (Eventually.of_forall fun b ↦ by dsimp only; ring))
              (Eventually.of_forall fun b ↦
                mul_nonneg (sq_nonneg _) (brownianHeatKernel_nonneg _ _)))
      _ = ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (g' b ^ 2 * brownianHeatKernel ε (a - b)) :=
          lintegral_lintegral_swap hm_prod.aemeasurable
      _ = ∫⁻ b : ℝ, ENNReal.ofReal (g' b ^ 2) * 1 := lintegral_congr fun b ↦ by
          simp_rw [ENNReal.ofReal_mul (sq_nonneg (g' b))]
          have hm_kr : Measurable (fun a : ℝ ↦ ENNReal.ofReal (brownianHeatKernel ε (a - b))) :=
            (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
              (measurable_id.sub measurable_const))).ennreal_ofReal
          rw [lintegral_const_mul _ hm_kr]; congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal
              ((integrable_brownianHeatKernel hε).comp_sub_right b)
              (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _),
            integral_sub_right_eq_self (brownianHeatKernel ε) b, integral_brownianHeatKernel hε,
            ENNReal.ofReal_one]
      _ = ENNReal.ofReal (∫ b : ℝ, g' b ^ 2) := by
          simp_rw [mul_one]; exact (ofReal_integral_eq_lintegral_ofReal hg'_lp.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hF_sq_int : Integrable (fun a : ℝ ↦ F a ^ 2) volume :=
    (lintegral_ofReal_ne_top_iff_integrable (hm_F.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hF_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
    show (∫ b : ℝ, g b ^ 2) = ∫ b : ℝ, g' b ^ 2 from
      integral_congr_ae (hg_ae.mono fun b hb ↦ by dsimp only; rw [hb])]
  exact hlint_le

private lemma integral_unrefrMollifiedOcc_scale_sq {Y Y' : ℝ≥0 → ℝ}
    (hY : Continuous Y) (hY' : Continuous Y') {τ : ℝ} (hτ : 0 < τ) (n : ℕ)
    (hscale : ∀ r : ℝ≥0, Y (τ.toNNReal * r) = Real.sqrt τ * Y' r) :
    ∫ b : ℝ, unrefrMollifiedOcc Y τ n b ^ 2 =
      τ ^ (3 / 2 : ℝ) * ∫ a : ℝ, (∫ r in Set.Ioc (0 : ℝ) 1,
        brownianHeatKernel (localTimeScale n / τ) (Y' r.toNNReal - a)) ^ 2 := by
  let ε' := localTimeScale n / τ; have hε' : 0 < ε' := div_pos (localTimeScale_pos n) hτ
  have hsqτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hpt (a : ℝ) : unrefrMollifiedOcc Y τ n (Real.sqrt τ * a) =
      Real.sqrt τ * ∫ r in Set.Ioc (0 : ℝ) 1, brownianHeatKernel ε' (Y' r.toNNReal - a) := by
    let f : ℝ → ℝ := fun s ↦ brownianHeatKernel (localTimeScale n) (Y s.toNNReal - Real.sqrt τ * a)
    have hcomp := intervalIntegral.integral_comp_mul_left f hτ.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hcomp
    have h1 : unrefrMollifiedOcc Y τ n (Real.sqrt τ * a) = τ * ∫ r in (0 : ℝ)..1, f (τ * r) := by
      rw [unrefrMollifiedOcc_def, ← intervalIntegral.integral_of_le hτ.le, hcomp, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    rw [h1, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    dsimp [f]; rw [Real.toNNReal_mul hτ.le, hscale r.toNNReal, ← mul_sub]
    have hker : brownianHeatKernel (localTimeScale n) (Real.sqrt τ * (Y' r.toNNReal - a)) =
        (Real.sqrt τ)⁻¹ * brownianHeatKernel ε' (Y' r.toNNReal - a) := by
      rw [brownianHeatKernel_eq_of_pos (localTimeScale_pos n), brownianHeatKernel_eq_of_pos hε',
        show Real.sqrt (2 * Real.pi * localTimeScale n) =
            Real.sqrt τ * Real.sqrt (2 * Real.pi * ε') by
          rw [← Real.sqrt_mul hτ.le]; congr 1; dsimp [ε']; field_simp [hτ.ne'],
        show -(Real.sqrt τ * (Y' r.toNNReal - a)) ^ 2 / (2 * localTimeScale n) =
            -(Y' r.toNNReal - a) ^ 2 / (2 * ε') by
          rw [mul_pow, Real.sq_sqrt hτ.le]; dsimp [ε']; field_simp [hτ.ne'], mul_inv]; ring
    rw [hker, ← mul_assoc, show τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ by
      rw [mul_inv_eq_iff_eq_mul₀ hsqτ.ne', Real.mul_self_sqrt hτ.le]]
  have hcomp_b := Measure.integral_comp_mul_left
    (fun b ↦ unrefrMollifiedOcc Y τ n b ^ 2) (Real.sqrt τ)
  rw [abs_of_pos (inv_pos.mpr hsqτ), smul_eq_mul] at hcomp_b
  have hpow3 : Real.sqrt τ * Real.sqrt τ ^ 2 = τ ^ (3 / 2 : ℝ) := by
    rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  have _ := hY; have _ := hY'
  calc ∫ b : ℝ, unrefrMollifiedOcc Y τ n b ^ 2
      = Real.sqrt τ * ∫ a : ℝ, unrefrMollifiedOcc Y τ n (Real.sqrt τ * a) ^ 2 := by
        rw [hcomp_b, ← mul_assoc, mul_inv_cancel₀ hsqτ.ne', one_mul]
    _ = (Real.sqrt τ * Real.sqrt τ ^ 2) * ∫ a : ℝ, (∫ r in Set.Ioc (0 : ℝ) 1,
          brownianHeatKernel ε' (Y' r.toNNReal - a)) ^ 2 := by
        simp_rw [hpt, mul_pow, integral_const_mul]; ring
    _ = _ := by rw [hpow3]

/-- **Midpoint `h`-transform `L²` inequality** for monotone lower semicontinuous functionals
`Φ : ℝ → ℝ≥0∞`:
`∫⁻ ω, Φ (‖L_t(X_t^{x,x})(ω)‖₂²) ≤ 4 √2 · ∫⁻ ω_B, Φ (8 (t / 2)^{3/2} L₀(B)(ω_B))`. -/
theorem lintegral_halfLineL2NormSq_reflectedLocalTime_le_of_lowerSemicontinuous
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    {Φ : ℝ → ℝ≥0∞} (hΦ_mono : Monotone Φ) (hΦ_lsc : LowerSemicontinuous Φ) :
    (∫⁻ ω, Φ (halfLineL2NormSq (reflectedLocalTime t x B ω)) ∂(reflectedBridgeMeasure P_B)) ≤
      ENNReal.ofReal (4 * Real.sqrt 2) *
        ∫⁻ ω_B, Φ (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ∂P_B := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let τ := t / 2; have hτ : 0 < τ := half_pos ht
  let B' : ℝ≥0 → Ω_B → ℝ := fun r ω_B ↦ (Real.sqrt (τ.toNNReal : ℝ))⁻¹ * B (τ.toNNReal * r) ω_B
  have hB' : IsBrownianReal B' P_B := hB.smul (Real.toNNReal_pos.mpr hτ).ne'
  have hB'_meas (r : ℝ≥0) : Measurable (B' r) := measurable_const.mul (hB_meas _)
  have hlhs_law : ∫⁻ ω_B, Φ (8 * τ ^ (3 / 2 : ℝ) * unitBrownianSelfInter B' ω_B) ∂P_B =
      ∫⁻ ω_B, Φ (8 * τ ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ∂P_B := by
    let H : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun f ↦
      Φ (8 * τ ^ (3 / 2 : ℝ) * unitBrownianSelfInter (fun s g ↦ g s) f)
    have hH_meas : Measurable H := hΦ_lsc.measurable.comp (measurable_const.mul
      (measurable_unitBrownianSelfInter (fun s ↦ measurable_pi_apply s)))
    have hae_eq {W : ℝ≥0 → Ω_B → ℝ} (hW : IsBrownianReal W P_B) :
        (fun ω_B ↦ Φ (8 * τ ^ (3 / 2 : ℝ) * unitBrownianSelfInter W ω_B)) =ᵐ[P_B]
          fun ω_B ↦ H (fun s ↦ W s ω_B) := by
      filter_upwards [ae_forall_reflectedContMod_eq hW] with ω_B hmod
      simp only [H, unitBrownianSelfInter_def]
      rw [show (fun s ↦ reflectedContMod W s ω_B) =
          fun s ↦ reflectedContMod (fun s (g : ℝ≥0 → ℝ) ↦ g s) s (fun u ↦ W u ω_B) from
        funext fun s ↦ (hmod s).trans (reflectedContMod_eq_of_continuous
          (W := fun s (g : ℝ≥0 → ℝ) ↦ g s) ((continuous_reflectedContMod W ω_B).congr hmod)
          (by rw [← hmod 0, reflectedContMod_zero]) s).symm]
    rw [lintegral_congr_ae (hae_eq hB'), lintegral_congr_ae (hae_eq hB),
      ← lintegral_map hH_meas (measurable_pi_iff.mpr hB'_meas),
      ← lintegral_map hH_meas (measurable_pi_iff.mpr hB_meas),
      map_eq_of_isPreBrownianReal hB'.toIsPreBrownianReal hB.toIsPreBrownianReal hB'_meas hB_meas]
  have h_level (n : ℕ) :
      (∫⁻ ω, Φ (reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω))
        ∂(reflectedBridgeMeasure P_B)) ≤
        ENNReal.ofReal (4 * Real.sqrt 2) *
          ∫⁻ ω_B, Φ (8 * τ ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ∂P_B := by
    let F : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun γ ↦ Φ (4 * reflFinNormSq τ n γ)
    have hF_meas : Measurable F :=
      hΦ_lsc.measurable.comp (measurable_const.mul (measurable_reflFinNormSq hτ.le n))
    have h_mid_pt (ω : Ω_B × ℝ) :
        Φ (reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω)) ≤
          1 * (F (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω) +
            F (fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω)) := by
      let X := fun s ↦ reflectedBrownianBridge t x B s ω
      let γ₁ := fun s ↦ X (min s τ.toNNReal)
      let γ₂ := fun s ↦ X (t.toNNReal - min s τ.toNNReal)
      have hX_cont := continuous_reflectedBrownianBridge t x B ω
      have hγ₁ : Continuous γ₁ := hX_cont.comp (continuous_id.min continuous_const)
      have hγ₂ : Continuous γ₂ :=
        hX_cont.comp (continuous_const.sub (continuous_id.min continuous_const))
      rw [reflFinNormSq_eq_halfLineL2NormSq_of_continuous ht n hX_cont, one_mul]
      have hsp := halfLineL2NormSq_reflectedMollifiedOcc_split_le hX_cont ht n
      rw [← reflFinNormSq_eq_halfLineL2NormSq_of_continuous hτ n hγ₁,
        ← reflFinNormSq_eq_halfLineL2NormSq_of_continuous hτ n hγ₂] at hsp
      rcases le_total (reflFinNormSq τ n γ₁) (reflFinNormSq τ n γ₂) with hle | hle
      · exact (hΦ_mono (hsp.trans (by linarith))).trans le_add_self
      · exact (hΦ_mono (hsp.trans (by linarith))).trans le_self_add
    have h_mid := lintegral_midpoint_symm_le hB hB_meas ht hx (1 : ℝ≥0∞) hF_meas
    rw [show ENNReal.ofReal (2 * Real.sqrt 2) * (2 * 1) = ENNReal.ofReal (4 * Real.sqrt 2) by
      rw [mul_one, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring] at h_mid
    have h_scale_ae : ∀ᵐ ω_B ∂P_B,
        F (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B| else |x + B τ.toNNReal ω_B|) ≤
          Φ (8 * τ ^ (3 / 2 : ℝ) * unitBrownianSelfInter B' ω_B) := by
      filter_upwards [ae_forall_reflectedContMod_eq hB, ae_forall_reflectedContMod_eq hB',
        tendsto_unrefrMollifiedOcc_L2_ae hB' hB'_meas one_pos] with ω_B hmod hmod' htend'
      let B0 : ℝ≥0 → ℝ := fun s ↦ reflectedContMod B s ω_B
      let Y : ℝ≥0 → ℝ := fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B| else |x + B τ.toNNReal ω_B|
      have hY_eq : Y = fun s ↦ |x + B0 (min s τ.toNNReal)| := by
        ext s; dsimp [Y, B0]; rw [← hmod s, ← hmod τ.toNNReal]
        by_cases hs : s ≤ τ.toNNReal
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, min_eq_left hs]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, min_eq_right (le_of_not_ge hs)]
      have hY_cont : Continuous Y := by
        rw [hY_eq]; exact continuous_abs.comp (continuous_const.add
          ((continuous_reflectedContMod B ω_B).comp (continuous_id.min continuous_const)))
      have hocc_eq : reflectedMollifiedOcc Y τ n =
          reflectedMollifiedOcc (fun s ↦ |x + B0 s|) τ n := by
        ext a; rw [reflectedMollifiedOcc_def, reflectedMollifiedOcc_def]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [hY_eq]; dsimp; rw [min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
      have hscale_r (r : ℝ≥0) : B0 (τ.toNNReal * r) = Real.sqrt τ * reflectedContMod B' r ω_B := by
        dsimp [B0]; rw [hmod (τ.toNNReal * r), hmod' r]; dsimp [B']; rw [max_eq_left hτ.le]
        have hsq : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'; field_simp [hsq]
      refine hΦ_mono ?_
      rw [reflFinNormSq_eq_halfLineL2NormSq_of_continuous hτ n hY_cont, hocc_eq,
        unitBrownianSelfInter_def]
      have h1 := halfLineL2NormSq_reflectedMollifiedOcc_abs_add_le
        (continuous_reflectedContMod B ω_B) hτ n x
      have h2 := integral_unrefrMollifiedOcc_scale_sq (continuous_reflectedContMod B ω_B)
        (continuous_reflectedContMod B' ω_B) hτ n hscale_r
      have h3 := integral_unrefr_kernel_sq_le (continuous_reflectedContMod B' ω_B) htend'
        (div_pos (localTimeScale_pos n) hτ)
      have hτ_nn : 0 ≤ τ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hτ.le _
      nlinarith
    exact ((lintegral_mono h_mid_pt).trans h_mid).trans
      ((mul_le_mul_of_nonneg_left (lintegral_mono_ae h_scale_ae) zero_le).trans_eq
        (by rw [hlhs_law]))
  have hae_fatou : ∀ᵐ ω ∂(reflectedBridgeMeasure P_B),
      Φ (halfLineL2NormSq (reflectedLocalTime t x B ω)) ≤
        Filter.liminf (fun n : ℕ ↦
          Φ (reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω))) atTop := by
    filter_upwards [tendsto_reflectedMollifiedOcc_L2_ae hB hB_meas ht hx] with ω htend
    have hX_cont := continuous_reflectedBrownianBridge t x B ω
    have heq_norm : ∀ n, reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω) =
        ‖(memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp
          (reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n)‖ ^ 2 := by
      intro n; rw [reflFinNormSq_eq_halfLineL2NormSq_of_continuous ht n hX_cont,
        norm_toLp_sq_eq_halfLineL2NormSq]
    have hlim_norm : Tendsto (fun n ↦
          reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω)) atTop
        (𝓝 (halfLineL2NormSq (reflectedLocalTime t x B ω))) := by
      simp_rw [heq_norm, ← norm_toLp_sq_eq_halfLineL2NormSq (memLp_reflectedLocalTime t x B ω)]
      exact (htend.norm.pow 2)
    exact le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le (by isBoundedDefault)
      ((hlim_norm.eventually (hΦ_lsc _ b hb)).mono fun _ h ↦ h.le)
  calc (∫⁻ ω, Φ (halfLineL2NormSq (reflectedLocalTime t x B ω)) ∂(reflectedBridgeMeasure P_B))
      ≤ ∫⁻ ω, Filter.liminf (fun n : ℕ ↦
          Φ (reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω))) atTop
          ∂(reflectedBridgeMeasure P_B) := lintegral_mono_ae hae_fatou
    _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ ω,
          Φ (reflFinNormSq t n (fun s ↦ reflectedBrownianBridge t x B s ω))
          ∂(reflectedBridgeMeasure P_B)) atTop := lintegral_liminf_le fun n ↦
        hΦ_lsc.measurable.comp ((measurable_reflFinNormSq ht.le n).comp
          (measurable_path_reflectedBrownianBridge hB_meas t x))
    _ ≤ ENNReal.ofReal (4 * Real.sqrt 2) *
          ∫⁻ ω_B, Φ (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ∂P_B :=
        liminf_le_of_frequently_le' (Frequently.of_forall h_level)

/-- **Midpoint `h`-transform `L²` inequality** for monotone continuous functionals
`Φ : ℝ → ℝ≥0∞`:
`∫⁻ ω, Φ (‖L_t(X_t^{x,x})(ω)‖₂²) ≤ 4 √2 · ∫⁻ ω_B, Φ (8 (t / 2)^{3/2} L₀(B)(ω_B))`. -/
theorem lintegral_halfLineL2NormSq_reflectedLocalTime_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    {Φ : ℝ → ℝ≥0∞} (hΦ_mono : Monotone Φ) (hΦ_cont : Continuous Φ) :
    (∫⁻ ω, Φ (halfLineL2NormSq (reflectedLocalTime t x B ω)) ∂(reflectedBridgeMeasure P_B)) ≤
      ENNReal.ofReal (4 * Real.sqrt 2) *
        ∫⁻ ω_B, Φ (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ∂P_B :=
  lintegral_halfLineL2NormSq_reflectedLocalTime_le_of_lowerSemicontinuous
    hB hB_meas ht hx hΦ_mono hΦ_cont.lowerSemicontinuous

end MidpointL2Bound

end ProbabilityTheory
