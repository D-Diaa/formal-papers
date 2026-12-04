module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticAiry.ReflectedBridge

import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Midpoint Markov Factorization and Désiré André Reflection Bound for Reflected Brownian Bridges

Proves the midpoint Markov factorization (`lintegral_reflectedBrownianBridge_midpoint`) and the
Désiré André reflection Radon–Nikodym bound (`lintegral_reflectedBrownianBridge_le_two_mul`) for
diagonal reflected Brownian bridges `reflectedBrownianBridge t x W` on `(0, ∞)`, together with a
canonical Wiener-space witness (`exists_gluedWiener_reflectedBridge_witness`).

## Main declarations

* `ProbabilityTheory.lintegral_reflectedBrownianBridge_midpoint`: midpoint Markov decomposition of
  `reflectedBrownianBridge t x W` (`0 < t`, `0 < x`) into independent half-horizon endpoint bridges
  `reflectedBrownianBridgeEndpoints (t / 2) x y W` integrated against
  `reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x`
  over `y ∈ (0, ∞)`.
* `ProbabilityTheory.lintegral_reflectedBrownianBridge_le_two_mul`: global Radon–Nikodym domination
  of `reflectedBrownianBridge t x W` (`0 < t`, `0 < x`) by `2` times the reflected zero-pinned
  bridge `s ↦ |x + brownianBridge t.toNNReal W s|`.
* `ProbabilityTheory.exists_gluedWiener_reflectedBridge_witness`: canonical Wiener-space witness on
  `stdWienerInfinitePi` via `reflectedContMod gluedWienerProcess`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Shared Endpoint-Mixture, Path-Law, and Affine-Bridge Helpers -/

section SharedHelpers

private def affineBridge (τ : ℝ≥0) (a b : ℝ) (β : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  (1 - ((min s τ : ℝ≥0) : ℝ) / (τ : ℝ)) * a +
    (((min s τ : ℝ≥0) : ℝ) / (τ : ℝ)) * b + β s

private lemma affineBridge_eq_pinnedBrownianBridge {Ω_B : Type*} {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : ℝ) (X : ℝ≥0 → Ω_B → ℝ) (ω_B : Ω_B) (s : ℝ≥0) :
    affineBridge τ a b (fun r ↦ brownianBridge τ X r ω_B) s =
      pinnedBrownianBridge τ a b X s ω_B := by
  rw [pinnedBrownianBridge_of_pos hτ]
  rfl

private lemma abs_affineBridge_neg_left (τ : ℝ≥0) (x w : ℝ) (β : ℝ≥0 → ℝ) (s : ℝ≥0) :
    |affineBridge τ (-x) w β s| = |affineBridge τ x (-w) (-β) s| := by
  have hneg : affineBridge τ (-x) w β s = -affineBridge τ x (-w) (-β) s := by
    dsimp [affineBridge]; ring
  rw [hneg, abs_neg]

private lemma measurable_abs_affineBridge {α : Type*} [MeasurableSpace α] (τ : ℝ≥0)
    {fa fb : α → ℝ} {fβ : α → ℝ≥0 → ℝ}
    (ha : Measurable fa) (hb : Measurable fb) (hβ : Measurable fβ) :
    Measurable (fun (a : α) (s : ℝ≥0) ↦ |affineBridge τ (fa a) (fb a) (fβ a) s|) := by
  refine measurable_pi_iff.mpr fun s ↦ continuous_abs.measurable.comp ?_
  dsimp [affineBridge]
  exact ((ha.const_mul _).add (hb.const_mul _)).add ((measurable_pi_apply s).comp hβ)

private lemma measurable_path_brownianBridge {Ω_B : Type*} [MeasurableSpace Ω_B]
    {X : ℝ≥0 → Ω_B → ℝ} (hX : ∀ s : ℝ≥0, Measurable (X s)) (τ : ℝ≥0) :
    Measurable (fun (ω_B : Ω_B) (s : ℝ≥0) ↦ brownianBridge τ X s ω_B) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  simp_rw [brownianBridge_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_const)
    ((hX s).sub ((hX τ).const_mul _)) measurable_const

private lemma measurable_path_pinnedAbs {Ω_B : Type*} [MeasurableSpace Ω_B]
    {X : ℝ≥0 → Ω_B → ℝ} (hX : ∀ s : ℝ≥0, Measurable (X s)) (τ : ℝ≥0) (a b : ℝ) :
    Measurable (fun (ω_B : Ω_B) (s : ℝ≥0) ↦ |pinnedBrownianBridge τ a b X s ω_B|) := by
  by_cases h0 : τ = 0
  · refine measurable_pi_iff.mpr fun s ↦ ?_
    simp_rw [h0, pinnedBrownianBridge_zero_horizon]; exact measurable_const
  · have hpos : 0 < τ := pos_iff_ne_zero.mpr h0
    simp_rw [← affineBridge_eq_pinnedBrownianBridge hpos]
    exact measurable_abs_affineBridge τ measurable_const measurable_const
      (measurable_path_brownianBridge hX τ)

private lemma map_eq_of_isPreBrownianReal {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → ℝ} {X₂ : ℝ≥0 → Ω₂ → ℝ}
    (h₁ : IsPreBrownianReal X₁ P₁) (h₂ : IsPreBrownianReal X₂ P₂)
    (hm₁ : ∀ s : ℝ≥0, Measurable (X₁ s)) (hm₂ : ∀ s : ℝ≥0, Measurable (X₂ s)) :
    P₁.map (fun ω s ↦ X₁ s ω) = P₂.map (fun ω s ↦ X₂ s ω) := by
  have hp₁ : IsProjectiveLimit (P₁.map (fun ω s ↦ X₁ s ω)) BrownianReal.projectiveFamily :=
    fun I ↦ (isProjectiveLimit_map (P := P₁) (X := X₁)
      (measurable_pi_iff.mpr hm₁).aemeasurable I).trans (h₁.hasLaw I).map_eq
  have hp₂ : IsProjectiveLimit (P₂.map (fun ω s ↦ X₂ s ω)) BrownianReal.projectiveFamily :=
    fun I ↦ (isProjectiveLimit_map (P := P₂) (X := X₂)
      (measurable_pi_iff.mpr hm₂).aemeasurable I).trans (h₂.hasLaw I).map_eq
  exact hp₁.unique hp₂

private lemma map_brownianBridge_eq_of_isPreBrownianReal {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → ℝ} {X₂ : ℝ≥0 → Ω₂ → ℝ}
    (h₁ : IsPreBrownianReal X₁ P₁) (h₂ : IsPreBrownianReal X₂ P₂)
    (hm₁ : ∀ s : ℝ≥0, Measurable (X₁ s)) (hm₂ : ∀ s : ℝ≥0, Measurable (X₂ s)) (τ : ℝ≥0) :
    P₁.map (fun ω s ↦ brownianBridge τ X₁ s ω) =
      P₂.map (fun ω s ↦ brownianBridge τ X₂ s ω) := by
  let brOp : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f s ↦ brownianBridge τ (fun r g ↦ g r) s f
  have hbr_meas : Measurable brOp :=
    measurable_path_brownianBridge (fun r ↦ measurable_pi_apply r) τ
  have h1 : (fun (ω : Ω₁) s ↦ brownianBridge τ X₁ s ω) = brOp ∘ (fun ω s ↦ X₁ s ω) := rfl
  have h2 : (fun (ω : Ω₂) s ↦ brownianBridge τ X₂ s ω) = brOp ∘ (fun ω s ↦ X₂ s ω) := rfl
  rw [h1, h2, ← Measure.map_map hbr_meas (measurable_pi_iff.mpr hm₁),
    ← Measure.map_map hbr_meas (measurable_pi_iff.mpr hm₂),
    map_eq_of_isPreBrownianReal h₁ h₂ hm₁ hm₂]

private lemma lintegral_reflectedBridgeMeasure_endpoints_path {Ω_B : Type*} [MeasurableSpace Ω_B]
    (P_B : Measure Ω_B) {W : ℝ≥0 → Ω_B → ℝ}
    (hW_meas : ∀ s : ℝ≥0, Measurable (W s)) {τ : ℝ} (hτ : 0 < τ) (x y : ℝ)
    {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (reflectedHeatKernel τ x y) *
        ∫⁻ ω, F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s ω)
          ∂(reflectedBridgeMeasure P_B) =
      ENNReal.ofReal (brownianHeatKernel τ (x - y)) *
          (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|)
            ∂P_B) +
        ENNReal.ofReal (brownianHeatKernel τ (x + y)) *
          (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x (-y) (reflectedContMod W) s ω_B|)
            ∂P_B) := by
  let θ : ℝ := brownianHeatKernel τ (x - y) / reflectedHeatKernel τ x y
  have hpR : 0 < reflectedHeatKernel τ x y := reflectedHeatKernel_pos hτ x y
  have hθ_pos : 0 < θ := div_pos (brownianHeatKernel_pos hτ _) hpR
  have hθ_lt : θ < 1 := by
    dsimp [θ]; rw [div_lt_one hpR, reflectedHeatKernel_def]
    linarith [brownianHeatKernel_pos hτ (x + y)]
  have h1mθ : 1 - θ = brownianHeatKernel τ (x + y) / reflectedHeatKernel τ x y := by
    dsimp [θ]
    rw [eq_div_iff hpR.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpR.ne', reflectedHeatKernel_def]
    ring
  have hm_prod : Measurable (fun ω : Ω_B × ℝ ↦
      F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s ω)) :=
    hF.comp (measurable_path_reflectedBrownianBridgeEndpoints hW_meas τ x y)
  rw [reflectedBridgeMeasure_def, lintegral_prod _ hm_prod.aemeasurable]
  have hinner (ω_B : Ω_B) :
      (∫⁻ u in Ioc (0 : ℝ) 1,
          F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s (ω_B, u))) =
        ENNReal.ofReal θ *
            F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|) +
          ENNReal.ofReal (1 - θ) *
            F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x (-y) (reflectedContMod W) s ω_B|) := by
    have hdisj : Disjoint (Ioc (0 : ℝ) θ) (Ioc θ 1) :=
      disjoint_left.mpr fun u hu1 hu2 ↦ hu1.2.not_gt hu2.1
    rw [← Ioc_union_Ioc_eq_Ioc hθ_pos.le hθ_lt.le, lintegral_union measurableSet_Ioc hdisj]
    have hc1 : ∀ u ∈ Ioc (0 : ℝ) θ,
        F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s (ω_B, u)) =
          F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|) :=
      fun u hu ↦ congr_arg F (funext fun s ↦ by
        rw [reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hτ h, ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h])
    have hc2 : ∀ u ∈ Ioc θ 1,
        F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s (ω_B, u)) =
          F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x (-y) (reflectedContMod W) s ω_B|) :=
      fun u hu ↦ congr_arg F (funext fun s ↦ by
        rw [reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.not_ge])
    rw [setLIntegral_congr_fun measurableSet_Ioc hc1, setLIntegral_congr_fun measurableSet_Ioc hc2,
      setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
      mul_comm _ (ENNReal.ofReal θ), mul_comm _ (ENNReal.ofReal (1 - θ))]
  simp_rw [hinner]
  have hm_pos : Measurable (fun ω_B : Ω_B ↦
      F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|)) :=
    hF.comp (measurable_path_pinnedAbs (measurable_reflectedContMod hW_meas) τ.toNNReal x y)
  rw [lintegral_add_left (hm_pos.const_mul _), lintegral_const_mul _ hm_pos,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hpR.le, ← ENNReal.ofReal_mul hpR.le, h1mθ]
  rw [show reflectedHeatKernel τ x y * θ = brownianHeatKernel τ (x - y) from
      mul_div_cancel₀ _ hpR.ne',
    mul_div_cancel₀ _ hpR.ne']

end SharedHelpers

/-! ### 2. Midpoint Markov Factorization (`lintegral_reflectedBrownianBridge_midpoint`) -/

section MidpointFactorization

private lemma brownianHeatKernel_mul_quarter {t : ℝ} (ht : 0 < t) (x z w : ℝ) :
    brownianHeatKernel t (x - z) * brownianHeatKernel (t / 4) (w - (x + z) / 2) =
      brownianHeatKernel (t / 2) (x - w) * brownianHeatKernel (t / 2) (w - z) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have ht4 : 0 < t / 4 := by linarith
  rw [brownianHeatKernel_eq_of_pos ht, brownianHeatKernel_eq_of_pos ht4,
    brownianHeatKernel_eq_of_pos ht2, brownianHeatKernel_eq_of_pos ht2]
  have hsq1 : Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (t / 4)) = Real.pi * t := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 * Real.pi * t) * (2 * Real.pi * (t / 4)) = (Real.pi * t) ^ 2 by ring,
      Real.sqrt_sq (mul_pos Real.pi_pos ht).le]
  have hsq2 : Real.sqrt (2 * Real.pi * (t / 2)) * Real.sqrt (2 * Real.pi * (t / 2)) =
      Real.pi * t := by rw [Real.mul_self_sqrt (by positivity)]; ring
  have hexp : -(x - z) ^ 2 / (2 * t) + -(w - (x + z) / 2) ^ 2 / (2 * (t / 4)) =
      -(x - w) ^ 2 / (2 * (t / 2)) + -(w - z) ^ 2 / (2 * (t / 2)) := by
    field_simp [ht.ne']; ring
  calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * t)) *
        ((Real.sqrt (2 * Real.pi * (t / 4)))⁻¹ *
          Real.exp (-(w - (x + z) / 2) ^ 2 / (2 * (t / 4))))
      = (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (t / 4)))⁻¹ *
          Real.exp (-(x - z) ^ 2 / (2 * t) + -(w - (x + z) / 2) ^ 2 / (2 * (t / 4))) := by
        rw [mul_inv, Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi * (t / 2)) * Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ *
          Real.exp (-(x - w) ^ 2 / (2 * (t / 2)) + -(w - z) ^ 2 / (2 * (t / 2))) := by
        rw [hsq1, hsq2, hexp]
    _ = (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ * Real.exp (-(x - w) ^ 2 / (2 * (t / 2))) *
          ((Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ *
            Real.exp (-(w - z) ^ 2 / (2 * (t / 2)))) := by
        rw [mul_inv, Real.exp_add]; ring

private lemma cov_brownianBridge_eval_of_ge {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {X : ℝ≥0 → Ω_B → ℝ} (hX : IsPreBrownianReal X P_B)
    {τ : ℝ≥0} (hτ : 0 < τ) (s : ℝ≥0) {r : ℝ≥0} (hr : τ ≤ r) :
    cov[brownianBridge τ X s, X r; P_B] = 0 := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  have hL2 (u : ℝ≥0) : MemLp (X u) 2 P_B := (hX.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  rw [funext (brownianBridge_eq_min hτ X s),
    covariance_fun_sub_left (hL2 _) ((hL2 τ).const_mul _) (hL2 r),
    covariance_const_mul_left, hX.covariance_eval, hX.covariance_eval,
    min_eq_left ((min_le_right s τ).trans hr), min_eq_left hr]
  push_cast; field_simp [hτ_ne]; ring

private lemma midpoint_triple_map_eq {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {X : ℝ≥0 → Ω_B → ℝ} (hX : IsPreBrownianReal X P_B)
    (hX_meas : ∀ s : ℝ≥0, Measurable (X s)) {t : ℝ} (ht : 0 < t) :
    let τ : ℝ≥0 := (t / 2).toNNReal
    let T : ℝ≥0 := t.toNNReal
    let X₂ : ℝ≥0 → Ω_B → ℝ := fun r ω ↦ X (τ + r) ω - X τ ω
    let B₁ : Ω_B → (ℝ≥0 → ℝ) := fun ω s ↦ brownianBridge τ X s ω
    let B₂ : Ω_B → (ℝ≥0 → ℝ) := fun ω s ↦ timeReversedBridge τ X₂ s ω
    let Z₀ : Ω_B → ℝ := fun ω ↦ X τ ω - (1 / 2 : ℝ) * X T ω
    P_B.map (fun ω ↦ ((B₁ ω, B₂ ω), Z₀ ω)) =
      ((P_B.map B₁).prod (P_B.map B₁)).prod (gaussianReal 0 (t / 4).toNNReal) := by
  intro τ T X₂ B₁ B₂ Z₀
  have := hX.isGaussianProcess.isProbabilityMeasure
  have ht2 : 0 < t / 2 := half_pos ht
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr ht2
  have hτ_coe : (τ : ℝ) = t / 2 := Real.coe_toNNReal (t / 2) ht2.le
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht.le
  have hT_eq : T = τ + τ := NNReal.eq (by rw [NNReal.coe_add, hT_coe, hτ_coe]; ring)
  have hX₂ : IsPreBrownianReal X₂ P_B := hX.shift τ
  have hX₂_meas (r : ℝ≥0) : Measurable (X₂ r) := (hX_meas (τ + r)).sub (hX_meas τ)
  have hB₁_meas : Measurable B₁ := measurable_path_brownianBridge hX_meas τ
  have hB₂_meas : Measurable B₂ := measurable_pi_iff.mpr fun s ↦ by
    simp_rw [B₂, timeReversedBridge_def]
    exact (measurable_pi_apply (τ - min s τ)).comp (measurable_path_brownianBridge hX₂_meas τ)
  have hZ₀_meas : Measurable Z₀ := (hX_meas τ).sub ((hX_meas T).const_mul _)
  let B₁₂ : ℝ≥0 ⊕ ℝ≥0 → Ω_B → ℝ := Sum.elim (fun s ω ↦ B₁ ω s) (fun s ω ↦ B₂ ω s)
  have hGP : IsGaussianProcess (Sum.elim B₁₂ (fun (_ : Unit) ω ↦ Z₀ ω)) P_B := by
    apply hX.isGaussianProcess.of_isGaussianProcess
    rintro ((s | s) | _)
    · classical
      exact ⟨{min s τ, τ},
        { toFun x := x ⟨min s τ, by simp⟩ - ((min s τ : ℝ≥0) : ℝ) / (τ : ℝ) * x ⟨τ, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp [B₁₂, B₁, brownianBridge_eq_min hτ_pos X s ω]⟩
    · classical
      let u : ℝ≥0 := τ - min s τ
      exact ⟨{τ + u, τ, τ + τ},
        { toFun x := (x ⟨τ + u, by simp⟩ - x ⟨τ, by simp⟩) -
            ((u : ℝ) / (τ : ℝ)) * (x ⟨τ + τ, by simp⟩ - x ⟨τ, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp [B₁₂, B₂, X₂, u, timeReversedBridge_def,
          brownianBridge_of_le hτ_pos (tsub_le_self : τ - min s τ ≤ τ)]⟩
    · classical
      exact ⟨{τ, T},
        { toFun x := x ⟨τ, by simp⟩ - (1 / 2 : ℝ) * x ⟨T, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp [Z₀]⟩
  have hL2 (u : ℝ≥0) : MemLp (X u) 2 P_B := (hX.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hX₂_L2 (r : ℝ≥0) : MemLp (X₂ r) 2 P_B :=
    (hX₂.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hB₁_L2 (s : ℝ≥0) : MemLp (fun ω ↦ B₁ ω s) 2 P_B :=
    ((isGaussianProcess_brownianBridge hX τ).hasGaussianLaw_eval s).memLp_two
  have hcov_B₁_X₂ (s₁ r : ℝ≥0) : cov[fun ω ↦ B₁ ω s₁, X₂ r; P_B] = 0 := by
    dsimp [X₂]
    rw [covariance_fun_sub_right (hB₁_L2 s₁) (hL2 (τ + r)) (hL2 τ),
      cov_brownianBridge_eval_of_ge hX hτ_pos s₁ le_self_add,
      cov_brownianBridge_eval_of_ge hX hτ_pos s₁ le_rfl, sub_self]
  have hcov_B₁_B₂ (s₁ s₂ : ℝ≥0) : cov[fun ω ↦ B₁ ω s₁, fun ω ↦ B₂ ω s₂; P_B] = 0 := by
    let u : ℝ≥0 := τ - min s₂ τ
    rw [show (fun ω ↦ B₂ ω s₂) = fun ω ↦ X₂ u ω - ((u : ℝ) / (τ : ℝ)) * X₂ τ ω by
        ext ω; simp [B₂, u, timeReversedBridge_def,
          brownianBridge_of_le hτ_pos (tsub_le_self : τ - min s₂ τ ≤ τ)],
      covariance_fun_sub_right (hB₁_L2 s₁) (hX₂_L2 u) ((hX₂_L2 τ).const_mul _),
      covariance_const_mul_right, hcov_B₁_X₂, hcov_B₁_X₂]
    ring
  have hcov_B₁_Z₀ (s₁ : ℝ≥0) : cov[fun ω ↦ B₁ ω s₁, Z₀; P_B] = 0 := by
    rw [show Z₀ = fun ω ↦ X τ ω - (1 / 2 : ℝ) * X T ω from rfl,
      covariance_fun_sub_right (hB₁_L2 s₁) (hL2 τ) ((hL2 T).const_mul _),
      covariance_const_mul_right, cov_brownianBridge_eval_of_ge hX hτ_pos s₁ le_rfl,
      cov_brownianBridge_eval_of_ge hX hτ_pos s₁ (hT_eq ▸ le_self_add)]
    ring
  have hcov_B₂_Z₀ (s₂ : ℝ≥0) : cov[fun ω ↦ B₂ ω s₂, Z₀; P_B] = 0 := by
    let u : ℝ≥0 := τ - min s₂ τ
    have hcov_X₂_Xτ (r : ℝ≥0) : cov[X₂ r, X τ; P_B] = 0 := by
      dsimp [X₂]
      rw [covariance_fun_sub_left (hL2 (τ + r)) (hL2 τ) (hL2 τ),
        hX.covariance_eval, hX.covariance_eval, min_eq_right le_self_add, min_self, sub_self]
    have hcov_br : cov[brownianBridge τ X₂ u, X τ; P_B] = 0 := by
      rw [funext (brownianBridge_eq_min hτ_pos X₂ u),
        covariance_fun_sub_left (hX₂_L2 _) ((hX₂_L2 τ).const_mul _) (hL2 τ),
        covariance_const_mul_left, hcov_X₂_Xτ, hcov_X₂_Xτ]; ring
    rw [show (fun ω ↦ B₂ ω s₂) = brownianBridge τ X₂ u from
        funext fun ω ↦ timeReversedBridge_def τ X₂ s₂ ω,
      show Z₀ = fun ω ↦ (1 / 2 : ℝ) * X τ ω - (1 / 2 : ℝ) * X₂ τ ω by
        ext ω; dsimp [Z₀, X₂]; rw [hT_eq]; ring,
      covariance_fun_sub_right
        (((isGaussianProcess_brownianBridge hX₂ τ).hasGaussianLaw_eval u).memLp_two)
        ((hL2 τ).const_mul _) ((hX₂_L2 τ).const_mul _),
      covariance_const_mul_right, covariance_const_mul_right,
      hcov_br, cov_brownianBridge_eval_of_ge hX₂ hτ_pos u le_rfl]
    ring
  have hind_Z₀ : IndepFun (fun ω p ↦ B₁₂ p ω) (fun ω (_ : Unit) ↦ Z₀ ω) P_B := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hGP ?_
      (fun _ ↦ hZ₀_meas.aemeasurable) ?_
    · rintro (s | s)
      · exact ((measurable_pi_apply s).comp hB₁_meas).aemeasurable
      · exact ((measurable_pi_apply s).comp hB₂_meas).aemeasurable
    · rintro (s | s) _
      · exact hcov_B₁_Z₀ s
      · exact hcov_B₂_Z₀ s
  have hind_pair_Z₀ : IndepFun (fun ω ↦ (B₁ ω, B₂ ω)) Z₀ P_B :=
    hind_Z₀.comp
      ((measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (Sum.inl s)).prodMk
        (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (Sum.inr s)))
      (measurable_pi_apply ())
  have hind_B₁_B₂ : IndepFun B₁ B₂ P_B :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero (hGP.comp_right Sum.inl)
      (fun s ↦ ((measurable_pi_apply s).comp hB₁_meas).aemeasurable)
      (fun s ↦ ((measurable_pi_apply s).comp hB₂_meas).aemeasurable)
      hcov_B₁_B₂
  have hmap_B₂ : P_B.map B₂ = P_B.map B₁ := by
    refine (?_ : P_B.map B₂ = P_B.map (fun ω s ↦ brownianBridge τ X₂ s ω)).trans
      (map_brownianBridge_eq_of_isPreBrownianReal hX₂ hX hX₂_meas hX_meas τ)
    rw [map_eq_iff_forall_finset_map_restrict_eq hB₂_meas.aemeasurable
      (measurable_path_brownianBridge hX₂_meas τ).aemeasurable]
    exact fun I ↦ (identDistrib_restrict_timeReversedBridge hX₂ hτ_pos I).map_eq
  have hZ₀_mean : P_B[Z₀] = 0 := by
    dsimp [Z₀]
    rw [integral_sub (hX.integrable_eval τ) ((hX.integrable_eval T).const_mul _),
      integral_const_mul, hX.integral_eval, hX.integral_eval]; ring
  have hZ₀_var : Var[Z₀; P_B].toNNReal = (t / 4).toNNReal := by
    rw [← covariance_self hZ₀_meas.aemeasurable]
    have hZ₀_m2 : MemLp Z₀ 2 P_B := (hL2 τ).sub ((hL2 T).const_mul _)
    rw [show cov[Z₀, Z₀; P_B] = cov[fun ω ↦ X τ ω - (1 / 2 : ℝ) * X T ω, Z₀; P_B] from rfl,
      covariance_fun_sub_left (hL2 τ) ((hL2 T).const_mul _) hZ₀_m2,
      covariance_const_mul_left,
      show Z₀ = fun ω ↦ X τ ω - (1 / 2 : ℝ) * X T ω from rfl,
      covariance_fun_sub_right (hL2 τ) (hL2 τ) ((hL2 T).const_mul _),
      covariance_fun_sub_right (hL2 T) (hL2 τ) ((hL2 T).const_mul _),
      covariance_const_mul_right, covariance_const_mul_right,
      hX.covariance_eval, hX.covariance_eval, hX.covariance_eval, hX.covariance_eval]
    have hle : τ ≤ T := hT_eq ▸ le_self_add
    rw [min_self, min_eq_left hle, min_eq_right hle, min_self, hτ_coe, hT_coe]
    congr 1; ring
  have hmap_Z₀ : P_B.map Z₀ = gaussianReal 0 (t / 4).toNNReal := by
    have hg := ((hGP.comp_right Sum.inr).hasGaussianLaw_eval ()).map_eq_gaussianReal
    dsimp only [Function.comp_apply, Sum.elim_inr] at hg
    rw [hg, hZ₀_mean, hZ₀_var]
  rw [hind_pair_Z₀.map_prod_eq_prod_map_map (hB₁_meas.prodMk hB₂_meas).aemeasurable
      hZ₀_meas.aemeasurable,
    hind_B₁_B₂.map_prod_eq_prod_map_map hB₁_meas.aemeasurable hB₂_meas.aemeasurable,
    hmap_B₂, hmap_Z₀]

private lemma lintegral_pinnedBrownianBridge_midpoint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {X : ℝ≥0 → Ω_B → ℝ} (hX : IsPreBrownianReal X P_B)
    (hX_meas : ∀ s : ℝ≥0, Measurable (X s)) {t : ℝ} (ht : 0 < t) (x z : ℝ)
    {G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    let τ : ℝ≥0 := (t / 2).toNNReal
    let T : ℝ≥0 := t.toNNReal
    let μ_br : Measure (ℝ≥0 → ℝ) := P_B.map (fun ω s ↦ brownianBridge τ X s ω)
    ENNReal.ofReal (brownianHeatKernel t (x - z)) *
        (∫⁻ ω_B,
          G (fun s ↦ |pinnedBrownianBridge T x z X (min s τ) ω_B|,
             fun s ↦ |pinnedBrownianBridge T x z X (T - min s τ) ω_B|) ∂P_B) =
      ∫⁻ w : ℝ,
        ENNReal.ofReal (brownianHeatKernel (t / 2) (x - w) *
            brownianHeatKernel (t / 2) (w - z)) *
          ∫⁻ p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
            G (fun s ↦ |affineBridge τ x w p.1 s|,
               fun s ↦ |affineBridge τ z w p.2 s|) ∂(μ_br.prod μ_br) := by
  intro τ T μ_br
  have := hX.isGaussianProcess.isProbabilityMeasure
  have ht2 : 0 < t / 2 := half_pos ht
  have ht4 : 0 < t / 4 := by linarith
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr ht2
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht
  have hτ_coe : (τ : ℝ) = t / 2 := Real.coe_toNNReal (t / 2) ht2.le
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht.le
  have hT_eq : T = τ + τ := NNReal.eq (by rw [NNReal.coe_add, hT_coe, hτ_coe]; ring)
  let v : ℝ≥0 := (t / 4).toNNReal
  have hv_pos : 0 < v := Real.toNNReal_pos.mpr ht4
  have hv_coe : (v : ℝ) = t / 4 := Real.coe_toNNReal (t / 4) ht4.le
  let X₂ : ℝ≥0 → Ω_B → ℝ := fun r ω ↦ X (τ + r) ω - X τ ω
  let B₁ : Ω_B → (ℝ≥0 → ℝ) := fun ω s ↦ brownianBridge τ X s ω
  let B₂ : Ω_B → (ℝ≥0 → ℝ) := fun ω s ↦ timeReversedBridge τ X₂ s ω
  let Z₀ : Ω_B → ℝ := fun ω ↦ X τ ω - (1 / 2 : ℝ) * X T ω
  have hB₁_meas : Measurable B₁ := measurable_path_brownianBridge hX_meas τ
  have hB₂_meas : Measurable B₂ := measurable_pi_iff.mpr fun s ↦ by
    simp_rw [B₂, timeReversedBridge_def]
    exact (measurable_pi_apply (τ - min s τ)).comp
      (measurable_path_brownianBridge (fun r ↦ (hX_meas (τ + r)).sub (hX_meas τ)) τ)
  have hZ₀_meas : Measurable Z₀ := (hX_meas τ).sub ((hX_meas T).const_mul _)
  have halg1 (ω : Ω_B) (s : ℝ≥0) :
      pinnedBrownianBridge T x z X (min s τ) ω =
        affineBridge τ x ((x + z) / 2 + Z₀ ω) (B₁ ω) s := by
    have huT : min s τ ≤ T := (min_le_right s τ).trans (hT_eq ▸ le_self_add)
    rw [pinnedBrownianBridge_of_le hT_pos huT, brownianBridge_of_le hT_pos huT]
    dsimp [affineBridge, B₁, Z₀]
    rw [brownianBridge_eq_min hτ_pos, hT_coe, hτ_coe]; field_simp [ht.ne']; ring
  have halg2 (ω : Ω_B) (s : ℝ≥0) :
      pinnedBrownianBridge T x z X (T - min s τ) ω =
        affineBridge τ z ((x + z) / 2 + Z₀ ω) (B₂ ω) s := by
    let u : ℝ≥0 := min s τ
    have huτ : u ≤ τ := min_le_right s τ
    have huT : u ≤ T := huτ.trans (hT_eq ▸ le_self_add)
    have hsub_eq : T - u = τ + (τ - u) := by rw [hT_eq, add_tsub_assoc_of_le huτ]
    rw [pinnedBrownianBridge_of_le hT_pos tsub_le_self, brownianBridge_of_le hT_pos tsub_le_self]
    dsimp [affineBridge, B₂, X₂, Z₀, u]
    rw [timeReversedBridge_def, brownianBridge_of_le hτ_pos tsub_le_self]
    change (1 - (((T - u : ℝ≥0) : ℝ) / (T : ℝ))) * x + (((T - u : ℝ≥0) : ℝ) / (T : ℝ)) * z +
        (X (T - u) ω - (((T - u : ℝ≥0) : ℝ) / (T : ℝ)) * X T ω) =
      (1 - ((u : ℝ) / (τ : ℝ))) * z + ((u : ℝ) / (τ : ℝ)) * ((x + z) / 2 +
        (X τ ω - (1 / 2 : ℝ) * X T ω)) +
        ((X (τ + (τ - u)) ω - X τ ω) - (((τ - u : ℝ≥0) : ℝ) / (τ : ℝ)) * (X (τ + τ) ω - X τ ω))
    rw [← hsub_eq, ← hT_eq, NNReal.coe_sub huT, NNReal.coe_sub huτ, hT_coe, hτ_coe]
    field_simp [ht.ne']; ring
  let Ψ : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞ := fun q ↦
    G (fun s ↦ |affineBridge τ x q.2 q.1.1 s|, fun s ↦ |affineBridge τ z q.2 q.1.2 s|)
  have hΨ_meas : Measurable Ψ :=
    hG.comp ((measurable_abs_affineBridge τ measurable_const measurable_snd
        (measurable_fst.comp measurable_fst)).prodMk
      (measurable_abs_affineBridge τ measurable_const measurable_snd
        (measurable_snd.comp measurable_fst)))
  let inner : ℝ → ℝ≥0∞ := fun w ↦ ∫⁻ p, Ψ (p, w) ∂(μ_br.prod μ_br)
  have hinner_meas : Measurable inner := hΨ_meas.lintegral_prod_left'
  have : IsProbabilityMeasure μ_br := inferInstance
  let Ψ_sh : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞ := fun q ↦ Ψ (q.1, (x + z) / 2 + q.2)
  have hΨ_sh_meas : Measurable Ψ_sh :=
    hΨ_meas.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hlhs_int :
      (∫⁻ ω_B, G (fun s ↦ |pinnedBrownianBridge T x z X (min s τ) ω_B|,
          fun s ↦ |pinnedBrownianBridge T x z X (T - min s τ) ω_B|) ∂P_B) =
        ∫⁻ w : ℝ, ENNReal.ofReal (brownianHeatKernel (t / 4) (w - (x + z) / 2)) * inner w := by
    have hshift :
        (∫⁻ w : ℝ, ENNReal.ofReal (brownianHeatKernel (t / 4) (w - (x + z) / 2)) * inner w) =
          ∫⁻ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v u) * inner ((x + z) / 2 + u) := by
      rw [← (measurePreserving_add_left volume ((x + z) / 2)).lintegral_comp_emb
        (measurableEmbedding_addLeft ((x + z) / 2))]
      refine lintegral_congr fun u ↦ ?_
      rw [show (x + z) / 2 + u - (x + z) / 2 = u by ring, ← hv_coe,
        brownianHeatKernel_eq_gaussianPDFReal hv_pos]
    rw [hshift]
    calc (∫⁻ ω_B, G (fun s ↦ |pinnedBrownianBridge T x z X (min s τ) ω_B|,
            fun s ↦ |pinnedBrownianBridge T x z X (T - min s τ) ω_B|) ∂P_B)
        = ∫⁻ ω_B, Ψ_sh ((B₁ ω_B, B₂ ω_B), Z₀ ω_B) ∂P_B := by
          refine lintegral_congr fun ω_B ↦ ?_; dsimp [Ψ_sh, Ψ]; simp_rw [halg1, halg2]
      _ = ∫⁻ q, Ψ_sh q ∂(((μ_br.prod μ_br).prod (gaussianReal 0 v))) := by
          rw [← midpoint_triple_map_eq hX hX_meas ht,
            lintegral_map hΨ_sh_meas ((hB₁_meas.prodMk hB₂_meas).prodMk hZ₀_meas)]
      _ = ∫⁻ u : ℝ, inner ((x + z) / 2 + u) ∂(gaussianReal 0 v) :=
          lintegral_prod_symm Ψ_sh hΨ_sh_meas.aemeasurable
      _ = ∫⁻ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v u) * inner ((x + z) / 2 + u) := by
          rw [gaussianReal_of_var_ne_zero 0 hv_pos.ne']
          exact lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
            (measurable_gaussianPDF 0 v).aemeasurable
            (hinner_meas.comp (measurable_const_add _)).aemeasurable
  have hm_prod_w : Measurable (fun w : ℝ ↦
      ENNReal.ofReal (brownianHeatKernel (t / 4) (w - (x + z) / 2)) * inner w) :=
    ((measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_sub_const _))).ennreal_ofReal).mul hinner_meas
  rw [hlhs_int, ← lintegral_const_mul _ hm_prod_w]
  refine lintegral_congr fun w ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg t (x - z)),
    brownianHeatKernel_mul_quarter ht x z w]

/-- **Midpoint Markov factorization for diagonal reflected Brownian bridges**: for any standard
Brownian motion `W` with Borel-measurable evaluations, `0 < t`, `0 < x`, and any measurable
two-path functional `G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞`, the joint law of the first-half path
`s ↦ reflectedBrownianBridge t x W (min s (t / 2).toNNReal) ω` and time-reversed second-half path
`s ↦ reflectedBrownianBridge t x W (t.toNNReal - min s (t / 2).toNNReal) ω` under
`reflectedBridgeMeasure P_B` factors over the midpoint `y ∈ (0, ∞)` with density
`reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x`
into two independent copies of `reflectedBrownianBridgeEndpoints (t / 2) x y W`. -/
theorem lintegral_reflectedBrownianBridge_midpoint
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {W : ℝ≥0 → Ω_B → ℝ}
    (hW : IsBrownianReal W P_B) (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x)
    {G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω,
        G (fun s ↦ reflectedBrownianBridge t x W (min s (t / 2).toNNReal) ω,
           fun s ↦ reflectedBrownianBridge t x W (t.toNNReal - min s (t / 2).toNNReal) ω)
        ∂(reflectedBridgeMeasure P_B)) =
      ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal
          (reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x /
            reflectedHeatKernel t x x) *
          ∫⁻ p,
            G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.1,
               fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.2)
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by
  have := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let τ : ℝ≥0 := (t / 2).toNNReal
  let T : ℝ≥0 := t.toNNReal
  have ht2 : 0 < t / 2 := half_pos ht
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr ht2
  let W' : ℝ≥0 → Ω_B → ℝ := reflectedContMod W
  have hW' : IsPreBrownianReal W' P_B := hW.reflectedContMod.toIsPreBrownianReal
  have hW'_meas : ∀ s : ℝ≥0, Measurable (W' s) := measurable_reflectedContMod hW_meas
  let brPath : Ω_B → (ℝ≥0 → ℝ) := fun ω s ↦ brownianBridge τ W' s ω
  have hB₁_meas : Measurable brPath := measurable_path_brownianBridge hW'_meas τ
  let μ_br : Measure (ℝ≥0 → ℝ) := P_B.map brPath
  have : IsProbabilityMeasure μ_br := inferInstance
  let negPath : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := Neg.neg
  have hneg_meas : Measurable negPath :=
    measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s).neg
  have hμ_neg : μ_br.map negPath = μ_br := by
    rw [Measure.map_map hneg_meas hB₁_meas]
    have hcomp : negPath ∘ brPath = fun ω s ↦ brownianBridge τ (-W') s ω := by
      ext ω s; simp only [Function.comp_apply, negPath, brPath, Pi.neg_apply, brownianBridge_def]
      split_ifs <;> ring
    rw [hcomp]
    exact map_brownianBridge_eq_of_isPreBrownianReal hW'.neg hW'
      (fun s ↦ (hW'_meas s).neg) hW'_meas τ
  let J : ℝ → ℝ → ℝ≥0∞ := fun w₁ w₂ ↦ ∫⁻ p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
    G (fun s ↦ |affineBridge τ x w₁ p.1 s|, fun s ↦ |affineBridge τ x w₂ p.2 s|) ∂(μ_br.prod μ_br)
  have hJ_meas : Measurable (fun q : ℝ × ℝ ↦ J q.1 q.2) :=
    (hG.comp ((measurable_abs_affineBridge τ measurable_const
        (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).prodMk
      (measurable_abs_affineBridge τ measurable_const (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd)))).lintegral_prod_right'
  let K : ℝ → ℝ → ℝ≥0∞ := fun w₁ w₂ ↦
    ENNReal.ofReal (brownianHeatKernel (t / 2) (x - w₁) * brownianHeatKernel (t / 2) (w₂ - x)) *
      J w₁ w₂
  have hK_meas : Measurable (fun q : ℝ × ℝ ↦ K q.1 q.2) :=
    (((measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
      (measurable_uncurry_brownianHeatKernel.comp
        (measurable_const.prodMk (measurable_snd.sub measurable_const)))).ennreal_ofReal).mul
      hJ_meas
  let splitOp : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) :=
    fun γ ↦ (fun s ↦ γ (min s τ), fun s ↦ γ (T - min s τ))
  have hsplit_meas : Measurable splitOp :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hlhs_mix : ENNReal.ofReal (reflectedHeatKernel t x x) *
        (∫⁻ ω, G (splitOp (fun s ↦ reflectedBrownianBridge t x W s ω))
          ∂(reflectedBridgeMeasure P_B)) =
      ∑ z ∈ ({x, -x} : Finset ℝ), ENNReal.ofReal (brownianHeatKernel t (x - z)) *
        ∫⁻ ω_B, G (splitOp (fun s ↦ |pinnedBrownianBridge T x z W' s ω_B|)) ∂P_B := by
    rw [Finset.sum_pair (neg_lt_self hx).ne', sub_neg_eq_add]; simp_rw [reflectedBrownianBridge_def]
    exact lintegral_reflectedBridgeMeasure_endpoints_path P_B hW_meas ht x x (hG.comp hsplit_meas)
  have hbranch_pos : ENNReal.ofReal (brownianHeatKernel t (x - x)) *
      (∫⁻ ω_B, G (splitOp (fun s ↦ |pinnedBrownianBridge T x x W' s ω_B|)) ∂P_B) =
        ∫⁻ w : ℝ, K w w := lintegral_pinnedBrownianBridge_midpoint hW' hW'_meas ht x x hG
  have hbranch_neg : ENNReal.ofReal (brownianHeatKernel t (x - -x)) *
      (∫⁻ ω_B, G (splitOp (fun s ↦ |pinnedBrownianBridge T x (-x) W' s ω_B|)) ∂P_B) =
        ∫⁻ w : ℝ, K w (-w) := by
    rw [lintegral_pinnedBrownianBridge_midpoint hW' hW'_meas ht x (-x) hG]
    refine lintegral_congr fun w ↦ ?_
    have hker_eq : brownianHeatKernel (t / 2) (w - -x) = brownianHeatKernel (t / 2) (-w - x) := by
      rw [show w - -x = -(-w - x) by ring, brownianHeatKernel_neg]
    have hprod_map : (μ_br.prod μ_br).map (Prod.map id negPath) = μ_br.prod μ_br := by
      rw [← Measure.map_prod_map _ _ measurable_id hneg_meas, Measure.map_id, hμ_neg]
    let Φw : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ :=
      fun p ↦ G (fun s ↦ |affineBridge τ x w p.1 s|, fun s ↦ |affineBridge τ x (-w) p.2 s|)
    have hΦw_meas : Measurable Φw :=
      hG.comp ((measurable_abs_affineBridge τ measurable_const measurable_const
          measurable_fst).prodMk
        (measurable_abs_affineBridge τ measurable_const measurable_const measurable_snd))
    have hJ_eq : (∫⁻ p, G (fun s ↦ |affineBridge τ x w p.1 s|,
          fun s ↦ |affineBridge τ (-x) w p.2 s|) ∂(μ_br.prod μ_br)) = J w (-w) := by
      calc (∫⁻ p, G (fun s ↦ |affineBridge τ x w p.1 s|,
                fun s ↦ |affineBridge τ (-x) w p.2 s|) ∂(μ_br.prod μ_br))
          = ∫⁻ p, Φw (Prod.map id negPath p) ∂(μ_br.prod μ_br) :=
              lintegral_congr fun p ↦ congr_arg G (Prod.ext rfl
                (funext fun s ↦ abs_affineBridge_neg_left τ x w p.2 s))
        _ = ∫⁻ p, Φw p ∂((μ_br.prod μ_br).map (Prod.map id negPath)) :=
              (lintegral_map hΦw_meas (measurable_id.prodMap hneg_meas)).symm
        _ = J w (-w) := by rw [hprod_map]
    rw [hker_eq, hJ_eq]
  have hm_Kdiag : Measurable (fun w : ℝ ↦ K w w) :=
    hK_meas.comp (measurable_id.prodMk measurable_id)
  have hm_Kanti : Measurable (fun w : ℝ ↦ K w (-w)) :=
    hK_meas.comp (measurable_id.prodMk measurable_id.neg)
  have hm_sum : Measurable (fun w : ℝ ↦ K w w + K w (-w)) := hm_Kdiag.add hm_Kanti
  have hsum_R : (∫⁻ w : ℝ, K w w) + (∫⁻ w : ℝ, K w (-w)) =
      ∫⁻ y in Ioi (0 : ℝ), (K y y + K y (-y) + (K (-y) (-y) + K (-y) y)) := by
    rw [← lintegral_add_left hm_Kdiag]
    have hunion : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
      have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
        ext z; simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff]
        exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hp ↦ h (Or.inr hp))
          (not_lt.mp fun hn ↦ h (Or.inl hn)), fun h ↦ by subst h; simp⟩
      rw [ae_eq_univ, hcompl, Real.volume_singleton]
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioi (0 : ℝ)))
        (volume.restrict (Iio (0 : ℝ))) := by
      refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : Neg.neg ⁻¹' s ∩ Ioi (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Iio (0 : ℝ)) := by ext z; simp
      rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio),
        Measure.map_neg_eq_self]
    nth_rw 1 [← Measure.restrict_univ (μ := volume)]
    rw [← setLIntegral_congr hunion, lintegral_union measurableSet_Ioi
        (disjoint_left.mpr fun z (hz1 : z < 0) (hz2 : 0 < z) ↦ hz1.not_gt hz2),
      ← hmp.lintegral_comp hm_sum, add_comm, ← lintegral_add_left hm_sum]
    exact lintegral_congr fun y ↦ by simp only [neg_neg]
  have hrhs_y (y : ℝ) :
      ENNReal.ofReal (reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x) *
          (∫⁻ p, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.1,
              fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.2)
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
        K y y + K y (-y) + (K (-y) (-y) + K (-y) y) := by
    have hm_ep : Measurable (fun (ω : Ω_B × ℝ) (s : ℝ≥0) ↦
        reflectedBrownianBridgeEndpoints (t / 2) x y W s ω) :=
      measurable_path_reflectedBrownianBridgeEndpoints hW_meas (t / 2) x y
    have hm_Gep : Measurable (fun p : (Ω_B × ℝ) × (Ω_B × ℝ) ↦
        G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.1,
           fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.2)) :=
      hG.comp ((hm_ep.comp measurable_fst).prodMk (hm_ep.comp measurable_snd))
    rw [ENNReal.ofReal_mul (reflectedHeatKernel_nonneg (t / 2) x y), mul_assoc,
      lintegral_prod _ hm_Gep.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have Dinner (ω₁ : Ω_B × ℝ) : ENNReal.ofReal (reflectedHeatKernel (t / 2) y x) *
          (∫⁻ ω₂, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁,
              fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₂)
            ∂(reflectedBridgeMeasure P_B)) =
        ENNReal.ofReal (brownianHeatKernel (t / 2) (y - x)) *
            (∫⁻ ω_B, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁,
                fun s ↦ |pinnedBrownianBridge τ x y W' s ω_B|) ∂P_B) +
          ENNReal.ofReal (brownianHeatKernel (t / 2) (-y - x)) *
            (∫⁻ ω_B, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁,
                fun s ↦ |pinnedBrownianBridge τ x (-y) W' s ω_B|) ∂P_B) := by
      let g₂ : (ℝ≥0 → ℝ) → ℝ≥0∞ :=
        fun γ₂ ↦ G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁, γ₂)
      have hg₂_meas : Measurable g₂ := hG.comp (measurable_const.prodMk measurable_id)
      rw [reflectedHeatKernel_symm (t / 2) y x,
        show (∫⁻ ω₂, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁,
            fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₂)
              ∂(reflectedBridgeMeasure P_B)) =
          ∫⁻ ω₂, g₂ (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₂)
            ∂(reflectedBridgeMeasure P_B) from rfl,
        lintegral_reflectedBridgeMeasure_endpoints_path P_B hW_meas ht2 x y hg₂_meas,
        show x - y = -(y - x) by ring, brownianHeatKernel_neg,
        show x + y = -(-y - x) by ring, brownianHeatKernel_neg]
    simp_rw [Dinner]
    have hm_int2 (z₂ : ℝ) : Measurable (fun ω₁ : Ω_B × ℝ ↦
        ∫⁻ ω_B, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁,
            fun s ↦ |pinnedBrownianBridge τ x z₂ W' s ω_B|) ∂P_B) :=
      (hG.comp ((hm_ep.comp measurable_fst).prodMk
        ((measurable_path_pinnedAbs hW'_meas τ x z₂).comp measurable_snd))).lintegral_prod_right'
    rw [lintegral_add_left ((hm_int2 y).const_mul _),
      lintegral_const_mul _ (hm_int2 y), lintegral_const_mul _ (hm_int2 (-y)), mul_add]
    have houter (z₂ : ℝ) : ENNReal.ofReal (reflectedHeatKernel (t / 2) x y) *
          (ENNReal.ofReal (brownianHeatKernel (t / 2) (z₂ - x)) *
            ∫⁻ ω₁, (∫⁻ ω_B, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s ω₁,
                fun s ↦ |pinnedBrownianBridge τ x z₂ W' s ω_B|) ∂P_B)
              ∂(reflectedBridgeMeasure P_B)) = K y z₂ + K (-y) z₂ := by
      let g₁ : (ℝ≥0 → ℝ) → ℝ≥0∞ :=
        fun γ₁ ↦ ∫⁻ ω_B, G (γ₁, fun s ↦ |pinnedBrownianBridge τ x z₂ W' s ω_B|) ∂P_B
      have hg₁_meas : Measurable g₁ :=
        (hG.comp (measurable_fst.prodMk
          ((measurable_path_pinnedAbs hW'_meas τ x z₂).comp measurable_snd))).lintegral_prod_right'
      rw [mul_left_comm (ENNReal.ofReal (reflectedHeatKernel (t / 2) x y)),
        lintegral_reflectedBridgeMeasure_endpoints_path P_B hW_meas ht2 x y hg₁_meas, mul_add]
      have hterm (z₁ : ℝ) : ENNReal.ofReal (brownianHeatKernel (t / 2) (z₂ - x)) *
            (ENNReal.ofReal (brownianHeatKernel (t / 2) (x - z₁)) *
              ∫⁻ ω₁, g₁ (fun s ↦ |pinnedBrownianBridge τ x z₁ W' s ω₁|) ∂P_B) = K z₁ z₂ := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (brownianHeatKernel (t / 2) (z₂ - x))),
          ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg (t / 2) (x - z₁))]
        congr 1
        let Ψz : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ :=
          fun p ↦ G (fun s ↦ |affineBridge τ x z₁ p.1 s|, fun s ↦ |affineBridge τ x z₂ p.2 s|)
        have hΨz_meas : Measurable Ψz :=
          hG.comp ((measurable_abs_affineBridge τ measurable_const measurable_const
              measurable_fst).prodMk
            (measurable_abs_affineBridge τ measurable_const measurable_const measurable_snd))
        calc (∫⁻ ω₁, g₁ (fun s ↦ |pinnedBrownianBridge τ x z₁ W' s ω₁|) ∂P_B)
            = ∫⁻ q : Ω_B × Ω_B, (Ψz ∘ Prod.map brPath brPath) q ∂(P_B.prod P_B) := by
              rw [lintegral_prod _ (hΨz_meas.comp (hB₁_meas.prodMap hB₁_meas)).aemeasurable]
              refine lintegral_congr fun ω₁ ↦ lintegral_congr fun ω₂ ↦ ?_
              dsimp [g₁, Ψz, brPath]; simp_rw [affineBridge_eq_pinnedBrownianBridge hτ_pos]
          _ = ∫⁻ p, Ψz p ∂((P_B.prod P_B).map (Prod.map brPath brPath)) :=
              (lintegral_map hΨz_meas (hB₁_meas.prodMap hB₁_meas)).symm
          _ = J z₁ z₂ := by rw [← Measure.map_prod_map P_B P_B hB₁_meas hB₁_meas]
      rw [show x + y = x - -y by ring, hterm y, hterm (-y)]
    rw [houter y, houter (-y)]; abel
  have hpR_pos : 0 < reflectedHeatKernel t x x := reflectedHeatKernel_pos ht x x
  have hpR_ne0 : ENNReal.ofReal (reflectedHeatKernel t x x) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpR_pos).ne'
  have hcomb : ENNReal.ofReal (reflectedHeatKernel t x x) *
        (∫⁻ ω, G (splitOp (fun s ↦ reflectedBrownianBridge t x W s ω))
          ∂(reflectedBridgeMeasure P_B)) =
      ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x) *
          ∫⁻ p, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.1,
              fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.2)
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by
    rw [hlhs_mix, Finset.sum_pair (neg_lt_self hx).ne', hbranch_pos, hbranch_neg, hsum_R]
    exact lintegral_congr fun y ↦ (hrhs_y y).symm
  have hm_rhs : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x) *
        ∫⁻ p, G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.1,
            fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.2)
          ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) := by
    simp_rw [hrhs_y]
    exact hm_sum.add ((hK_meas.comp (measurable_id.neg.prodMk measurable_id.neg)).add
      (hK_meas.comp (measurable_id.neg.prodMk measurable_id)))
  have hmul := congrArg ((ENNReal.ofReal (reflectedHeatKernel t x x))⁻¹ * ·) hcomb
  rw [ENNReal.inv_mul_cancel_left hpR_ne0 ENNReal.ofReal_ne_top,
    ← lintegral_const_mul _ hm_rhs] at hmul
  refine hmul.trans (lintegral_congr fun y ↦ ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hpR_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpR_pos.le), inv_mul_eq_div]

end MidpointFactorization

/-! ### 3. Désiré André Reflection Bound (`lintegral_reflectedBrownianBridge_le_two_mul`) -/

section ReflectionBound

private lemma exists_countable_cylinder_of_measurableSet {S : Set (ℝ≥0 → ℝ)}
    (hS : MeasurableSet S) :
    ∃ (u : ℕ → ℝ≥0) (B : Set (ℕ → ℝ)), MeasurableSet B ∧
      S = (fun (γ : ℝ≥0 → ℝ) (n : ℕ) ↦ γ (u n)) ⁻¹' B := by
  let m' : MeasurableSpace (ℝ≥0 → ℝ) :=
    { MeasurableSet' := fun A ↦ ∃ (u : ℕ → ℝ≥0) (B : Set (ℕ → ℝ)), MeasurableSet B ∧
          A = (fun (γ : ℝ≥0 → ℝ) (n : ℕ) ↦ γ (u n)) ⁻¹' B
      measurableSet_empty := ⟨fun _ ↦ 0, ∅, MeasurableSet.empty, rfl⟩
      measurableSet_compl := fun _ ⟨u, B, hB, hA⟩ ↦ ⟨u, Bᶜ, hB.compl, by rw [hA]; rfl⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose u B hB hf_eq using hf
        refine ⟨fun p ↦ u p.unpair.1 p.unpair.2,
          ⋃ k : ℕ, (fun (y : ℕ → ℝ) (j : ℕ) ↦ y (Nat.pair k j)) ⁻¹' B k,
          MeasurableSet.iUnion fun k ↦
            (hB k).preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), ?_⟩
        ext γ; simp only [mem_iUnion, mem_preimage, hf_eq, Nat.unpair_pair] }
  have hle : (⨆ s : ℝ≥0, MeasurableSpace.comap (fun γ : ℝ≥0 → ℝ ↦ γ s) inferInstance) ≤ m' := by
    refine iSup_le fun s A ↦ ?_; rintro ⟨E, hE, rfl⟩
    exact ⟨fun _ ↦ s, (fun y : ℕ → ℝ ↦ y 0) ⁻¹' E, hE.preimage (measurable_pi_apply 0), rfl⟩
  exact hle S hS

private lemma tendsto_inv_two_mul_setIntegral_Ioo {f : ℝ → ℝ} (hf : Continuous f) (u₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ u in Ioo (u₀ - ε) (u₀ + ε), f u)
      (𝓝[>] 0) (𝓝 (f u₀)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
  have hvol : volume.real (Ioo (u₀ - ε) (u₀ + ε)) = 2 * ε := by
    rw [Measure.real_def, Real.volume_Ioo, show u₀ + ε - (u₀ - ε) = 2 * ε by ring,
      ENNReal.toReal_ofReal (by linarith)]
  have hint_f : IntegrableOn f (Ioo (u₀ - ε) (u₀ + ε)) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_c : IntegrableOn (fun _ : ℝ ↦ f u₀) (Ioo (u₀ - ε) (u₀ + ε)) volume :=
    (continuous_const : Continuous fun _ : ℝ ↦ f u₀).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hconst : (2 * ε)⁻¹ * (∫ _ in Ioo (u₀ - ε) (u₀ + ε), f u₀) = f u₀ := by
    rw [setIntegral_const, smul_eq_mul, hvol, inv_mul_cancel_left₀ (by positivity)]
  rw [Real.dist_eq, ← hconst, ← mul_sub, ← integral_sub hint_f hint_c,
    abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), ← Real.norm_eq_abs]
  have hbound : ‖∫ u in Ioo (u₀ - ε) (u₀ + ε), (f u - f u₀)‖ ≤
      ∫ u in Ioo (u₀ - ε) (u₀ + ε), (η / 2) := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hint_f.sub hint_c).norm
      ((continuous_const : Continuous fun _ : ℝ ↦ η / 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) measurableSet_Ioo fun u hu ↦ ?_)
    have hdist : dist u u₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ hdist).le
  calc (2 * ε)⁻¹ * ‖∫ u in Ioo (u₀ - ε) (u₀ + ε), (f u - f u₀)‖
      ≤ (2 * ε)⁻¹ * ∫ _ in Ioo (u₀ - ε) (u₀ + ε), (η / 2) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = η / 2 := by rw [setIntegral_const, smul_eq_mul, hvol, inv_mul_cancel_left₀ (by positivity)]
    _ < η := half_lt_self hη

private lemma tendsto_slit_gluedWiener {t : ℝ} (ht : 0 < t) (x z : ℝ) {m : ℕ}
    (s : Fin m → ℝ≥0) {g : (Fin m → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ v, 0 ≤ g v) {M : ℝ} (hg_bdd : ∀ v, g v ≤ M) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ *
        ∫ ω₀ in {ω₀ | x - gluedWienerProcess t.toNNReal ω₀ ∈ Ioo (z - ε) (z + ε)},
          g (fun i ↦ |x - gluedWienerProcess (min (s i) t.toNNReal) ω₀|) ∂stdWienerInfinitePi)
      (𝓝[>] 0)
      (𝓝 (brownianHeatKernel t (x - z) *
        ∫ ω₀, g (fun i ↦ |pinnedBrownianBridge t.toNNReal x z gluedWienerProcess (s i) ω₀|)
          ∂stdWienerInfinitePi)) := by
  let T : ℝ≥0 := t.toNNReal
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht.le
  have hW₀_pre : IsPreBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess
  have hW₀_neg : IsPreBrownianReal (-gluedWienerProcess) stdWienerInfinitePi := hW₀_pre.neg
  let Bneg : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) :=
    fun ω₀ r ↦ brownianBridge T (-gluedWienerProcess) r ω₀
  have hBneg_meas : Measurable Bneg :=
    measurable_path_brownianBridge (fun r ↦ (measurable_gluedWienerProcess r).neg) T
  have hB₀_meas : Measurable (fun ω₀ r ↦ brownianBridge T gluedWienerProcess r ω₀) :=
    measurable_path_brownianBridge measurable_gluedWienerProcess T
  have hmap_Bneg :
      stdWienerInfinitePi.map Bneg =
        stdWienerInfinitePi.map (fun ω₀ r ↦ brownianBridge T gluedWienerProcess r ω₀) :=
    map_brownianBridge_eq_of_isPreBrownianReal hW₀_neg hW₀_pre
      (fun r ↦ (measurable_gluedWienerProcess r).neg) measurable_gluedWienerProcess T
  let φ : ℝ → (ℝ≥0 → ℝ) → ℝ := fun u β ↦ g (fun i ↦ |affineBridge T x u β (s i)|)
  have hφ_meas (u : ℝ) : Measurable (φ u) :=
    hg_cont.measurable.comp (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (s i)).comp
        (measurable_abs_affineBridge T measurable_const measurable_const measurable_id))
  let ψ : ℝ → ℝ := fun u ↦
    ∫ ω₀, φ u (fun r ↦ brownianBridge T gluedWienerProcess r ω₀) ∂stdWienerInfinitePi
  have hψ_cont : Continuous ψ := by
    refine SeqContinuous.continuous fun useq u hu ↦ ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hφ_meas (useq n)).comp hB₀_meas).aestronglyMeasurable)
      (integrable_const M)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg _)]; exact hg_bdd _)
      (Eventually.of_forall fun ω₀ ↦ ?_)
    refine (hg_cont.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    have hcont_i : Continuous (fun w : ℝ ↦
        |affineBridge T x w (fun r ↦ brownianBridge T gluedWienerProcess r ω₀) (s i)|) := by
      unfold affineBridge; fun_prop
    exact (hcont_i.tendsto u).comp hu
  have hψ_nonneg (u : ℝ) : 0 ≤ ψ u := integral_nonneg fun _ ↦ hg_nonneg _
  have hψ_eq_neg (u : ℝ) : ψ u = ∫ ω₀, φ u (Bneg ω₀) ∂stdWienerInfinitePi := by
    dsimp only [ψ]
    rw [← integral_map hB₀_meas.aemeasurable (hφ_meas u).aestronglyMeasurable, ← hmap_Bneg,
      integral_map hBneg_meas.aemeasurable (hφ_meas u).aestronglyMeasurable]
  let WnegT : (ℕ → C(unitInterval, ℝ)) → ℝ := (-gluedWienerProcess) T
  have hWnegT_meas : Measurable WnegT := (measurable_gluedWienerProcess T).neg
  have hind := indepFun_brownianBridge_eval hW₀_neg hT_pos
  have hprod_eq :
      (stdWienerInfinitePi.map fun ω₀ ↦ (Bneg ω₀, WnegT ω₀)) =
        (stdWienerInfinitePi.map Bneg).prod (gaussianReal 0 T) := by
    rw [hind.map_prod_eq_prod_map_map hBneg_meas.aemeasurable hWnegT_meas.aemeasurable,
      (hW₀_neg.hasLaw_eval T).map_eq]
  have hslit_eq (ε : ℝ) :
      (∫ ω₀ in {ω₀ | x - gluedWienerProcess T ω₀ ∈ Ioo (z - ε) (z + ε)},
          g (fun i ↦ |x - gluedWienerProcess (min (s i) T) ω₀|) ∂stdWienerInfinitePi) =
        ∫ u in Ioo (z - ε) (z + ε), brownianHeatKernel t (x - u) * ψ u := by
    let Ev : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω₀ | x - gluedWienerProcess T ω₀ ∈ Ioo (z - ε) (z + ε)}
    have hEv_meas : MeasurableSet Ev :=
      measurableSet_Ioo.preimage (measurable_const.sub (measurable_gluedWienerProcess T))
    have hfunc_meas : Measurable (fun ω₀ ↦
        g (fun i ↦ |x - gluedWienerProcess (min (s i) T) ω₀|)) :=
      hg_cont.measurable.comp (measurable_pi_iff.mpr fun i ↦
        continuous_abs.measurable.comp
          (measurable_const.sub (measurable_gluedWienerProcess (min (s i) T))))
    let Φε : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞ := fun p ↦
      (Ioo (z - ε) (z + ε)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + p.2) *
        ENNReal.ofReal (φ (x + p.2) p.1)
    have hΦε_meas : Measurable Φε :=
      ((measurable_const.indicator measurableSet_Ioo).comp
        (measurable_const.add measurable_snd)).mul
        ((hg_cont.measurable.comp (measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (s i)).comp
            (measurable_abs_affineBridge T measurable_const
              (measurable_const.add measurable_snd) measurable_fst))).ennreal_ofReal)
    have hlint :
        (∫⁻ ω₀ in Ev, ENNReal.ofReal
            (g (fun i ↦ |x - gluedWienerProcess (min (s i) T) ω₀|)) ∂stdWienerInfinitePi) =
          ∫⁻ u in Ioo (z - ε) (z + ε),
            ENNReal.ofReal (brownianHeatKernel t (x - u) * ψ u) := by
      have hstep0 :
          (∫⁻ ω₀ in Ev, ENNReal.ofReal
              (g (fun i ↦ |x - gluedWienerProcess (min (s i) T) ω₀|)) ∂stdWienerInfinitePi) =
            ∫⁻ ω₀, Φε (Bneg ω₀, WnegT ω₀) ∂stdWienerInfinitePi := by
        rw [← lintegral_indicator hEv_meas]
        refine lintegral_congr fun ω₀ ↦ ?_
        have halg (i : Fin m) :
            x - gluedWienerProcess (min (s i) T) ω₀ =
              affineBridge T x (x + WnegT ω₀) (Bneg ω₀) (s i) := by
          rw [affineBridge_eq_pinnedBrownianBridge hT_pos, pinnedBrownianBridge_of_pos hT_pos,
            brownianBridge_eq_min hT_pos]; simp only [WnegT, Pi.neg_apply]; ring
        by_cases hmem : ω₀ ∈ Ev
        · have hmem' : x + WnegT ω₀ ∈ Ioo (z - ε) (z + ε) := by
            simpa only [Ev, WnegT, mem_ofPred_eq, Pi.neg_apply, sub_eq_add_neg] using hmem
          rw [Set.indicator_of_mem hmem]; dsimp only [Φε, φ]
          rw [Set.indicator_of_mem hmem', one_mul]; simp_rw [halg]
        · have hmem' : x + WnegT ω₀ ∉ Ioo (z - ε) (z + ε) := by
            simpa only [Ev, WnegT, mem_ofPred_eq, Pi.neg_apply, sub_eq_add_neg] using hmem
          rw [Set.indicator_of_notMem hmem]; dsimp only [Φε]
          rw [Set.indicator_of_notMem hmem', zero_mul]
      have hinner_eq (w : ℝ) :
          (∫⁻ β, ENNReal.ofReal (φ (x + w) β) ∂(stdWienerInfinitePi.map Bneg)) =
            ENNReal.ofReal (ψ (x + w)) := by
        rw [lintegral_map (hφ_meas (x + w)).ennreal_ofReal hBneg_meas, hψ_eq_neg (x + w),
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hg_nonneg _)
            ((hφ_meas (x + w)).comp hBneg_meas).aestronglyMeasurable, ENNReal.ofReal_toReal]
        exact ((lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hg_bdd _)).trans_lt (by simp)).ne
      rw [hstep0, ← lintegral_map hΦε_meas (hBneg_meas.prodMk hWnegT_meas),
        hprod_eq, lintegral_prod_symm Φε hΦε_meas.aemeasurable]
      have hpull (w : ℝ) : (∫⁻ β, Φε (β, w) ∂(stdWienerInfinitePi.map Bneg)) =
          (Ioo (z - ε) (z + ε)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + w) *
            ENNReal.ofReal (ψ (x + w)) := by
        dsimp [Φε]; rw [lintegral_const_mul _ (hφ_meas (x + w)).ennreal_ofReal, hinner_eq w]
      simp_rw [hpull]
      have hmeas_ind : Measurable (fun y : ℝ ↦
          (Ioo (z - ε) (z + ε)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) *
            ENNReal.ofReal (ψ (x + y))) :=
        ((measurable_const.indicator measurableSet_Ioo).comp (measurable_const_add x)).mul
          (hψ_cont.measurable.comp (measurable_const_add x)).ennreal_ofReal
      rw [gaussianReal_of_var_ne_zero 0 hT_pos.ne',
        lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
          (measurable_gaussianPDF 0 T).aemeasurable hmeas_ind.aemeasurable,
        ← (measurePreserving_add_left volume (-x)).lintegral_comp_emb
          (measurableEmbedding_addLeft (-x)),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      change ENNReal.ofReal (gaussianPDFReal 0 T (-x + u)) *
          ((Ioo (z - ε) (z + ε)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (-x + u)) *
            ENNReal.ofReal (ψ (x + (-x + u)))) = _
      rw [show x + (-x + u) = u by ring]
      have hpdf : gaussianPDFReal 0 T (-x + u) = brownianHeatKernel t (x - u) := by
        rw [← brownianHeatKernel_eq_gaussianPDFReal hT_pos, hT_coe,
          show -x + u = -(x - u) by ring, brownianHeatKernel_neg]
      by_cases hu : u ∈ Ioo (z - ε) (z + ε)
      · simp only [Set.indicator_of_mem hu, one_mul, hpdf,
          ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg t (x - u))]
      · simp only [Set.indicator_of_notMem hu, zero_mul, mul_zero]
    have hker_cont : Continuous (fun u : ℝ ↦ brownianHeatKernel t (x - u)) := by
      rw [funext fun u ↦ brownianHeatKernel_eq_of_pos ht (x - u)]; fun_prop
    have hint1 : IntegrableOn
        (fun ω₀ ↦ g (fun i ↦ |x - gluedWienerProcess (min (s i) T) ω₀|)) Ev
        stdWienerInfinitePi :=
      (Integrable.of_bound hfunc_meas.aestronglyMeasurable (max M 0)
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (hg_nonneg _)]
          exact (hg_bdd _).trans (le_max_left M 0))).integrableOn
    have hint2 : IntegrableOn (fun u ↦ brownianHeatKernel t (x - u) * ψ u)
        (Ioo (z - ε) (z + ε)) volume :=
      ((hker_cont.mul hψ_cont).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hg_nonneg _)
        hint1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun u ↦ mul_nonneg (brownianHeatKernel_nonneg t _) (hψ_nonneg u))
        hint2.aestronglyMeasurable, hlint]
  have hf_cont : Continuous (fun u : ℝ ↦ brownianHeatKernel t (x - u) * ψ u) :=
    (by rw [funext fun u ↦ brownianHeatKernel_eq_of_pos ht (x - u)]; fun_prop :
      Continuous fun u : ℝ ↦ brownianHeatKernel t (x - u)).mul hψ_cont
  have htarget : ψ z = ∫ ω₀, g (fun i ↦ |pinnedBrownianBridge T x z gluedWienerProcess (s i) ω₀|)
      ∂stdWienerInfinitePi :=
    integral_congr_ae (Eventually.of_forall fun ω₀ ↦
      congr_arg g (funext fun i ↦ congr_arg abs (affineBridge_eq_pinnedBrownianBridge hT_pos _ _
        gluedWienerProcess ω₀ (s i))))
  rw [← htarget]
  exact (tendsto_inv_two_mul_setIntegral_Ioo hf_cont z).congr fun ε ↦ by rw [hslit_eq ε]

private def stoppedGluedPath (q : (WithTop ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ)) (u : ℝ≥0) : ℝ :=
  q.1.2 u + if q.1.1 < (u : WithTop ℝ≥0) then
    reflectedContMod (fun r (f : ℝ≥0 → ℝ) ↦ f r) (u - q.1.1.untopD 0) q.2 else 0

private lemma stoppedGluedPath_of_lt {q : (WithTop ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ)} {u : ℝ≥0}
    (hlt : q.1.1 < (u : WithTop ℝ≥0)) (hcont : Continuous q.2) (h0 : q.2 0 = 0) :
    stoppedGluedPath q u = q.1.2 u + q.2 (u - q.1.1.untopD 0) := by
  unfold stoppedGluedPath
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, reflectedContMod_eq_of_continuous hcont h0]

private lemma stoppedGluedPath_of_not_lt {q : (WithTop ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ)} {u : ℝ≥0}
    (hnlt : ¬ q.1.1 < (u : WithTop ℝ≥0)) : stoppedGluedPath q u = q.1.2 u := by
  unfold stoppedGluedPath; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, add_zero]

private lemma measurable_stoppedGluedPath : Measurable stoppedGluedPath := by
  have hm_untop : Measurable (WithTop.untopD (0 : ℝ≥0)) := by
    rw [show WithTop.untopD (0 : ℝ≥0) = fun z ↦ if z = ⊤ then 0 else z.untopA by
      ext z; cases z <;> rfl]
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const measurable_id.untopA
  refine measurable_pi_iff.mpr fun u ↦ ?_
  unfold stoppedGluedPath
  let Q := (WithTop ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ)
  have hm_t : Measurable (fun q : Q ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hm_ec : Measurable (fun q : Q ↦
      reflectedContMod (fun r (f : ℝ≥0 → ℝ) ↦ f r) (u - q.1.1.untopD 0) q.2) :=
    (measurable_uncurry_reflectedContMod fun r ↦ measurable_pi_apply r).comp
      (((measurable_const : Measurable fun _ : Q ↦ u).sub (hm_untop.comp hm_t)).prodMk
        measurable_snd)
  exact ((measurable_pi_apply u).comp (measurable_snd.comp measurable_fst)).add
    (Measurable.ite
      (measurableSet_lt hm_t (measurable_const : Measurable fun _ : Q ↦ (u : WithTop ℝ≥0)))
      hm_ec measurable_const)

private lemma setIntegral_slit_neg_le_pos {t : ℝ} {x : ℝ} (hx : 0 < x)
    {ε : ℝ} (hε_lt : ε < x) {m : ℕ} (s : Fin m → ℝ≥0)
    {g : (Fin m → ℝ) → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ v, 0 ≤ g v)
    {M : ℝ} (hg_bdd : ∀ v, g v ≤ M) :
    (∫ ω₀ in {ω₀ | x - gluedWienerProcess t.toNNReal ω₀ ∈ Ioo (-x - ε) (-x + ε)},
        g (fun i ↦ |x - gluedWienerProcess (min (s i) t.toNNReal) ω₀|) ∂stdWienerInfinitePi) ≤
      ∫ ω₀ in {ω₀ | x - gluedWienerProcess t.toNNReal ω₀ ∈ Ioo (x - ε) (x + ε)},
        g (fun i ↦ |x - gluedWienerProcess (min (s i) t.toNNReal) ω₀|) ∂stdWienerInfinitePi := by
  let T : ℝ≥0 := t.toNNReal
  let hmeas₀ : ∀ u : ℝ≥0, StronglyMeasurable (gluedWienerProcess u) :=
    fun u ↦ (measurable_gluedWienerProcess u).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas₀
  have hW₀_filt : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas₀
  let τ := levelPassageTime gluedWienerProcess x
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_levelPassageTime hW₀_filt.adapted continuous_gluedWienerProcess x
  have hτ_meas : Measurable τ :=
    measurable_levelPassageTime measurable_gluedWienerProcess continuous_gluedWienerProcess x
  have hτ_fin : ∀ᵐ ω₀ ∂stdWienerInfinitePi, τ ω₀ ≠ ⊤ := by
    have hlt : ∀ᵐ ω₀ ∂stdWienerInfinitePi, τ ω₀ < ⊤ :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
        simpa [τ, driftedBrownian_zero_one] using
          hW₀_filt.prob_levelPassageTime_driftedBrownian_lt_top continuous_gluedWienerProcess
            gluedWienerProcess_zero (le_rfl : (0 : ℝ) ≤ 0) hx
    exact hlt.mono fun _ h ↦ h.ne
  let S := shiftedBrownian gluedWienerProcess τ
  have hS_bm : IsBrownianReal S stdWienerInfinitePi :=
    hW₀_filt.isBrownianReal_shiftedBrownian (Eventually.of_forall continuous_gluedWienerProcess)
      hτ hτ_fin
  have hS_meas (r : ℝ≥0) : Measurable (S r) :=
    measurable_shiftedBrownian measurable_gluedWienerProcess continuous_gluedWienerProcess hτ r
  have hind_S : Indep (.comap (fun ω₀ r ↦ S r ω₀) inferInstance) hτ.measurableSpace
      stdWienerInfinitePi :=
    hW₀_filt.indep_shiftedBrownian_stoppedMeasurableSpace continuous_gluedWienerProcess hτ hτ_fin
  have hprog : IsStronglyProgressive ℱ gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hmeas₀).isStronglyProgressive_of_continuous
      continuous_gluedWienerProcess
  let A : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 × (ℝ≥0 → ℝ) :=
    fun ω₀ ↦ (τ ω₀, fun u ↦ stoppedProcess gluedWienerProcess τ u ω₀)
  have hA_mτ : @Measurable (ℕ → C(unitInterval, ℝ)) (WithTop ℝ≥0 × (ℝ≥0 → ℝ))
      hτ.measurableSpace inferInstance A := by
    refine hτ.measurable.prodMk (@measurable_pi_iff _ _ _ hτ.measurableSpace _ _ |>.mpr fun u ↦ ?_)
    rw [show stoppedProcess gluedWienerProcess τ u =
        stoppedValue gluedWienerProcess (fun ω₀ ↦ min (τ ω₀) u) by
      ext ω₀; simp only [stoppedProcess, stoppedValue, min_comm]]
    exact (measurable_stoppedValue hprog (hτ.min_const u)).mono
      (IsStoppingTime.measurableSpace_mono (hτ.min_const u) hτ fun _ ↦ min_le_left _ _) le_rfl
  have hA_meas : Measurable A := hA_mτ.mono hτ.measurableSpace_le le_rfl
  let Bsh : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) := fun ω₀ r ↦ S r ω₀
  have hBsh_meas : Measurable Bsh := measurable_pi_iff.mpr hS_meas
  have hBsh_neg_meas : Measurable (-Bsh) := measurable_pi_iff.mpr fun r ↦ (hS_meas r).neg
  have hind_Bsh_A : IndepFun Bsh A stdWienerInfinitePi :=
    (IndepFun_iff_Indep Bsh A stdWienerInfinitePi).mpr
      (indep_of_indep_of_le_right hind_S hA_mτ.comap_le)
  have hind_neg_A : IndepFun (-Bsh) A stdWienerInfinitePi :=
    hind_Bsh_A.comp (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s).neg) measurable_id
  have hmap_pair : stdWienerInfinitePi.map (fun ω₀ ↦ (A ω₀, (-Bsh) ω₀)) =
      stdWienerInfinitePi.map (fun ω₀ ↦ (A ω₀, Bsh ω₀)) := by
    rw [hind_neg_A.symm.map_prod_eq_prod_map_map hA_meas.aemeasurable hBsh_neg_meas.aemeasurable,
      hind_Bsh_A.symm.map_prod_eq_prod_map_map hA_meas.aemeasurable hBsh_meas.aemeasurable]
    congr 1
    exact map_eq_of_isPreBrownianReal hS_bm.neg.toIsPreBrownianReal hS_bm.toIsPreBrownianReal
      (fun r ↦ (hS_meas r).neg) hS_meas
  have hS_cont (ω₀ : ℕ → C(unitInterval, ℝ)) : Continuous (Bsh ω₀) :=
    ((continuous_gluedWienerProcess ω₀).comp (continuous_id.add continuous_const)).sub
      continuous_const
  have hlt_aux {ω₀ : ℕ → C(unitInterval, ℝ)} {u : ℝ≥0} (hlt : τ ω₀ < (u : WithTop ℝ≥0)) :
      stoppedProcess gluedWienerProcess τ u ω₀ = gluedWienerProcess ((τ ω₀).untopD 0) ω₀ ∧
        u - (τ ω₀).untopD 0 + (τ ω₀).untopD 0 = u := by
    rw [stoppedProcess_eq_of_ge hlt.le]
    cases hτ_val : τ ω₀ with
    | top => rw [hτ_val] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe r => exact ⟨rfl, tsub_add_cancel_of_le (WithTop.coe_lt_coe.mp (hτ_val ▸ hlt)).le⟩
  have hglue_pos (ω₀ : ℕ → C(unitInterval, ℝ)) :
      stoppedGluedPath (A ω₀, Bsh ω₀) = fun u ↦ gluedWienerProcess u ω₀ := by
    ext u
    by_cases hlt : τ ω₀ < (u : WithTop ℝ≥0)
    · obtain ⟨hsp, hadd⟩ := hlt_aux hlt
      rw [stoppedGluedPath_of_lt hlt (hS_cont ω₀) (shiftedBrownian_zero _ _ _)]
      dsimp only [A, Bsh]
      rw [hsp, show S = shiftedBrownian gluedWienerProcess τ from rfl,
        shiftedBrownian_apply, hadd, add_sub_cancel]
    · rw [stoppedGluedPath_of_not_lt hlt]; exact stoppedProcess_eq_of_le (not_lt.mp hlt)
  let W_refl : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) := fun ω₀ ↦ stoppedGluedPath (A ω₀, (-Bsh) ω₀)
  have hW_refl_meas : Measurable W_refl :=
    measurable_stoppedGluedPath.comp (hA_meas.prodMk hBsh_neg_meas)
  have hmap_W_refl : stdWienerInfinitePi.map W_refl =
      stdWienerInfinitePi.map (fun ω₀ u ↦ gluedWienerProcess u ω₀) := by
    have h1 : W_refl = stoppedGluedPath ∘ (fun ω₀ ↦ (A ω₀, (-Bsh) ω₀)) := rfl
    have h2 : (fun ω₀ u ↦ gluedWienerProcess u ω₀) =
        stoppedGluedPath ∘ (fun ω₀ ↦ (A ω₀, Bsh ω₀)) := funext fun ω₀ ↦ (hglue_pos ω₀).symm
    rw [h1, h2, ← Measure.map_map measurable_stoppedGluedPath (hA_meas.prodMk hBsh_neg_meas),
      ← Measure.map_map measurable_stoppedGluedPath (hA_meas.prodMk hBsh_meas), hmap_pair]
  have hrefl_lt {ω₀ : ℕ → C(unitInterval, ℝ)} {u : ℝ≥0} (hlt : τ ω₀ < (u : WithTop ℝ≥0)) :
      x - W_refl ω₀ u = -(x - gluedWienerProcess u ω₀) := by
    obtain ⟨hsp, hadd⟩ := hlt_aux hlt
    have hhit : gluedWienerProcess ((τ ω₀).untopD 0) ω₀ = x :=
      (levelPassageTime_spec_of_lt_top (continuous_gluedWienerProcess ω₀)
        (by rw [gluedWienerProcess_zero]; exact hx.le) (hlt.trans_le le_top)).1
    have hzero_neg : ((-Bsh) ω₀) 0 = 0 := by
      simp only [Pi.neg_apply, Bsh, S, shiftedBrownian_zero, neg_zero]
    rw [show W_refl ω₀ u = stoppedGluedPath (A ω₀, (-Bsh) ω₀) u from rfl,
      stoppedGluedPath_of_lt hlt (hS_cont ω₀).neg hzero_neg]
    dsimp only [A, Bsh, Pi.neg_apply]
    rw [hsp, show S = shiftedBrownian gluedWienerProcess τ from rfl,
      shiftedBrownian_apply, hadd, hhit]; ring
  have habs_eq (ω₀ : ℕ → C(unitInterval, ℝ)) (u : ℝ≥0) :
      |x - W_refl ω₀ u| = |x - gluedWienerProcess u ω₀| := by
    by_cases hlt : τ ω₀ < (u : WithTop ℝ≥0)
    · rw [hrefl_lt hlt, abs_neg]
    · rw [show W_refl ω₀ u = stoppedGluedPath (A ω₀, (-Bsh) ω₀) u from rfl,
        stoppedGluedPath_of_not_lt hlt]
      dsimp only [A]; rw [stoppedProcess_eq_of_le (not_lt.mp hlt)]
  have hmem_imp (ω₀ : ℕ → C(unitInterval, ℝ))
      (hmem : x - gluedWienerProcess T ω₀ ∈ Ioo (-x - ε) (-x + ε)) :
      x - W_refl ω₀ T ∈ Ioo (x - ε) (x + ε) := by
    have hWT_gt : x < gluedWienerProcess T ω₀ := by linarith [hmem.2]
    have hτ_le : τ ω₀ ≤ (T : WithTop ℝ≥0) := by
      rw [levelPassageTime_le_iff_le_processRunningMax (continuous_gluedWienerProcess ω₀)]
      exact hWT_gt.le.trans
        (le_processRunningMax_of_mem_Icc (continuous_gluedWienerProcess ω₀) ⟨bot_le, le_rfl⟩)
    have hτ_lt : τ ω₀ < (T : WithTop ℝ≥0) := by
      refine lt_of_le_of_ne hτ_le fun heq ↦ ?_
      have hτ_top : levelPassageTime gluedWienerProcess x ω₀ < ⊤ := by
        rw [show levelPassageTime gluedWienerProcess x ω₀ = τ ω₀ from rfl, heq]
        exact WithTop.coe_lt_top T
      have hhit : gluedWienerProcess ((τ ω₀).untopD 0) ω₀ = x :=
        (levelPassageTime_spec_of_lt_top (continuous_gluedWienerProcess ω₀)
          (by rw [gluedWienerProcess_zero]; exact hx.le) hτ_top).1
      rw [heq, WithTop.untopD_coe] at hhit; exact hWT_gt.ne' hhit
    rw [hrefl_lt hτ_lt]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  let Φpos : (ℝ≥0 → ℝ) → ℝ := fun γ ↦
    (Ioo (x - ε) (x + ε)).indicator (fun _ ↦ (1 : ℝ)) (x - γ T) *
      g (fun i ↦ |x - γ (min (s i) T)|)
  have hΦ_nn (γ : ℝ≥0 → ℝ) : 0 ≤ Φpos γ :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hg_nonneg _)
  have hΦpos_meas : Measurable Φpos :=
    ((measurable_const.indicator measurableSet_Ioo).comp
      (measurable_const.sub (measurable_pi_apply T))).mul
      (hg_cont.measurable.comp (measurable_pi_iff.mpr fun _ ↦
        continuous_abs.measurable.comp (measurable_const.sub (measurable_pi_apply _))))
  have hW₀_path_meas : Measurable (fun ω₀ u ↦ gluedWienerProcess u ω₀) :=
    measurable_pi_iff.mpr measurable_gluedWienerProcess
  let Ev_neg : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω₀ | x - gluedWienerProcess T ω₀ ∈ Ioo (-x - ε) (-x + ε)}
  let Ev_pos : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω₀ | x - gluedWienerProcess T ω₀ ∈ Ioo (x - ε) (x + ε)}
  have hEv_neg : MeasurableSet Ev_neg :=
    measurableSet_Ioo.preimage (measurable_const.sub (measurable_gluedWienerProcess T))
  have hEv_pos : MeasurableSet Ev_pos :=
    measurableSet_Ioo.preimage (measurable_const.sub (measurable_gluedWienerProcess T))
  let fg : (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun ω ↦ g (fun i ↦ |x - gluedWienerProcess (min (s i) T) ω|)
  have hfg_meas : Measurable fg :=
    hg_cont.measurable.comp (measurable_pi_iff.mpr fun _ ↦
      continuous_abs.measurable.comp (measurable_const.sub (measurable_gluedWienerProcess _)))
  have hpointwise (ω₀ : ℕ → C(unitInterval, ℝ)) : Ev_neg.indicator fg ω₀ ≤ Φpos (W_refl ω₀) := by
    by_cases hmem : ω₀ ∈ Ev_neg
    · have hmem' : x - W_refl ω₀ T ∈ Ioo (x - ε) (x + ε) := hmem_imp ω₀ hmem
      rw [Set.indicator_of_mem hmem]; dsimp only [Φpos, fg]
      simp only [Set.indicator_of_mem hmem', one_mul, habs_eq, le_rfl]
    · rw [Set.indicator_of_notMem hmem]; exact hΦ_nn (W_refl ω₀)
  have hint_lhs : Integrable (Ev_neg.indicator fg) stdWienerInfinitePi :=
    (Integrable.of_bound hfg_meas.aestronglyMeasurable (max M 0)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg _)]
        exact (hg_bdd _).trans (le_max_left M 0))).indicator hEv_neg
  have hint_Φ_map : Integrable Φpos (stdWienerInfinitePi.map W_refl) := by
    refine Integrable.of_bound hΦpos_meas.aestronglyMeasurable (max M 0)
      (Eventually.of_forall fun γ ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ_nn γ)]
    by_cases h' : x - γ T ∈ Ioo (x - ε) (x + ε)
    · dsimp only [Φpos]; rw [Set.indicator_of_mem h', one_mul]
      exact (hg_bdd _).trans (le_max_left M 0)
    · dsimp only [Φpos]; rw [Set.indicator_of_notMem h', zero_mul]; exact le_max_right M 0
  have hint_rhs : Integrable (fun ω₀ ↦ Φpos (W_refl ω₀)) stdWienerInfinitePi :=
    (integrable_map_measure hΦpos_meas.aestronglyMeasurable hW_refl_meas.aemeasurable).mp hint_Φ_map
  calc (∫ ω₀ in Ev_neg, fg ω₀ ∂stdWienerInfinitePi)
      = ∫ ω₀, Ev_neg.indicator fg ω₀ ∂stdWienerInfinitePi := (integral_indicator hEv_neg).symm
    _ ≤ ∫ ω₀, Φpos (W_refl ω₀) ∂stdWienerInfinitePi :=
        integral_mono_ae hint_lhs hint_rhs (Eventually.of_forall hpointwise)
    _ = ∫ γ, Φpos γ ∂(stdWienerInfinitePi.map W_refl) :=
        (integral_map hW_refl_meas.aemeasurable hΦpos_meas.aestronglyMeasurable).symm
    _ = ∫ γ, Φpos γ ∂(stdWienerInfinitePi.map (fun ω₀ u ↦ gluedWienerProcess u ω₀)) := by
        rw [hmap_W_refl]
    _ = ∫ ω₀, Φpos (fun u ↦ gluedWienerProcess u ω₀) ∂stdWienerInfinitePi :=
        integral_map hW₀_path_meas.aemeasurable hΦpos_meas.aestronglyMeasurable
    _ = ∫ ω₀ in Ev_pos, fg ω₀ ∂stdWienerInfinitePi := by
        rw [← integral_indicator hEv_pos]
        refine integral_congr_ae (Eventually.of_forall fun ω₀ ↦ ?_)
        dsimp only [Φpos]
        by_cases h' : x - gluedWienerProcess T ω₀ ∈ Ioo (x - ε) (x + ε)
        · have h'' : ω₀ ∈ Ev_pos := h'
          rw [Set.indicator_of_mem h', one_mul, Set.indicator_of_mem h'']
        · have h'' : ω₀ ∉ Ev_pos := h'
          rw [Set.indicator_of_notMem h', zero_mul, Set.indicator_of_notMem h'']

private lemma pinned_reflection_bound_gluedWiener {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x)
    {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (brownianHeatKernel t (2 * x)) *
        (∫⁻ ω₀, F (fun s ↦ |pinnedBrownianBridge t.toNNReal x (-x) gluedWienerProcess s ω₀|)
          ∂stdWienerInfinitePi) ≤
      ENNReal.ofReal (brownianHeatKernel t 0) *
        (∫⁻ ω₀, F (fun s ↦ |pinnedBrownianBridge t.toNNReal x x gluedWienerProcess s ω₀|)
          ∂stdWienerInfinitePi) := by
  let T : ℝ≥0 := t.toNNReal
  let φ_neg : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) :=
    fun ω₀ s ↦ |pinnedBrownianBridge T x (-x) gluedWienerProcess s ω₀|
  let φ_pos : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) :=
    fun ω₀ s ↦ |pinnedBrownianBridge T x x gluedWienerProcess s ω₀|
  have hφ_neg_meas : Measurable φ_neg :=
    measurable_path_pinnedAbs measurable_gluedWienerProcess T x (-x)
  have hφ_pos_meas : Measurable φ_pos :=
    measurable_path_pinnedAbs measurable_gluedWienerProcess T x x
  let c_neg : ℝ≥0 := (brownianHeatKernel t (2 * x)).toNNReal
  let c_pos : ℝ≥0 := (brownianHeatKernel t 0).toNNReal
  have hc_neg : (c_neg : ℝ≥0∞) = ENNReal.ofReal (brownianHeatKernel t (2 * x)) := rfl
  have hc_pos : (c_pos : ℝ≥0∞) = ENNReal.ofReal (brownianHeatKernel t 0) := rfl
  let μ_neg : Measure (ℝ≥0 → ℝ) := c_neg • stdWienerInfinitePi.map φ_neg
  let μ_pos : Measure (ℝ≥0 → ℝ) := c_pos • stdWienerInfinitePi.map φ_pos
  have hfin_cyl {m : ℕ} (s : Fin m → ℝ≥0) {g : (Fin m → ℝ) → ℝ} (hg_cont : Continuous g)
      (hg_nonneg : ∀ v, 0 ≤ g v) {M : ℝ} (hg_bdd : ∀ v, g v ≤ M) :
      (∫⁻ γ, ENNReal.ofReal (g (fun i ↦ γ (s i))) ∂μ_neg) ≤
        ∫⁻ γ, ENNReal.ofReal (g (fun i ↦ γ (s i))) ∂μ_pos := by
    have hle_real : brownianHeatKernel t (x - -x) *
          (∫ ω₀, g (fun i ↦ |pinnedBrownianBridge T x (-x) gluedWienerProcess (s i) ω₀|)
            ∂stdWienerInfinitePi) ≤
        brownianHeatKernel t (x - x) *
          (∫ ω₀, g (fun i ↦ |pinnedBrownianBridge T x x gluedWienerProcess (s i) ω₀|)
            ∂stdWienerInfinitePi) := by
      refine le_of_tendsto_of_tendsto
        (tendsto_slit_gluedWiener ht x (-x) s hg_cont hg_nonneg hg_bdd)
        (tendsto_slit_gluedWiener ht x x s hg_cont hg_nonneg hg_bdd) ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with ε ⟨hε_pos, hε_lt⟩
      exact mul_le_mul_of_nonneg_left
        (setIntegral_slit_neg_le_pos hx hε_lt s hg_cont hg_nonneg hg_bdd)
        (inv_nonneg.mpr (by positivity))
    have hg_meas : Measurable (fun γ : ℝ≥0 → ℝ ↦ ENNReal.ofReal (g (fun i ↦ γ (s i)))) :=
      (hg_cont.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (s i))).ennreal_ofReal
    have hint_φ (z : ℝ) :
        (∫⁻ ω₀, ENNReal.ofReal
            (g (fun i ↦ |pinnedBrownianBridge T x z gluedWienerProcess (s i) ω₀|))
            ∂stdWienerInfinitePi) =
          ENNReal.ofReal
            (∫ ω₀, g (fun i ↦ |pinnedBrownianBridge T x z gluedWienerProcess (s i) ω₀|)
              ∂stdWienerInfinitePi) := by
      have hm_z : Measurable (fun ω₀ ↦
          g (fun i ↦ |pinnedBrownianBridge T x z gluedWienerProcess (s i) ω₀|)) :=
        hg_cont.measurable.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (s i)).comp
          (measurable_path_pinnedAbs measurable_gluedWienerProcess T x z))
      have hint_z : Integrable (fun ω₀ ↦
          g (fun i ↦ |pinnedBrownianBridge T x z gluedWienerProcess (s i) ω₀|))
          stdWienerInfinitePi :=
        Integrable.of_bound hm_z.aestronglyMeasurable (max M 0)
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg (hg_nonneg _)]; exact (hg_bdd _).trans (le_max_left M 0))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun _ ↦ hg_nonneg _)]
    dsimp [μ_neg, μ_pos]
    rw [lintegral_smul_measure, lintegral_smul_measure, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, hc_neg, hc_pos, lintegral_map hg_meas hφ_neg_meas,
      lintegral_map hg_meas hφ_pos_meas]
    dsimp [φ_neg, φ_pos]
    rw [hint_φ (-x), hint_φ x, ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg t _),
      ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg t _),
      show 2 * x = x - -x by ring, show (0 : ℝ) = x - x by ring]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hμ_le : μ_neg ≤ μ_pos := by
    rw [Measure.le_iff]; intro S hS
    obtain ⟨u, B, hB, rfl⟩ := exists_countable_cylinder_of_measurableSet hS
    let πu : (ℝ≥0 → ℝ) → (ℕ → ℝ) := fun γ n ↦ γ (u n)
    have hπu_meas : Measurable πu := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (u n)
    let ν_neg : Measure (ℕ → ℝ) := μ_neg.map πu
    let ν_pos : Measure (ℕ → ℝ) := μ_pos.map πu
    have : IsFiniteMeasure ν_neg := inferInstance
    have : IsFiniteMeasure ν_pos := inferInstance
    have hbcf (f : (ℕ → ℝ) →ᵇ ℝ≥0) (hf1 : ∀ y, f y ≤ 1) :
        (∫⁻ y, (f y : ℝ≥0∞) ∂ν_neg) ≤ ∫⁻ y, (f y : ℝ≥0∞) ∂ν_pos := by
      let extFin : ∀ m : ℕ, (Fin m → ℝ) → (ℕ → ℝ) :=
        fun m v n ↦ if h : n < m then v ⟨n, h⟩ else 0
      have hext_cont (m : ℕ) : Continuous (extFin m) := by
        refine continuous_pi fun n ↦ ?_
        by_cases h : n < m
        · simpa only [extFin, h, ↓reduceDIte] using continuous_apply (⟨n, h⟩ : Fin m)
        · simpa only [extFin, h, ↓reduceDIte] using continuous_const
      have hm_y (m : ℕ) : Measurable (fun y : ℕ → ℝ ↦ (f (extFin m (fun i ↦ y i)) : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.comp (f.continuous.comp ((hext_cont m).comp
          (continuous_pi fun i : Fin m ↦ continuous_apply (A := fun _ : ℕ ↦ ℝ) i.1)))).measurable
      have htrunc_lim (y : ℕ → ℝ) :
          Tendsto (fun m : ℕ ↦ (f (extFin m (fun i ↦ y i)) : ℝ≥0∞)) atTop (𝓝 (f y : ℝ≥0∞)) := by
        refine ENNReal.continuous_coe.tendsto (f y) |>.comp ((f.continuous.tendsto y).comp ?_)
        refine tendsto_pi_nhds.mpr fun n ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop n] with m hm; simp [extFin, hm]
      have hdom (ν : Measure (ℕ → ℝ)) [IsFiniteMeasure ν] :
          Tendsto (fun m : ℕ ↦ ∫⁻ y, (f (extFin m (fun i ↦ y i)) : ℝ≥0∞) ∂ν) atTop
            (𝓝 (∫⁻ y, (f y : ℝ≥0∞) ∂ν)) :=
        tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
          (Eventually.of_forall hm_y)
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
            ENNReal.coe_le_one_iff.mpr (hf1 _))
          (lintegral_const_lt_top (μ := ν) ENNReal.one_ne_top).ne
          (Eventually.of_forall htrunc_lim)
      refine le_of_tendsto_of_tendsto (hdom ν_neg) (hdom ν_pos) (Eventually.of_forall fun m ↦ ?_)
      let gm : (Fin m → ℝ) → ℝ := fun v ↦ (f (extFin m v) : ℝ)
      have hstep := hfin_cyl (fun i : Fin m ↦ u i.1)
        (NNReal.continuous_coe.comp (f.continuous.comp (hext_cont m)))
        (fun v ↦ (f (extFin m v)).coe_nonneg)
        (M := 1) (fun v ↦ show (f (extFin m v) : ℝ) ≤ (1 : ℝ≥0) from
          NNReal.coe_le_coe.mpr (hf1 (extFin m v)))
      have hrew (μ : Measure (ℝ≥0 → ℝ)) :
          (∫⁻ y, (f (extFin m (fun i ↦ y i)) : ℝ≥0∞) ∂(μ.map πu)) =
            ∫⁻ γ, ENNReal.ofReal (gm (fun i ↦ γ (u i.1))) ∂μ := by
        rw [lintegral_map (hm_y m) hπu_meas]
        exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
      dsimp [ν_neg, ν_pos]; rw [hrew μ_neg, hrew μ_pos]; exact hstep
    have hclosed (K : Set (ℕ → ℝ)) (hK : IsClosed K) : ν_neg K ≤ ν_pos K :=
      le_of_tendsto_of_tendsto
        (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν_neg)
        (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν_pos)
        (Eventually.of_forall fun n ↦
          hbcf (hK.apprSeq n) (HasOuterApproxClosed.apprSeq_apply_le_one hK n))
    rw [← Measure.map_apply hπu_meas hB, ← Measure.map_apply hπu_meas hB]
    change ν_neg B ≤ ν_pos B
    rw [hB.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν_neg B)]
    exact iSup₂_le fun K hKB ↦ iSup_le fun hK ↦ (hclosed K hK).trans (measure_mono hKB)
  have hlint_le := lintegral_mono' hμ_le (le_rfl : F ≤ F)
  dsimp [μ_neg, μ_pos] at hlint_le
  rwa [lintegral_smul_measure, lintegral_smul_measure, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, hc_neg, hc_pos, lintegral_map hF hφ_neg_meas,
    lintegral_map hF hφ_pos_meas] at hlint_le

/-- **Désiré André reflection Radon–Nikodym bound for diagonal reflected Brownian bridges**: for
any standard Brownian motion `W` with Borel-measurable evaluations, `0 < t`, `0 < x`, and any
measurable functional `F : (ℝ≥0 → ℝ) → ℝ≥0∞`, the expectation of `F` on
`reflectedBrownianBridge t x W` under `reflectedBridgeMeasure P_B` is at most `2` times the `P_B`
expectation of `F` on `s ↦ |x + brownianBridge t.toNNReal W s|`. -/
theorem lintegral_reflectedBrownianBridge_le_two_mul
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {W : ℝ≥0 → Ω_B → ℝ}
    (hW : IsBrownianReal W P_B) (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x)
    {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (fun s ↦ reflectedBrownianBridge t x W s ω) ∂(reflectedBridgeMeasure P_B)) ≤
      2 * ∫⁻ ω_B, F (fun s ↦ |x + brownianBridge t.toNNReal W s ω_B|) ∂P_B := by
  let T : ℝ≥0 := t.toNNReal
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht
  let W' : ℝ≥0 → Ω_B → ℝ := reflectedContMod W
  have hW' : IsPreBrownianReal W' P_B := hW.reflectedContMod.toIsPreBrownianReal
  have hW'_meas : ∀ s : ℝ≥0, Measurable (W' s) := measurable_reflectedContMod hW_meas
  have hW'_mpath : Measurable (fun ω_B s ↦ W' s ω_B) := measurable_pi_iff.mpr hW'_meas
  have hW₀_mpath : Measurable (fun ω₀ s ↦ gluedWienerProcess s ω₀) :=
    measurable_pi_iff.mpr measurable_gluedWienerProcess
  have hmap_W :
      P_B.map (fun ω_B s ↦ W' s ω_B) =
        stdWienerInfinitePi.map (fun ω₀ s ↦ gluedWienerProcess s ω₀) :=
    map_eq_of_isPreBrownianReal hW' isPreBrownianReal_gluedWienerProcess
      hW'_meas measurable_gluedWienerProcess
  have htransfer (z : ℝ) :
      (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge T x z W' s ω_B|) ∂P_B) =
        ∫⁻ ω₀, F (fun s ↦ |pinnedBrownianBridge T x z gluedWienerProcess s ω₀|)
          ∂stdWienerInfinitePi := by
    let pinOp : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) :=
      fun f s ↦ |pinnedBrownianBridge T x z (fun r g ↦ g r) s f|
    have hpin_meas : Measurable (F ∘ pinOp) :=
      hF.comp (measurable_path_pinnedAbs (fun r ↦ measurable_pi_apply r) T x z)
    calc (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge T x z W' s ω_B|) ∂P_B)
        = ∫⁻ ω_B, (F ∘ pinOp) (fun s ↦ W' s ω_B) ∂P_B := rfl
      _ = ∫⁻ γ, (F ∘ pinOp) γ ∂(P_B.map (fun ω_B s ↦ W' s ω_B)) :=
          (lintegral_map hpin_meas hW'_mpath).symm
      _ = ∫⁻ γ, (F ∘ pinOp) γ ∂(stdWienerInfinitePi.map (fun ω₀ s ↦ gluedWienerProcess s ω₀)) := by
          rw [hmap_W]
      _ = ∫⁻ ω₀, F (fun s ↦ |pinnedBrownianBridge T x z gluedWienerProcess s ω₀|)
            ∂stdWienerInfinitePi :=
          lintegral_map hpin_meas hW₀_mpath
  have hpos_eq :
      (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge T x x W' s ω_B|) ∂P_B) =
        ∫⁻ ω_B, F (fun s ↦ |x + brownianBridge T W s ω_B|) ∂P_B := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_forall_reflectedContMod_eq hW] with ω_B hω
    refine congr_arg F (funext fun s ↦ ?_)
    rw [pinnedBrownianBridge_of_pos hT_pos]
    have hbr : brownianBridge T W' s ω_B = brownianBridge T W s ω_B := by
      dsimp [W']; rw [brownianBridge_def, brownianBridge_def, hω s, hω T]
    rw [hbr]; congr 1; ring
  have hrefl_PB :
      ENNReal.ofReal (brownianHeatKernel t (2 * x)) *
          (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge T x (-x) W' s ω_B|) ∂P_B) ≤
        ENNReal.ofReal (brownianHeatKernel t 0) *
          (∫⁻ ω_B, F (fun s ↦ |x + brownianBridge T W s ω_B|) ∂P_B) := by
    rw [htransfer (-x), ← hpos_eq, htransfer x]
    exact pinned_reflection_bound_gluedWiener ht hx hF
  have hpR_pos : 0 < reflectedHeatKernel t x x := reflectedHeatKernel_pos ht x x
  have hpR_ge : brownianHeatKernel t 0 ≤ reflectedHeatKernel t x x := by
    rw [reflectedHeatKernel_def, sub_self]; linarith [brownianHeatKernel_nonneg t (x + x)]
  let pR : ℝ≥0∞ := ENNReal.ofReal (reflectedHeatKernel t x x)
  let I₀ : ℝ≥0∞ := ∫⁻ ω_B, F (fun s ↦ |x + brownianBridge T W s ω_B|) ∂P_B
  have hpR_ne0 : pR ≠ 0 := (ENNReal.ofReal_pos.mpr hpR_pos).ne'
  have hmix := lintegral_reflectedBridgeMeasure_endpoints_path P_B hW_meas ht x x hF
  rw [sub_self, show x + x = 2 * x by ring] at hmix
  have hmul_le : pR * (∫⁻ ω, F (fun s ↦ reflectedBrownianBridge t x W s ω)
      ∂(reflectedBridgeMeasure P_B)) ≤ pR * (2 * I₀) := by
    simp_rw [reflectedBrownianBridge_def]; rw [hmix, hpos_eq]
    calc ENNReal.ofReal (brownianHeatKernel t 0) * I₀ +
          ENNReal.ofReal (brownianHeatKernel t (2 * x)) *
            (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge T x (-x) W' s ω_B|) ∂P_B)
        ≤ ENNReal.ofReal (brownianHeatKernel t 0) * I₀ +
            ENNReal.ofReal (brownianHeatKernel t 0) * I₀ := add_le_add_right hrefl_PB _
      _ = (2 * ENNReal.ofReal (brownianHeatKernel t 0)) * I₀ := by rw [← two_mul, mul_assoc]
      _ ≤ (2 * pR) * I₀ := by gcongr; exact ENNReal.ofReal_le_ofReal hpR_ge
      _ = pR * (2 * I₀) := by rw [mul_comm 2, mul_assoc]
  calc (∫⁻ ω, F (fun s ↦ reflectedBrownianBridge t x W s ω) ∂(reflectedBridgeMeasure P_B))
      = pR⁻¹ * (pR * ∫⁻ ω, F (fun s ↦ reflectedBrownianBridge t x W s ω)
          ∂(reflectedBridgeMeasure P_B)) :=
        (ENNReal.inv_mul_cancel_left hpR_ne0 ENNReal.ofReal_ne_top).symm
    _ ≤ pR⁻¹ * (pR * (2 * I₀)) := by gcongr
    _ = 2 * I₀ := ENNReal.inv_mul_cancel_left hpR_ne0 ENNReal.ofReal_ne_top

end ReflectionBound

/-! ### 4. Canonical Wiener-Space Witness (`exists_gluedWiener_reflectedBridge_witness`) -/

section WienerWitness

/-- **Canonical Wiener-space witness for reflected Brownian bridge coupling**: on
`ℕ → C(unitInterval, ℝ)` equipped with `stdWienerInfinitePi` (paired with `volume` on `(0, 1]` via
`reflectedBridgeMeasure stdWienerInfinitePi`), the continuous modification
`W := reflectedContMod gluedWienerProcess` satisfies `IsBrownianReal W stdWienerInfinitePi`,
coordinate Borel measurability, midpoint Markov factorization, and the Désiré André reflection
Radon–Nikodym bound. -/
theorem exists_gluedWiener_reflectedBridge_witness :
    let W := reflectedContMod gluedWienerProcess
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsBrownianReal W stdWienerInfinitePi ∧
      (∀ s : ℝ≥0, Measurable (W s)) ∧
      (∀ {t : ℝ}, 0 < t → ∀ {x : ℝ}, 0 < x →
        ∀ {G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞}, Measurable G →
          (∫⁻ ω,
              G (fun s ↦ reflectedBrownianBridge t x W (min s (t / 2).toNNReal) ω,
                 fun s ↦ reflectedBrownianBridge t x W
                   (t.toNNReal - min s (t / 2).toNNReal) ω)
              ∂(reflectedBridgeMeasure stdWienerInfinitePi)) =
            ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal
                (reflectedHeatKernel (t / 2) x y * reflectedHeatKernel (t / 2) y x /
                  reflectedHeatKernel t x x) *
                ∫⁻ p,
                  G (fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.1,
                     fun s ↦ reflectedBrownianBridgeEndpoints (t / 2) x y W s p.2)
                  ∂((reflectedBridgeMeasure stdWienerInfinitePi).prod
                    (reflectedBridgeMeasure stdWienerInfinitePi))) ∧
      (∀ {t : ℝ}, 0 < t → ∀ {x : ℝ}, 0 < x →
        ∀ {F : (ℝ≥0 → ℝ) → ℝ≥0∞}, Measurable F →
          (∫⁻ ω, F (fun s ↦ reflectedBrownianBridge t x W s ω)
              ∂(reflectedBridgeMeasure stdWienerInfinitePi)) ≤
            2 * ∫⁻ ω_B, F (fun s ↦ |x + brownianBridge t.toNNReal W s ω_B|)
              ∂stdWienerInfinitePi) := by
  intro W
  have hW : IsBrownianReal W stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess.reflectedContMod
  have hW_meas : ∀ s : ℝ≥0, Measurable (W s) :=
    measurable_reflectedContMod measurable_gluedWienerProcess
  exact ⟨inferInstance, hW, hW_meas,
    fun {_} ht {_} hx {_} hG ↦ lintegral_reflectedBrownianBridge_midpoint hW hW_meas ht hx hG,
    fun {_} ht {_} hx {_} hF ↦ lintegral_reflectedBrownianBridge_le_two_mul hW hW_meas ht hx hF⟩

end WienerWitness

end ProbabilityTheory
