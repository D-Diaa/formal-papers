module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Polar Integral Identities, Carleman Combinations, and Normal-Form Invariance on `overline(ℍ)`

This module develops the foundational polar-coordinate Green–Carleman machinery and meromorphic
normal-form invariance properties on neighborhoods of the closed upper half-plane
`{z : ℂ | 0 ≤ z.im}`:

1. **Normal-form invariance and local bounds**: `toMeromorphicNFOn f G` agrees with `f` (along with
   its derivative and spherical derivative) outside a countable set in `{z : ℂ | 0 ≤ z.im}`,
   leaving `uhpCounting`, `uhpProximityReal`, `uhpProximityArc`, `uhpCharacteristic`, and
   `uhpAhlforsShimizu` invariant; existence of divisor-avoiding radii
   (`exists_radius_Ioo_divisor_eq_zero`), local rational factorizations on open thickenings
   (`exists_open_thickening_factorization`), and uniform compact bounds for `uhpProximityReal` and
   `uhpProximityArc` on `[1, r₀]`.
2. **Polar Carleman averages and Laplacian–Ahlfors identity**: the weighted real-axis average
   `uhpRealAvg u a r`, the sine-weighted upper semicircular average `uhpArcAvg u r`, their sum
   `uhpCarlemanComb u a r`, linearity APIs, and the second-order radial-angular integration-by-parts
   identity `uhpCarlemanComb_sub_eq_ahlforsIntegral` (together with its harmonic specialization
   `uhpCarlemanComb_sub_eq_zero_of_harmonicOnNhd`).

## Main declarations

* `ValueDistribution.exists_countable_toMeromorphicNFOn_eq`,
  `ValueDistribution.uhpCounting_toMeromorphicNFOn`,
  `ValueDistribution.uhpProximityReal_toMeromorphicNFOn`,
  `ValueDistribution.uhpProximityArc_toMeromorphicNFOn`,
  `ValueDistribution.uhpCharacteristic_toMeromorphicNFOn`,
  `ValueDistribution.uhpAhlforsShimizu_toMeromorphicNFOn`
* `ValueDistribution.exists_radius_Ioo_divisor_eq_zero`,
  `ValueDistribution.exists_open_thickening_factorization`,
  `ValueDistribution.exists_bound_uhpProximityReal_on_Icc`,
  `ValueDistribution.exists_bound_uhpProximityArc_on_Icc`
* `ValueDistribution.uhpRealAvg`, `ValueDistribution.uhpArcAvg`,
  `ValueDistribution.uhpCarlemanComb`, `ValueDistribution.uhpPolarPt`,
  `ValueDistribution.uhpLapArc`
* `ValueDistribution.differentiableAt_uhpArcAvg_of_contDiffOn`,
  `ValueDistribution.uhpCarlemanComb_sub_eq_ahlforsIntegral`,
  `ValueDistribution.uhpCarlemanComb_sub_eq_zero_of_harmonicOnNhd`

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); A. A. Gol'dberg and I. V. Ostrovskii, *Value Distribution of Meromorphic
  Functions*, Chapter I, Section 5 (Carleman's polar Green formula on half-annuli).
-/

public section

open Complex Filter InnerProductSpace Laplacian MeasureTheory MeromorphicOn Metric Real Set
open Topology PaperLib.ValueDistribution
open scoped ComplexConjugate Interval

namespace ValueDistribution

/-! ### Section 1: Normal-Form Reduction, Factorization, and `[1, r₀]` Bounds -/

section SetupAndSmallRadii

/-- On an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`, a meromorphic function `f` agrees with
its normal form `toMeromorphicNFOn f G` (as do their derivatives and spherical derivatives) outside
a countable set of non-analytic points in `{z : ℂ | 0 ≤ z.im}`. -/
theorem exists_countable_toMeromorphicNFOn_eq {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    let F := toMeromorphicNFOn f G
    let C := {z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}
    C.Countable ∧
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} \ C, F =ᶠ[𝓝 z] f) ∧
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} \ C, F z = f z ∧ deriv F z = deriv f z ∧
        Complex.sphericalDeriv F z = Complex.sphericalDeriv f z) := by
  intro F C
  have hC_count : C.Countable := (hf.mono_set hG).countable_compl_analyticAt_inter
  have h_nhds : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ C, F =ᶠ[𝓝 z] f := by
    intro z hz
    have hzan : AnalyticAt ℂ f z := by
      by_contra hna
      exact hz.2 ⟨hna, hz.1⟩
    have hopen : IsOpen (G ∩ {w : ℂ | AnalyticAt ℂ f w}) :=
      hGo.inter (isOpen_analyticAt ℂ f)
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hG hz.1, hzan⟩) fun w hw ↦ ?_
    simp only [F, toMeromorphicNFOn, hf, ↓reduceDIte, hw.1, toMeromorphicNFAt_eq_self.2
      hw.2.meromorphicNFAt]
  refine ⟨hC_count, h_nhds, fun z hz ↦ ?_⟩
  have heq := h_nhds z hz
  refine ⟨heq.eq_of_nhds, heq.deriv_eq, ?_⟩
  rw [Complex.sphericalDeriv_complex_eq, Complex.sphericalDeriv_complex_eq, heq.eq_of_nhds,
    heq.deriv_eq]

/-- Normal-form normalization preserves `uhpCounting`. -/
theorem uhpCounting_toMeromorphicNFOn {f : ℂ → ℂ} {G : Set ℂ} (hf : MeromorphicOn f G)
    (r : ℝ) : uhpCounting (toMeromorphicNFOn f G) G r = uhpCounting f G r := by
  have hpm : ∀ w, uhpPoleMult (toMeromorphicNFOn f G) G w = uhpPoleMult f G w := fun w ↦ by
    simp [uhpPoleMult_def, MeromorphicOn.divisor_of_toMeromorphicNFOn hf]
  have hunint : ∀ t, uhpCountingUnint (toMeromorphicNFOn f G) G t = uhpCountingUnint f G t :=
    fun t ↦ by simp only [uhpCountingUnint_def, hpm]
  simp only [uhpCounting_def, hunint]

/-- Normal-form normalization preserves `uhpProximityReal`. -/
theorem uhpProximityReal_toMeromorphicNFOn {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (r : ℝ) :
    uhpProximityReal (toMeromorphicNFOn f G) r = uhpProximityReal f r := by
  obtain ⟨hC_count, _, hC_eq⟩ := exists_countable_toMeromorphicNFOn_eq hGo hG hf
  let C : Set ℂ := {z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}
  let S₁ : Set ℝ := (fun t : ℝ ↦ (t : ℂ)) ⁻¹' C
  let S₂ : Set ℝ := (fun t : ℝ ↦ ((-t : ℝ) : ℂ)) ⁻¹' C
  have hS₁ : (volume : Measure ℝ) S₁ = 0 :=
    (hC_count.preimage Complex.ofReal_injective).measure_zero (volume : Measure ℝ)
  have hS₂ : (volume : Measure ℝ) S₂ = 0 :=
    (hC_count.preimage (Complex.ofReal_injective.comp neg_injective)).measure_zero
      (volume : Measure ℝ)
  have hae : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
      toMeromorphicNFOn f G (t : ℂ) = f (t : ℂ) ∧
        toMeromorphicNFOn f G ((-t : ℝ) : ℂ) = f ((-t : ℝ) : ℂ) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS₁,
      (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS₂] with t ht₁ ht₂
    exact ⟨(hC_eq (t : ℂ) ⟨by simp, ht₁⟩).1, (hC_eq ((-t : ℝ) : ℂ) ⟨by simp, ht₂⟩).1⟩
  rw [uhpProximityReal_def, uhpProximityReal_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with t ht _
  rw [ht.1, ht.2]

private lemma injOn_arcMap (t : ℝ) (ht : t ≠ 0) :
    Set.InjOn (fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I)) (Set.Icc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht) heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp
  exact Real.injOn_cos hθ₁ hθ₂ hcos

private lemma countable_preimage_arc {C : Set ℂ} (hC : C.Countable) {t : ℝ} (ht : t ≠ 0) :
    (Set.Icc 0 Real.pi ∩ ((fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' C)).Countable :=
  Set.MapsTo.countable_of_injOn (f := fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I))
    (fun _ hθ ↦ hθ.2) ((injOn_arcMap t ht).mono Set.inter_subset_left) hC

/-- Normal-form normalization preserves `uhpProximityArc` for `0 ≤ r`. -/
theorem uhpProximityArc_toMeromorphicNFOn {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    {r : ℝ} (hr : 0 ≤ r) :
    uhpProximityArc (toMeromorphicNFOn f G) r = uhpProximityArc f r := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  obtain ⟨hC_count, _, hC_eq⟩ := exists_countable_toMeromorphicNFOn_eq hGo hG hf
  let C : Set ℂ := {z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}
  let S : Set ℝ :=
    Set.Icc 0 Real.pi ∩ ((fun θ : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' C)
  have hS_meas : (volume : Measure ℝ) S = 0 :=
    (countable_preimage_arc hC_count hr0.ne').measure_zero _
  rw [uhpProximityArc_def, uhpProximityArc_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS_meas]
    with θ hθ_notMem hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
  have hz_im : 0 ≤ ((r : ℂ) * Complex.exp (θ * Complex.I)).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hθ_icc)
  have hz_notC : (r : ℂ) * Complex.exp (θ * Complex.I) ∉ C := fun hc ↦
    hθ_notMem ⟨hθ_icc, hc⟩
  rw [(hC_eq _ ⟨hz_im, hz_notC⟩).1]

/-- Normal-form normalization preserves `uhpCharacteristic` for `0 ≤ r`. -/
theorem uhpCharacteristic_toMeromorphicNFOn {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    {r : ℝ} (hr : 0 ≤ r) :
    uhpCharacteristic (toMeromorphicNFOn f G) G r = uhpCharacteristic f G r := by
  rw [uhpCharacteristic_def, uhpCharacteristic_def,
    uhpProximityReal_toMeromorphicNFOn hGo hG hf r,
    uhpProximityArc_toMeromorphicNFOn hGo hG hf hr,
    uhpCounting_toMeromorphicNFOn hf r]

/-- Normal-form normalization preserves `uhpAhlforsShimizu` for `1 ≤ r`. -/
theorem uhpAhlforsShimizu_toMeromorphicNFOn {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpAhlforsShimizu (toMeromorphicNFOn f G) r = uhpAhlforsShimizu f r := by
  obtain ⟨hC_count, _, hC_eq⟩ := exists_countable_toMeromorphicNFOn_eq hGo hG hf
  let C : Set ℂ := {z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}
  have h_inner : ∀ t : ℝ, 0 < t →
      ∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv (toMeromorphicNFOn f G) ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 *
          Real.sin θ =
      ∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ := by
    intro t ht
    let S : Set ℝ :=
      Set.Icc 0 Real.pi ∩ ((fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' C)
    have hS_meas : (volume : Measure ℝ) S = 0 :=
      (countable_preimage_arc hC_count ht.ne').measure_zero _
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS_meas]
      with θ hθ_notMem hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
    have hz_im : 0 ≤ ((t : ℂ) * Complex.exp (θ * Complex.I)).im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg ht.le (Real.sin_nonneg_of_mem_Icc hθ_icc)
    have hz_notC : (t : ℂ) * Complex.exp (θ * Complex.I) ∉ C := fun hc ↦
      hθ_notMem ⟨hθ_icc, hc⟩
    rw [(hC_eq _ ⟨hz_im, hz_notC⟩).2.2]
  rw [uhpAhlforsShimizu_def, uhpAhlforsShimizu_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [uIoc_of_le hr] at ht
  rw [h_inner t (zero_lt_one.trans ht.1)]

/-- Every nonempty open interval `(a, b)` contains a radius `r₀` avoiding all zeros and poles
(divisor support) of `f` on `G` in `{z : ℂ | 0 ≤ z.im}`. -/
theorem exists_radius_Ioo_divisor_eq_zero {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    {a b : ℝ} (hab : a < b) :
    ∃ r₀ ∈ Set.Ioo a b, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ = r₀ → divisor f G z = 0 := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) b ∩ {z : ℂ | 0 ≤ z.im}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) b).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  have hfin : (K ∩ Function.support (divisor f G)).Finite :=
    divisor_finite_inter_support_of_isCompact hK (fun z hz ↦ hG hz.2) subset_rfl
  have hinf :
      (Set.Ioo a b \ ((fun z : ℂ ↦ ‖z‖) '' (K ∩ Function.support (divisor f G)))).Infinite :=
    (Set.Ioo_infinite hab).sdiff (hfin.image _)
  obtain ⟨r₀, hr₀_Ioo, hr₀_not⟩ := hinf.nonempty
  refine ⟨r₀, hr₀_Ioo, fun z hzim hzn ↦ ?_⟩
  by_contra hnz
  have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hzn] using hr₀_Ioo.2.le,
    hzim⟩
  exact hr₀_not ⟨z, ⟨hzK, hnz⟩, hzn⟩

private lemma meromorphicNFAt_eq_of_eventuallyEq_nhdsNE {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : MeromorphicNFAt f₁ z) (h₂ : MeromorphicNFAt f₂ z) (heq : f₁ =ᶠ[𝓝[≠] z] f₂) :
    f₁ z = f₂ z := by
  have hord : meromorphicOrderAt f₁ z = meromorphicOrderAt f₂ z := meromorphicOrderAt_congr heq
  by_cases h0 : meromorphicOrderAt f₁ z = 0
  · have ha₁ : AnalyticAt ℂ f₁ z := h₁.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [h0])
    have ha₂ : AnalyticAt ℂ f₂ z :=
      h₂.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [← hord, h0])
    exact tendsto_nhds_unique (ha₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((ha₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  · have hf₁0 : f₁ z = 0 := by
      rw [← toMeromorphicNFAt_eq_self.2 h₁]
      exact toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero h0
    have hf₂0 : f₂ z = 0 := by
      rw [← toMeromorphicNFAt_eq_self.2 h₂]
      exact toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (hord ▸ h0)
    rw [hf₁0, hf₂0]

/-- Rational factorization of `toMeromorphicNFOn f G` on an open thickening `V` of
`closedBall 0 R ∩ {z : ℂ | 0 ≤ z.im}` with finite divisor support `S` and nonvanishing analytic
quotient `g` on `V`. -/
theorem exists_open_thickening_factorization {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (hntop : ∀ w ∈ G, meromorphicOrderAt f w ≠ ⊤) (R : ℝ) :
    let F := toMeromorphicNFOn f G
    ∃ (V : Set ℂ) (S : Finset ℂ) (g : ℂ → ℂ),
      IsOpen V ∧
      (Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}) ⊆ V ∧
      V ⊆ G ∧
      (∀ a, a ∈ S ↔ a ∈ (divisor F V).support) ∧
      AnalyticOnNhd ℂ g V ∧
      (∀ z ∈ V, g z ≠ 0) ∧
      (∀ z ∈ V, divisor F V z = divisor f G z) ∧
      (∀ z ∈ V, F z = (∏ a ∈ S, (z - a) ^ divisor f G a) * g z) := by
  intro F
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  have hKG : K ⊆ G := fun z hz ↦ hG hz.2
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hGo hKG
  let V : Set ℂ := Metric.thickening (δ / 2) K
  have hVo : IsOpen V := Metric.isOpen_thickening
  have hKV : K ⊆ V := Metric.self_subset_thickening (half_pos hδ) K
  have hVcl : closure V ⊆ G :=
    (Metric.closure_thickening_subset_cthickening (δ / 2) K).trans
      ((Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hthick)
  have hVbdd : Bornology.IsBounded V := hK.isBounded.thickening
  have hF_nf : MeromorphicNFOn F G := meromorphicNFOn_toMeromorphicNFOn f G
  have hF_m : MeromorphicOn F G := hF_nf.meromorphicOn
  have hF_V : MeromorphicOn F V := hF_m.mono_set (subset_closure.trans hVcl)
  have hVG : V ⊆ G := subset_closure.trans hVcl
  have hntop_V : ∀ u : V, meromorphicOrderAt F u ≠ ⊤ := fun ⟨u, hu⟩ ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (hVG hu)]
    exact hntop u (hVG hu)
  have hD_fin : (divisor F V).support.Finite := by
    have hsub : (divisor F V).support ⊆ V ∩ Function.support (divisor F G) := by
      intro z hz
      simp only [Set.mem_inter_iff, Function.mem_support] at hz ⊢
      have hzV : z ∈ V := (divisor F V).supportWithinDomain hz
      refine ⟨hzV, ?_⟩
      rwa [divisor_apply hF_V hzV, ← divisor_apply hF_m (hVG hzV)] at hz
    exact (MeromorphicOn.divisor_finite_inter_support hVbdd hVcl).subset hsub
  obtain ⟨g, hg_an, hg_ne, hcod⟩ := hF_V.extract_zeros_poles hntop_V hD_fin
  let S : Finset ℂ := hD_fin.toFinset
  have hS_iff : ∀ a, a ∈ S ↔ a ∈ (divisor F V).support := fun a ↦ hD_fin.mem_toFinset
  have hD_eq : ∀ z ∈ V, divisor F V z = divisor f G z := fun z hz ↦ by
    rw [divisor_apply hF_V hz, ← divisor_apply hF_m (hVG hz),
      MeromorphicOn.divisor_of_toMeromorphicNFOn hf]
  refine ⟨V, S, g, hVo, hKV, hVG, hS_iff, hg_an, fun z hz ↦ hg_ne ⟨z, hz⟩, hD_eq, ?_⟩
  intro z hz
  let H : ℂ → ℂ := fun w ↦ (∏ a ∈ S, (w - a) ^ divisor f G a) * g w
  have hcod' : F =ᶠ[codiscreteWithin V] H := by
    filter_upwards [hcod, self_mem_codiscreteWithin V] with w hw hwV
    rw [hw, Pi.smul_apply', smul_eq_mul]
    have hsupp : (fun u : ℂ ↦ (· - u) ^ divisor F V u).mulSupport ⊆ S := by
      intro u hu
      rw [Finset.mem_coe, hS_iff]
      change u ∈ Function.support (divisor F V : ℂ → ℤ)
      rwa [← Function.FactorizedRational.mulSupport]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_apply]
    congr 1
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have haV : a ∈ V := (divisor F V).supportWithinDomain ((hS_iff a).mp ha)
    simp only [Pi.pow_apply, hD_eq a haV]
  have hH_nf : MeromorphicNFAt H z := by
    let D' : ℂ → ℤ := fun a ↦ if a ∈ S then divisor f G a else 0
    have hH_eq : H = (∏ᶠ a, (· - a) ^ D' a) * g := by
      ext w
      have hsupp' : (fun a : ℂ ↦ (· - a) ^ D' a).mulSupport ⊆ S := by
        intro a ha
        by_contra hna
        simp [Function.mem_mulSupport, D'] at ha
        exact hna (by tauto)
      rw [Pi.mul_apply, finprod_eq_prod_of_mulSupport_subset _ hsupp', Finset.prod_apply]
      dsimp only [H]
      congr 1
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      simp [D', ha]
    rw [hH_eq]
    exact (meromorphicNFAt_mul_iff_left (hg_an z hz) (hg_ne ⟨z, hz⟩)).mpr
      (Function.FactorizedRational.meromorphicNFOn_univ D' (mem_univ z))
  have hnhdsNE : F =ᶠ[𝓝[≠] z] H := by
    have hV_mem : V ∈ 𝓝 z := hVo.mem_nhds hz
    have hw := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hcod') z hz
    change ∀ᶠ y in 𝓝[≠] z, y ∈ V → F y = H y at hw
    change ∀ᶠ x in 𝓝[≠] z, F x = H x
    rw [eventually_nhdsWithin_iff] at hw ⊢
    filter_upwards [hw, hV_mem] with w hw hwV hne
    exact hw hne hwV
  exact meromorphicNFAt_eq_of_eventuallyEq_nhdsNE (hF_nf (hVG hz)) hH_nf hnhdsNE

/-- Uniform upper bound for `uhpProximityReal f r` on compact intervals `[1, r₀]`. -/
theorem exists_bound_uhpProximityReal_on_Icc {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r₀ : ℝ} (hr₀ : 1 ≤ r₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc 1 r₀, uhpProximityReal f r ≤ M := by
  let M : ℝ := (1 / Real.pi) *
    ∫ t in (1 : ℝ)..r₀, (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) volume 1 r₀ :=
    (intervalIntegrable_posLog_norm_ofReal hG hf 1 r₀).add
      (intervalIntegrable_posLog_norm_neg_ofReal hG hf 1 r₀)
  have hM_nn : 0 ≤ M := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr₀ fun t _ ↦ ?_)
    exact add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  refine ⟨M, hM_nn, fun r hr ↦ ?_⟩
  rw [uhpProximityReal_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi_r : IntervalIntegrable (fun t : ℝ ↦
      (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖))
      volume 1 r := intervalIntegrable_uhpProximityReal hG hf hr.1
  have hint_pos_r : IntervalIntegrable
      (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) volume 1 r :=
    hint_pos.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hr₀]; exact hr))
  calc ∫ t in (1 : ℝ)..r,
        (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)
      ≤ ∫ t in (1 : ℝ)..r, (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) := by
        refine intervalIntegral.integral_mono_on hr.1 hi_r hint_pos_r fun t ht ↦ ?_
        have ht1 : 1 ≤ t := ht.1
        have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
        have hker : 1 / t ^ 2 - 1 / r ^ 2 ≤ 1 := by
          have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
          have hr2 : 0 < r ^ 2 := pow_pos hr_pos 2
          linarith [one_div_le_one_div_of_le zero_lt_one ht2, show (1 : ℝ) / 1 = 1 from one_div_one,
            div_nonneg zero_le_one hr2.le]
        have hnn : 0 ≤ Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖ :=
          add_nonneg Real.posLog_nonneg Real.posLog_nonneg
        nlinarith
    _ ≤ ∫ t in (1 : ℝ)..r₀, (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) := by
        have hint_r_r0 : IntervalIntegrable
            (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) volume r r₀ :=
          hint_pos.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hr₀]; exact hr))
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_pos_r hint_r_r0]
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.2 fun t _ ↦ ?_)
        exact add_nonneg Real.posLog_nonneg Real.posLog_nonneg

private lemma integral_posLog_inv_sub_const_le {r₀ r : ℝ} (hr₁ : 1 ≤ r) (hrr₀ : r ≤ r₀) (a : ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ ≤
        2 * Real.pi * Real.posLog (r₀ + ‖a‖) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr₁
  have hi_inv : IntervalIntegrable
      (fun θ : ℝ ↦ Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹)
      volume 0 (2 * Real.pi) := by
    have hcirc : CircleIntegrable (fun z : ℂ ↦ Real.posLog ‖(z - a)⁻¹‖) 0 r :=
      ((MeromorphicOn.id.sub (MeromorphicOn.const a)).inv).circleIntegrable_posLog_norm
    simpa [CircleIntegrable, circleMap, norm_inv] using hcirc
  have hi_inv_pi : IntervalIntegrable
      (fun θ : ℝ ↦ Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹)
      volume 0 Real.pi :=
    hi_inv.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
  have hi_sin : IntervalIntegrable
      (fun θ : ℝ ↦ Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ)
      volume 0 Real.pi :=
    hi_inv_pi.mul_continuousOn Real.continuousOn_sin
  have h1 : ∫ θ in (0 : ℝ)..Real.pi,
        Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le hi_sin hi_inv_pi fun θ _ ↦ ?_
    exact mul_le_of_le_one_right Real.posLog_nonneg (Real.sin_le_one θ)
  have h2 : ∫ θ in (0 : ℝ)..Real.pi,
        Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ := by
    have hi_tail : IntervalIntegrable
        (fun θ : ℝ ↦ Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹)
        volume Real.pi (2 * Real.pi) :=
      hi_inv.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_inv_pi hi_tail]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ Real.posLog_nonneg)
  have h_eq_ca : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ =
      (2 * Real.pi) * circleAverage (fun z : ℂ ↦ Real.posLog ‖z - a‖⁻¹) 0 r := by
    rw [circleAverage_def]
    simp only [circleMap, zero_add, smul_eq_mul]
    have hc : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.posLog ‖(r : ℂ) * Complex.exp (Complex.I * θ) - a‖⁻¹ :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [mul_comm (θ : ℂ) Complex.I]
    rw [hc]
    field_simp [Real.pi_ne_zero]
  have hca_log : circleAverage (fun z : ℂ ↦ Real.log ‖z - a‖) 0 r = Real.log (max r ‖a‖) := by
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr_pos.ne', zero_sub, norm_neg,
      Real.posLog_def, Pi.sup_apply, Pi.zero_apply, inv_mul_eq_div]
    by_cases hle : ‖a‖ ≤ r
    · rw [max_eq_left hle,
        sup_eq_left.mpr (Real.log_nonpos (by positivity) ((div_le_one hr_pos).mpr hle)), add_zero]
    · push Not at hle
      rw [max_eq_right hle.le,
        sup_eq_right.mpr (Real.log_nonneg ((one_le_div hr_pos).mpr hle.le)),
        Real.log_div (by linarith) hr_pos.ne', add_sub_cancel]
  have hca_le : circleAverage (fun z : ℂ ↦ Real.posLog ‖z - a‖⁻¹) 0 r ≤
      Real.posLog (r₀ + ‖a‖) := by
    have hi_pos : CircleIntegrable (fun z : ℂ ↦ Real.posLog ‖z - a‖) 0 r :=
      (MeromorphicOn.id.sub (MeromorphicOn.const a)).circleIntegrable_posLog_norm
    have hi_log : CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - a‖) 0 r :=
      circleIntegrable_log_norm_sub_const r
    have hcongr : circleAverage (fun z : ℂ ↦ Real.posLog ‖z - a‖⁻¹) 0 r =
        circleAverage (fun z : ℂ ↦ Real.posLog ‖z - a‖ - Real.log ‖z - a‖) 0 r := by
      refine circleAverage_congr_sphere fun z _ ↦ ?_
      have hsub := Real.posLog_sub_posLog_inv (x := ‖z - a‖)
      linarith
    rw [hcongr, circleAverage_fun_sub hi_pos hi_log, hca_log]
    have hlog_nn : 0 ≤ Real.log (max r ‖a‖) := Real.log_nonneg (hr₁.trans (le_max_left r ‖a‖))
    have hpos_le : circleAverage (fun z : ℂ ↦ Real.posLog ‖z - a‖) 0 r ≤
        Real.posLog (r₀ + ‖a‖) := by
      refine circleAverage_mono_on_of_le_circle hi_pos fun z hz ↦ ?_
      have hz_norm : ‖z‖ = r := by
        simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr_pos] using hz
      exact Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _))
        ((norm_sub_le z a).trans (by linarith))
    linarith
  calc ∫ θ in (0 : ℝ)..Real.pi,
        Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ
      ≤ (2 * Real.pi) * circleAverage (fun z : ℂ ↦ Real.posLog ‖z - a‖⁻¹) 0 r := by
        linarith [h1, h2, h_eq_ca]
    _ ≤ (2 * Real.pi) * Real.posLog (r₀ + ‖a‖) := by gcongr

/-- Uniform upper bound for `uhpProximityArc f r` on compact intervals `[1, r₀]`. -/
theorem exists_bound_uhpProximityArc_on_Icc {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (hntop : ∀ w ∈ G, meromorphicOrderAt f w ≠ ⊤) {r₀ : ℝ} (hr₀ : 1 ≤ r₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc 1 r₀, uhpProximityArc f r ≤ M := by
  let F := toMeromorphicNFOn f G
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
  obtain ⟨V, S, g, _, hKV, hVG, _, hg_an, _, _, hF_eq⟩ :=
    exists_open_thickening_factorization hGo hG hf hntop r₀
  let K : Set ℂ := Metric.closedBall (0 : ℂ) r₀ ∩ {z : ℂ | 0 ≤ z.im}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r₀).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn ((hg_an.mono hKV).continuousOn)
  let C_0 : ℝ := Real.posLog (max 0 Cg) +
    ∑ a ∈ S.filter (fun a ↦ 0 ≤ divisor f G a),
      ((divisor f G a).toNat : ℝ) * Real.posLog (r₀ + ‖a‖)
  let C_p : ℝ := ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0),
    ((-divisor f G a).toNat : ℝ) * (2 * Real.pi * Real.posLog (r₀ + ‖a‖))
  let M : ℝ := (2 / Real.pi) * (2 * C_0 + C_p)
  have hC0_nn : 0 ≤ C_0 := add_nonneg Real.posLog_nonneg
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
  have hCp_nn : 0 ≤ C_p := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) Real.posLog_nonneg)
  refine ⟨M, mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) hC0_nn) hCp_nn),
    fun r hr ↦ ?_⟩
  rw [← uhpProximityArc_toMeromorphicNFOn hGo hG hf (zero_le_one.trans hr.1), uhpProximityArc_def]
  have h_fac_le : ∀ z ∈ K, z ∉ (S : Set ℂ) →
      Real.posLog ‖F z‖ ≤ C_0 + ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0),
        ((-divisor f G a).toNat : ℝ) * Real.posLog ‖z - a‖⁻¹ := by
    intro z hzK _
    have hz_norm : ‖z‖ ≤ r₀ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK.1
    dsimp only [F]
    rw [hF_eq z (hKV hzK)]
    have h1 : Real.posLog ‖(∏ a ∈ S, (z - a) ^ divisor f G a) * g z‖ ≤
        Real.posLog ‖∏ a ∈ S, (z - a) ^ divisor f G a‖ + Real.posLog ‖g z‖ := by
      simpa [norm_mul] using Real.posLog_mul (x := ‖∏ a ∈ S, (z - a) ^ divisor f G a‖) (y := ‖g z‖)
    have h2 : Real.posLog ‖g z‖ ≤ Real.posLog (max 0 Cg) :=
      Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _))
        ((hCg z hzK).trans (le_max_right _ _))
    have h3 : Real.posLog ‖∏ a ∈ S, (z - a) ^ divisor f G a‖ ≤
        ∑ a ∈ S, Real.posLog ‖(z - a) ^ divisor f G a‖ := by
      rw [norm_prod]
      exact Real.posLog_prod _ _
    have h4 : ∑ a ∈ S, Real.posLog ‖(z - a) ^ divisor f G a‖ ≤
        (∑ a ∈ S.filter (fun a ↦ 0 ≤ divisor f G a),
          ((divisor f G a).toNat : ℝ) * Real.posLog (r₀ + ‖a‖)) +
        ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0),
          ((-divisor f G a).toNat : ℝ) * Real.posLog ‖z - a‖⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun a ↦ 0 ≤ divisor f G a)]
      refine add_le_add (Finset.sum_le_sum fun a ha ↦ ?_) ?_
      · rw [Finset.mem_filter] at ha
        lift divisor f G a to ℕ using ha.2 with n hn
        rw [zpow_natCast, norm_pow, Real.posLog_pow]
        have hza : ‖z - a‖ ≤ r₀ + ‖a‖ := (norm_sub_le z a).trans (by linarith)
        exact mul_le_mul_of_nonneg_left
          (Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _)) hza) (Nat.cast_nonneg _)
      · have hflt : S.filter (fun a ↦ ¬ 0 ≤ divisor f G a) =
            S.filter (fun a ↦ divisor f G a < 0) := by
          ext a; simp only [Finset.mem_filter, not_le]
        rw [hflt]
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [Finset.mem_filter] at ha
        have hneg : 0 ≤ -divisor f G a := by omega
        lift -divisor f G a to ℕ using hneg with n hn
        have hd : divisor f G a = -(n : ℤ) := by omega
        rw [hd, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, Real.posLog_pow,
          Int.toNat_natCast]
    linarith [h1, h2, h3, h4]
  let S_exc : Set ℝ :=
    Set.Icc 0 Real.pi ∩ ((fun θ : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' (S : Set ℂ))
  have hS_meas : (volume : Measure ℝ) S_exc = 0 :=
    (countable_preimage_arc S.finite_toSet.countable (zero_lt_one.trans_le hr.1).ne').measure_zero
      (volume : Measure ℝ)
  have hi_F : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi :=
    intervalIntegrable_uhpProximityArc hG (meromorphicNFOn_toMeromorphicNFOn f G).meromorphicOn
      (zero_le_one.trans hr.1)
  have hi_C0 : IntervalIntegrable (fun θ : ℝ ↦ C_0 * Real.sin θ) volume 0 Real.pi :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have hi_p : ∀ a ∈ S.filter (fun a ↦ divisor f G a < 0),
      IntervalIntegrable (fun θ : ℝ ↦ ((-divisor f G a).toNat : ℝ) *
        (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ))
        volume 0 Real.pi := fun a _ ↦ by
    have hcirc : IntervalIntegrable
        (fun θ : ℝ ↦ Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹)
        volume 0 Real.pi := by
      have hc : CircleIntegrable (fun z : ℂ ↦ Real.posLog ‖(z - a)⁻¹‖) 0 r :=
        ((MeromorphicOn.id.sub (MeromorphicOn.const a)).inv).circleIntegrable_posLog_norm
      have hc' : IntervalIntegrable
          (fun θ : ℝ ↦ Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹)
          volume 0 (2 * Real.pi) := by
        simpa [CircleIntegrable, circleMap, norm_inv] using hc
      exact hc'.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
    exact (hcirc.mul_continuousOn Real.continuousOn_sin).const_mul _
  have hi_sum : IntervalIntegrable (fun θ : ℝ ↦
      ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0), ((-divisor f G a).toNat : ℝ) *
        (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ))
      volume 0 Real.pi := by
    have hfn : (∑ a ∈ S.filter (fun a ↦ divisor f G a < 0), fun θ : ℝ ↦
        ((-divisor f G a).toNat : ℝ) *
          (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ)) =
        fun θ : ℝ ↦ ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0), ((-divisor f G a).toNat : ℝ) *
          (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ) := by
      ext θ; simp
    exact hfn ▸ IntervalIntegrable.sum _ hi_p
  have hi_rhs : IntervalIntegrable (fun θ : ℝ ↦ C_0 * Real.sin θ +
      ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0), ((-divisor f G a).toNat : ℝ) *
        (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ))
      volume 0 Real.pi :=
    hi_C0.add hi_sum
  have h_int_le : ∫ θ in (0 : ℝ)..Real.pi,
        Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ ≤ 2 * C_0 + C_p := by
    calc ∫ θ in (0 : ℝ)..Real.pi,
          Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ
        ≤ ∫ θ in (0 : ℝ)..Real.pi, (C_0 * Real.sin θ +
            ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0), ((-divisor f G a).toNat : ℝ) *
              (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ)) := by
          refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le hi_F hi_rhs ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS_meas]
            with θ hθ_notMem hθ
          have hθ_icc : θ ∈ Set.Icc 0 Real.pi := hθ
          have hzK : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ K := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_closedBall, dist_zero_right, norm_mul,
                Complex.norm_of_nonneg (zero_le_one.trans hr.1), Complex.norm_exp_ofReal_mul_I,
                mul_one]
              exact hr.2
            · rw [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
                add_zero, Complex.exp_ofReal_mul_I_im]
              exact mul_nonneg (zero_le_one.trans hr.1) (Real.sin_nonneg_of_mem_Icc hθ_icc)
          have hnotS : (r : ℂ) * Complex.exp (θ * Complex.I) ∉ (S : Set ℂ) := fun hs ↦
            hθ_notMem ⟨hθ_icc, hs⟩
          have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ_icc
          have hle := h_fac_le _ hzK hnotS
          calc Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ
              ≤ (C_0 + ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0),
                  ((-divisor f G a).toNat : ℝ) *
                    Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹) * Real.sin θ :=
                mul_le_mul_of_nonneg_right hle hsin_nn
            _ = C_0 * Real.sin θ + ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0),
                  ((-divisor f G a).toNat : ℝ) *
                    (Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ) := by
                rw [add_mul, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∫ θ in (0 : ℝ)..Real.pi, C_0 * Real.sin θ) +
            ∑ a ∈ S.filter (fun a ↦ divisor f G a < 0), ((-divisor f G a).toNat : ℝ) *
              ∫ θ in (0 : ℝ)..Real.pi,
                Real.posLog ‖(r : ℂ) * Complex.exp (θ * Complex.I) - a‖⁻¹ * Real.sin θ := by
          rw [intervalIntegral.integral_add hi_C0 hi_sum, intervalIntegral.integral_finsetSum hi_p]
          congr 1
          refine Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * C_0 + C_p := by
          have hC0_eval : ∫ θ in (0 : ℝ)..Real.pi, C_0 * Real.sin θ = 2 * C_0 := by
            rw [intervalIntegral.integral_const_mul, integral_sin]
            simp only [Real.cos_zero, Real.cos_pi, sub_neg_eq_add]
            ring
          rw [hC0_eval]
          refine add_le_add_right (Finset.sum_le_sum fun a _ ↦ ?_) _
          exact mul_le_mul_of_nonneg_left (integral_posLog_inv_sub_const_le hr.1 hr.2 a)
            (Nat.cast_nonneg _)
  have hpi_le : 2 / (Real.pi * r) ≤ 2 / Real.pi := by
    have hpr_pos : 0 < Real.pi * r := mul_pos Real.pi_pos (zero_lt_one.trans_le hr.1)
    have hr_ge : Real.pi ≤ Real.pi * r := le_mul_of_one_le_right Real.pi_pos.le hr.1
    exact div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hr_ge
  have h_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ hθ ↦
      mul_nonneg Real.posLog_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  calc (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ
      ≤ (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ :=
        mul_le_mul_of_nonneg_right hpi_le h_nn
    _ ≤ (2 / Real.pi) * (2 * C_0 + C_p) :=
        mul_le_mul_of_nonneg_left h_int_le (by positivity)

end SetupAndSmallRadii

/-! ### Section 2: Polar Averages, Carleman Combinations, and Radial-Laplacian ODE -/

section PolarLaplacianODE

/-- Weighted real-axis average
`(1 / π) * ∫ t in a..r, (t⁻² - r⁻²) * (u(t) + u(-t))` for `u : ℂ → ℝ`. -/
noncomputable def uhpRealAvg (u : ℂ → ℝ) (a r : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t in a..r, (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ))

/-- Definitional formula for `ValueDistribution.uhpRealAvg`. -/
theorem uhpRealAvg_def (u : ℂ → ℝ) (a r : ℝ) :
    uhpRealAvg u a r =
      (1 / Real.pi) * ∫ t in a..r, (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ)) := by
  rw [uhpRealAvg]

/-- Sine-weighted semicircular average
`(2 / (π r)) * ∫ θ in 0..π, u(r e^{iθ}) sin θ` for `u : ℂ → ℝ`. -/
noncomputable def uhpArcAvg (u : ℂ → ℝ) (r : ℝ) : ℝ :=
  (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
    u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ

/-- Definitional formula for `ValueDistribution.uhpArcAvg`. -/
theorem uhpArcAvg_def (u : ℂ → ℝ) (r : ℝ) :
    uhpArcAvg u r =
      (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
        u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ := by
  rw [uhpArcAvg]

/-- Carleman half-annulus boundary combination `uhpRealAvg u a r + uhpArcAvg u r`. -/
noncomputable def uhpCarlemanComb (u : ℂ → ℝ) (a r : ℝ) : ℝ :=
  uhpRealAvg u a r + uhpArcAvg u r

/-- Definitional formula for `ValueDistribution.uhpCarlemanComb`. -/
theorem uhpCarlemanComb_def (u : ℂ → ℝ) (a r : ℝ) :
    uhpCarlemanComb u a r = uhpRealAvg u a r + uhpArcAvg u r := by
  rw [uhpCarlemanComb]

/-- Polar point `(r : ℂ) * exp (θ * I)` in the complex plane. -/
noncomputable def uhpPolarPt (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (θ * Complex.I)

/-- Definitional formula for `ValueDistribution.uhpPolarPt`. -/
theorem uhpPolarPt_def (r θ : ℝ) :
    uhpPolarPt r θ = (r : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [uhpPolarPt]

/-- At `θ = 0`, `uhpPolarPt r 0 = r`. -/
@[simp]
theorem uhpPolarPt_zero (r : ℝ) : uhpPolarPt r 0 = (r : ℂ) := by
  simp [uhpPolarPt_def]

/-- At `θ = π`, `uhpPolarPt r π = -r`. -/
@[simp]
theorem uhpPolarPt_pi (r : ℝ) : uhpPolarPt r Real.pi = ((-r : ℝ) : ℂ) := by
  simp [uhpPolarPt_def, Complex.exp_pi_mul_I]

/-- For `0 ≤ r` and `θ ∈ [0, π]`, `uhpPolarPt r θ` lies in the closed upper half-plane. -/
theorem uhpPolarPt_im_nonneg {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 ≤ (uhpPolarPt r θ).im := by
  rw [uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hθ)

/-- For `0 ≤ r`, `‖uhpPolarPt r θ‖ = r`. -/
theorem norm_uhpPolarPt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖uhpPolarPt r θ‖ = r := by
  rw [uhpPolarPt_def, norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Sine-weighted semicircular integral of `(1 / 2) * Δ u`:
`∫ θ in 0..π, (1 / 2) * Δ u (r e^{iθ}) * sin θ`. -/
noncomputable def uhpLapArc (u : ℂ → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * Δ u (uhpPolarPt s θ) * Real.sin θ

/-- Definitional formula for `ValueDistribution.uhpLapArc`. -/
theorem uhpLapArc_def (u : ℂ → ℝ) (s : ℝ) :
    uhpLapArc u s =
      ∫ θ in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * Δ u (uhpPolarPt s θ) * Real.sin θ := by
  rw [uhpLapArc]

/-- At identical endpoints, `uhpRealAvg u r r = 0`. -/
@[simp]
theorem uhpRealAvg_same (u : ℂ → ℝ) (r : ℝ) : uhpRealAvg u r r = 0 := by
  simp [uhpRealAvg_def]

/-- Scaling `uhpRealAvg` by a real constant. -/
theorem uhpRealAvg_const_mul (c : ℝ) (u : ℂ → ℝ) (a r : ℝ) :
    uhpRealAvg (fun z ↦ c * u z) a r = c * uhpRealAvg u a r := by
  rw [uhpRealAvg_def, uhpRealAvg_def, show (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (c * u (t : ℂ) + c * u ((-t : ℝ) : ℂ))) = fun t : ℝ ↦ c * ((1 / t ^ 2 - 1 / r ^ 2) *
      (u (t : ℂ) + u ((-t : ℝ) : ℂ))) from funext fun t ↦ by ring,
    intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `uhpRealAvg` under interval integrability. -/
theorem uhpRealAvg_add {u v : ℂ → ℝ} {a r : ℝ}
    (hu : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ))) volume a r)
    (hv : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (v (t : ℂ) + v ((-t : ℝ) : ℂ))) volume a r) :
    uhpRealAvg (fun z ↦ u z + v z) a r = uhpRealAvg u a r + uhpRealAvg v a r := by
  rw [uhpRealAvg_def, uhpRealAvg_def, uhpRealAvg_def, show (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      ((u (t : ℂ) + v (t : ℂ)) + (u ((-t : ℝ) : ℂ) + v ((-t : ℝ) : ℂ)))) = fun t : ℝ ↦
      (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ)) +
        (1 / t ^ 2 - 1 / r ^ 2) * (v (t : ℂ) + v ((-t : ℝ) : ℂ)) from funext fun t ↦ by ring,
    intervalIntegral.integral_add hu hv, mul_add]

/-- Subtractivity of `uhpRealAvg` under interval integrability. -/
theorem uhpRealAvg_sub {u v : ℂ → ℝ} {a r : ℝ}
    (hu : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ))) volume a r)
    (hv : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (v (t : ℂ) + v ((-t : ℝ) : ℂ))) volume a r) :
    uhpRealAvg (fun z ↦ u z - v z) a r = uhpRealAvg u a r - uhpRealAvg v a r := by
  rw [uhpRealAvg_def, uhpRealAvg_def, uhpRealAvg_def, show (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      ((u (t : ℂ) - v (t : ℂ)) + (u ((-t : ℝ) : ℂ) - v ((-t : ℝ) : ℂ)))) = fun t : ℝ ↦
      (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ)) -
        (1 / t ^ 2 - 1 / r ^ 2) * (v (t : ℂ) + v ((-t : ℝ) : ℂ)) from funext fun t ↦ by ring,
    intervalIntegral.integral_sub hu hv, mul_sub]

/-- Finite-sum linearity of `uhpRealAvg` under interval integrability. -/
theorem uhpRealAvg_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℝ) {a r : ℝ}
    (hu : ∀ i ∈ s, IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u i (t : ℂ) + u i ((-t : ℝ) : ℂ))) volume a r) :
    uhpRealAvg (fun z ↦ ∑ i ∈ s, u i z) a r = ∑ i ∈ s, uhpRealAvg (u i) a r := by
  simp only [uhpRealAvg_def, ← Finset.sum_add_distrib]
  rw [intervalIntegral.integral_congr fun t _ ↦ Finset.mul_sum _ _ _,
    intervalIntegral.integral_finsetSum hu, Finset.mul_sum]

/-- At radius `r = 0`, `uhpArcAvg u 0 = 0`. -/
@[simp]
theorem uhpArcAvg_zero_radius (u : ℂ → ℝ) : uhpArcAvg u 0 = 0 := by
  simp [uhpArcAvg_def]

/-- Evaluation of `uhpArcAvg` on a constant function. -/
theorem uhpArcAvg_const (c r : ℝ) : uhpArcAvg (fun _ ↦ c) r = (4 / (Real.pi * r)) * c := by
  rw [uhpArcAvg_def, intervalIntegral.integral_const_mul, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi, sub_neg_eq_add]; ring

/-- Scaling `uhpArcAvg` by a real constant. -/
theorem uhpArcAvg_const_mul (c : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    uhpArcAvg (fun z ↦ c * u z) r = c * uhpArcAvg u r := by
  rw [uhpArcAvg_def, uhpArcAvg_def, show (fun θ : ℝ ↦ c *
      u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) = fun θ : ℝ ↦
      c * (u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) from funext fun θ ↦ by ring,
    intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `uhpArcAvg` under interval integrability. -/
theorem uhpArcAvg_add {u v : ℂ → ℝ} {r : ℝ}
    (hu : IntervalIntegrable
      (fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi)
    (hv : IntervalIntegrable
      (fun θ : ℝ ↦ v ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi) :
    uhpArcAvg (fun z ↦ u z + v z) r = uhpArcAvg u r + uhpArcAvg v r := by
  rw [uhpArcAvg_def, uhpArcAvg_def, uhpArcAvg_def, show (fun θ : ℝ ↦
      (u ((r : ℂ) * Complex.exp (θ * Complex.I)) + v ((r : ℂ) * Complex.exp (θ * Complex.I))) *
        Real.sin θ) = fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ +
      v ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ from funext fun θ ↦ by ring,
    intervalIntegral.integral_add hu hv, mul_add]

/-- Subtractivity of `uhpArcAvg` under interval integrability. -/
theorem uhpArcAvg_sub {u v : ℂ → ℝ} {r : ℝ}
    (hu : IntervalIntegrable
      (fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi)
    (hv : IntervalIntegrable
      (fun θ : ℝ ↦ v ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi) :
    uhpArcAvg (fun z ↦ u z - v z) r = uhpArcAvg u r - uhpArcAvg v r := by
  rw [uhpArcAvg_def, uhpArcAvg_def, uhpArcAvg_def, show (fun θ : ℝ ↦
      (u ((r : ℂ) * Complex.exp (θ * Complex.I)) - v ((r : ℂ) * Complex.exp (θ * Complex.I))) *
        Real.sin θ) = fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ -
      v ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ from funext fun θ ↦ by ring,
    intervalIntegral.integral_sub hu hv, mul_sub]

/-- Finite-sum linearity of `uhpArcAvg` under interval integrability. -/
theorem uhpArcAvg_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℝ) {r : ℝ}
    (hu : ∀ i ∈ s, IntervalIntegrable
      (fun θ : ℝ ↦ u i ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi) :
    uhpArcAvg (fun z ↦ ∑ i ∈ s, u i z) r = ∑ i ∈ s, uhpArcAvg (u i) r := by
  simp only [uhpArcAvg_def]
  rw [intervalIntegral.integral_congr fun θ _ ↦ Finset.sum_mul _ _ _,
    intervalIntegral.integral_finsetSum hu, Finset.mul_sum]

/-- At `a = r`, `uhpCarlemanComb u r r = uhpArcAvg u r`. -/
@[simp]
theorem uhpCarlemanComb_same (u : ℂ → ℝ) (r : ℝ) : uhpCarlemanComb u r r = uhpArcAvg u r := by
  simp [uhpCarlemanComb_def]

/-- Scaling `uhpCarlemanComb` by a real constant. -/
theorem uhpCarlemanComb_const_mul (c : ℝ) (u : ℂ → ℝ) (a r : ℝ) :
    uhpCarlemanComb (fun z ↦ c * u z) a r = c * uhpCarlemanComb u a r := by
  rw [uhpCarlemanComb_def, uhpRealAvg_const_mul, uhpArcAvg_const_mul, uhpCarlemanComb_def]; ring

/-- Additivity of `uhpCarlemanComb` under interval integrability. -/
theorem uhpCarlemanComb_add {u v : ℂ → ℝ} {a r : ℝ}
    (hu_r : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ))) volume a r)
    (hv_r : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (v (t : ℂ) + v ((-t : ℝ) : ℂ))) volume a r)
    (hu_a : IntervalIntegrable
      (fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi)
    (hv_a : IntervalIntegrable
      (fun θ : ℝ ↦ v ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi) :
    uhpCarlemanComb (fun z ↦ u z + v z) a r = uhpCarlemanComb u a r + uhpCarlemanComb v a r := by
  rw [uhpCarlemanComb_def, uhpRealAvg_add hu_r hv_r, uhpArcAvg_add hu_a hv_a,
    uhpCarlemanComb_def, uhpCarlemanComb_def]; ring

/-- Subtractivity of `uhpCarlemanComb` under interval integrability. -/
theorem uhpCarlemanComb_sub {u v : ℂ → ℝ} {a r : ℝ}
    (hu_r : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u (t : ℂ) + u ((-t : ℝ) : ℂ))) volume a r)
    (hv_r : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (v (t : ℂ) + v ((-t : ℝ) : ℂ))) volume a r)
    (hu_a : IntervalIntegrable
      (fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi)
    (hv_a : IntervalIntegrable
      (fun θ : ℝ ↦ v ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi) :
    uhpCarlemanComb (fun z ↦ u z - v z) a r = uhpCarlemanComb u a r - uhpCarlemanComb v a r := by
  rw [uhpCarlemanComb_def, uhpRealAvg_sub hu_r hv_r, uhpArcAvg_sub hu_a hv_a,
    uhpCarlemanComb_def, uhpCarlemanComb_def]; ring

/-- Finite-sum linearity of `uhpCarlemanComb` under interval integrability. -/
theorem uhpCarlemanComb_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℝ) {a r : ℝ}
    (hu_r : ∀ i ∈ s, IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u i (t : ℂ) + u i ((-t : ℝ) : ℂ))) volume a r)
    (hu_a : ∀ i ∈ s, IntervalIntegrable
      (fun θ : ℝ ↦ u i ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi) :
    uhpCarlemanComb (fun z ↦ ∑ i ∈ s, u i z) a r = ∑ i ∈ s, uhpCarlemanComb (u i) a r := by
  rw [uhpCarlemanComb_def, uhpRealAvg_sum s u hu_r, uhpArcAvg_sum s u hu_a,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uhpCarlemanComb_def]

/-- If `u` is harmonic on a neighborhood of `{uhpPolarPt s θ | θ ∈ [0, π]}`, then
`uhpLapArc u s = 0`. -/
theorem uhpLapArc_eq_zero_of_harmonicOnNhd {u : ℂ → ℝ} {W : Set ℂ}
    (hu : HarmonicOnNhd u W) {s : ℝ}
    (hW : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W) :
    uhpLapArc u s = 0 := by
  rw [uhpLapArc_def, intervalIntegral.integral_congr fun θ hθ ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  simp [(hu _ (hW θ hθ)).2.eq_of_nhds]

private noncomputable def uhpEr (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I)

private noncomputable def uhpEθ (θ : ℝ) : ℂ :=
  Complex.I * Complex.exp (θ * Complex.I)

private lemma hasDerivAt_uhpPolarPt_radius (r θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ uhpPolarPt s θ) (uhpEr θ) r := by
  have h : (fun s : ℝ ↦ uhpPolarPt s θ) = fun s : ℝ ↦ (s : ℂ) * uhpEr θ := by
    ext s; exact uhpPolarPt_def s θ
  rw [h]
  simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (uhpEr θ)

private lemma hasDerivAt_uhpPolarPt_angle (r θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ uhpPolarPt r φ) (r • uhpEθ θ) θ := by
  have h1 : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have hfun : (fun φ : ℝ ↦ uhpPolarPt r φ) =
      fun φ : ℝ ↦ (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    ext φ; exact uhpPolarPt_def r φ
  rw [hfun]
  refine (h1.cexp.const_mul (r : ℂ)).congr_deriv ?_
  simp only [uhpEθ, Complex.real_smul]; ring

private lemma hasDerivAt_uhpEθ (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ uhpEθ φ) (-uhpEr θ) θ := by
  have h1 : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  refine (h1.cexp.const_mul Complex.I).congr_deriv ?_
  simp only [uhpEr]
  calc Complex.I * (Complex.exp (↑θ * Complex.I) * Complex.I)
      = (Complex.I * Complex.I) * Complex.exp (↑θ * Complex.I) := by ring
    _ = -Complex.exp (↑θ * Complex.I) := by rw [Complex.I_mul_I, neg_one_mul]

private lemma continuous_uhpPolarPt : Continuous (fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    ext p; exact uhpPolarPt_def p.1 p.2
  rw [h]
  fun_prop

private lemma contDiff_uhpPolarPt : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    ext p; exact uhpPolarPt_def p.1 p.2
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

private lemma contDiff_uhpEr : ContDiff ℝ ⊤ uhpEr :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const)

private lemma continuous_uhpEr : Continuous uhpEr := contDiff_uhpEr.continuous

private lemma continuous_uhpEθ : Continuous uhpEθ := by
  change Continuous (fun θ : ℝ ↦ Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
  fun_prop

private lemma laplacian_uhpPolarPt {u : ℂ → ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (uhpPolarPt r θ)) :
    Δ u (uhpPolarPt r θ) =
      fderiv ℝ (fderiv ℝ u) (uhpPolarPt r θ) (uhpEr θ) (uhpEr θ) +
        fderiv ℝ (fderiv ℝ u) (uhpPolarPt r θ) (uhpEθ θ) (uhpEθ θ) := by
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ)
  have he_r : e (r : ℂ) = uhpPolarPt r θ := by
    simp [e, rotation_apply, Circle.coe_exp, uhpPolarPt_def, mul_comm]
  have he_1 : e 1 = uhpEr θ := by
    simp [e, rotation_apply, Circle.coe_exp, uhpEr]
  have he_I : e Complex.I = uhpEθ θ := by
    simp [e, rotation_apply, Circle.coe_exp, uhpEθ, mul_comm]
  have hue : ContDiffAt ℝ 2 (u ∘ e) (r : ℂ) :=
    (he_r.symm ▸ hu).comp (r : ℂ) e.contDiff.contDiffAt
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (u ∘ e)) (r : ℂ) :=
    (hue.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e u) (r : ℂ)
  rw [Function.comp_apply, he_r] at hlap
  rw [← hlap, TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hfd_diff]
  have h_chain (v : ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ e) w v) (r : ℂ) v =
        fderiv ℝ (fderiv ℝ u) (uhpPolarPt r θ) (e v) (e v) := by
    have hfun : (fun w ↦ fderiv ℝ (u ∘ e) w v) = fun w ↦ fderiv ℝ u (e w) (e v) := by
      ext w
      have hcoe : (u ∘ e) = (u ∘ e.toContinuousLinearEquiv) := rfl
      rw [hcoe, e.toContinuousLinearEquiv.comp_right_fderiv]
      simp
    rw [hfun]
    have hu_fd : DifferentiableAt ℝ (fderiv ℝ u) (e (r : ℂ)) :=
      ((he_r.symm ▸ hu).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun w ↦ fderiv ℝ u (e w))
        ((fderiv ℝ (fderiv ℝ u) (e (r : ℂ))).comp (e : ℂ →L[ℝ] ℂ)) (r : ℂ) :=
      hu_fd.hasFDerivAt.comp (r : ℂ) e.toContinuousLinearEquiv.hasFDerivAt
    have happly : HasFDerivAt (fun w ↦ fderiv ℝ u (e w) (e v))
        ((ContinuousLinearMap.apply ℝ ℝ (e v)).comp
          ((fderiv ℝ (fderiv ℝ u) (e (r : ℂ))).comp (e : ℂ →L[ℝ] ℂ))) (r : ℂ) :=
      (ContinuousLinearMap.apply ℝ ℝ (e v)).hasFDerivAt.comp (r : ℂ) hcomp
    rw [happly.fderiv]
    simp [he_r]
  rw [h_chain 1, h_chain Complex.I, he_1, he_I]

private lemma hasDerivAt_uhpRealAvg {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : ContinuousOn u W) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hW : ∀ s ∈ Set.Icc r₀ r, (s : ℂ) ∈ W ∧ ((-s : ℝ) : ℂ) ∈ W) :
    ∃ J : Set ℝ, IsOpen J ∧ Set.Icc r₀ r ⊆ J ∧
      (∀ s ∈ J,
        HasDerivAt (uhpRealAvg u r₀)
          ((2 / (Real.pi * s ^ 3)) * ∫ t in r₀..s, (u (t : ℂ) + u ((-t : ℝ) : ℂ))) s ∧
        HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * ∫ t in r₀..x, (u (t : ℂ) + u ((-t : ℝ) : ℂ)))
          ((2 / Real.pi) * (u (s : ℂ) + u ((-s : ℝ) : ℂ))) s) := by
  let g : ℝ → ℝ := fun t ↦ u (t : ℂ) + u ((-t : ℝ) : ℂ)
  let I₀ : Set ℝ := {t : ℝ | 0 < t ∧ (t : ℂ) ∈ W ∧ ((-t : ℝ) : ℂ) ∈ W}
  have hI₀_open : IsOpen I₀ :=
    isOpen_Ioi.inter ((hWo.preimage Complex.continuous_ofReal).inter
      (hWo.preimage (Complex.continuous_ofReal.comp continuous_neg)))
  obtain ⟨δ, _, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hI₀_open
    fun t ht ↦ ⟨hr₀.trans_le ht.1, (hW t ht).1, (hW t ht).2⟩
  let J : Set ℝ := Set.Ioo (r₀ - δ) (r + δ)
  have hIcc_J : Set.Icc r₀ r ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ_sub : J ⊆ I₀ := by
    refine Set.Subset.trans (fun t ht ↦ ?_) hthick
    rw [Metric.mem_thickening_iff]
    rcases le_total t r₀ with htr₀ | hr₀t
    · refine ⟨r₀, ⟨le_rfl, hr⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htr₀)]; linarith [ht.1]
    · rcases le_total t r with htr | hrt
      · exact ⟨t, ⟨hr₀t, htr⟩, by simpa⟩
      · refine ⟨r, ⟨hr, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt)]; linarith [ht.2]
  have hg_cont : ContinuousOn g J :=
    (hu.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ (hJ_sub ht).2.1).add
      (hu.comp (Complex.continuous_ofReal.comp continuous_neg).continuousOn
        fun t ht ↦ (hJ_sub ht).2.2)
  have hg2_cont : ContinuousOn (fun t : ℝ ↦ g t / t ^ 2) J :=
    hg_cont.div (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 (hJ_sub ht).1.ne'
  refine ⟨J, isOpen_Ioo, hIcc_J, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := (hJ_sub hs).1
  have huIcc : Set.uIcc r₀ s ⊆ J :=
    Set.ordConnected_Ioo.uIcc_subset (hIcc_J ⟨le_rfl, hr⟩) hs
  have hcont_g : ContinuousAt g s :=
    (hg_cont.continuousWithinAt hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  have hcont_g2 : ContinuousAt (fun t : ℝ ↦ g t / t ^ 2) s :=
    (hg2_cont.continuousWithinAt hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  have hd_g := intervalIntegral.integral_hasDerivAt_right
    (hg_cont.mono huIcc).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs) hcont_g
  have hd_g2 := intervalIntegral.integral_hasDerivAt_right
    (hg2_cont.mono huIcc).intervalIntegrable
    (hg2_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs) hcont_g2
  have hd_inv2 : HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-2 / s ^ 3) s := by
    have hi := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs_pos.ne')
    simp_rw [← one_div] at hi
    exact hi.congr_deriv (by field_simp [hs_pos.ne']; ring)
  have hd_prod : HasDerivAt (fun x : ℝ ↦ (1 / x ^ 2) * ∫ t in r₀..x, g t)
      ((-2 / s ^ 3) * (∫ t in r₀..s, g t) + (1 / s ^ 2) * g s) s :=
    hd_inv2.fun_mul hd_g
  have hd_comb : HasDerivAt (fun x : ℝ ↦ (1 / Real.pi) *
      ((∫ t in r₀..x, g t / t ^ 2) - (1 / x ^ 2) * ∫ t in r₀..x, g t))
      ((2 / (Real.pi * s ^ 3)) * ∫ t in r₀..s, g t) s :=
    ((hd_g2.fun_sub hd_prod).const_mul (1 / Real.pi)).congr_deriv
      (by field_simp [Real.pi_ne_zero, hs_pos.ne']; ring)
  have h_eq : uhpRealAvg u r₀ =ᶠ[𝓝 s] fun x : ℝ ↦ (1 / Real.pi) *
      ((∫ t in r₀..x, g t / t ^ 2) - (1 / x ^ 2) * ∫ t in r₀..x, g t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    have hx_sub := Set.ordConnected_Ioo.uIcc_subset (hIcc_J ⟨le_rfl, hr⟩) hx
    have hsplit : (fun t : ℝ ↦ (1 / t ^ 2 - 1 / x ^ 2) * g t) =
        fun t : ℝ ↦ g t / t ^ 2 - (1 / x ^ 2) * g t := by ext t; ring
    rw [uhpRealAvg_def, show (fun t : ℝ ↦ (1 / t ^ 2 - 1 / x ^ 2) *
          (u (t : ℂ) + u ((-t : ℝ) : ℂ))) =
        fun t : ℝ ↦ g t / t ^ 2 - (1 / x ^ 2) * g t from hsplit,
      intervalIntegral.integral_sub (hg2_cont.mono hx_sub).intervalIntegrable
        ((hg_cont.mono hx_sub).intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul]
  exact ⟨hd_comb.congr_of_eventuallyEq h_eq, hd_g.const_mul (2 / Real.pi)⟩

private lemma fderiv_prod_fst_one_zero_eq_deriv {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) {r θ : ℝ} (hrθ : (r, θ) ∈ U)
    {d : ℝ} (hd : HasDerivAt (fun s : ℝ ↦ G (s, θ)) d r) :
    fderiv ℝ G (r, θ) (1, 0) = d := by
  have hG_diff : DifferentiableAt ℝ G (r, θ) :=
    (hG.differentiableOn one_ne_zero (r, θ) hrθ).differentiableAt (hU.mem_nhds hrθ)
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (s, θ)) (fderiv ℝ G (r, θ) (1, 0)) r :=
    hG_diff.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))
  exact (hd.unique hcomp).symm

private noncomputable def uhpArcSin (u : ℂ → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, u (uhpPolarPt s θ) * Real.sin θ

private noncomputable def uhpArcSinDr (u : ℂ → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, fderiv ℝ u (uhpPolarPt s θ) (uhpEr θ) * Real.sin θ

private noncomputable def uhpArcSinDr2 (u : ℂ → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEr θ) (uhpEr θ) * Real.sin θ

private lemma hasDerivAt_uhpArcAvg_pieces {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : ContDiffOn ℝ 2 u W) {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hW : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W)
    {s : ℝ} (hs : s ∈ Set.Icc r₀ r) :
    HasDerivAt (uhpArcSin u) (uhpArcSinDr u s) s ∧
      HasDerivAt (uhpArcSinDr u) (uhpArcSinDr2 u s) s ∧
      HasDerivAt (uhpArcAvg u)
        ((2 / Real.pi) * (uhpArcSinDr u s / s - uhpArcSin u s / s ^ 2)) s := by
  let Ω : Set (ℝ × ℝ) := ((fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) ⁻¹' W) ∩ (Set.Ioi 0 ×ˢ Set.univ)
  have hΩ_open : IsOpen Ω :=
    (hWo.preimage continuous_uhpPolarPt).inter (isOpen_Ioi.prod isOpen_univ)
  have hΩ_sub : ∀ x ∈ Set.Icc r₀ r, {x} ×ˢ Set.uIcc (0 : ℝ) Real.pi ⊆ Ω := by
    intro x hx p hp
    rw [Set.mem_prod, Set.mem_singleton_iff, Set.uIcc_of_le Real.pi_pos.le] at hp
    exact ⟨by simpa [hp.1] using hW x hx p.2 hp.2, ⟨hr₀.trans_le (hp.1 ▸ hx.1), Set.mem_univ _⟩⟩
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ u (uhpPolarPt p.1 p.2) * Real.sin p.2
  have hG₁_cd : ContDiffOn ℝ 1 G₁ Ω :=
    ((hu.comp ((contDiff_uhpPolarPt.contDiffOn (s := Ω)).of_le le_top)
      fun p (hp : p ∈ Ω) ↦ hp.1).of_le (by norm_num)).mul
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hU_deriv : HasDerivAt (uhpArcSin u) (uhpArcSinDr u s) s := by
    refine (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hΩ_open hG₁_cd
      (hΩ_sub s hs)).2.congr_deriv (intervalIntegral.integral_congr fun θ hθ ↦ ?_)
    have hmem : (s, θ) ∈ Ω := hΩ_sub s hs ⟨rfl, hθ⟩
    have hu_diff : DifferentiableAt ℝ u (uhpPolarPt s θ) :=
      (hu.differentiableOn (by norm_num) _ hmem.1).differentiableAt (hWo.mem_nhds hmem.1)
    have hd : HasDerivAt (fun x : ℝ ↦ G₁ (x, θ))
        (fderiv ℝ u (uhpPolarPt s θ) (uhpEr θ) * Real.sin θ) s := by
      have h1 := (hu_diff.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_uhpPolarPt_radius s θ)).fun_mul (hasDerivAt_const s (Real.sin θ))
      simpa [G₁] using h1
    exact fderiv_prod_fst_one_zero_eq_deriv hΩ_open hG₁_cd hmem hd
  let D : ℂ → ℂ →L[ℝ] ℝ := fderiv ℝ u
  have hD_cd : ContDiffOn ℝ 1 D W := hu.fderiv_of_isOpen hWo le_rfl
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ D (uhpPolarPt p.1 p.2) (uhpEr p.2) * Real.sin p.2
  have hG₂_cd : ContDiffOn ℝ 1 G₂ Ω :=
    (((hD_cd.comp ((contDiff_uhpPolarPt.contDiffOn (s := Ω)).of_le le_top)
      fun p (hp : p ∈ Ω) ↦ hp.1).clm_apply
      (((contDiff_uhpEr.comp contDiff_snd).contDiffOn (s := Ω)).of_le le_top)).mul
      ((Real.contDiff_sin.comp contDiff_snd).contDiffOn.of_le le_top))
  have hU₁_deriv : HasDerivAt (uhpArcSinDr u) (uhpArcSinDr2 u s) s := by
    refine (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hΩ_open hG₂_cd
      (hΩ_sub s hs)).2.congr_deriv (intervalIntegral.integral_congr fun θ hθ ↦ ?_)
    have hmem : (s, θ) ∈ Ω := hΩ_sub s hs ⟨rfl, hθ⟩
    have hD_diff : DifferentiableAt ℝ D (uhpPolarPt s θ) :=
      (hD_cd.differentiableOn one_ne_zero _ hmem.1).differentiableAt (hWo.mem_nhds hmem.1)
    have hd : HasDerivAt (fun x : ℝ ↦ G₂ (x, θ))
        (fderiv ℝ D (uhpPolarPt s θ) (uhpEr θ) (uhpEr θ) * Real.sin θ) s := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (uhpEr θ)).hasFDerivAt.comp_hasDerivAt s
        (hD_diff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_uhpPolarPt_radius s θ))).fun_mul
          (hasDerivAt_const s (Real.sin θ))
      simpa [G₂] using h1
    exact fderiv_prod_fst_one_zero_eq_deriv hΩ_open hG₂_cd hmem hd
  have hs_pos : 0 < s := hr₀.trans_le hs.1
  have hd_arc : HasDerivAt (uhpArcAvg u)
      ((2 / Real.pi) * (uhpArcSinDr u s / s - uhpArcSin u s / s ^ 2)) s := by
    have hfun : uhpArcAvg u = fun x : ℝ ↦ (2 / Real.pi) * (uhpArcSin u x / x) := by
      ext x; simp only [uhpArcAvg_def, uhpArcSin, uhpPolarPt_def]; ring
    rw [hfun]
    refine ((hU_deriv.fun_div (hasDerivAt_id s) hs_pos.ne').const_mul
      (2 / Real.pi)).congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hs_pos.ne', Real.pi_ne_zero]
  exact ⟨hU_deriv, hU₁_deriv, hd_arc⟩

/-- If `u` is `C^2` on an open neighborhood `W` of `{uhpPolarPt r₀ θ | θ ∈ [0, π]}` with
`0 < r₀`, then `uhpArcAvg u` is differentiable at `r₀`. -/
theorem differentiableAt_uhpArcAvg_of_contDiffOn {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : ContDiffOn ℝ 2 u W) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hW : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt r₀ θ ∈ W) :
    DifferentiableAt ℝ (uhpArcAvg u) r₀ :=
  (hasDerivAt_uhpArcAvg_pieces hWo hu hr₀ (fun _ hs θ hθ ↦ by
    obtain rfl : _ = r₀ := le_antisymm hs.2 hs.1
    exact hW θ hθ) ⟨le_rfl, le_rfl⟩).2.2.differentiableAt

private lemma continuousOn_polar_hessian {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : ContDiffOn ℝ 2 u W) {s : ℝ}
    (hWs : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W) :
    ContinuousOn (fun θ : ℝ ↦ fderiv ℝ u (uhpPolarPt s θ) (uhpEr θ) * Real.sin θ)
      [[(0 : ℝ), Real.pi]] ∧
    ContinuousOn (fun θ : ℝ ↦
      fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEr θ) (uhpEr θ) * Real.sin θ)
      [[(0 : ℝ), Real.pi]] ∧
    ContinuousOn (fun θ : ℝ ↦
      fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ)
      [[(0 : ℝ), Real.pi]] := by
  rw [uIcc_of_le Real.pi_pos.le]
  have hp : Continuous (fun θ : ℝ ↦ uhpPolarPt s θ) :=
    continuous_uhpPolarPt.comp (continuous_const.prodMk continuous_id)
  have hD_cont := (hu.continuousOn_fderiv_of_isOpen hWo (by norm_num)).comp hp.continuousOn hWs
  have hDD_cont :=
    ((hu.fderiv_of_isOpen hWo le_rfl).continuousOn_fderiv_of_isOpen hWo le_rfl).comp
      hp.continuousOn hWs
  exact ⟨(hD_cont.clm_apply continuous_uhpEr.continuousOn).mul Real.continuousOn_sin,
    ((hDD_cont.clm_apply continuous_uhpEr.continuousOn).clm_apply
      continuous_uhpEr.continuousOn).mul Real.continuousOn_sin,
    ((hDD_cont.clm_apply continuous_uhpEθ.continuousOn).clm_apply
      continuous_uhpEθ.continuousOn).mul Real.continuousOn_sin⟩

private lemma uhpArc_ibp_identity {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : ContDiffOn ℝ 2 u W) {s : ℝ}
    (hWs : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W) :
    s ^ 2 * (∫ θ in (0 : ℝ)..Real.pi,
      fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ) -
        s * uhpArcSinDr u s =
      (u (s : ℂ) + u ((-s : ℝ) : ℂ)) - uhpArcSin u s := by
  let φ : ℝ → ℝ := fun θ ↦ u (uhpPolarPt s θ)
  let φ₁ : ℝ → ℝ := fun θ ↦ fderiv ℝ u (uhpPolarPt s θ) (s • uhpEθ θ)
  let φ₂ : ℝ → ℝ := fun θ ↦
    s ^ 2 * fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) -
      s * fderiv ℝ u (uhpPolarPt s θ) (uhpEr θ)
  have hu_cd : ∀ θ ∈ [[(0 : ℝ), Real.pi]], ContDiffAt ℝ 2 u (uhpPolarPt s θ) := fun θ hθ ↦
    hu.contDiffAt (hWo.mem_nhds (hWs θ (uIcc_of_le Real.pi_pos.le ▸ hθ)))
  have hφ_deriv : ∀ θ ∈ [[(0 : ℝ), Real.pi]], HasDerivAt φ (φ₁ θ) θ := fun θ hθ ↦
    ((hu_cd θ hθ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_uhpPolarPt_angle s θ)
  have hφ₁_deriv : ∀ θ ∈ [[(0 : ℝ), Real.pi]], HasDerivAt φ₁ (φ₂ θ) θ := by
    intro θ hθ
    have hD_diff : DifferentiableAt ℝ (fderiv ℝ u) (uhpPolarPt s θ) :=
      ((hu_cd θ hθ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hv : HasDerivAt (fun α : ℝ ↦ s • uhpEθ α) (s • (-uhpEr θ)) θ :=
      ((hasDerivAt_uhpEθ θ).const_smul s).congr_deriv (by simp)
    have hclm := (hD_diff.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_uhpPolarPt_angle s θ)).clm_apply hv
    refine hclm.congr_deriv ?_
    simp only [φ₂, Function.comp_apply, map_smul, smul_apply, map_neg, smul_eq_mul]; ring
  have hφ_cont : ContinuousOn φ [[(0 : ℝ), Real.pi]] :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨θ, hθ⟩ ↦
      (hφ_deriv θ hθ).continuousAt.comp continuous_subtype_val.continuousAt)
  have hφ₁_cont : ContinuousOn φ₁ [[(0 : ℝ), Real.pi]] :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨θ, hθ⟩ ↦
      (hφ₁_deriv θ hθ).continuousAt.comp continuous_subtype_val.continuousAt)
  obtain ⟨hc_r, _, hc_θ⟩ := continuousOn_polar_hessian hWo hu hWs
  have hp : Continuous (fun θ : ℝ ↦ uhpPolarPt s θ) :=
    continuous_uhpPolarPt.comp (continuous_const.prodMk continuous_id)
  have hD_cont := (hu.continuousOn_fderiv_of_isOpen hWo (by norm_num)).comp hp.continuousOn
    (uIcc_of_le Real.pi_pos.le ▸ hWs)
  have hDD_cont :=
    ((hu.fderiv_of_isOpen hWo le_rfl).continuousOn_fderiv_of_isOpen hWo le_rfl).comp
      hp.continuousOn (uIcc_of_le Real.pi_pos.le ▸ hWs)
  have hφ₂_cont : ContinuousOn φ₂ [[(0 : ℝ), Real.pi]] :=
    (continuousOn_const.mul ((hDD_cont.clm_apply continuous_uhpEθ.continuousOn).clm_apply
      continuous_uhpEθ.continuousOn)).sub
      (continuousOn_const.mul (hD_cont.clm_apply continuous_uhpEr.continuousOn))
  have ibp1 : ∫ θ in (0 : ℝ)..Real.pi, φ₂ θ * Real.sin θ =
      -∫ θ in (0 : ℝ)..Real.pi, φ₁ θ * Real.cos θ := by
    have hsub := intervalIntegral.integral_deriv_mul_eq_sub hφ₁_deriv
      (fun θ _ ↦ Real.hasDerivAt_sin θ) hφ₂_cont.intervalIntegrable
      (Real.continuous_cos.intervalIntegrable _ _)
    rw [Real.sin_pi, Real.sin_zero, mul_zero, mul_zero, sub_zero,
      intervalIntegral.integral_add (hφ₂_cont.fun_mul Real.continuousOn_sin).intervalIntegrable
        (hφ₁_cont.fun_mul Real.continuousOn_cos).intervalIntegrable] at hsub
    linarith
  have ibp2 : ∫ θ in (0 : ℝ)..Real.pi, φ₁ θ * Real.cos θ =
      -(u (s : ℂ) + u ((-s : ℝ) : ℂ)) + uhpArcSin u s := by
    have hsub := intervalIntegral.integral_deriv_mul_eq_sub hφ_deriv
      (fun θ _ ↦ Real.hasDerivAt_cos θ) hφ₁_cont.intervalIntegrable
      (Real.continuous_sin.fun_neg.intervalIntegrable _ _)
    rw [Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one,
      intervalIntegral.integral_add (hφ₁_cont.fun_mul Real.continuousOn_cos).intervalIntegrable
        (hφ_cont.fun_mul Real.continuousOn_sin.fun_neg).intervalIntegrable] at hsub
    have hφ0 : φ 0 = u (s : ℂ) := by simp [φ, uhpPolarPt_zero]
    have hφπ : φ Real.pi = u ((-s : ℝ) : ℂ) := by simp [φ, uhpPolarPt_pi]
    have hneg : ∫ θ in (0 : ℝ)..Real.pi, φ θ * (-Real.sin θ) = -uhpArcSin u s := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]; rfl
    linarith [hsub, hφ0, hφπ, hneg]
  have h1_int : IntervalIntegrable (fun θ : ℝ ↦ s ^ 2 *
      (fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ)) volume 0 Real.pi :=
    (continuousOn_const.mul hc_θ).intervalIntegrable
  have h2_int : IntervalIntegrable (fun θ : ℝ ↦ s *
      (fderiv ℝ u (uhpPolarPt s θ) (uhpEr θ) * Real.sin θ)) volume 0 Real.pi :=
    (continuousOn_const.mul hc_r).intervalIntegrable
  have hfun : (fun θ : ℝ ↦ φ₂ θ * Real.sin θ) = fun θ : ℝ ↦
      s ^ 2 * (fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ) -
      s * (fderiv ℝ u (uhpPolarPt s θ) (uhpEr θ) * Real.sin θ) := by
    ext θ; simp only [φ₂]; ring
  rw [hfun, intervalIntegral.integral_sub h1_int h2_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at ibp1
  change s ^ 2 * (∫ θ in (0 : ℝ)..Real.pi,
      fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ) -
    s * uhpArcSinDr u s = -∫ θ in (0 : ℝ)..Real.pi, φ₁ θ * Real.cos θ at ibp1
  linarith [ibp1, ibp2]

/-- **Polar Green–Carleman identity on a half-annulus**: for a `C^2` function `u` on an open set
`W` containing `{uhpPolarPt s θ | s ∈ [r₀, r], θ ∈ [0, π]}` (`0 < r₀ ≤ r`),
`uhpCarlemanComb u r₀ r` equals `(2 / π) ∫ t in r₀..r, (t⁻¹ - t / r²) * uhpLapArc u t * t` up to
explicit `r₀`-boundary terms. -/
theorem uhpCarlemanComb_sub_eq_ahlforsIntegral {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : ContDiffOn ℝ 2 u W) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hW : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W) :
    uhpCarlemanComb u r₀ r - uhpArcAvg u r₀ -
        ((r₀ ^ 3 * deriv (uhpArcAvg u) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) =
      (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc u t * t := by
  have hW_real : ∀ s ∈ Set.Icc r₀ r, (s : ℂ) ∈ W ∧ ((-s : ℝ) : ℂ) ∈ W := fun s hs ↦
    ⟨uhpPolarPt_zero s ▸ hW s hs 0 ⟨le_rfl, Real.pi_pos.le⟩,
      uhpPolarPt_pi s ▸ hW s hs Real.pi ⟨Real.pi_pos.le, le_rfl⟩⟩
  obtain ⟨_, _, hIcc_J, h_real_deriv⟩ :=
    hasDerivAt_uhpRealAvg hWo hu.continuousOn hr₀ hr hW_real
  have h_arc_all : ∀ s ∈ Set.Icc r₀ r,
      HasDerivAt (uhpArcSin u) (uhpArcSinDr u s) s ∧
        HasDerivAt (uhpArcSinDr u) (uhpArcSinDr2 u s) s ∧
        HasDerivAt (uhpArcAvg u)
          ((2 / Real.pi) * (uhpArcSinDr u s / s - uhpArcSin u s / s ^ 2)) s :=
    fun s hs ↦ hasDerivAt_uhpArcAvg_pieces hWo hu hr₀ hW hs
  let G_r : ℝ → ℝ := fun s ↦ ∫ t in r₀..s, (u (t : ℂ) + u ((-t : ℝ) : ℂ))
  let S : ℝ → ℝ := fun s ↦ (2 / Real.pi) * (G_r s + s ^ 2 * uhpArcSinDr u s - s * uhpArcSin u s)
  have hI_deriv : ∀ s ∈ Set.Icc r₀ r, HasDerivAt (uhpCarlemanComb u r₀) (S s / s ^ 3) s := by
    intro s hs
    have hs_pos : 0 < s := hr₀.trans_le hs.1
    refine ((h_real_deriv s (hIcc_J hs)).1.fun_add (h_arc_all s hs).2.2).congr_deriv ?_
    simp only [S, G_r]; field_simp [Real.pi_ne_zero, hs_pos.ne']; ring
  have hS_deriv : ∀ s ∈ Set.Icc r₀ r,
      HasDerivAt S ((4 / Real.pi) * s ^ 2 * uhpLapArc u s) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * G_r x)
        ((2 / Real.pi) * (u (s : ℂ) + u ((-s : ℝ) : ℂ))) s := (h_real_deriv s (hIcc_J hs)).2
    obtain ⟨hU, hU₁, _⟩ := h_arc_all s hs
    have h_s2U1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * uhpArcSinDr u x)
        (2 * s * uhpArcSinDr u s + s ^ 2 * uhpArcSinDr2 u s) s := by
      refine ((hasDerivAt_pow 2 s).fun_mul hU₁).congr_deriv ?_
      norm_num
    have h_sU : HasDerivAt (fun x : ℝ ↦ x * uhpArcSin u x)
        (1 * uhpArcSin u s + s * uhpArcSinDr u s) s :=
      (hasDerivAt_id s).fun_mul hU
    have h_sum := (h1.fun_add (h_s2U1.const_mul (2 / Real.pi))).fun_sub
      (h_sU.const_mul (2 / Real.pi))
    have hS_eq : S = fun x : ℝ ↦
        (2 / Real.pi) * G_r x + (2 / Real.pi) * (x ^ 2 * uhpArcSinDr u x) -
          (2 / Real.pi) * (x * uhpArcSin u x) := by
      ext x; simp only [S]; ring
    rw [hS_eq]
    refine h_sum.congr_deriv ?_
    have hibp := uhpArc_ibp_identity hWo hu (hW s hs)
    obtain ⟨_, hc_r2, hc_θ2⟩ := continuousOn_polar_hessian hWo hu (hW s hs)
    have h_int_lap : 2 * uhpLapArc u s = uhpArcSinDr2 u s + ∫ θ in (0 : ℝ)..Real.pi,
        fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ := by
      simp only [uhpLapArc_def, uhpArcSinDr2, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hc_r2.intervalIntegrable hc_θ2.intervalIntegrable]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      rw [laplacian_uhpPolarPt (hu.contDiffAt (hWo.mem_nhds (hW s hs θ hθ)))]
      ring
    have h_mul : s ^ 2 * (2 * uhpLapArc u s) =
        s ^ 2 * uhpArcSinDr2 u s + s ^ 2 * ∫ θ in (0 : ℝ)..Real.pi,
          fderiv ℝ (fderiv ℝ u) (uhpPolarPt s θ) (uhpEθ θ) (uhpEθ θ) * Real.sin θ := by
      rw [h_int_lap, mul_add]
    have h_comb : (u (s : ℂ) + u ((-s : ℝ) : ℂ)) +
          (2 * s * uhpArcSinDr u s + s ^ 2 * uhpArcSinDr2 u s) -
          (1 * uhpArcSin u s + s * uhpArcSinDr u s) = 2 * s ^ 2 * uhpLapArc u s := by
      linarith [hibp, h_mul]
    rw [← mul_add, ← mul_sub, h_comb]
    ring
  let w : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (1 / s ^ 2 - 1 / r ^ 2)
  have hw_deriv : ∀ s ∈ [[r₀, r]], HasDerivAt w (-1 / s ^ 3) s := by
    intro s hs
    have hs_pos : 0 < s := hr₀.trans_le (uIcc_of_le hr ▸ hs).1
    have hi := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs_pos.ne')
    simp_rw [← one_div] at hi
    exact ((hi.sub_const (1 / r ^ 2)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by field_simp [hs_pos.ne']; ring)
  have hS_deriv_uIcc : ∀ s ∈ [[r₀, r]],
      HasDerivAt S ((4 / Real.pi) * s ^ 2 * uhpLapArc u s) s :=
    fun s hs ↦ hS_deriv s (uIcc_of_le hr ▸ hs)
  have hΦ_cont : ContinuousOn (uhpLapArc u) (Set.Icc r₀ r) := by
    let F_lap : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * Δ u (uhpPolarPt p.1 p.2) * Real.sin p.2
    have hF_cont : ContinuousOn F_lap (Set.Icc r₀ r ×ˢ Set.Icc 0 Real.pi) :=
      (continuousOn_const.mul
        ((hu.continuousOn_laplacian hWo).comp continuous_uhpPolarPt.continuousOn
          fun p hp ↦ hW p.1 (Set.mem_prod.mp hp).1 p.2 (Set.mem_prod.mp hp).2)).mul
        (Real.continuous_sin.comp continuous_snd).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun s : Set.Icc r₀ r ↦ ∫ θ in (0 : ℝ)..Real.pi, F_lap (s.1, θ)
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ max 0 C) ?_ ?_
      intervalIntegrable_const ?_
    · intro x
      have hx : ContinuousOn (fun θ : ℝ ↦ F_lap (x.1, θ)) [[(0 : ℝ), Real.pi]] := by
        rw [uIcc_of_le Real.pi_pos.le]
        exact hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨x.2, hθ⟩
      exact (hx.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · intro x
      filter_upwards with θ hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      exact (hC (x.1, θ) ⟨x.2, ⟨hθ.1.le, hθ.2⟩⟩).trans (le_max_right _ _)
    · filter_upwards with θ hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      exact hF_cont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun s ↦ ⟨s.2, ⟨hθ.1.le, hθ.2⟩⟩
  have hS'_int : IntervalIntegrable (fun s : ℝ ↦ (4 / Real.pi) * s ^ 2 * uhpLapArc u s)
      volume r₀ r := by
    rw [← uIcc_of_le hr] at hΦ_cont
    exact ((continuousOn_const.mul (continuous_pow 2).continuousOn).mul hΦ_cont).intervalIntegrable
  have hw'_int : IntervalIntegrable (fun s : ℝ ↦ -1 / s ^ 3) volume r₀ r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr]
    exact continuousOn_const.div (continuous_pow 3).continuousOn
      fun s hs ↦ pow_ne_zero 3 (hr₀.trans_le hs.1).ne'
  have hS_cont : ContinuousOn S [[r₀, r]] :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
      (hS_deriv_uIcc s hs).continuousAt.comp continuous_subtype_val.continuousAt)
  have h_ftc : uhpCarlemanComb u r₀ r - uhpCarlemanComb u r₀ r₀ = ∫ s in r₀..r, S s / s ^ 3 := by
    have hI_cont : ContinuousOn (fun s : ℝ ↦ S s / s ^ 3) [[r₀, r]] :=
      hS_cont.div (continuous_pow 3).continuousOn fun s hs ↦
        pow_ne_zero 3 (hr₀.trans_le (uIcc_of_le hr ▸ hs).1).ne'
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hI_deriv s (uIcc_of_le hr ▸ hs)) hI_cont.intervalIntegrable).symm
  have hwr : w r = 0 := by simp [w]
  have hSr0 : S r₀ = r₀ ^ 3 * deriv (uhpArcAvg u) r₀ := by
    rw [(h_arc_all r₀ ⟨le_rfl, hr⟩).2.2.deriv]
    simp only [S, G_r, intervalIntegral.integral_same, zero_add]
    field_simp [Real.pi_ne_zero, hr₀.ne']
  have hI_r0 : uhpCarlemanComb u r₀ r₀ = uhpArcAvg u r₀ := uhpCarlemanComb_same u r₀
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hS_deriv_uIcc hw_deriv hS'_int hw'_int
  have h_add_split : ∫ s in r₀..r,
        ((4 / Real.pi) * s ^ 2 * uhpLapArc u s * w s + S s * (-1 / s ^ 3)) =
      (∫ s in r₀..r, (4 / Real.pi) * s ^ 2 * uhpLapArc u s * w s) - ∫ s in r₀..r, S s / s ^ 3 := by
    have hw_cont : ContinuousOn w [[r₀, r]] := by
      rw [uIcc_of_le hr]
      exact continuousOn_const.mul ((continuousOn_const.div (continuous_pow 2).continuousOn
        fun s (hs : s ∈ Set.Icc r₀ r) ↦ pow_ne_zero 2 (hr₀.trans_le hs.1).ne').sub
        continuousOn_const)
    rw [intervalIntegral.integral_add (hS'_int.mul_continuousOn hw_cont)
      (hw'_int.continuousOn_mul hS_cont)]
    congr 1
    have hneg : (fun s : ℝ ↦ S s * (-1 / s ^ 3)) = fun s : ℝ ↦ -(S s / s ^ 3) := by ext s; ring
    rw [hneg, intervalIntegral.integral_neg]
  have h_rhs_eq : ∫ s in r₀..r, (4 / Real.pi) * s ^ 2 * uhpLapArc u s * w s =
      (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc u t * t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_ne : t ≠ 0 := (hr₀.trans_le (uIcc_of_le hr ▸ ht).1).ne'
    simp only [w]; field_simp [ht_ne, Real.pi_ne_zero]; ring
  have hwr0 : w r₀ = (1 / 2 : ℝ) * (1 / r₀ ^ 2 - 1 / r ^ 2) := rfl
  rw [hwr, mul_zero, zero_sub, hSr0, h_add_split, ← h_ftc, hI_r0, hwr0] at hibp
  linarith [hibp, h_rhs_eq]

/-- Harmonic specialization of `uhpCarlemanComb_sub_eq_ahlforsIntegral`: if `u` is harmonic on an
open neighborhood `W` of `{uhpPolarPt s θ | s ∈ [r₀, r], θ ∈ [0, π]}` (`0 < r₀ ≤ r`), then the
Carleman boundary combination cancels against the `r₀`-boundary terms. -/
theorem uhpCarlemanComb_sub_eq_zero_of_harmonicOnNhd {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : HarmonicOnNhd u W) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hW : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W) :
    uhpCarlemanComb u r₀ r - uhpArcAvg u r₀ -
        ((r₀ ^ 3 * deriv (uhpArcAvg u) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) = 0 := by
  rw [uhpCarlemanComb_sub_eq_ahlforsIntegral hWo hu.contDiffOn hr₀ hr hW]
  have h0 : ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc u t * t = 0 := by
    have hz : ∀ t ∈ [[r₀, r]], (1 / t - t / r ^ 2) * uhpLapArc u t * t = 0 := by
      intro t ht
      have ht' : t ∈ Set.Icc r₀ r := uIcc_of_le hr ▸ ht
      simp [uhpLapArc_eq_zero_of_harmonicOnNhd hu (hW t ht')]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  rw [h0, mul_zero]

end PolarLaplacianODE

end ValueDistribution
