module

public import PaperLib.Probability.ConvexOrder.CallOption

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two-Crossing Convex Order and Symmetric Power Replacement

This module develops reusable Layer 3 probability theory connecting two-crossing density criteria,
half-line convex order, the Eskenazis–Nayar–Tkocz symmetrized power profile, and symmetric `L^p`
replacement inequalities:

1. **Two-crossing density criterion and half-line convex order**: if two probability densities
   `f, g` on `ℝ` have equal means and `g - f` changes sign at most twice with pattern `(+, -, +)`
   across `a, b : ℝ`, then `f · λ ≼_cx g · λ` (`IsCallConvexOrder`, `IsConvexOrderLe`, and
   `ConvexOrder`). For nonnegative probability measures in `ConvexOrder`, integral dominance extends
   from globally convex functions to continuous convex and concave functions on `[0, ∞)`.
2. **Symmetrized power profile and symmetric replacement**: for any `x : ℝ`, the Eskenazis–Nayar–
   Tkocz profile `t ↦ |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p` is convex on `[0, ∞)` for `1 ≤ p ≤ 2`
   and concave on `[0, ∞)` for `p ≥ 2`. Consequently, coordinatewise convex ordering of `|X_i|^p`
   for independent symmetric real random variables implies `L^p` comparison of arbitrary linear
   combinations (preserving direction for `1 ≤ p ≤ 2` and reversing for `p ≥ 2`).

Applications to generalized-gamma convex order, normalized projection power laws, and endpoint
limits (`q → 1⁺` and `q → ∞`) are developed in
`PaperLib.Probability.ConvexOrder.GeneralizedGammaOrder`.

## Main declarations

* `ProbabilityTheory.isCallConvexOrder_of_two_crossing_density`,
  `ProbabilityTheory.convexOrder_of_two_crossing_density`,
  `ProbabilityTheory.isConvexOrderLe_of_two_crossing_density`: two-crossing density criteria for
  one-dimensional convex orders.
* `ProbabilityTheory.ConvexOrder.integral_le_of_convexOn_Ici`,
  `ProbabilityTheory.ConvexOrder.integral_ge_of_concaveOn_Ici`: extension of `ConvexOrder` on
  `[0, ∞)`-supported measures to continuous convex and concave functions on `[0, ∞)`.
* `ProbabilityTheory.symmPowerProfile`, `ProbabilityTheory.convexOn_symmPowerProfile`,
  `ProbabilityTheory.concaveOn_symmPowerProfile`: Eskenazis–Nayar–Tkocz convexity/concavity of
  `t ↦ |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p` on `[0, ∞)`.
* `ProbabilityTheory.integral_add_mul_rpow_le_of_convexOrder`,
  `ProbabilityTheory.integral_add_mul_rpow_ge_of_convexOrder`,
  `ProbabilityTheory.integral_abs_sum_rpow_le_of_convexOrder`,
  `ProbabilityTheory.integral_abs_sum_rpow_ge_of_convexOrder`: symmetric replacement theorems for
  `L^p` moments of linear combinations of independent symmetric random variables.
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Two-crossing density criterion and half-line convex order -/

section TwoCrossingDensity

private lemma integrable_density_of_withDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) : Integrable f volume := by
  refine ⟨hf_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf_nn).mpr ?_⟩
  have h1 : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
  rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1

private lemma integral_density_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) : ∫ x, f x ∂volume = 1 := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1 := by
    have hu : μ Set.univ = 1 := measure_univ
    rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable, h1, ENNReal.toReal_one]

private lemma integrable_mul_density {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hh : Integrable h μ) :
    Integrable (fun x ↦ h x * f x) volume := by
  have hcoe : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ (Real.toNNReal (f x) : ℝ≥0∞) := rfl
  rw [hμ, hcoe] at hh
  refine ((integrable_withDensity_iff_integrable_smul₀ hf_meas.real_toNNReal).mp hh).congr ?_
  filter_upwards [hf_nn] with x hx
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hx, mul_comm]

private lemma integral_withDensity_ofReal {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x, h x ∂μ = ∫ x, h x * f x ∂volume := by
  rw [hμ, integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nn] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-- **Two-crossing density criterion for call-option convex order**: if probability measures
`μ = f · λ` and `ν = g · λ` on `ℝ` have integrable identities, equal means, and `g - f` changes
sign with pattern `(+, -, +)` across `a, b : ℝ` (that is, `f ≤ g` a.e. on `(-∞, a)`, `g ≤ f` a.e.
on `(a, b)`, and `f ≤ g` a.e. on `(b, ∞)`), then `IsCallConvexOrder μ ν`. -/
theorem isCallConvexOrder_of_two_crossing_density {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hg_meas : AEMeasurable g volume)
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hμ_id : Integrable id μ) (hν_id : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {a b : ℝ}
    (hleft : ∀ᵐ x ∂volume, x < a → f x ≤ g x)
    (hmid : ∀ᵐ x ∂volume, a < x → x < b → g x ≤ f x)
    (hright : ∀ᵐ x ∂volume, b < x → f x ≤ g x) :
    IsCallConvexOrder μ ν := by
  rw [isCallConvexOrder_iff]
  refine ⟨hμ_id, hν_id, hmean, fun K ↦ ?_⟩
  have hf_int := integrable_density_of_withDensity hf_meas hf_nn hμ
  have hg_int := integrable_density_of_withDensity hg_meas hg_nn hν
  have hf_x := integrable_mul_density hf_meas hf_nn hμ hμ_id
  have hg_x := integrable_mul_density hg_meas hg_nn hν hν_id
  have hcall_f := integrable_mul_density hf_meas hf_nn hμ
    (integrable_callPayoff_of_integrable_id hμ_id K)
  have hcall_g := integrable_mul_density hg_meas hg_nn hν
    (integrable_callPayoff_of_integrable_id hν_id K)
  have hdiff_zero : ∫ x, (g x - f x) ∂volume = 0 := by
    rw [integral_sub hg_int hf_int, integral_density_eq_one hg_meas hg_nn hν,
      integral_density_eq_one hf_meas hf_nn hμ, sub_self]
  have hxdiff_zero : ∫ x, x * (g x - f x) ∂volume = 0 := by
    have hm : ∫ x, x * f x ∂volume = ∫ x, x * g x ∂volume := by
      simpa only [integral_withDensity_ofReal hf_meas hf_nn hμ,
        integral_withDensity_ofReal hg_meas hg_nn hν] using hmean
    have hf_x' : Integrable (fun x ↦ x * f x) volume := hf_x
    have hg_x' : Integrable (fun x ↦ x * g x) volume := hg_x
    rw [show (fun x ↦ x * (g x - f x)) = fun x ↦ x * g x - x * f x from by ext x; ring,
      integral_sub hg_x' hf_x', hm, sub_self]
  have hcall_diff : Integrable (fun x ↦ callPayoff K x * (g x - f x)) volume :=
    (hcall_g.sub hcall_f).congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hsub_affine : ∀ c₀ c₁ : ℝ, ∫ x, callPayoff K x * (g x - f x) ∂volume =
      ∫ x, (callPayoff K x - (c₀ + c₁ * x)) * (g x - f x) ∂volume := fun c₀ c₁ ↦ by
    have hf_x' : Integrable (fun x ↦ x * f x) volume := hf_x
    have hg_x' : Integrable (fun x ↦ x * g x) volume := hg_x
    have h1 : Integrable (fun x ↦ c₀ * (g x - f x)) volume := (hg_int.sub hf_int).const_mul c₀
    have h2 : Integrable (fun x ↦ c₁ * (x * (g x - f x))) volume :=
      ((hg_x'.sub hf_x').congr (ae_of_all _ fun x ↦ by
        simp only [Pi.sub_apply]; ring)).const_mul c₁
    have haff_int : Integrable (fun x ↦ (c₀ + c₁ * x) * (g x - f x)) volume :=
      (h1.add h2).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
    have haff_zero : ∫ x, (c₀ + c₁ * x) * (g x - f x) ∂volume = 0 := by
      rw [show (fun x ↦ (c₀ + c₁ * x) * (g x - f x)) =
          fun x ↦ c₀ * (g x - f x) + c₁ * (x * (g x - f x)) from by ext x; ring,
        integral_add h1 h2, integral_const_mul, integral_const_mul,
        hdiff_zero, hxdiff_zero, mul_zero, mul_zero, add_zero]
    rw [show (fun x ↦ (callPayoff K x - (c₀ + c₁ * x)) * (g x - f x)) =
        fun x ↦ callPayoff K x * (g x - f x) - (c₀ + c₁ * x) * (g x - f x) from by ext x; ring,
      integral_sub hcall_diff haff_int, haff_zero, sub_zero]
  suffices hnn : 0 ≤ ∫ x, callPayoff K x * (g x - f x) ∂volume by
    have hC : callPriceMeasure ν K - callPriceMeasure μ K =
        ∫ x, callPayoff K x * (g x - f x) ∂volume := by
      rw [callPriceMeasure_apply, callPriceMeasure_apply,
        integral_withDensity_ofReal hf_meas hf_nn hμ,
        integral_withDensity_ofReal hg_meas hg_nn hν, ← integral_sub hcall_g hcall_f]
      congr 1; ext x; ring
    linarith
  by_cases hKb : b ≤ K
  · refine integral_nonneg_of_ae (hright.mono fun x hx ↦ ?_)
    rcases le_or_gt x K with hxK | hKx
    · simp only [Pi.zero_apply, callPayoff_of_le hxK, zero_mul, le_rfl]
    · exact mul_nonneg (callPayoff_nonneg K x) (sub_nonneg.mpr (hx (hKb.trans_lt hKx)))
  · push Not at hKb
    by_cases hKa : K ≤ a
    · rw [hsub_affine (-K) 1]
      refine integral_nonneg_of_ae (hleft.mono fun x hx ↦ ?_)
      rcases lt_or_ge x K with hxK | hKx
      · simp only [Pi.zero_apply, callPayoff_of_le hxK.le]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (hx (hxK.trans_le hKa)))
      · simp only [Pi.zero_apply, callPayoff_of_ge hKx,
          show x - K - (-K + 1 * x) = 0 by ring, zero_mul, le_rfl]
    · push Not at hKa
      have hba : 0 < b - a := sub_pos.mpr (hKa.trans hKb)
      let lam : ℝ := (b - K) / (b - a)
      have hlam : 0 < lam := div_pos (sub_pos.mpr hKb) hba
      have h1mlam : 0 < 1 - lam := by
        rw [show 1 - lam = (K - a) / (b - a) by dsimp only [lam]; field_simp; ring]
        exact div_pos (sub_pos.mpr hKa) hba
      rw [hsub_affine (-(lam * a)) lam]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hleft, hmid, hright, (volume : Measure ℝ).ae_ne a,
        (volume : Measure ℝ).ae_ne b] with x hxl hxm hxr hxa hxb
      have hsec : x - K - (-(lam * a) + lam * x) = (1 - lam) * (x - b) := by
        dsimp only [lam]; field_simp; ring
      rcases lt_or_gt_of_ne hxa with hxa' | hxa'
      · rw [Pi.zero_apply, callPayoff_of_le (hxa'.trans hKa).le,
          show 0 - (-(lam * a) + lam * x) = lam * (a - x) by ring]
        exact mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hxa'.le))
          (sub_nonneg.mpr (hxl hxa'))
      · rcases lt_or_gt_of_ne hxb with hxb' | hxb'
        · rw [Pi.zero_apply]
          have hnp : callPayoff K x - (-(lam * a) + lam * x) ≤ 0 := by
            rw [callPayoff_apply]
            rcases le_total (x - K) 0 with h | h
            · rw [max_eq_right h, show 0 - (-(lam * a) + lam * x) = -(lam * (x - a)) by ring]
              exact neg_nonpos.mpr (mul_nonneg hlam.le (sub_nonneg.mpr hxa'.le))
            · rw [max_eq_left h, hsec]
              exact mul_nonpos_of_nonneg_of_nonpos h1mlam.le (sub_nonpos.mpr hxb'.le)
          exact mul_nonneg_of_nonpos_of_nonpos hnp (sub_nonpos.mpr (hxm hxa' hxb'))
        · rw [Pi.zero_apply, callPayoff_of_ge (hKb.trans hxb').le, hsec]
          exact mul_nonneg (mul_nonneg h1mlam.le (sub_nonneg.mpr hxb'.le))
            (sub_nonneg.mpr (hxr hxb'))

/-- **Two-crossing density criterion for `ConvexOrder`**: under the hypotheses of
`ProbabilityTheory.isCallConvexOrder_of_two_crossing_density`, `ConvexOrder μ ν` holds. -/
theorem convexOrder_of_two_crossing_density {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hg_meas : AEMeasurable g volume)
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hμ_id : Integrable id μ) (hν_id : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {a b : ℝ}
    (hleft : ∀ᵐ x ∂volume, x < a → f x ≤ g x)
    (hmid : ∀ᵐ x ∂volume, a < x → x < b → g x ≤ f x)
    (hright : ∀ᵐ x ∂volume, b < x → f x ≤ g x) :
    ConvexOrder μ ν :=
  (isCallConvexOrder_of_two_crossing_density hf_meas hg_meas hf_nn hg_nn hμ hν hμ_id hν_id hmean
    hleft hmid hright).convexOrder

/-- **Two-crossing density criterion for `IsConvexOrderLe`**: under the hypotheses of
`ProbabilityTheory.isCallConvexOrder_of_two_crossing_density`, `IsConvexOrderLe μ ν` holds. -/
theorem isConvexOrderLe_of_two_crossing_density {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hg_meas : AEMeasurable g volume)
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hμ_id : Integrable id μ) (hν_id : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {a b : ℝ}
    (hleft : ∀ᵐ x ∂volume, x < a → f x ≤ g x)
    (hmid : ∀ᵐ x ∂volume, a < x → x < b → g x ≤ f x)
    (hright : ∀ᵐ x ∂volume, b < x → f x ≤ g x) :
    IsConvexOrderLe μ ν :=
  (isCallConvexOrder_of_two_crossing_density hf_meas hg_meas hf_nn hg_nn hμ hν hμ_id hν_id hmean
    hleft hmid hright).isConvexOrderLe

private lemma convexOn_linear_ext_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (fun t ↦ if ε ≤ t then f t else f 0 + ((f ε - f 0) / ε) * t) := by
  let m : ℝ := (f ε - f 0) / ε
  let g : ℝ → ℝ := fun t ↦ if ε ≤ t then f t else f 0 + m * t
  have hge : ∀ t, ε ≤ t → f 0 + m * t ≤ f t := fun t ht ↦ by
    have ht0 : 0 < t := hε.trans_le ht
    have hsec := hf.secant_mono (a := 0) (x := ε) (y := t) le_rfl hε.le ht0.le hε.ne' ht0.ne' ht
    simp only [sub_zero] at hsec
    have hmul := mul_le_mul_of_nonneg_right hsec ht0.le
    rw [div_mul_cancel₀ _ ht0.ne'] at hmul
    dsimp only [m]; linarith
  have hcomb : ∀ x y a b : ℝ, x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a * x + b * y) ≤ a * g x + b * g y := fun x y a b hxy ha hb hab ↦ by
    have hb_eq : b = 1 - a := by linarith
    by_cases hxe : ε ≤ x
    · have hye : ε ≤ y := hxe.trans hxy
      have hze : ε ≤ a * x + b * y := by nlinarith
      simp only [g, hxe, hye, hze, ↓reduceIte]
      exact hf.2 (hε.le.trans hxe) (hε.le.trans hye) ha hb hab
    · push Not at hxe
      by_cases hye : ε ≤ y
      · rw [show g x = f 0 + m * x from ite_eq_right (not_le.mpr hxe),
          show g y = f y from ite_eq_left hye]
        by_cases hze : ε ≤ a * x + b * y
        · rw [show g (a * x + b * y) = f (a * x + b * y) from ite_eq_left hze]
          rcases eq_or_lt_of_le hye with rfl | hy_gt
          · have : a = 0 := by nlinarith
            subst this; have : b = 1 := by linarith
            subst this; simp
          · have hye_pos : 0 < y - ε := sub_pos.mpr hy_gt
            let α : ℝ := a * (y - x) / (y - ε)
            have hα : 0 ≤ α := div_nonneg (mul_nonneg ha (sub_nonneg.mpr hxy)) hye_pos.le
            have h1mα : 0 ≤ 1 - α := by
              rw [show 1 - α = ((a * x + b * y) - ε) / (y - ε) by
                dsimp only [α]; rw [hb_eq]; field_simp [hye_pos.ne']; ring]
              exact div_nonneg (sub_nonneg.mpr hze) hye_pos.le
            have hpt : α * ε + (1 - α) * y = a * x + b * y := by
              dsimp only [α]; rw [hb_eq]; field_simp [hye_pos.ne']; ring
            have hf_conv := hf.2 hε.le (hε.le.trans hye) hα h1mα (by ring)
            simp only [smul_eq_mul, hpt] at hf_conv
            have hαa : a ≤ α := by dsimp only [α]; rw [le_div_iff₀ hye_pos]; nlinarith
            have hfe : f ε = f 0 + m * ε := by dsimp only [m]; field_simp [hε.ne']; ring
            have hxy_id : α * (y - ε) = a * (y - x) := div_mul_cancel₀ _ hye_pos.ne'
            have hdiff_nn := mul_nonneg (sub_nonneg.mpr hαa) (sub_nonneg.mpr (hge y hye))
            have hlin_comb : a * (f 0 + m * x) + b * f y - (α * f ε + (1 - α) * f y) =
                (α - a) * (f y - (f 0 + m * y)) := by
              rw [hfe, hb_eq]
              calc a * (f 0 + m * x) + (1 - a) * f y - (α * (f 0 + m * ε) + (1 - α) * f y)
                  = (α - a) * (f y - f 0) - m * (α * ε - a * x) := by ring
                _ = (α - a) * (f y - f 0) - m * ((α - a) * y - (α * (y - ε) - a * (y - x))) := by
                    ring_nf
                _ = (α - a) * (f y - (f 0 + m * y)) := by rw [hxy_id]; ring
            linarith
        · rw [show g (a * x + b * y) = f 0 + m * (a * x + b * y) from ite_eq_right hze]
          have hlin : f 0 + m * (a * x + b * y) = a * (f 0 + m * x) + b * (f 0 + m * y) := by
            rw [hb_eq]; ring
          linarith [mul_le_mul_of_nonneg_left (hge y hye) hb]
      · push Not at hye
        simp only [g, not_le.mpr hxe, not_le.mpr hye, not_le.mpr (by nlinarith : a * x + b * y < ε),
          ↓reduceIte]
        rw [hb_eq]; ring_nf; exact le_rfl
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hcomb x y a b hxy ha hb hab
  · rw [add_comm (a * x), add_comm (a * g x)]
    exact hcomb y x b a hyx hb ha (by linarith)

/-- For Borel probability measures `μ` and `ν` on `ℝ` supported on `[0, ∞)` with `ConvexOrder μ ν`,
integral dominance `∫ t, f t ∂μ ≤ ∫ t, f t ∂ν` holds for every continuous convex function
`f : ℝ → ℝ` on `[0, ∞)` integrable under both `μ` and `ν`. -/
theorem ConvexOrder.integral_le_of_convexOn_Ici {μ ν : Measure ℝ}
    (h : ConvexOrder μ ν) (hμ0 : ∀ᵐ t ∂μ, 0 ≤ t) (hν0 : ∀ᵐ t ∂ν, 0 ≤ t)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hfc : ContinuousOn f (Set.Ici 0))
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ t, f t ∂μ ≤ ∫ t, f t ∂ν := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_le : ∀ n, ε n ≤ 1 := fun n ↦ by
    dsimp only [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℕ → ℝ → ℝ := fun n t ↦
    if ε n ≤ t then f t else f 0 + ((f (ε n) - f 0) / ε n) * t
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦ by
    have hl : ContinuousOn (fun t ↦ f 0 + ((f (ε n) - f 0) / ε n) * t) (Set.Iic (ε n)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy t (ε n) with ht | rfl | ht
    · exact (hl.continuousAt (Iic_mem_nhds ht)).congr
        ((gt_mem_nhds ht).mono fun s hs ↦ (ite_eq_right (not_le.mpr hs)).symm)
    · have hval : f 0 + ((f (ε n) - f 0) / ε n) * ε n = f (ε n) := by
        rw [div_mul_cancel₀ _ (hε_pos n).ne']; ring
      refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · refine (hl (ε n) le_rfl).congr (fun s hs ↦ ?_) (by simp only [g, le_rfl, ↓reduceIte, hval])
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp only [g, le_rfl, ↓reduceIte, hval]
        · exact ite_eq_right (not_le.mpr hlt)
      · exact ((hfc.mono fun s hs ↦ (hε_pos n).le.trans hs) (ε n) le_rfl).congr
          (fun _ hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    · exact (hfc.continuousAt (Ici_mem_nhds ((hε_pos n).trans ht))).congr
        ((lt_mem_nhds ht).mono fun s hs ↦ (ite_eq_left hs.le).symm)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hfc.mono fun _ ht ↦ ht.1)
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hg_bound : ∀ n t, 0 ≤ t → ‖g n t‖ ≤ ‖f t‖ + M := fun n t ht ↦ by
    by_cases hte : ε n ≤ t
    · simp only [g, hte, ↓reduceIte]; linarith
    · push Not at hte; simp only [g, not_le.mpr hte, ↓reduceIte]
      rw [show f 0 + (f (ε n) - f 0) / ε n * t = (1 - t / ε n) * f 0 + (t / ε n) * f (ε n) by
        field_simp [(hε_pos n).ne']; ring]
      have h1 : 0 ≤ t / ε n := div_nonneg ht (hε_pos n).le
      have h2 : 0 ≤ 1 - t / ε n := sub_nonneg.mpr ((div_le_one (hε_pos n)).mpr hte.le)
      have htri : ‖(1 - t / ε n) * f 0 + (t / ε n) * f (ε n)‖ ≤ M :=
        (norm_add_le _ _).trans <| by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg h2, Real.norm_of_nonneg h1]
          nlinarith [hM 0 ⟨le_rfl, zero_le_one⟩, hM (ε n) ⟨(hε_pos n).le, hε_le n⟩]
      linarith [norm_nonneg (f t)]
  have hg_tend : ∀ t, 0 ≤ t → Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht0
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        simp only [g, not_le.mpr (hε_pos n), ↓reduceIte, mul_zero, add_zero])
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
      refine tendsto_const_nhds.congr'
        ((eventually_ge_atTop N).mono fun n hn ↦ (ite_eq_left ?_).symm)
      dsimp only [ε]; rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / t < (n : ℝ) + 1 := hN.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      rw [div_lt_iff₀ ht0] at h1; linarith
  have h_tend {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ0 : ∀ᵐ t ∂ξ, 0 ≤ t)
      (hfξ : Integrable f ξ) : Tendsto (fun n ↦ ∫ t, g n t ∂ξ) atTop (𝓝 (∫ t, f t ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖ + M)
      (fun n ↦ (hg_cont n).aestronglyMeasurable) (hfξ.norm.add (integrable_const M))
      (fun n ↦ hξ0.mono fun t ht ↦ hg_bound n t ht) (hξ0.mono fun t ht ↦ hg_tend t ht)
  exact le_of_tendsto_of_tendsto (h_tend hμ0 hfμ) (h_tend hν0 hfν)
    (Eventually.of_forall fun n ↦ h.integral_le (convexOn_linear_ext_Ici hf (hε_pos n)) (hg_cont n)
      ((hfμ.norm.add (integrable_const M)).mono' (hg_cont n).aestronglyMeasurable
        (hμ0.mono fun t ht ↦ hg_bound n t ht))
      ((hfν.norm.add (integrable_const M)).mono' (hg_cont n).aestronglyMeasurable
        (hν0.mono fun t ht ↦ hg_bound n t ht)))

/-- For Borel probability measures `μ` and `ν` on `ℝ` supported on `[0, ∞)` with `ConvexOrder μ ν`,
every continuous concave function `f : ℝ → ℝ` on `[0, ∞)` integrable under both `μ` and `ν`
satisfies the reversed inequality `∫ t, f t ∂ν ≤ ∫ t, f t ∂μ`. -/
theorem ConvexOrder.integral_ge_of_concaveOn_Ici {μ ν : Measure ℝ}
    (h : ConvexOrder μ ν) (hμ0 : ∀ᵐ t ∂μ, 0 ≤ t) (hν0 : ∀ᵐ t ∂ν, 0 ≤ t)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfc : ContinuousOn f (Set.Ici 0))
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ t, f t ∂ν ≤ ∫ t, f t ∂μ := by
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using
    h.integral_le_of_convexOn_Ici hμ0 hν0 hf.neg hfc.neg hfμ.neg hfν.neg

end TwoCrossingDensity

/-! ### Symmetrized power profile and symmetric replacement -/

section SymmetricReplacement

/-- The Eskenazis–Nayar–Tkocz symmetrized `p`-th power profile
`t ↦ |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p`. -/
noncomputable def symmPowerProfile (x p t : ℝ) : ℝ :=
  |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p

/-- Definitional unfolding of `ProbabilityTheory.symmPowerProfile`. -/
lemma symmPowerProfile_def (x p : ℝ) :
    symmPowerProfile x p = fun t ↦ |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p := by rfl

/-- Evaluation formula for `ProbabilityTheory.symmPowerProfile`. -/
@[simp, grind =]
lemma symmPowerProfile_apply (x p t : ℝ) :
    symmPowerProfile x p t = |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p := by rfl

lemma symmPowerProfile_nonneg (x p t : ℝ) : 0 ≤ symmPowerProfile x p t :=
  add_nonneg (rpow_nonneg (abs_nonneg _) p) (rpow_nonneg (abs_nonneg _) p)

lemma symmPowerProfile_neg_left (x p t : ℝ) :
    symmPowerProfile (-x) p t = symmPowerProfile x p t := by
  simp only [symmPowerProfile_apply]
  rw [show |-x + t ^ p⁻¹| = |x - t ^ p⁻¹| by rw [← abs_neg]; congr 1; ring,
    show |-x - t ^ p⁻¹| = |x + t ^ p⁻¹| by rw [← abs_neg]; congr 1; ring, add_comm]

lemma symmPowerProfile_zero_left {p t : ℝ} (hp : p ≠ 0) (ht : 0 ≤ t) :
    symmPowerProfile 0 p t = 2 * t := by
  simp only [symmPowerProfile_apply, zero_add, zero_sub, abs_neg,
    abs_of_nonneg (rpow_nonneg ht p⁻¹), rpow_inv_rpow ht hp]
  ring

lemma symmPowerProfile_one (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    symmPowerProfile x 1 t = 2 * max |x| t := by
  simp only [symmPowerProfile_apply, inv_one, rpow_one]
  rcases le_total 0 x with hx | hx <;> rcases le_total |x| t with h | h <;>
    (try rw [abs_of_nonneg hx] at h ⊢) <;> (try rw [abs_of_nonpos hx] at h ⊢)
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left h]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_left h]; ring

lemma symmPowerProfile_two (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    symmPowerProfile x 2 t = 2 * x ^ 2 + 2 * t := by
  simp only [symmPowerProfile_apply]
  have hsq : ∀ y : ℝ, |y| ^ (2 : ℝ) = y ^ 2 := fun y ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs]
  rw [hsq, hsq]
  have hr : (t ^ (2 : ℝ)⁻¹) ^ 2 = t := by
    rw [← rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, rpow_inv_rpow ht (by norm_num)]
  linarith [hr]

lemma symmPowerProfile_smul {x p t : ℝ} (hp : 0 < p) (hx : x ≠ 0) (ht : 0 ≤ t) :
    symmPowerProfile x p t = |x| ^ p * symmPowerProfile 1 p (t / |x| ^ p) := by
  let r : ℝ := |x|
  have hr_pos : 0 < r := abs_pos.mpr hx
  have hrp_pos : 0 < r ^ p := rpow_pos_of_pos hr_pos p
  have hdiv : (t / r ^ p) ^ p⁻¹ = t ^ p⁻¹ / r := by
    rw [div_rpow ht hrp_pos.le, rpow_rpow_inv hr_pos.le hp.ne']
  have heven : symmPowerProfile x p t = symmPowerProfile r p t := by
    rcases le_or_gt 0 x with h | h
    · simp only [r, abs_of_nonneg h]
    · simp only [r, abs_of_neg h, symmPowerProfile_neg_left]
  rw [heven]
  change |r + t ^ p⁻¹| ^ p + |r - t ^ p⁻¹| ^ p =
    r ^ p * (|1 + (t / r ^ p) ^ p⁻¹| ^ p + |1 - (t / r ^ p) ^ p⁻¹| ^ p)
  rw [hdiv]
  have h1 : |r + t ^ p⁻¹| ^ p = r ^ p * |1 + t ^ p⁻¹ / r| ^ p := by
    rw [show r + t ^ p⁻¹ = r * (1 + t ^ p⁻¹ / r) by field_simp [hr_pos.ne'],
      abs_mul, abs_of_pos hr_pos, mul_rpow hr_pos.le (abs_nonneg _)]
  have h2 : |r - t ^ p⁻¹| ^ p = r ^ p * |1 - t ^ p⁻¹ / r| ^ p := by
    rw [show r - t ^ p⁻¹ = r * (1 - t ^ p⁻¹ / r) by field_simp [hr_pos.ne'],
      abs_mul, abs_of_pos hr_pos, mul_rpow hr_pos.le (abs_nonneg _)]
  rw [h1, h2, mul_add]

lemma continuousOn_symmPowerProfile (x : ℝ) {p : ℝ} (hp : 0 < p) :
    ContinuousOn (symmPowerProfile x p) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ t ^ p⁻¹) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hp).le
  have hpow : Continuous (fun y : ℝ ↦ |y| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  exact (hpow.comp_continuousOn (continuousOn_const.add h1)).add
    (hpow.comp_continuousOn (continuousOn_const.sub h1))

private noncomputable def symmProfileDeriv (p v : ℝ) : ℝ :=
  (v + 1) ^ (p - 1) + if v ≤ 1 then (1 - v) ^ (p - 1) else -((v - 1) ^ (p - 1))

private lemma rpow_deriv_factor {p t a : ℝ} (hp : 0 < p) (ht : 0 < t) (ha : 0 ≤ a) :
    p⁻¹ * t ^ (p⁻¹ - 1) * p * a ^ (p - 1) = (a * t ^ (-p⁻¹)) ^ (p - 1) := by
  have hfac : t ^ (p⁻¹ - 1) = (t ^ (-p⁻¹)) ^ (p - 1) := by
    rw [← rpow_mul ht.le]; congr 1; field_simp [hp.ne']; ring
  rw [show p⁻¹ * t ^ (p⁻¹ - 1) * p * a ^ (p - 1) =
      (p⁻¹ * p) * (a ^ (p - 1) * t ^ (p⁻¹ - 1)) by ring,
    inv_mul_cancel₀ hp.ne', one_mul, hfac, ← mul_rpow ha (rpow_nonneg ht.le _)]

private lemma hasDerivAt_abs_rpow_zero {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsub : 0 < p - 1 := sub_pos.mpr hp
  have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont := (continuous_abs.rpow_const fun _ ↦ Or.inr hsub.le).continuousAt (x := (0 : ℝ))
    simpa only [abs_zero, zero_rpow hsub.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [zero_add, abs_zero, zero_rpow (zero_lt_one.trans hp).ne', sub_zero, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (rpow_nonneg (abs_nonneg t) p)]
  rw [inv_mul_eq_div, ← rpow_sub_one (abs_pos.mpr ht).ne']

private lemma hasDerivAt_symmPowerProfile_one {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    HasDerivAt (symmPowerProfile 1 p) (symmProfileDeriv p (t ^ (-p⁻¹))) t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have htp_pos : 0 < t ^ p⁻¹ := rpow_pos_of_pos ht p⁻¹
  have hbase : HasDerivAt (fun s : ℝ ↦ s ^ p⁻¹) (p⁻¹ * t ^ (p⁻¹ - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  have hmul_inv : t ^ p⁻¹ * t ^ (-p⁻¹) = 1 := by rw [← rpow_add ht, add_neg_cancel, rpow_zero]
  have hterm1 : HasDerivAt (fun s : ℝ ↦ |1 + s ^ p⁻¹| ^ p) ((t ^ (-p⁻¹) + 1) ^ (p - 1)) t := by
    have hpos : 0 < 1 + t ^ p⁻¹ := by positivity
    have h1 := ((hbase.const_add (1 : ℝ)).rpow_const (p := p) (Or.inl hpos.ne')).congr_deriv <| by
      rw [rpow_deriv_factor hp_pos ht hpos.le, add_mul, one_mul, hmul_inv]
    exact h1.congr_of_eventuallyEq <| (lt_mem_nhds ht).mono fun s hs ↦ by
      dsimp only; rw [abs_of_pos (by positivity : 0 < 1 + s ^ p⁻¹)]
  have hterm2 : HasDerivAt (fun s : ℝ ↦ |1 - s ^ p⁻¹| ^ p)
      (if t ^ (-p⁻¹) ≤ 1 then (1 - t ^ (-p⁻¹)) ^ (p - 1)
       else -((t ^ (-p⁻¹) - 1) ^ (p - 1))) t := by
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hlt : t ^ p⁻¹ < 1 := rpow_lt_one ht.le ht1 (inv_pos.mpr hp_pos)
      have hgt_v : 1 < t ^ (-p⁻¹) := by
        rw [rpow_neg ht.le]; exact (one_lt_inv₀ htp_pos).mpr hlt
      rw [ite_eq_right (not_le.mpr hgt_v)]
      have hpos : 0 < 1 - t ^ p⁻¹ := sub_pos.mpr hlt
      have h2 := ((hbase.const_sub (1 : ℝ)).rpow_const (p := p) (Or.inl hpos.ne')).congr_deriv <| by
        rw [neg_mul, neg_mul, rpow_deriv_factor hp_pos ht hpos.le, sub_mul, one_mul, hmul_inv]
      exact h2.congr_of_eventuallyEq <| ((lt_mem_nhds ht).and (gt_mem_nhds ht1)).mono
        fun s ⟨hs0, hs1⟩ ↦ by
          dsimp only
          rw [abs_of_pos (sub_pos.mpr (rpow_lt_one hs0.le hs1 (inv_pos.mpr hp_pos)))]
    · simp only [one_rpow, le_rfl, ↓reduceIte, sub_self, zero_rpow (sub_pos.mpr hp).ne']
      have h0 : HasDerivAt (fun y : ℝ ↦ |y| ^ p) 0 (1 - (1 : ℝ) ^ p⁻¹) := by
        simpa only [one_rpow, sub_self] using hasDerivAt_abs_rpow_zero hp
      exact (h0.comp (1 : ℝ) (hbase.const_sub (1 : ℝ))).congr_deriv (zero_mul _)
    · have hgt : 1 < t ^ p⁻¹ := one_lt_rpow ht1 (inv_pos.mpr hp_pos)
      have hle_v : t ^ (-p⁻¹) ≤ 1 := by
        rw [rpow_neg ht.le]; exact inv_le_one_of_one_le₀ hgt.le
      rw [ite_eq_left hle_v]
      have hpos : 0 < t ^ p⁻¹ - 1 := sub_pos.mpr hgt
      have h2 := ((hbase.sub_const (1 : ℝ)).rpow_const (p := p) (Or.inl hpos.ne')).congr_deriv <| by
        rw [rpow_deriv_factor hp_pos ht hpos.le, sub_mul, one_mul, hmul_inv]
      exact h2.congr_of_eventuallyEq <| (lt_mem_nhds ht1).mono fun s hs1 ↦ by
        dsimp only
        rw [abs_of_neg (sub_neg.mpr (one_lt_rpow hs1 (inv_pos.mpr hp_pos))), neg_sub]
  exact hterm1.add hterm2

private lemma continuousOn_symmProfileDeriv {p : ℝ} (hp : 1 < p) :
    ContinuousOn (symmProfileDeriv p) (Set.Ioi 0) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : ContinuousOn (fun v : ℝ ↦ (v + 1) ^ (p - 1)) (Set.Ioi 0) :=
    (continuous_id.add continuous_const).continuousOn.rpow_const fun _ _ ↦ Or.inr hp1.le
  have hl : Continuous (fun w : ℝ ↦ (1 - w) ^ (p - 1)) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp1.le
  have hr : Continuous (fun w : ℝ ↦ -((w - 1) ^ (p - 1))) :=
    ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp1.le).neg
  refine h1.add fun v _ ↦ ?_
  rcases lt_trichotomy v 1 with hv1 | rfl | hv1
  · refine hl.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (ite_eq_left hv1.le)
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hv1)] with _ hw
    exact ite_eq_left hw.le
  · refine (continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩).continuousWithinAt
    · exact (hl.continuousWithinAt (s := Set.Iic 1)).congr (fun _ hw ↦ ite_eq_left hw)
        (ite_eq_left le_rfl)
    · refine (hr.continuousWithinAt (s := Set.Ici 1)).congr (fun w hw ↦ ?_)
        (by simp [zero_rpow hp1.ne'])
      rcases eq_or_lt_of_le hw with rfl | hlt
      · simp [zero_rpow hp1.ne']
      · exact ite_eq_right (not_le.mpr hlt)
  · refine hr.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
      (ite_eq_right (not_le.mpr hv1))
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hv1)] with _ hw
    exact ite_eq_right (not_le.mpr hw)

private lemma hasDerivAt_symmProfileDeriv {p v : ℝ} (hv0 : 0 < v) (hv1 : v ≠ 1) :
    HasDerivAt (symmProfileDeriv p)
      ((p - 1) * ((v + 1) ^ (p - 2) - |v - 1| ^ (p - 2))) v := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (w + 1) ^ (p - 1)) ((p - 1) * (v + 1) ^ (p - 2)) v :=
    (((hasDerivAt_id v).add_const (1 : ℝ)).rpow_const (p := p - 1)
      (Or.inl (by linarith : v + 1 ≠ 0))).congr_deriv (by
        simp [show p - 1 - 1 = p - 2 by ring])
  rcases lt_or_gt_of_ne hv1 with hv_lt | hv_gt
  · have h2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ (p - 1)) (-((p - 1) * (1 - v) ^ (p - 2))) v :=
      (((hasDerivAt_id v).const_sub (1 : ℝ)).rpow_const (p := p - 1)
        (Or.inl (by linarith : 1 - v ≠ 0))).congr_deriv (by
          simp only [id_eq, show p - 1 - 1 = p - 2 by ring]; ring)
    have hsum : HasDerivAt (fun w : ℝ ↦ (w + 1) ^ (p - 1) + (1 - w) ^ (p - 1))
        ((p - 1) * ((v + 1) ^ (p - 2) - |v - 1| ^ (p - 2))) v := by
      rw [abs_of_neg (sub_neg.mpr hv_lt), neg_sub]
      exact (h1.add h2).congr_deriv (by ring)
    exact hsum.congr_of_eventuallyEq <| (gt_mem_nhds hv_lt).mono fun w hw ↦
      by simp only [symmProfileDeriv, ite_eq_left hw.le]
  · have h2 : HasDerivAt (fun w : ℝ ↦ -((w - 1) ^ (p - 1))) (-((p - 1) * (v - 1) ^ (p - 2))) v :=
      ((((hasDerivAt_id v).sub_const (1 : ℝ)).rpow_const (p := p - 1)
        (Or.inl (by linarith : v - 1 ≠ 0))).neg).congr_deriv (by
          simp only [id_eq, show p - 1 - 1 = p - 2 by ring]; ring)
    have hsum : HasDerivAt (fun w : ℝ ↦ (w + 1) ^ (p - 1) + -((w - 1) ^ (p - 1)))
        ((p - 1) * ((v + 1) ^ (p - 2) - |v - 1| ^ (p - 2))) v := by
      rw [abs_of_pos (sub_pos.mpr hv_gt)]
      exact (h1.add h2).congr_deriv (by ring)
    exact hsum.congr_of_eventuallyEq <| (lt_mem_nhds hv_gt).mono fun w hw ↦
      by simp only [symmProfileDeriv, ite_eq_right (not_le.mpr hw)]

private lemma symmProfileDeriv_mono_aux {p : ℝ} (hp1 : 1 < p) :
    (p ≤ 2 → AntitoneOn (symmProfileDeriv p) (Set.Ioi 0)) ∧
    (2 ≤ p → MonotoneOn (symmProfileDeriv p) (Set.Ioi 0)) := by
  have hcont := continuousOn_symmProfileDeriv hp1
  have hdiffL : DifferentiableOn ℝ (symmProfileDeriv p) (interior (Set.Ioc 0 1)) := by
    rw [interior_Ioc]; exact fun v hv ↦
      (hasDerivAt_symmProfileDeriv hv.1 hv.2.ne).differentiableAt.differentiableWithinAt
  have hdiffR : DifferentiableOn ℝ (symmProfileDeriv p) (interior (Set.Ici 1)) := by
    rw [interior_Ici]; exact fun v hv ↦ (hasDerivAt_symmProfileDeriv
      (zero_lt_one.trans hv) hv.ne').differentiableAt.differentiableWithinAt
  have hlt_abs : ∀ v : ℝ, 0 < v → |v - 1| ≤ v + 1 := fun v hv ↦
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hderiv_nonpos : p ≤ 2 → ∀ v, 0 < v → v ≠ 1 → deriv (symmProfileDeriv p) v ≤ 0 :=
    fun hp2 v hv0 hv1 ↦ by
      rw [(hasDerivAt_symmProfileDeriv hv0 hv1).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1.le)
        (sub_nonpos.mpr (rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hv1))
          (hlt_abs v hv0) (sub_nonpos.mpr hp2)))
  have hderiv_nonneg : 2 ≤ p → ∀ v, 0 < v → v ≠ 1 → 0 ≤ deriv (symmProfileDeriv p) v :=
    fun hp2 v hv0 hv1 ↦ by
      rw [(hasDerivAt_symmProfileDeriv hv0 hv1).deriv]
      exact mul_nonneg (sub_nonneg.mpr hp1.le)
        (sub_nonneg.mpr (rpow_le_rpow (abs_nonneg _) (hlt_abs v hv0) (sub_nonneg.mpr hp2)))
  refine ⟨fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · have hL : AntitoneOn (symmProfileDeriv p) (Set.Ioc 0 1) := antitoneOn_of_deriv_nonpos
      (convex_Ioc 0 1) (hcont.mono Ioc_subset_Ioi_self) hdiffL fun v hv ↦ by
        rw [interior_Ioc] at hv; exact hderiv_nonpos hp2 v hv.1 hv.2.ne
    have hR : AntitoneOn (symmProfileDeriv p) (Set.Ici 1) := antitoneOn_of_deriv_nonpos
      (convex_Ici 1) (hcont.mono fun _ hv ↦ zero_lt_one.trans_le hv) hdiffR fun v hv ↦ by
        rw [interior_Ici] at hv; exact hderiv_nonpos hp2 v (zero_lt_one.trans hv) hv.ne'
    intro x hx y hy hxy
    rcases le_total y 1 with hy1 | h1y
    · exact hL ⟨hx, hxy.trans hy1⟩ ⟨hy, hy1⟩ hxy
    · rcases le_total x 1 with hx1 | h1x
      · exact (hR le_rfl h1y h1y).trans (hL ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1)
      · exact hR h1x h1y hxy
  · have hL : MonotoneOn (symmProfileDeriv p) (Set.Ioc 0 1) := monotoneOn_of_deriv_nonneg
      (convex_Ioc 0 1) (hcont.mono Ioc_subset_Ioi_self) hdiffL fun v hv ↦ by
        rw [interior_Ioc] at hv; exact hderiv_nonneg hp2 v hv.1 hv.2.ne
    have hR : MonotoneOn (symmProfileDeriv p) (Set.Ici 1) := monotoneOn_of_deriv_nonneg
      (convex_Ici 1) (hcont.mono fun _ hv ↦ zero_lt_one.trans_le hv) hdiffR fun v hv ↦ by
        rw [interior_Ici] at hv; exact hderiv_nonneg hp2 v (zero_lt_one.trans hv) hv.ne'
    intro x hx y hy hxy
    rcases le_total y 1 with hy1 | h1y
    · exact hL ⟨hx, hxy.trans hy1⟩ ⟨hy, hy1⟩ hxy
    · rcases le_total x 1 with hx1 | h1x
      · exact (hL ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1).trans (hR le_rfl h1y h1y)
      · exact hR h1x h1y hxy

private lemma symmPowerProfile_scale_convex {p : ℝ} (hp : 0 < p)
    (h1 : ConvexOn ℝ (Set.Ici 0) (symmPowerProfile 1 p)) (x : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (symmPowerProfile x p) := by
  by_cases hx : x = 0
  · subst hx; refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb _ ↦ ?_⟩
    have hpt : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    simp only [smul_eq_mul, symmPowerProfile_zero_left hp.ne' ht₁,
      symmPowerProfile_zero_left hp.ne' ht₂, symmPowerProfile_zero_left hp.ne' hpt]; linarith
  · have hxp : 0 < |x| ^ p := rpow_pos_of_pos (abs_pos.mpr hx) p
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    simp only [smul_eq_mul, symmPowerProfile_smul hp hx ht₁,
      symmPowerProfile_smul hp hx ht₂, symmPowerProfile_smul hp hx hpt]
    have hc := h1.2 (div_nonneg ht₁ hxp.le) (div_nonneg ht₂ hxp.le) ha hb hab
    simp only [smul_eq_mul, show a * (t₁ / |x| ^ p) + b * (t₂ / |x| ^ p) =
      (a * t₁ + b * t₂) / |x| ^ p by ring] at hc
    linarith [mul_le_mul_of_nonneg_left hc hxp.le]

/-- **Eskenazis–Nayar–Tkocz symmetrized power profile (convex regime)**: for `1 ≤ p ≤ 2` and any
`x : ℝ`, the symmetrized power profile `t ↦ |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p` is convex on
`[0, ∞)`. -/
theorem convexOn_symmPowerProfile {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (symmPowerProfile x p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  refine symmPowerProfile_scale_convex hp_pos ?_ x
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    simp only [smul_eq_mul, symmPowerProfile_one 1 ht₁, symmPowerProfile_one 1 ht₂,
      symmPowerProfile_one 1 hpt, abs_one]
    have hmax : max 1 (a * t₁ + b * t₂) ≤ a * max 1 t₁ + b * max 1 t₂ :=
      max_le (by nlinarith [le_max_left 1 t₁, le_max_left 1 t₂])
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 1 t₁) ha)
          (mul_le_mul_of_nonneg_left (le_max_right 1 t₂) hb))
    linarith
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      (continuousOn_symmPowerProfile 1 hp_pos) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦
        (hasDerivAt_symmPowerProfile_one hp1_lt ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro t₁ ht₁ t₂ ht₂ h12
      rw [(hasDerivAt_symmPowerProfile_one hp1_lt ht₁).deriv,
        (hasDerivAt_symmPowerProfile_one hp1_lt ht₂).deriv]
      exact (symmProfileDeriv_mono_aux hp1_lt).1 hp2 (rpow_pos_of_pos ht₂ _)
        (rpow_pos_of_pos ht₁ _)
        (rpow_le_rpow_of_nonpos ht₁ h12 (neg_nonpos.mpr (inv_pos.mpr hp_pos).le))

/-- **Eskenazis–Nayar–Tkocz symmetrized power profile (concave regime)**: for `p ≥ 2` and any
`x : ℝ`, the symmetrized power profile `t ↦ |x + t ^ p⁻¹| ^ p + |x - t ^ p⁻¹| ^ p` is concave on
`[0, ∞)`. -/
theorem concaveOn_symmPowerProfile {p : ℝ} (hp2 : 2 ≤ p) (x : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (symmPowerProfile x p) := by
  have hp1_lt : 1 < p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1_lt
  have h1 : ConcaveOn ℝ (Set.Ici 0) (symmPowerProfile 1 p) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (continuousOn_symmPowerProfile 1 hp_pos) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦
        (hasDerivAt_symmPowerProfile_one hp1_lt ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro t₁ ht₁ t₂ ht₂ h12
      rw [(hasDerivAt_symmPowerProfile_one hp1_lt ht₁).deriv,
        (hasDerivAt_symmPowerProfile_one hp1_lt ht₂).deriv]
      exact (symmProfileDeriv_mono_aux hp1_lt).2 hp2 (rpow_pos_of_pos ht₂ _)
        (rpow_pos_of_pos ht₁ _)
        (rpow_le_rpow_of_nonpos ht₁ h12 (neg_nonpos.mpr (inv_pos.mpr hp_pos).le))
  by_cases hx : x = 0
  · subst hx; refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb _ ↦ ?_⟩
    have hpt : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    simp only [smul_eq_mul, symmPowerProfile_zero_left hp_pos.ne' ht₁,
      symmPowerProfile_zero_left hp_pos.ne' ht₂, symmPowerProfile_zero_left hp_pos.ne' hpt]
    linarith
  · have hxp : 0 < |x| ^ p := rpow_pos_of_pos (abs_pos.mpr hx) p
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    simp only [smul_eq_mul, symmPowerProfile_smul hp_pos hx ht₁,
      symmPowerProfile_smul hp_pos hx ht₂, symmPowerProfile_smul hp_pos hx hpt]
    have hconc := h1.2 (div_nonneg ht₁ hxp.le) (div_nonneg ht₂ hxp.le) ha hb hab
    simp only [smul_eq_mul, show a * (t₁ / |x| ^ p) + b * (t₂ / |x| ^ p) =
      (a * t₁ + b * t₂) / |x| ^ p by ring] at hconc
    linarith [mul_le_mul_of_nonneg_left hconc hxp.le]

private lemma abs_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmax : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := by ring
  calc |a + b| ^ p
      ≤ (2 * max |a| |b|) ^ p := rpow_le_rpow (abs_nonneg _) hmax hp_pos.le
    _ = 2 ^ p * (max |a| |b|) ^ p := mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg a))
    _ ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := mul_le_mul_of_nonneg_left (by
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h]; linarith [rpow_nonneg (abs_nonneg a) p]
        · rw [max_eq_left h]; linarith [rpow_nonneg (abs_nonneg b) p])
        (rpow_nonneg (by norm_num) p)

private lemma integrable_abs_rpow_of_map {μ : Measure ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hint : Integrable id (μ.map (fun x : ℝ ↦ |x| ^ p))) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ :=
  (integrable_map_measure aestronglyMeasurable_id
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp).aemeasurable).mp hint

private lemma ae_nonneg_map_abs_rpow (μ : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∀ᵐ t ∂(μ.map (fun x : ℝ ↦ |x| ^ p)), 0 ≤ t :=
  (ae_map_iff (continuous_abs.rpow_const fun _ ↦ Or.inr hp).aemeasurable measurableSet_Ici).mpr
    (ae_of_all μ fun x ↦ rpow_nonneg (abs_nonneg x) p)

private lemma integrable_symmPowerProfile_comp_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) (hμ_id : Integrable id μ) (hμ0 : ∀ᵐ t ∂μ, 0 ≤ t) (s c : ℝ) :
    Integrable (fun t ↦ symmPowerProfile s p (|c| ^ p * t)) μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmeas : Measurable (fun t : ℝ ↦ symmPowerProfile s p (|c| ^ p * t)) := by
    unfold symmPowerProfile; fun_prop
  have hdom := (((integrable_const (|s| ^ p)).add (hμ_id.norm.const_mul (|c| ^ p))).const_mul
    (2 ^ p)).const_mul 2
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hμ0] with t ht
  rw [Real.norm_of_nonneg (symmPowerProfile_nonneg s p _), symmPowerProfile_apply]
  have hpow : |(|c| ^ p * t) ^ p⁻¹| ^ p = |c| ^ p * t := by
    have hnn := mul_nonneg (rpow_nonneg (abs_nonneg c) p) ht
    rw [abs_of_nonneg (rpow_nonneg hnn p⁻¹), rpow_inv_rpow hnn hp_pos.ne']
  have h1 := abs_add_rpow_le hp s ((|c| ^ p * t) ^ p⁻¹)
  have h2 := abs_add_rpow_le hp s (-((|c| ^ p * t) ^ p⁻¹))
  rw [abs_neg, hpow] at h2; rw [hpow] at h1
  have hnorm_t : ‖id t‖ = t := Real.norm_of_nonneg ht
  change |s + (|c| ^ p * t) ^ p⁻¹| ^ p + |s - (|c| ^ p * t) ^ p⁻¹| ^ p ≤
      2 * (2 ^ p * (|s| ^ p + |c| ^ p * ‖id t‖))
  rw [hnorm_t, sub_eq_add_neg]; linarith

private lemma integral_add_mul_rpow_eq_half {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_symm : μ.map Neg.neg = μ) {p : ℝ} (hp : 1 ≤ p)
    (hμp : Integrable (fun x : ℝ ↦ |x| ^ p) μ) (s c : ℝ) :
    ∫ x, |s + c * x| ^ p ∂μ =
      (1 / 2 : ℝ) * ∫ t, symmPowerProfile s p (|c| ^ p * t) ∂(μ.map (fun x : ℝ ↦ |x| ^ p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hint_c : ∀ d : ℝ, Integrable (fun x : ℝ ↦ |s + d * x| ^ p) μ := fun d ↦
    (((integrable_const (|s| ^ p)).add (hμp.const_mul (|d| ^ p))).const_mul (2 ^ p)).mono'
      (by fun_prop) (ae_of_all μ fun x ↦ by
        rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
        change |s + d * x| ^ p ≤ 2 ^ p * (|s| ^ p + |d| ^ p * |x| ^ p)
        simpa only [abs_mul, mul_rpow (abs_nonneg d) (abs_nonneg x)] using
          abs_add_rpow_le hp s (d * x))
  have hint_neg : Integrable (fun x : ℝ ↦ |s - c * x| ^ p) μ :=
    (hint_c (-c)).congr (ae_of_all μ fun x ↦ by simp only [sub_eq_add_neg, neg_mul])
  have hneg_eq : ∫ x, |s - c * x| ^ p ∂μ = ∫ x, |s + c * x| ^ p ∂μ := by
    conv_rhs => rw [← hμ_symm]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    congr 1; ext x; congr 2; ring
  have hsymm : ∀ x : ℝ, |s + c * x| ^ p + |s - c * x| ^ p =
      symmPowerProfile s p (|c| ^ p * |x| ^ p) := fun x ↦ by
    have hpow : (|c| ^ p * |x| ^ p) ^ p⁻¹ = |c * x| := by
      rw [← mul_rpow (abs_nonneg c) (abs_nonneg x), ← abs_mul,
        rpow_rpow_inv (abs_nonneg _) hp_pos.ne']
    rw [symmPowerProfile_apply, hpow]
    rcases le_or_gt 0 (c * x) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, sub_neg_eq_add, show s + -(c * x) = s - c * x by ring, add_comm]
  have hm : AEMeasurable (fun x : ℝ ↦ |x| ^ p) μ :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).aemeasurable
  have hmap : ∫ t, symmPowerProfile s p (|c| ^ p * t) ∂(μ.map (fun x : ℝ ↦ |x| ^ p)) =
      ∫ x, symmPowerProfile s p (|c| ^ p * |x| ^ p) ∂μ :=
    integral_map hm (by unfold symmPowerProfile; fun_prop : Measurable _).aestronglyMeasurable
  rw [hmap, show ∫ x, symmPowerProfile s p (|c| ^ p * |x| ^ p) ∂μ =
      ∫ x, (|s + c * x| ^ p + |s - c * x| ^ p) ∂μ from
      integral_congr_ae (ae_of_all μ fun x ↦ (hsymm x).symm),
    integral_add (hint_c c) hint_neg, hneg_eq]
  ring

/-- **One-variable symmetric replacement, `1 ≤ p ≤ 2`**: if `μ` and `ν` are symmetric probability
measures on `ℝ` with `|X|^p ≼_cx |Y|^p`, then `∫ |s + c * x|^p dμ ≤ ∫ |s + c * y|^p dν` for all
`s, c : ℝ`. -/
theorem integral_add_mul_rpow_le_of_convexOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_symm : μ.map Neg.neg = μ) (hν_symm : ν.map Neg.neg = ν)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hcx : ConvexOrder (μ.map (fun x : ℝ ↦ |x| ^ p)) (ν.map (fun x : ℝ ↦ |x| ^ p)))
    (s c : ℝ) :
    ∫ x, |s + c * x| ^ p ∂μ ≤ ∫ y, |s + c * y| ^ p ∂ν := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [integral_add_mul_rpow_eq_half hμ_symm hp1
      (integrable_abs_rpow_of_map hp_pos.le hcx.hasFiniteFirstMoment_left.integrable_id) s c,
    integral_add_mul_rpow_eq_half hν_symm hp1
      (integrable_abs_rpow_of_map hp_pos.le hcx.hasFiniteFirstMoment_right.integrable_id) s c]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ symmPowerProfile s p (|c| ^ p * t)) :=
    ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
      have hc := rpow_nonneg (abs_nonneg c) p
      simpa only [smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (|c| ^ p)] using
        (convexOn_symmPowerProfile hp1 hp2 s).2 (mul_nonneg hc ht₁) (mul_nonneg hc ht₂) ha hb hab⟩
  have hcont : ContinuousOn (fun t ↦ symmPowerProfile s p (|c| ^ p * t)) (Set.Ici 0) :=
    (continuousOn_symmPowerProfile s hp_pos).comp (continuous_const_mul (|c| ^ p)).continuousOn
      fun _ ht ↦ mul_nonneg (rpow_nonneg (abs_nonneg c) p) ht
  have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  exact hcx.integral_le_of_convexOn_Ici (ae_nonneg_map_abs_rpow μ hp_pos.le)
    (ae_nonneg_map_abs_rpow ν hp_pos.le) hconv hcont
    (integrable_symmPowerProfile_comp_mul hp1 hcx.hasFiniteFirstMoment_left.integrable_id
      (ae_nonneg_map_abs_rpow μ hp_pos.le) s c)
    (integrable_symmPowerProfile_comp_mul hp1 hcx.hasFiniteFirstMoment_right.integrable_id
      (ae_nonneg_map_abs_rpow ν hp_pos.le) s c)

/-- **One-variable symmetric replacement, `p ≥ 2`**: if `μ` and `ν` are symmetric probability
measures on `ℝ` with `|X|^p ≼_cx |Y|^p`, then `∫ |s + c * y|^p dν ≤ ∫ |s + c * x|^p dμ` for all
`s, c : ℝ`. -/
theorem integral_add_mul_rpow_ge_of_convexOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_symm : μ.map Neg.neg = μ) (hν_symm : ν.map Neg.neg = ν)
    {p : ℝ} (hp2 : 2 ≤ p)
    (hcx : ConvexOrder (μ.map (fun x : ℝ ↦ |x| ^ p)) (ν.map (fun x : ℝ ↦ |x| ^ p)))
    (s c : ℝ) :
    ∫ y, |s + c * y| ^ p ∂ν ≤ ∫ x, |s + c * x| ^ p ∂μ := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [integral_add_mul_rpow_eq_half hμ_symm hp1
      (integrable_abs_rpow_of_map hp_pos.le hcx.hasFiniteFirstMoment_left.integrable_id) s c,
    integral_add_mul_rpow_eq_half hν_symm hp1
      (integrable_abs_rpow_of_map hp_pos.le hcx.hasFiniteFirstMoment_right.integrable_id) s c]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t ↦ symmPowerProfile s p (|c| ^ p * t)) :=
    ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
      have hc := rpow_nonneg (abs_nonneg c) p
      simpa only [smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (|c| ^ p)] using
        (concaveOn_symmPowerProfile hp2 s).2 (mul_nonneg hc ht₁) (mul_nonneg hc ht₂) ha hb hab⟩
  have hcont : ContinuousOn (fun t ↦ symmPowerProfile s p (|c| ^ p * t)) (Set.Ici 0) :=
    (continuousOn_symmPowerProfile s hp_pos).comp (continuous_const_mul (|c| ^ p)).continuousOn
      fun _ ht ↦ mul_nonneg (rpow_nonneg (abs_nonneg c) p) ht
  have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  exact hcx.integral_ge_of_concaveOn_Ici (ae_nonneg_map_abs_rpow μ hp_pos.le)
    (ae_nonneg_map_abs_rpow ν hp_pos.le) hconc hcont
    (integrable_symmPowerProfile_comp_mul hp1 hcx.hasFiniteFirstMoment_left.integrable_id
      (ae_nonneg_map_abs_rpow μ hp_pos.le) s c)
    (integrable_symmPowerProfile_comp_mul hp1 hcx.hasFiniteFirstMoment_right.integrable_id
      (ae_nonneg_map_abs_rpow ν hp_pos.le) s c)

private lemma abs_sum_rpow_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (u : ι → ℝ) :
    |∑ i, u i| ^ p ≤ (Fintype.card ι : ℝ) ^ p * ∑ i, |u i| ^ p := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |u i|) hne
    have hsum : |∑ i, u i| ≤ (Fintype.card ι : ℝ) * |u i₀| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    calc |∑ i, u i| ^ p
        ≤ ((Fintype.card ι : ℝ) * |u i₀|) ^ p := rpow_le_rpow (abs_nonneg _) hsum hp.le
      _ = (Fintype.card ι : ℝ) ^ p * |u i₀| ^ p := mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)
      _ ≤ (Fintype.card ι : ℝ) ^ p * ∑ i, |u i| ^ p := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ rpow_nonneg (abs_nonneg (u i)) p) (Finset.mem_univ i₀))
          (rpow_nonneg (Nat.cast_nonneg _) p)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne, zero_rpow hp.ne']

private lemma measurable_add_sum_rpow {ι : Type*} [Fintype ι] (s p : ℝ) (a : ι → ℝ) :
    Measurable (fun x : ι → ℝ ↦ |s + ∑ i, a i * x i| ^ p) := by
  have hsum : Measurable (fun x : ι → ℝ ↦ ∑ i, a i * x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  exact (continuous_abs.measurable.comp (measurable_const.add hsum)).pow_const p

private lemma integrable_add_sum_rpow_pi {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {p : ℝ} (hp : 1 ≤ p) (hμp : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ p) (μ i))
    (s : ℝ) (a : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |s + ∑ i, a i * x i| ^ p) (Measure.pi μ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcoord : ∀ i : ι, Integrable (fun x : ι → ℝ ↦ |a i * x i| ^ p) (Measure.pi μ) := fun i ↦
    ((measurePreserving_eval μ i).integrable_comp_of_integrable
      ((hμp i).const_mul (|a i| ^ p))).congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply, abs_mul, mul_rpow (abs_nonneg (a i)) (abs_nonneg (x i))])
  have hdom := ((integrable_const (|s| ^ p)).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul
      ((Fintype.card ι : ℝ) ^ p))).const_mul (2 ^ p)
  refine hdom.mono' (measurable_add_sum_rpow s p a).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
  change |s + ∑ i, a i * x i| ^ p ≤
    2 ^ p * (|s| ^ p + (Fintype.card ι : ℝ) ^ p * ∑ i, |a i * x i| ^ p)
  exact (abs_add_rpow_le hp s (∑ i, a i * x i)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (abs_sum_rpow_le hp_pos _) _)
      (rpow_nonneg (by norm_num) p))

private lemma piFinSuccAbove_zero_sum {m : ℕ} (a : Fin (m + 1) → ℝ) (z : ℝ × (Fin m → ℝ)) :
    ∑ i, a i * ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm z) i =
      a 0 * z.1 + ∑ j : Fin m, a j.succ * z.2 j := by
  simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma integral_add_sum_rpow_fin_le_of_step {n : ℕ} {μ ν : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℝ} (hp : 1 ≤ p)
    (hμp : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ p) (μ i))
    (hνp : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ p) (ν i))
    (hstep : ∀ (i : Fin n) (s c : ℝ),
      ∫ x, |s + c * x| ^ p ∂(μ i) ≤ ∫ y, |s + c * y| ^ p ∂(ν i))
    (a : Fin n → ℝ) (s : ℝ) :
    ∫ x, |s + ∑ i, a i * x i| ^ p ∂(Measure.pi μ) ≤
      ∫ y, |s + ∑ i, a i * y i| ^ p ∂(Measure.pi ν) := by
  induction n generalizing s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, integral_const, probReal_univ,
      one_smul, le_rfl]
  | succ m ih =>
    have hprod_int : ∀ (η₀ : Measure ℝ) (η' : Fin m → Measure ℝ)
        [IsProbabilityMeasure η₀] [∀ j, IsProbabilityMeasure (η' j)],
        Integrable (fun x : ℝ ↦ |x| ^ p) η₀ →
        (∀ j, Integrable (fun x : ℝ ↦ |x| ^ p) (η' j)) →
        Integrable (fun z : ℝ × (Fin m → ℝ) ↦
          |(s + a 0 * z.1) + ∑ j : Fin m, a j.succ * z.2 j| ^ p)
          (η₀.prod (Measure.pi η')) := fun η₀ η' h0p h'p h0 h' ↦ by
      let ξ : Fin (m + 1) → Measure ℝ := Fin.cons η₀ η'
      have : ∀ i, IsProbabilityMeasure (ξ i) := Fin.cases h0p h'p
      have hξp : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ p) (ξ i) := Fin.cases h0 h'
      have hmp := (measurePreserving_piFinSuccAbove ξ 0).symm
      have hξ0 : ξ 0 = η₀ := rfl
      have hξs : (fun j : Fin m ↦ ξ (Fin.succAbove 0 j)) = η' := by ext j; simp [ξ]
      rw [hξ0, hξs] at hmp
      refine (hmp.integrable_comp_of_integrable (integrable_add_sum_rpow_pi hp hξp s a)).congr
        (ae_of_all _ fun z ↦ ?_)
      simp only [Function.comp_apply, piFinSuccAbove_zero_sum, add_assoc]
    have hsplit : ∀ (η : Fin (m + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (η i)],
        (∀ i, Integrable (fun x : ℝ ↦ |x| ^ p) (η i)) →
        ∫ x, |s + ∑ i, a i * x i| ^ p ∂(Measure.pi η) =
          ∫ x₀, (∫ x', |(s + a 0 * x₀) + ∑ j : Fin m, a j.succ * x' j| ^ p
            ∂(Measure.pi fun j ↦ η j.succ)) ∂(η 0) := fun η _ hηp ↦ by
      have hmp := (measurePreserving_piFinSuccAbove η 0).symm
      have hηs : (fun j : Fin m ↦ η (Fin.succAbove 0 j)) = fun j ↦ η j.succ := by ext j; simp
      rw [hηs] at hmp
      rw [← hmp.integral_comp' (g := fun x ↦ |s + ∑ i, a i * x i| ^ p)]
      have hfun : (fun z : ℝ × (Fin m → ℝ) ↦
          |s + ∑ i, a i * ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm z) i| ^ p) =
          fun z ↦ |(s + a 0 * z.1) + ∑ j : Fin m, a j.succ * z.2 j| ^ p := by
        ext z; rw [piFinSuccAbove_zero_sum, add_assoc]
      rw [hfun, integral_prod _ (hprod_int (η 0) (fun j ↦ η j.succ) (hηp 0) (fun j ↦ hηp j.succ))]
    rw [hsplit μ hμp, hsplit ν hνp]
    have hL := hprod_int (μ 0) (fun j ↦ μ j.succ) (hμp 0) (fun j ↦ hμp j.succ)
    have hM := hprod_int (μ 0) (fun j ↦ ν j.succ) (hμp 0) (fun j ↦ hνp j.succ)
    have hR := hprod_int (ν 0) (fun j ↦ ν j.succ) (hνp 0) (fun j ↦ hνp j.succ)
    have h1 : ∫ x₀, (∫ x', |(s + a 0 * x₀) + ∑ j : Fin m, a j.succ * x' j| ^ p
          ∂(Measure.pi fun j ↦ μ j.succ)) ∂(μ 0) ≤
        ∫ x₀, (∫ y', |(s + a 0 * x₀) + ∑ j : Fin m, a j.succ * y' j| ^ p
          ∂(Measure.pi fun j ↦ ν j.succ)) ∂(μ 0) :=
      integral_mono hL.integral_prod_left hM.integral_prod_left fun x₀ ↦
        ih (fun j ↦ hμp j.succ) (fun j ↦ hνp j.succ) (fun j ↦ hstep j.succ)
          (fun j ↦ a j.succ) (s + a 0 * x₀)
    have h2 : ∫ x₀, (∫ y', |(s + a 0 * x₀) + ∑ j : Fin m, a j.succ * y' j| ^ p
          ∂(Measure.pi fun j ↦ ν j.succ)) ∂(μ 0) ≤
        ∫ y₀, (∫ y', |(s + a 0 * y₀) + ∑ j : Fin m, a j.succ * y' j| ^ p
          ∂(Measure.pi fun j ↦ ν j.succ)) ∂(ν 0) := by
      rw [← integral_prod _ hM, integral_prod_symm _ hM, ← integral_prod _ hR,
        integral_prod_symm _ hR]
      refine integral_mono hM.integral_prod_right hR.integral_prod_right fun y' ↦ ?_
      simp_rw [show ∀ x₀ : ℝ, (s + a 0 * x₀) + ∑ j : Fin m, a j.succ * y' j =
          (s + ∑ j : Fin m, a j.succ * y' j) + a 0 * x₀ from fun _ ↦ by ring]
      exact hstep 0 (s + ∑ j : Fin m, a j.succ * y' j) (a 0)
    exact h1.trans h2

private lemma integral_abs_sum_rpow_equiv {ι : Type*} [Fintype ι]
    (η : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (η i)] (p : ℝ) (a : ι → ℝ) :
    ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi η) =
      ∫ x, |(0 : ℝ) + ∑ j : Fin (Fintype.card ι), a ((Fintype.equivFin ι).symm j) * x j| ^ p
        ∂(Measure.pi fun j ↦ η ((Fintype.equivFin ι).symm j)) := by
  let e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft η e.symm
  rw [← hmp.integral_comp' (g := fun x ↦ |∑ i, a i * x i| ^ p)]
  congr 1; ext x; simp only [zero_add]
  congr 2
  refine (Fintype.sum_equiv e.symm _ _ fun j ↦ ?_).symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm x) (e.symm j) = x j :=
    Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) (e := e.symm) x j
  rw [he]

/-- **Symmetric replacement theorem (`1 ≤ p ≤ 2`)**: if `μ, ν : ι → Measure ℝ` are finite families
of symmetric probability measures whose `p`-th absolute power laws satisfy
`ConvexOrder ((μ i).map (|·|^p)) ((ν i).map (|·|^p))` for every `i`, then for every coefficient
vector `a : ι → ℝ`,
`∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi μ) ≤ ∫ y, |∑ i, a i * y i| ^ p ∂(Measure.pi ν)`. -/
theorem integral_abs_sum_rpow_le_of_convexOrder {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ_symm : ∀ i, (μ i).map Neg.neg = μ i) (hν_symm : ∀ i, (ν i).map Neg.neg = ν i)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hcx : ∀ i, ConvexOrder ((μ i).map (fun x : ℝ ↦ |x| ^ p)) ((ν i).map (fun x : ℝ ↦ |x| ^ p)))
    (a : ι → ℝ) :
    ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi μ) ≤ ∫ y, |∑ i, a i * y i| ^ p ∂(Measure.pi ν) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [integral_abs_sum_rpow_equiv μ p a, integral_abs_sum_rpow_equiv ν p a]
  exact integral_add_sum_rpow_fin_le_of_step hp1
    (fun j ↦ integrable_abs_rpow_of_map hp_pos.le
      (hcx ((Fintype.equivFin ι).symm j)).hasFiniteFirstMoment_left.integrable_id)
    (fun j ↦ integrable_abs_rpow_of_map hp_pos.le
      (hcx ((Fintype.equivFin ι).symm j)).hasFiniteFirstMoment_right.integrable_id)
    (fun j s c ↦ integral_add_mul_rpow_le_of_convexOrder
      (hμ_symm ((Fintype.equivFin ι).symm j)) (hν_symm ((Fintype.equivFin ι).symm j))
      hp1 hp2 (hcx ((Fintype.equivFin ι).symm j)) s c)
    (fun j ↦ a ((Fintype.equivFin ι).symm j)) 0

/-- **Symmetric replacement theorem (`p ≥ 2`)**: if `μ, ν : ι → Measure ℝ` are finite families of
symmetric probability measures whose `p`-th absolute power laws satisfy
`ConvexOrder ((μ i).map (|·|^p)) ((ν i).map (|·|^p))` for every `i`, then for every coefficient
vector `a : ι → ℝ`,
`∫ y, |∑ i, a i * y i| ^ p ∂(Measure.pi ν) ≤ ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi μ)`. -/
theorem integral_abs_sum_rpow_ge_of_convexOrder {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ_symm : ∀ i, (μ i).map Neg.neg = μ i) (hν_symm : ∀ i, (ν i).map Neg.neg = ν i)
    {p : ℝ} (hp2 : 2 ≤ p)
    (hcx : ∀ i, ConvexOrder ((μ i).map (fun x : ℝ ↦ |x| ^ p)) ((ν i).map (fun x : ℝ ↦ |x| ^ p)))
    (a : ι → ℝ) :
    ∫ y, |∑ i, a i * y i| ^ p ∂(Measure.pi ν) ≤ ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi μ) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [integral_abs_sum_rpow_equiv ν p a, integral_abs_sum_rpow_equiv μ p a]
  exact integral_add_sum_rpow_fin_le_of_step hp1
    (fun j ↦ integrable_abs_rpow_of_map hp_pos.le
      (hcx ((Fintype.equivFin ι).symm j)).hasFiniteFirstMoment_right.integrable_id)
    (fun j ↦ integrable_abs_rpow_of_map hp_pos.le
      (hcx ((Fintype.equivFin ι).symm j)).hasFiniteFirstMoment_left.integrable_id)
    (fun j s c ↦ integral_add_mul_rpow_ge_of_convexOrder
      (hμ_symm ((Fintype.equivFin ι).symm j)) (hν_symm ((Fintype.equivFin ι).symm j))
      hp2 (hcx ((Fintype.equivFin ι).symm j)) s c)
    (fun j ↦ a ((Fintype.equivFin ι).symm j)) 0

/-- **Sharpness witness (`p < 2`)**: at `p = 1`, `symmPowerProfile 1 1` is not concave on
`[0, ∞)`. -/
theorem not_concaveOn_symmPowerProfile_one :
    ¬ ConcaveOn ℝ (Set.Ici 0) (symmPowerProfile 1 1) := by
  intro hconc
  have h := hconc.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 by norm_num,
    symmPowerProfile_one 1 (by norm_num : (0 : ℝ) ≤ 0),
    symmPowerProfile_one 1 (by norm_num : (0 : ℝ) ≤ 2),
    symmPowerProfile_one 1 (by norm_num : (0 : ℝ) ≤ 1), abs_one] at h
  norm_num at h

/-- **Sharpness witness (`p > 2`)**: at `p = 3`, `symmPowerProfile 1 3` is not convex on
`[0, ∞)`. -/
theorem not_convexOn_symmPowerProfile_three :
    ¬ ConvexOn ℝ (Set.Ici 0) (symmPowerProfile 1 3) := by
  intro hconv
  have h := hconv.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (8 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 7 / 8 by norm_num) (show (0 : ℝ) ≤ 1 / 8 by norm_num) (by norm_num)
  have h8 : (8 : ℝ) ^ (3 : ℝ)⁻¹ = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, rpow_rpow_inv (by norm_num) (by norm_num)]
  simp only [smul_eq_mul, show (7 / 8 : ℝ) * 0 + 1 / 8 * 8 = 1 by norm_num,
    symmPowerProfile_apply, zero_rpow (by norm_num : (3 : ℝ)⁻¹ ≠ 0), one_rpow, h8] at h
  norm_num at h

end SymmetricReplacement

end ProbabilityTheory
