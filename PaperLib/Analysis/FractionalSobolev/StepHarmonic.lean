module

public import PaperLib.Analysis.FractionalSobolev.UnitStepHarmonic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The 1D Odd Exterior-Step Fractional Harmonic Profile

For `0 < s < 1` and `R > 0`, this module proves that the rescaled odd exterior-step profile
`ζ_R(x) = R * ζ₁(x / R)` (`oneDimStepHarmonic s R`) solves `(-Δ)^s ζ_R = 0` pointwise on `(-R, R)`
and establishes the continuity and locally uniform convergence `q_R(x) = ζ_R(x) / x → c₀(s) > 0`
in `C_loc(ℝ)` as `R → ∞` under standard Lean axioms.

## Main declarations

* `TauCeti.RealFracSobolev.oneDimStepHarmonic`
* `TauCeti.RealFracSobolev.oneDimStepSlopeConst`
* `TauCeti.RealFracSobolev.oneDimStepSlope`
* `TauCeti.RealFracSobolev.fracLaplacianPointwise_oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.continuous_oneDimStepHarmonic`
* `TauCeti.RealFracSobolev.isLocC11On_oneDimStepHarmonic`
* `TauCeti.RealFracSobolev.memWeightedLs_oneDimStepHarmonic`
* `TauCeti.RealFracSobolev.fracLaplacianPointwise_oneDimStepHarmonic`
* `TauCeti.RealFracSobolev.oneDimStepSlopeConst_pos`
* `TauCeti.RealFracSobolev.continuous_oneDimStepSlope`
* `TauCeti.RealFracSobolev.tendsto_oneDimStepSlope_uniformOn_compact`
* `TauCeti.RealFracSobolev.not_tendstoUniformly_oneDimStepSlope_univ`
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

section StepHarmonic

/-- Scaled odd exterior-step `s`-harmonic profile `ζ_R(x) = R * ζ₁(x / R)`. -/
def oneDimStepHarmonic (s R x : ℝ) : ℝ :=
  R * oneDimStepHarmonicUnit s (x / R)

theorem oneDimStepHarmonic_def (s R x : ℝ) :
    oneDimStepHarmonic s R x = R * oneDimStepHarmonicUnit s (x / R) := by
  rfl

@[simp]
theorem oneDimStepHarmonic_zero (s R : ℝ) :
    oneDimStepHarmonic s R 0 = 0 := by
  simp [oneDimStepHarmonic]

/-- Positive asymptotic slope constant `c₀(s) = 2 a_s ∫_1^∞ (t^2 (t^2 - 1)^s)⁻¹ dt`. -/
def oneDimStepSlopeConst (s : ℝ) : ℝ :=
  2 * oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), (t ^ 2 * (t ^ 2 - 1) ^ s)⁻¹

theorem oneDimStepSlopeConst_def (s : ℝ) :
    oneDimStepSlopeConst s =
      2 * oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), (t ^ 2 * (t ^ 2 - 1) ^ s)⁻¹ := by
  rfl

/-- Difference-quotient profile `q_R(x) = ζ_R(x) / x` (`x ≠ 0`), continuously extended by
`q_R(0) = c₀(s)`. -/
def oneDimStepSlope (s R x : ℝ) : ℝ :=
  if x = 0 then oneDimStepSlopeConst s else oneDimStepHarmonic s R x / x

theorem oneDimStepSlope_def (s R x : ℝ) :
    oneDimStepSlope s R x =
      if x = 0 then oneDimStepSlopeConst s else oneDimStepHarmonic s R x / x := by
  rfl

@[simp]
theorem oneDimStepSlope_zero (s R : ℝ) :
    oneDimStepSlope s R 0 = oneDimStepSlopeConst s := by
  simp [oneDimStepSlope]

theorem oneDimStepSlope_of_ne_zero {s R x : ℝ} (hx : x ≠ 0) :
    oneDimStepSlope s R x = oneDimStepHarmonic s R x / x := by
  simp [oneDimStepSlope, hx]

/-- **Pointwise `s`-harmonicity of `oneDimStepHarmonicUnit s` on `(-1, 1)`**: for `0 < s < 1` and
`x ∈ (-1, 1)`, `fracLaplacianPointwise s (oneDimStepHarmonicUnit s) x = 0`. -/
theorem fracLaplacianPointwise_oneDimStepHarmonicUnit {s x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    fracLaplacianPointwise s (oneDimStepHarmonicUnit s) x = 0 := by
  let ζ_int : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (oneDimStepHarmonicUnit s)
  let ζ_ext : ℝ → ℝ := (Ioo (-1 : ℝ) 1)ᶜ.indicator (oneDimStepHarmonicUnit s)
  have hsum_ζ : oneDimStepHarmonicUnit s = ζ_int + ζ_ext := by
    ext y; dsimp only [ζ_int, ζ_ext, Pi.add_apply]
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hy, indicator_of_notMem (not_not.mpr hy), add_zero]
    · rw [indicator_of_notMem hy, indicator_of_mem hy, zero_add]
  have hζ_int_ls : MemWeightedLs s ζ_int :=
    memWeightedLs_of_bounded_aestronglyMeasurable hs₀ zero_le_one
      ((continuous_oneDimStepHarmonicUnit hs₀ hs₁).aestronglyMeasurable.indicator measurableSet_Ioo)
      fun y ↦ by
        dsimp only [ζ_int]
        by_cases hy : y ∈ Ioo (-1 : ℝ) 1
        · rw [indicator_of_mem hy]; exact abs_oneDimStepHarmonicUnit_le_one hs₀ hs₁ y
        · rw [indicator_of_notMem hy, abs_zero]; exact zero_le_one
  have hζ_ext_ls : MemWeightedLs s ζ_ext :=
    memWeightedLs_of_bounded_aestronglyMeasurable hs₀ zero_le_one
      ((continuous_oneDimStepHarmonicUnit hs₀ hs₁).aestronglyMeasurable.indicator
        measurableSet_Ioo.compl)
      fun y ↦ by
        dsimp only [ζ_ext]
        by_cases hy : y ∈ (Ioo (-1 : ℝ) 1)ᶜ
        · rw [indicator_of_mem hy]; exact abs_oneDimStepHarmonicUnit_le_one hs₀ hs₁ y
        · rw [indicator_of_notMem hy, abs_zero]; exact zero_le_one
  have hζ_int_c11 : MeasureTheory.IsLocC11On ζ_int (Ioo (-1 : ℝ) 1) := by
    rw [MeasureTheory.isLocC11On_iff]
    have heq_oo : EqOn ζ_int (oneDimStepHarmonicUnit s) (Ioo (-1 : ℝ) 1) :=
      fun y hy ↦ indicator_of_mem hy _
    obtain ⟨hd, hlip⟩ :=
      (MeasureTheory.isLocC11On_iff _ _).mp (isLocC11On_oneDimStepHarmonicUnit hs₀ hs₁)
    refine ⟨hd.congr heq_oo, fun y₀ hy₀ ↦ ?_⟩
    obtain ⟨r, hr, L, hsub, hl⟩ := hlip y₀ hy₀
    have hfd_eq : ∀ y ∈ ball y₀ r, fderiv ℝ ζ_int y = fderiv ℝ (oneDimStepHarmonicUnit s) y :=
      fun y hy ↦ (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds (hsub hy), heq_oo⟩).fderiv_eq
    refine ⟨r, hr, L, hsub, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    rw [hfd_eq y hy, hfd_eq z hz]
    exact hl.dist_le_mul y hy z hz
  have hζ_ext_c11 : MeasureTheory.IsLocC11On ζ_ext (Ioo (-1 : ℝ) 1) := by
    rw [MeasureTheory.isLocC11On_iff]
    have heq0 : EqOn ζ_ext 0 (Ioo (-1 : ℝ) 1) :=
      fun y hy ↦ indicator_of_notMem (not_not.mpr hy) _
    refine ⟨differentiableOn_const 0 |>.congr heq0, fun y₀ hy₀ ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo y₀ hy₀
    have hfd0 : ∀ y ∈ ball y₀ r, fderiv ℝ ζ_ext y = 0 := fun y hy ↦ by
      have hev : ζ_ext =ᶠ[𝓝 y] (0 : ℝ → ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds (hsub hy), heq0⟩
      rw [hev.fderiv_eq]; simp
    refine ⟨r, hr, 0, hsub, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    rw [hfd0 y hy, hfd0 z hz, dist_self, NNReal.coe_zero, zero_mul]
  have hint_sd_int := MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁ hζ_int_c11
    hζ_int_ls hx
  have hint_sd_ext := MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁ hζ_ext_c11
    hζ_ext_ls hx
  rw [hsum_ζ, MeasureTheory.fracLaplacianPointwise_add hint_sd_int hint_sd_ext]
  set c₁ : ℝ := MeasureTheory.fractionalKernelConst 1 (2 * s)
  -- 1. Compute `fracLaplacianPointwise s ζ_ext x`:
  have hlap_ext : fracLaplacianPointwise s ζ_ext x =
      -c₁ * ∫ t in Ioi (1 : ℝ), ((t - x) ^ (-(1 + 2 * s)) - (t + x) ^ (-(1 + 2 * s))) := by
    rw [fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one]
    simp_rw [Real.norm_eq_abs]
    have hζx0 : ζ_ext x = 0 := indicator_of_notMem (not_not.mpr hx) _
    have hy_int : Integrable (fun y : ℝ ↦ ζ_ext y / |y - x| ^ (1 + 2 * s)) volume := by
      set δ_x : ℝ := min (1 - x) (1 + x)
      have hδ_pos : 0 < δ_x := lt_min (sub_pos.mpr hx.2) (by linarith [hx.1])
      have hdom : IntegrableOn (fun y : ℝ ↦ (|y - x| ^ (1 + 2 * s))⁻¹) (ball x δ_x)ᶜ volume := by
        have hc := integrableOn_exterior_fracKernel hs₀ (V := ball x δ_x) isOpen_ball
          (memWeightedLs_const (E := ℝ) hs₀ 1) (x := x) (mem_ball_self hδ_pos)
        exact hc.congr_fun (fun y _ ↦ by
          dsimp only
          rw [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, abs_sub_comm x y, one_div])
          isOpen_ball.measurableSet.compl
      rw [← integrableOn_univ]
      have huniv : (univ : Set ℝ) = ball x δ_x ∪ (ball x δ_x)ᶜ := ( union_compl_self _ ).symm
      rw [huniv]
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_zero (μ := volume) (s := ball x δ_x)).congr_fun (fun y hy ↦ ?_)
          isOpen_ball.measurableSet
        rw [mem_ball, Real.dist_eq] at hy
        have hy_oo : y ∈ Ioo (-1 : ℝ) 1 := ⟨by
          have : δ_x ≤ 1 + x := min_le_right _ _; linarith [(abs_lt.mp hy).1], by
          have : δ_x ≤ 1 - x := min_le_left _ _; linarith [(abs_lt.mp hy).2]⟩
        have hnot_c : y ∉ (Ioo (-1 : ℝ) 1)ᶜ := fun hc ↦ hc hy_oo
        dsimp only [ζ_ext, Pi.zero_apply]
        rw [indicator_of_notMem hnot_c, zero_div]
      · refine hdom.mono' ?_ ?_
        · have hinv_m : ContinuousOn (fun y : ℝ ↦ (|y - x| ^ (1 + 2 * s))⁻¹) (ball x δ_x)ᶜ :=
            ContinuousOn.inv₀ (((continuousOn_id.sub continuousOn_const).abs.rpow_const
              fun _ _ ↦ Or.inr (by positivity))) fun y hy ↦ (Real.rpow_pos_of_pos
                (abs_pos.mpr (sub_ne_zero.mpr fun heq : y = x ↦
                  hy (by rw [heq]; exact mem_ball_self hδ_pos))) _).ne'
          exact ((hζ_ext_ls.aestronglyMeasurable.restrict.mul
            (hinv_m.aestronglyMeasurable isOpen_ball.measurableSet.compl)).congr
            (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
        · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y _
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← one_div]
          exact div_le_div_of_nonneg_right (by
            dsimp only [ζ_ext]
            by_cases hy : y ∈ (Ioo (-1 : ℝ) 1)ᶜ
            · rw [indicator_of_mem hy]; exact abs_oneDimStepHarmonicUnit_le_one hs₀ hs₁ y
            · rw [indicator_of_notMem hy, abs_zero]; exact zero_le_one)
            (Real.rpow_nonneg (abs_nonneg _) _)
    have hh1 : Integrable (fun h : ℝ ↦ ζ_ext (x + h) / |h| ^ (1 + 2 * s)) volume := by
      have hc := ((measurePreserving_add_left (volume : Measure ℝ) x).integrable_comp_emb
        (MeasurableEquiv.addLeft x).measurableEmbedding).mpr hy_int
      exact hc.congr (.of_forall fun h ↦ by
        dsimp only [Function.comp_apply]; rw [add_sub_cancel_left])
    have hh2 : Integrable (fun h : ℝ ↦ ζ_ext (x - h) / |h| ^ (1 + 2 * s)) volume := by
      have hmp : MeasurePreserving (fun h : ℝ ↦ x - h) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure ℝ) x).comp
            (Measure.measurePreserving_neg volume)
      have hc := (hmp.integrable_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hy_int
      exact hc.congr (.of_forall fun h ↦ by
        dsimp only [Function.comp_apply]; rw [show x - h - x = -h by ring, abs_neg])
    have hsplit_h : (∫ h : ℝ, (ζ_ext (x + h) + ζ_ext (x - h) - 2 * ζ_ext x) / |h| ^ (1 + 2 * s)) =
        2 * ∫ y : ℝ, ζ_ext y / |y - x| ^ (1 + 2 * s) := by
      have heq_fn : (fun h : ℝ ↦
          (ζ_ext (x + h) + ζ_ext (x - h) - 2 * ζ_ext x) / |h| ^ (1 + 2 * s)) =
          fun h : ℝ ↦ ζ_ext (x + h) / |h| ^ (1 + 2 * s) + ζ_ext (x - h) / |h| ^ (1 + 2 * s) := by
        ext h; rw [hζx0, mul_zero, sub_zero, add_div]
      rw [heq_fn, integral_add hh1 hh2]
      have hv1 : (∫ h : ℝ, ζ_ext (x + h) / |h| ^ (1 + 2 * s)) =
          ∫ y : ℝ, ζ_ext y / |y - x| ^ (1 + 2 * s) := by
        rw [← integral_add_left_eq_self (fun y : ℝ ↦ ζ_ext y / |y - x| ^ (1 + 2 * s)) x]
        exact integral_congr_ae (.of_forall fun h ↦ by dsimp; rw [add_sub_cancel_left])
      have hv2 : (∫ h : ℝ, ζ_ext (x - h) / |h| ^ (1 + 2 * s)) =
          ∫ y : ℝ, ζ_ext y / |y - x| ^ (1 + 2 * s) := by
        rw [← integral_sub_left_eq_self (fun y : ℝ ↦ ζ_ext y / |y - x| ^ (1 + 2 * s)) volume x]
        exact integral_congr_ae (.of_forall fun h ↦ by
          dsimp; rw [show x - h - x = -h by ring, abs_neg])
      rw [hv1, hv2]; ring
    have hy_eval : (∫ y : ℝ, ζ_ext y / |y - x| ^ (1 + 2 * s)) =
        ∫ t in Ioi (1 : ℝ), ((t - x) ^ (-(1 + 2 * s)) - (t + x) ^ (-(1 + 2 * s))) := by
      have hcompl_eq : (∫ y : ℝ, ζ_ext y / |y - x| ^ (1 + 2 * s)) =
          ∫ y in Iic (-1 : ℝ) ∪ Ici (1 : ℝ), ζ_ext y / |y - x| ^ (1 + 2 * s) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
        have hy_oo : y ∈ Ioo (-1 : ℝ) 1 := by
          simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hy
          exact hy
        have hnot_c : y ∉ (Ioo (-1 : ℝ) 1)ᶜ := fun hc ↦ hc hy_oo
        dsimp only [ζ_ext]
        rw [indicator_of_notMem hnot_c, zero_div]
      have hdisj : Disjoint (Iic (-1 : ℝ)) (Ici (1 : ℝ)) :=
        Set.disjoint_left.mpr fun y a b ↦ by linarith [mem_Iic.mp a, mem_Ici.mp b]
      rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ici
        (hy_int.integrableOn.mono_set (subset_union_left (s := Iic (-1 : ℝ)) (t := Ici 1)))
        (hy_int.integrableOn.mono_set (subset_union_right (s := Iic (-1 : ℝ)) (t := Ici 1))),
        integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi]
      have hpos_part : (∫ t in Ioi (1 : ℝ), ζ_ext t / |t - x| ^ (1 + 2 * s)) =
          ∫ t in Ioi (1 : ℝ), (t - x) ^ (-(1 + 2 * s)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [mem_Ioi] at ht
          have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.2]
          rw [show ζ_ext t = 1 by
            dsimp [ζ_ext]; rw [indicator_of_mem hnot, oneDimStepHarmonicUnit_of_one_le ht.le],
            abs_of_pos (by linarith [hx.2]), one_div, Real.rpow_neg (by linarith [hx.2])]
      have hneg_part : (∫ y in Iio (-1 : ℝ), ζ_ext y / |y - x| ^ (1 + 2 * s)) =
          -∫ t in Ioi (1 : ℝ), (t + x) ^ (-(1 + 2 * s)) := by
        have hpre : (fun t : ℝ ↦ -t) '' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
          ext y; simp only [mem_image, mem_Ioi, mem_Iio]
          constructor
          · rintro ⟨t, ht, rfl⟩; linarith
          · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
        rw [← hpre, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [mem_Ioi] at ht
        have hnot : -t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.1]
        rw [abs_neg, abs_one, one_smul, show ζ_ext (-t) = -1 by
          dsimp [ζ_ext]; rw [indicator_of_mem hnot,
            oneDimStepHarmonicUnit_of_le_neg_one (by linarith)],
          show |-t - x| = t + x by
            rw [show -t - x = -(t + x) by ring, abs_neg, abs_of_pos (by linarith [hx.1])],
          neg_div, one_div, Real.rpow_neg (by linarith [hx.1])]
      have hi1 : IntegrableOn (fun t : ℝ ↦ (t - x) ^ (-(1 + 2 * s))) (Ioi (1 : ℝ)) volume := by
        refine (hy_int.integrableOn (s := Ioi (1 : ℝ))).congr_fun
          (fun t ht ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [mem_Ioi] at ht
        have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.2]
        rw [show ζ_ext t = 1 by
          dsimp [ζ_ext]; rw [indicator_of_mem hnot, oneDimStepHarmonicUnit_of_one_le ht.le],
          abs_of_pos (by linarith [hx.2]), one_div, Real.rpow_neg (by linarith [hx.2])]
      have hi2 : IntegrableOn (fun t : ℝ ↦ (t + x) ^ (-(1 + 2 * s))) (Ioi (1 : ℝ)) volume := by
        have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + 2 * s))) (Ioi (1 + x)) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith [hx.1])
        have hpre : (fun t : ℝ ↦ t + x) ⁻¹' Ioi (1 + x) = Ioi (1 : ℝ) := by
          ext t; simp
        have h2 := ((measurePreserving_add_right (volume : Measure ℝ) x).integrableOn_comp_preimage
          (MeasurableEquiv.addRight x).measurableEmbedding).mpr h1
        rwa [hpre] at h2
      rw [hneg_part, hpos_part, neg_add_eq_sub, ← integral_sub hi1 hi2]
    rw [hsplit_h, hy_eval]
    ring
  -- 2. Compute `fracLaplacianPointwise s ζ_int x` via Fubini swap on `Ioi 1 × ℝ`:
  have hlap_int : fracLaplacianPointwise s ζ_int x =
      c₁ * ∫ t in Ioi (1 : ℝ), ((t - x) ^ (-(1 + 2 * s)) - (t + x) ^ (-(1 + 2 * s))) := by
    let Q : ℝ → ℝ → ℝ := fun t y ↦ oneDimPoissonPole s t y - oneDimPoissonPole s t (-y)
    have hQ_inner : ∀ {t y : ℝ}, 1 < t → y ∈ Ioo (-1 : ℝ) 1 →
        (t ^ 2 - 1) ^ (-s) * Q t y =
          2 * y * (1 - y ^ 2) ^ s * (((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) := by
      intro t y ht hy
      dsimp only [Q]
      rw [oneDimPoissonPole_def, oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_neg,
        MeasureTheory.oneDimTorsion_def, max_eq_left (by nlinarith [hy.1, hy.2]),
        sub_neg_eq_add, Real.rpow_neg (by nlinarith : (0 : ℝ) ≤ t ^ 2 - 1)]
      field_simp [(by linarith [hy.2] : t - y ≠ 0), (by linarith [hy.1] : t + y ≠ 0),
        (by nlinarith [hy.1, hy.2] : t ^ 2 - y ^ 2 ≠ 0),
        (Real.rpow_pos_of_pos (by nlinarith : 0 < t ^ 2 - 1) s).ne']
      ring
    have hQ_zero : ∀ {t y : ℝ}, 1 ≤ |y| → Q t y = 0 := by
      intro t y hy
      dsimp only [Q]
      rw [oneDimPoissonPole_eq_zero_of_one_le_abs hs₀ hy,
        oneDimPoissonPole_eq_zero_of_one_le_abs hs₀ (by rwa [abs_neg]), sub_self]
    have hζ_int_eq : ∀ y : ℝ, ζ_int y =
        oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), (t ^ 2 - 1) ^ (-s) * Q t y := fun y ↦ by
      by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · have hy_abs : |y| < 1 := abs_lt.mpr hy
        dsimp only [ζ_int]
        rw [indicator_of_mem hy, oneDimStepHarmonicUnit_def, ite_eq_left hy_abs]
        have heq_int : (∫ t in Ioi (1 : ℝ), (t ^ 2 - 1) ^ (-s) * Q t y) =
            2 * y * (1 - y ^ 2) ^ s *
              ∫ t in Ioi (1 : ℝ), ((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹ := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hQ_inner ht hy
        rw [heq_int]; ring
      · have hy_abs : 1 ≤ |y| := not_lt.mp fun hlt ↦ hy (abs_lt.mp hlt)
        dsimp only [ζ_int]
        rw [indicator_of_notMem hy]
        have h0 : (fun t : ℝ ↦ (t ^ 2 - 1) ^ (-s) * Q t y) = fun _ ↦ 0 := by
          ext t; rw [hQ_zero hy_abs, mul_zero]
        rw [h0, integral_zero, mul_zero]
    have hQ_t_int : ∀ y : ℝ,
        IntegrableOn (fun t : ℝ ↦ (t ^ 2 - 1) ^ (-s) * Q t y) (Ioi (1 : ℝ)) volume ∧
          (∫ t in Ioi (1 : ℝ), ‖(t ^ 2 - 1) ^ (-s) * Q t y‖) ≤ (oneDimPoissonConst s)⁻¹ := by
      intro y
      by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · have hy_abs : |y| < 1 := abs_lt.mpr hy
        have hint : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - 1) ^ (-s) * Q t y) (Ioi (1 : ℝ)) volume := by
          have hb : IntegrableOn
              (fun t : ℝ ↦ (2 * y * (1 - y ^ 2) ^ s) * (((t ^ 2 - |y| ^ 2) * (t ^ 2 - 1) ^ s)⁻¹))
              (Ioi (1 : ℝ)) volume :=
            (integrableOn_step_kernel hs₀ hs₁ (abs_nonneg y) hy_abs).const_mul _
          refine hb.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
          dsimp only; rw [sq_abs]; exact (hQ_inner ht hy).symm
        refine ⟨hint, ?_⟩
        have hnorm_eq : (∫ t in Ioi (1 : ℝ), ‖(t ^ 2 - 1) ^ (-s) * Q t y‖) =
            (oneDimPoissonConst s)⁻¹ * oneDimStepHarmonicUnit s |y| := by
          rw [oneDimStepHarmonicUnit_def, abs_abs, ite_eq_left hy_abs, sq_abs]
          have hpull : (oneDimPoissonConst s)⁻¹ *
              (2 * oneDimPoissonConst s * |y| * (1 - y ^ 2) ^ s *
                ∫ t in Ioi (1 : ℝ), ((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) =
              ∫ t in Ioi (1 : ℝ),
                2 * |y| * (1 - y ^ 2) ^ s * (((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) := by
            rw [integral_const_mul]
            field_simp [(oneDimPoissonConst_pos hs₀ hs₁).ne']
          rw [hpull]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [hQ_inner ht hy, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos two_pos,
            abs_of_pos (Real.rpow_pos_of_pos (by nlinarith [hy.1, hy.2]) _),
            abs_of_pos (inv_pos.mpr (mul_pos (by nlinarith [mem_Ioi.mp ht, hy.1, hy.2])
              (Real.rpow_pos_of_pos (by nlinarith [mem_Ioi.mp ht]) _)))]
        rw [hnorm_eq]
        calc (oneDimPoissonConst s)⁻¹ * oneDimStepHarmonicUnit s |y|
            ≤ (oneDimPoissonConst s)⁻¹ * |(oneDimStepHarmonicUnit s |y|)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _)
                (inv_nonneg.mpr (oneDimPoissonConst_pos hs₀ hs₁).le)
          _ ≤ (oneDimPoissonConst s)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (abs_oneDimStepHarmonicUnit_le_one hs₀ hs₁ |y|)
                (inv_nonneg.mpr (oneDimPoissonConst_pos hs₀ hs₁).le)
          _ = (oneDimPoissonConst s)⁻¹ := mul_one _
      · have hy_abs : 1 ≤ |y| := not_lt.mp fun hlt ↦ hy (abs_lt.mp hlt)
        simp_rw [hQ_zero hy_abs, mul_zero, norm_zero, integral_zero]
        exact ⟨integrableOn_zero, inv_nonneg.mpr (oneDimPoissonConst_pos hs₀ hs₁).le⟩
    -- Joint continuity of `oneDimPoissonPole s` on `Ioi 1 × univ` and product measurability:
    have hP_cont : ContinuousOn (fun p : ℝ × ℝ ↦ oneDimPoissonPole s p.1 p.2)
        (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) := by
      intro p₀ hp₀
      have ht₀ : 1 < p₀.1 := hp₀.1
      have hca : ContinuousAt (fun p : ℝ × ℝ ↦ oneDimPoissonPole s p.1 p.2) p₀ := by
        by_cases hy₀ : p₀.2 < (1 + p₀.1) / 2
        · let U : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.2 < (1 + p.1) / 2}
          have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_snd ((continuous_const.add continuous_fst).div_const 2))
          have hpU : p₀ ∈ U := ⟨ht₀, hy₀⟩
          have hcU : ContinuousOn (fun p : ℝ × ℝ ↦
              MeasureTheory.oneDimTorsion s p.2 / (p.1 - p.2)) U :=
            ((MeasureTheory.continuous_oneDimTorsion hs₀.le).comp continuous_snd).continuousOn.div
              (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦
                (by linarith only [hp.1, hp.2] : 0 < p.1 - p.2).ne'
          exact hcU.continuousAt (hU_open.mem_nhds hpU)
        · have hy1 : 1 < p₀.2 := by linarith only [ht₀, hy₀]
          have hev : (fun p : ℝ × ℝ ↦ oneDimPoissonPole s p.1 p.2) =ᶠ[𝓝 p₀] 0 := by
            filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨ trivial, hy1 ⟩] with p hp
            exact oneDimPoissonPole_eq_zero_of_one_le_abs hs₀
              ((le_abs_self p.2).trans' (le_of_lt hp.2))
          exact continuousAt_const.congr hev.symm
      exact hca.continuousWithinAt
    let F : ℝ × ℝ → ℝ := fun p ↦
      (p.1 ^ 2 - 1) ^ (-s) *
        ((Q p.1 (x + p.2) + Q p.1 (x - p.2) - 2 * Q p.1 x) / |p.2| ^ (1 + 2 * s))
    have hQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 p.2)
        (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) :=
      hP_cont.sub (hP_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
        fun _ hp ↦ ⟨(mem_prod.mp hp).1, trivial⟩)
    have hF_cont : ContinuousOn F (Ioi (1 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
      refine ContinuousOn.mul ?_ (ContinuousOn.div ?_ ?_ ?_)
      · exact ((continuousOn_fst.pow 2).sub continuousOn_const).rpow_const fun p hp ↦
          Or.inl (sub_pos.mpr (one_lt_pow₀ (mem_Ioi.mp (mem_prod.mp hp).1) two_ne_zero)).ne'
      · exact ((hQ_cont.comp (continuous_fst.prodMk
            (continuous_const.add continuous_snd)).continuousOn
            fun _ hp ↦ ⟨(mem_prod.mp hp).1, trivial⟩).add
          (hQ_cont.comp (continuous_fst.prodMk
            (continuous_const.sub continuous_snd)).continuousOn
            fun _ hp ↦ ⟨(mem_prod.mp hp).1, trivial⟩)).sub
          (continuousOn_const.mul (hQ_cont.comp
            (continuous_fst.prodMk continuous_const).continuousOn
            fun _ hp ↦ ⟨(mem_prod.mp hp).1, trivial⟩))
      · exact continuousOn_snd.abs.rpow_const fun _ _ ↦ Or.inr (by positivity)
      · intro p hp
        exact (Real.rpow_pos_of_pos (abs_pos.mpr (mem_prod.mp hp).2) _).ne'
    let μ_t : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
    have hvol_compl0 : (volume : Measure ℝ).restrict ({0}ᶜ : Set ℝ) = volume :=
      Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    have hF_meas : AEStronglyMeasurable F (μ_t.prod volume) := by
      rw [← hvol_compl0, Measure.prod_restrict]
      exact hF_cont.aestronglyMeasurable
        (measurableSet_Ioi.prod (measurableSet_singleton (0 : ℝ)).compl)
    -- Split `ℝ = ball 0 r ∪ (ball 0 r)ᶜ` for `r = (1 - |x|) / 2`:
    set r : ℝ := (1 - |x|) / 2
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hx_abs)
    set r₁ : ℝ := |x| + r
    have hr₁_nn : 0 ≤ r₁ := add_nonneg (abs_nonneg x) hr_pos.le
    have hr₁_lt1 : r₁ < 1 := by dsimp [r₁, r]; linarith only [hx_abs]
    have h1r1 : 0 < 1 - r₁ ^ 2 := sub_pos.mpr (pow_lt_one₀ hr₁_nn hr₁_lt1 two_ne_zero)
    -- Region 1: `Ioi 1 × ball 0 r` via quadratic second-difference bound on `Icc (-r₁) r₁`:
    have hF_int_near : Integrable F (μ_t.prod (volume.restrict (ball (0 : ℝ) r))) := by
      let φ : ℝ → ℝ := fun z ↦ 2 * z * (1 - z ^ 2) ^ s
      let φ' : ℝ → ℝ := fun z ↦ 2 * (1 - z ^ 2) ^ s - 4 * s * z ^ 2 * (1 - z ^ 2) ^ (s - 1)
      let φ'' : ℝ → ℝ := fun z ↦
        -12 * s * z * (1 - z ^ 2) ^ (s - 1) + 8 * s * (s - 1) * z ^ 3 * (1 - z ^ 2) ^ (s - 2)
      have hz_sq_lt1 : ∀ z ∈ Icc (-r₁) r₁, z ^ 2 < 1 := fun z hz ↦ by
        rw [← sq_abs]
        exact pow_lt_one₀ (abs_nonneg z) ((abs_le.mpr hz).trans_lt hr₁_lt1) two_ne_zero
      have hφ_d1 : ∀ z ∈ Icc (-r₁) r₁, HasDerivAt φ (φ' z) z := fun z hz ↦ by
        have hz2 : 0 < 1 - z ^ 2 := sub_pos.mpr (hz_sq_lt1 z hz)
        have hd_in : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * z) z := by
          simpa using ((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
        have hd_rp := hd_in.rpow_const (p := s) (Or.inl hz2.ne')
        exact (((hasDerivAt_id' z).const_mul 2).mul hd_rp).congr_deriv (by dsimp [φ']; ring)
      have hφ_d2 : ∀ z ∈ Icc (-r₁) r₁, HasDerivAt φ' (φ'' z) z := fun z hz ↦ by
        have hz2 : 0 < 1 - z ^ 2 := sub_pos.mpr (hz_sq_lt1 z hz)
        have hd_in : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * z) z := by
          simpa using ((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
        have hd1 := (hd_in.rpow_const (p := s) (Or.inl hz2.ne')).const_mul 2
        have hd2 := ((hasDerivAt_pow 2 z).const_mul (4 * s)).mul
          (hd_in.rpow_const (p := s - 1) (Or.inl hz2.ne'))
        exact (hd1.sub hd2).congr_deriv (by
          dsimp [φ'']; rw [show s - 1 - 1 = s - 2 by ring]; ring)
      let ψ : ℝ → ℝ → ℝ := fun t z ↦ (t ^ 2 - z ^ 2)⁻¹
      let ψ' : ℝ → ℝ → ℝ := fun t z ↦ 2 * z * ((t ^ 2 - z ^ 2) ^ 2)⁻¹
      let ψ'' : ℝ → ℝ → ℝ := fun t z ↦
        (2 * (t ^ 2 - z ^ 2) + 8 * z ^ 2) * ((t ^ 2 - z ^ 2) ^ 3)⁻¹
      have hψ_d1 : ∀ {t : ℝ}, 1 < t → ∀ z ∈ Icc (-r₁) r₁, HasDerivAt (ψ t) (ψ' t z) z := by
        intro t ht z hz
        have htz : 0 < t ^ 2 - z ^ 2 :=
          sub_pos.mpr ((hz_sq_lt1 z hz).trans (one_lt_pow₀ ht two_ne_zero))
        have hd_in : HasDerivAt (fun w : ℝ ↦ t ^ 2 - w ^ 2) (-2 * z) z := by
          simpa using ((hasDerivAt_pow 2 z).const_sub (t ^ 2)).congr_deriv (by ring)
        exact (hd_in.inv htz.ne').congr_deriv (by dsimp [ψ']; field_simp [htz.ne'])
      have hψ_d2 : ∀ {t : ℝ}, 1 < t → ∀ z ∈ Icc (-r₁) r₁, HasDerivAt (ψ' t) (ψ'' t z) z := by
        intro t ht z hz
        have htz : 0 < t ^ 2 - z ^ 2 :=
          sub_pos.mpr ((hz_sq_lt1 z hz).trans (one_lt_pow₀ ht two_ne_zero))
        have hd_num : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := by
          simpa using (hasDerivAt_id' z).const_mul 2
        have hd_den : HasDerivAt (fun w : ℝ ↦ (t ^ 2 - w ^ 2) ^ 2)
            (2 * (t ^ 2 - z ^ 2) * (-2 * z)) z := by
          have hd_in : HasDerivAt (fun w : ℝ ↦ t ^ 2 - w ^ 2) (-2 * z) z := by
            simpa using ((hasDerivAt_pow 2 z).const_sub (t ^ 2)).congr_deriv (by ring)
          exact (hd_in.mul hd_in).congr_of_eventuallyEq
            (.of_forall fun w ↦ sq (t ^ 2 - w ^ 2)) |>.congr_deriv (by ring)
        exact (hd_num.mul (hd_den.inv (sq_pos_of_pos htz).ne')).congr_deriv (by
          dsimp [ψ'']; field_simp [htz.ne']; ring)
      set C_φ : ℝ := 20 * (1 - r₁ ^ 2) ^ (s - 2) +
        24 * (1 - r₁ ^ 2) ^ (s - 1) * (1 - r₁ ^ 2)⁻¹ + 20 * ((1 - r₁ ^ 2) ^ 2)⁻¹
      have hC_φ_nn : 0 ≤ C_φ := by positivity
      have hQ_sd : ∀ {t h : ℝ}, 1 < t → h ∈ ball (0 : ℝ) r →
          |Q t (x + h) + Q t (x - h) - 2 * Q t x| ≤ 2 * C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ * |h| ^ 2 := by
        intro t h ht hh
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
        let q : ℝ → ℝ := fun z ↦ φ z * ψ t z
        let q' : ℝ → ℝ := fun z ↦ φ' z * ψ t z + φ z * ψ' t z
        let q'' : ℝ → ℝ := fun z ↦ φ'' z * ψ t z + 2 * φ' z * ψ' t z + φ z * ψ'' t z
        have hq_d1 : ∀ z ∈ Icc (-r₁) r₁, HasDerivAt q (q' z) z := fun z hz ↦
          (hφ_d1 z hz).mul (hψ_d1 ht z hz)
        have hq_d2 : ∀ z ∈ Icc (-r₁) r₁, HasDerivAt q' (q'' z) z := fun z hz ↦
          (((hφ_d2 z hz).mul (hψ_d1 ht z hz)).add
            ((hφ_d1 z hz).mul (hψ_d2 ht z hz))).congr_deriv (by dsimp [q'']; ring)
        have hq''_bd : ∀ z ∈ Icc (-r₁) r₁, ‖q'' z‖ ≤ C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ := fun z hz ↦ by
          have hz_abs_r : |z| ≤ r₁ := abs_le.mpr hz
          have hz_abs : |z| ≤ 1 := hz_abs_r.trans hr₁_lt1.le
          have hz_sq_r : z ^ 2 ≤ r₁ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg z) hz_abs_r 2
          have hz_sq_1 : z ^ 2 ≤ 1 := (hz_sq_lt1 z hz).le
          have h1z : 1 - r₁ ^ 2 ≤ 1 - z ^ 2 := by linarith only [hz_sq_r]
          have h1z_le1 : 1 - z ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg z)
          have h1r_le1 : 1 - r₁ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg r₁)
          have ht2_gt1 : 1 < t ^ 2 := one_lt_pow₀ ht two_ne_zero
          have htz_r : t ^ 2 - r₁ ^ 2 ≤ t ^ 2 - z ^ 2 := by linarith only [hz_sq_r]
          have htr_pos : 0 < t ^ 2 - r₁ ^ 2 := by linarith only [h1r1, ht2_gt1]
          have htz_pos : 0 < t ^ 2 - z ^ 2 := lt_of_lt_of_le htr_pos htz_r
          have h1z_pos : 0 < 1 - z ^ 2 := lt_of_lt_of_le h1r1 h1z
          have h1_le_tz : 1 - r₁ ^ 2 ≤ t ^ 2 - z ^ 2 := by linarith only [ht2_gt1, hz_sq_r]
          have hb_φ : |φ z| ≤ 2 := by
            dsimp [φ]
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.rpow_pos_of_pos h1z_pos _)]
            calc 2 * |z| * (1 - z ^ 2) ^ s ≤ 2 * 1 * 1 ^ s :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hz_abs zero_le_two)
                    (Real.rpow_le_rpow h1z_pos.le h1z_le1 hs₀.le) (by positivity) (by norm_num)
              _ = 2 := by simp
          have hb_φ' : |φ' z| ≤ 6 * (1 - r₁ ^ 2) ^ (s - 1) := by
            have hrp1 : (1 - z ^ 2) ^ s ≤ (1 - r₁ ^ 2) ^ (s - 1) :=
              (Real.rpow_le_one h1z_pos.le h1z_le1 hs₀.le).trans
                (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1r1 h1r_le1 (by linarith only [hs₁]))
            have hrp2 : (1 - z ^ 2) ^ (s - 1) ≤ (1 - r₁ ^ 2) ^ (s - 1) :=
              Real.rpow_le_rpow_of_nonpos h1r1 h1z (by linarith only [hs₁])
            dsimp [φ']
            calc |2 * (1 - z ^ 2) ^ s - 4 * s * z ^ 2 * (1 - z ^ 2) ^ (s - 1)|
                ≤ |2 * (1 - z ^ 2) ^ s| + |4 * s * z ^ 2 * (1 - z ^ 2) ^ (s - 1)| := abs_sub _ _
              _ = 2 * (1 - z ^ 2) ^ s + 4 * s * z ^ 2 * (1 - z ^ 2) ^ (s - 1) := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
              _ ≤ 2 * (1 - r₁ ^ 2) ^ (s - 1) + 4 * 1 * 1 * (1 - r₁ ^ 2) ^ (s - 1) := by
                  refine add_le_add (mul_le_mul_of_nonneg_left hrp1 zero_le_two) ?_
                  exact mul_le_mul (mul_le_mul
                    (mul_le_mul_of_nonneg_left hs₁.le (by norm_num)) hz_sq_1 (sq_nonneg z)
                    (by norm_num)) hrp2 (by positivity) (by norm_num)
              _ = 6 * (1 - r₁ ^ 2) ^ (s - 1) := by ring
          have hb_φ'' : |φ'' z| ≤ 20 * (1 - r₁ ^ 2) ^ (s - 2) := by
            have hrp1 : (1 - z ^ 2) ^ (s - 1) ≤ (1 - r₁ ^ 2) ^ (s - 2) :=
              (Real.rpow_le_rpow_of_nonpos h1r1 h1z (by linarith only [hs₁])).trans
                (Real.rpow_le_rpow_of_exponent_ge h1r1 h1r_le1 (by linarith only [hs₁]))
            have hrp2 : (1 - z ^ 2) ^ (s - 2) ≤ (1 - r₁ ^ 2) ^ (s - 2) :=
              Real.rpow_le_rpow_of_nonpos h1r1 h1z (by linarith only [hs₁])
            have hz3 : |z| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg z) hz_abs
            have hs_prod : s * |s - 1| ≤ 1 := by
              rw [abs_of_neg (by linarith only [hs₁])]
              calc s * -(s - 1) ≤ 1 * 1 :=
                    mul_le_mul hs₁.le (by linarith only [hs₀]) (by linarith only [hs₁]) zero_le_one
                _ = 1 := mul_one 1
            dsimp [φ'']
            calc |-12 * s * z * (1 - z ^ 2) ^ (s - 1) +
                    8 * s * (s - 1) * z ^ 3 * (1 - z ^ 2) ^ (s - 2)|
                ≤ |-12 * s * z * (1 - z ^ 2) ^ (s - 1)| +
                    |8 * s * (s - 1) * z ^ 3 * (1 - z ^ 2) ^ (s - 2)| := abs_add_le _ _
              _ = 12 * s * |z| * (1 - z ^ 2) ^ (s - 1) +
                    8 * (s * |s - 1|) * |z| ^ 3 * (1 - z ^ 2) ^ (s - 2) := by
                  simp only [abs_mul, abs_neg, abs_pow,
                    abs_of_pos (by norm_num : (0 : ℝ) < 12),
                    abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hs₀,
                    abs_of_pos (Real.rpow_pos_of_pos h1z_pos _)]
                  ring
              _ ≤ 12 * 1 * 1 * (1 - r₁ ^ 2) ^ (s - 2) +
                    8 * 1 * 1 * (1 - r₁ ^ 2) ^ (s - 2) := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs₁.le (by norm_num))
                      hz_abs (abs_nonneg z) (by norm_num)) hrp1 (by positivity) (by norm_num)
                  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs_prod (by norm_num))
                      hz3 (by positivity) (by norm_num)) hrp2 (by positivity) (by norm_num)
              _ = 20 * (1 - r₁ ^ 2) ^ (s - 2) := by ring
          have hb_ψ : |ψ t z| ≤ (t ^ 2 - r₁ ^ 2)⁻¹ := by
            dsimp [ψ]; rw [abs_of_pos (inv_pos.mpr htz_pos)]
            exact inv_anti₀ htr_pos htz_r
          have hden : (1 - r₁ ^ 2) * (t ^ 2 - r₁ ^ 2) ≤ (t ^ 2 - z ^ 2) ^ 2 := by
            rw [sq (t ^ 2 - z ^ 2)]
            exact mul_le_mul h1_le_tz htz_r htr_pos.le htz_pos.le
          have hb_ψ' : |ψ' t z| ≤ 2 * (1 - r₁ ^ 2)⁻¹ * (t ^ 2 - r₁ ^ 2)⁻¹ := by
            dsimp [ψ']
            rw [abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_pos (inv_pos.mpr (sq_pos_of_pos htz_pos))]
            calc 2 * |z| * ((t ^ 2 - z ^ 2) ^ 2)⁻¹
                ≤ 2 * 1 * ((1 - r₁ ^ 2) * (t ^ 2 - r₁ ^ 2))⁻¹ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hz_abs zero_le_two)
                    (inv_anti₀ (mul_pos h1r1 htr_pos) hden) (by positivity) (by norm_num)
              _ = 2 * (1 - r₁ ^ 2)⁻¹ * (t ^ 2 - r₁ ^ 2)⁻¹ := by rw [mul_inv]; ring
          have hb_ψ'' : |ψ'' t z| ≤ 10 * ((1 - r₁ ^ 2) ^ 2)⁻¹ * (t ^ 2 - r₁ ^ 2)⁻¹ := by
            dsimp [ψ'']
            rw [abs_of_nonneg (by positivity), add_mul,
              show 2 * (t ^ 2 - z ^ 2) * ((t ^ 2 - z ^ 2) ^ 3)⁻¹ =
                2 * ((t ^ 2 - z ^ 2) ^ 2)⁻¹ by field_simp [htz_pos.ne']]
            have hd2 : (1 - r₁ ^ 2) ^ 2 * (t ^ 2 - r₁ ^ 2) ≤ (t ^ 2 - z ^ 2) ^ 2 :=
              (mul_le_mul_of_nonneg_right
                (by rw [sq]; exact mul_le_of_le_one_left h1r1.le h1r_le1) htr_pos.le).trans hden
            have hd3 : (1 - r₁ ^ 2) ^ 2 * (t ^ 2 - r₁ ^ 2) ≤ (t ^ 2 - z ^ 2) ^ 3 := by
              rw [show (t ^ 2 - z ^ 2) ^ 3 = (t ^ 2 - z ^ 2) ^ 2 * (t ^ 2 - z ^ 2) by ring]
              exact mul_le_mul (pow_le_pow_left₀ h1r1.le h1_le_tz 2) htz_r htr_pos.le
                (sq_nonneg _)
            calc 2 * ((t ^ 2 - z ^ 2) ^ 2)⁻¹ + 8 * z ^ 2 * ((t ^ 2 - z ^ 2) ^ 3)⁻¹
                ≤ 2 * ((1 - r₁ ^ 2) ^ 2 * (t ^ 2 - r₁ ^ 2))⁻¹ +
                    8 * 1 * ((1 - r₁ ^ 2) ^ 2 * (t ^ 2 - r₁ ^ 2))⁻¹ :=
                  add_le_add (mul_le_mul_of_nonneg_left
                    (inv_anti₀ (mul_pos (sq_pos_of_pos h1r1) htr_pos) hd2) zero_le_two)
                    (mul_le_mul (mul_le_mul_of_nonneg_left hz_sq_1 (by norm_num))
                      (inv_anti₀ (mul_pos (sq_pos_of_pos h1r1) htr_pos) hd3)
                      (by positivity) (by norm_num))
              _ = 10 * ((1 - r₁ ^ 2) ^ 2)⁻¹ * (t ^ 2 - r₁ ^ 2)⁻¹ := by rw [mul_inv]; ring
          rw [Real.norm_eq_abs]; dsimp [q'']
          calc |φ'' z * ψ t z + 2 * φ' z * ψ' t z + φ z * ψ'' t z|
              ≤ |φ'' z| * |ψ t z| + 2 * |φ' z| * |ψ' t z| + |φ z| * |ψ'' t z| := by
                have h1 := abs_add_le (φ'' z * ψ t z + 2 * φ' z * ψ' t z) (φ z * ψ'' t z)
                have h2 := abs_add_le (φ'' z * ψ t z) (2 * φ' z * ψ' t z)
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h2
                rw [abs_mul] at h1
                linarith only [h1, h2]
            _ ≤ 20 * (1 - r₁ ^ 2) ^ (s - 2) * (t ^ 2 - r₁ ^ 2)⁻¹ +
                  2 * (6 * (1 - r₁ ^ 2) ^ (s - 1)) * (2 * (1 - r₁ ^ 2)⁻¹ * (t ^ 2 - r₁ ^ 2)⁻¹) +
                  2 * (10 * ((1 - r₁ ^ 2) ^ 2)⁻¹ * (t ^ 2 - r₁ ^ 2)⁻¹) :=
                add_le_add (add_le_add
                  (mul_le_mul hb_φ'' hb_ψ (abs_nonneg _) (by positivity))
                  (mul_le_mul (mul_le_mul_of_nonneg_left hb_φ' zero_le_two) hb_ψ'
                    (abs_nonneg _) (by positivity)))
                  (mul_le_mul hb_φ hb_ψ'' (abs_nonneg _) zero_le_two)
            _ = C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ := by dsimp [C_φ]; ring
        have hq'_lip : ∀ w₁ ∈ Icc (-r₁) r₁, ∀ w₂ ∈ Icc (-r₁) r₁,
            |q' w₁ - q' w₂| ≤ C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ * |w₁ - w₂| := fun w₁ hw₁ w₂ hw₂ ↦ by
          simpa [Real.norm_eq_abs] using
            (convex_Icc (-r₁) r₁).norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun z hz ↦ (hq_d2 z hz).hasDerivWithinAt) hq''_bd hw₂ hw₁
        have hmem_pm : ∀ τ ∈ Icc (0 : ℝ) 1,
            x + τ * h ∈ Icc (-r₁) r₁ ∧ x - τ * h ∈ Icc (-r₁) r₁ := fun τ hτ ↦ by
          have hτh : |τ * h| ≤ r := by
            rw [abs_mul, abs_of_nonneg hτ.1]
            exact (mul_le_of_le_one_left (abs_nonneg h) hτ.2).trans hh.le
          constructor <;> rw [mem_Icc, ← abs_le]
          · calc |x + τ * h| ≤ |x| + |τ * h| := abs_add_le _ _
              _ ≤ |x| + r := by linarith only [hτh]
              _ = r₁ := rfl
          · calc |x - τ * h| ≤ |x| + |τ * h| := abs_sub _ _
              _ ≤ |x| + r := by linarith only [hτh]
              _ = r₁ := rfl
        have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ : ℝ ↦ q (x + τ * h) + q (x - τ * h) - 2 * q x)
          (f' := fun τ : ℝ ↦ (q' (x + τ * h) - q' (x - τ * h)) * h)
          (C := 2 * C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ * |h| ^ 2)
          (fun τ hτ ↦ by
            obtain ⟨hp, hm⟩ := hmem_pm τ hτ
            have hd1 : HasDerivAt (fun s₀ : ℝ ↦ q (x + s₀ * h)) (q' (x + τ * h) * (1 * h)) τ := by
              simpa [Function.comp_def] using
                (hq_d1 _ hp).comp τ (((hasDerivAt_id' τ).mul_const h).const_add x)
            have hd2 : HasDerivAt (fun s₀ : ℝ ↦ q (x - s₀ * h))
                (q' (x - τ * h) * (-(1 * h))) τ := by
              simpa [Function.comp_def] using
                (hq_d1 _ hm).comp τ (((hasDerivAt_id' τ).mul_const h).const_sub x)
            exact (((hd1.add hd2).sub_const (2 * q x)).congr_deriv (by
              simp only [one_mul]; ring)).hasDerivWithinAt)
          (fun τ hτ ↦ by
            obtain ⟨hp, hm⟩ := hmem_pm τ hτ
            rw [Real.norm_eq_abs, abs_mul]
            have hstep : |q' (x + τ * h) - q' (x - τ * h)| ≤
                C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ * (2 * |h|) := by
              refine (hq'_lip _ hp _ hm).trans ?_
              rw [show (x + τ * h) - (x - τ * h) = 2 * τ * h by ring,
                abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hτ.1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (by positivity) hτ.2 |> fun hle ↦
                  mul_le_mul_of_nonneg_right hle (abs_nonneg h))
                (mul_nonneg hC_φ_nn
                  (inv_nonneg.mpr (by linarith only [h1r1, one_lt_pow₀ ht two_ne_zero])))
            calc |q' (x + τ * h) - q' (x - τ * h)| * |h|
                ≤ C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ * (2 * |h|) * |h| :=
                  mul_le_mul_of_nonneg_right hstep (abs_nonneg h)
              _ = 2 * C_φ * (t ^ 2 - r₁ ^ 2)⁻¹ * |h| ^ 2 := by ring)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        have hq_eq_Q : ∀ z ∈ Icc (-r₁) r₁, q z = Q t z := fun z hz ↦ by
          have hz_oo : z ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ((abs_le.mpr hz).trans_lt hr₁_lt1)
          have h1z : 0 ≤ 1 - z ^ 2 := (sub_pos.mpr (hz_sq_lt1 z hz)).le
          have htz_ne : t ^ 2 - z ^ 2 ≠ 0 :=
            (sub_pos.mpr ((hz_sq_lt1 z hz).trans (one_lt_pow₀ ht two_ne_zero))).ne'
          dsimp only [q, φ, ψ, Q]
          rw [oneDimPoissonPole_def, oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_neg,
            MeasureTheory.oneDimTorsion_def, max_eq_left h1z, sub_neg_eq_add]
          field_simp [(by linarith only [ht, hz_oo.2] : t - z ≠ 0),
            (by linarith only [ht, hz_oo.1] : t + z ≠ 0), htz_ne]
          ring
        obtain ⟨hp1, hm1⟩ := hmem_pm 1 ⟨zero_le_one, le_rfl⟩
        obtain ⟨hp0, _⟩ := hmem_pm 0 ⟨le_rfl, zero_le_one⟩
        simp only [one_mul, zero_mul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one,
          show q x + q x - 2 * q x = 0 by ring] at hmvt
        rw [← hq_eq_Q (x + h) (by simpa using hp1), ← hq_eq_Q (x - h) (by simpa using hm1),
          ← hq_eq_Q x (by simpa using hp0)]
        linarith only [hmvt]
      have hdom_t : Integrable (fun t : ℝ ↦ 2 * C_φ * (((t ^ 2 - r₁ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹))
          μ_t := (integrableOn_step_kernel hs₀ hs₁ hr₁_nn hr₁_lt1).const_mul (2 * C_φ)
      have hdom_h0 : IntegrableOn (fun h : ℝ ↦ ‖h‖ ^ (1 - 2 * s)) (ball (0 : ℝ) r) volume :=
        TauCeti.integrableOn_norm_rpow_ball (mu := (volume : Measure ℝ)) (s := 1 - 2 * s)
          (by rw [Module.finrank_self, Nat.cast_one]; linarith only [hs₁])
      have hdom_h : Integrable (fun h : ℝ ↦ |h| ^ (1 - 2 * s))
          (volume.restrict (ball (0 : ℝ) r)) := by
        simpa only [IntegrableOn, Real.norm_eq_abs] using hdom_h0
      refine (hdom_t.mul_prod hdom_h).mono'
        (hF_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)) ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂μ_t.prod (volume.restrict (ball (0 : ℝ) r)),
          p.1 ∈ Ioi (1 : ℝ) ∧ p.2 ∈ ball (0 : ℝ) r ∧ p.2 ≠ 0 := by
        have h1 : ∀ᵐ t ∂μ_t, t ∈ Ioi (1 : ℝ) := ae_restrict_mem measurableSet_Ioi
        have h2 : ∀ᵐ h ∂volume.restrict (ball (0 : ℝ) r), h ∈ ball (0 : ℝ) r ∧ h ≠ 0 :=
          (ae_restrict_mem isOpen_ball.measurableSet).and
            (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))))
        exact ((Measure.quasiMeasurePreserving_fst.ae h1).and
          (Measure.quasiMeasurePreserving_snd.ae h2)).mono fun _ ⟨a, b, c⟩ ↦ ⟨a, b, c⟩
      filter_upwards [hae] with p ⟨ht, hh, hh0⟩
      have ht21 : 0 < p.1 ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ (mem_Ioi.mp ht) two_ne_zero)
      have hh_pos : 0 < |p.2| := abs_pos.mpr hh0
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht21 _),
        abs_of_pos (Real.rpow_pos_of_pos hh_pos _)]
      calc (p.1 ^ 2 - 1) ^ (-s) *
              (|Q p.1 (x + p.2) + Q p.1 (x - p.2) - 2 * Q p.1 x| / |p.2| ^ (1 + 2 * s))
          ≤ (p.1 ^ 2 - 1) ^ (-s) *
              ((2 * C_φ * (p.1 ^ 2 - r₁ ^ 2)⁻¹ * |p.2| ^ 2) / |p.2| ^ (1 + 2 * s)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hQ_sd ht hh) (by positivity)) (by positivity)
        _ = (2 * C_φ * (((p.1 ^ 2 - r₁ ^ 2) * (p.1 ^ 2 - 1) ^ s)⁻¹)) * |p.2| ^ (1 - 2 * s) := by
            have hp_h : |p.2| ^ 2 / |p.2| ^ (1 + 2 * s) = |p.2| ^ (1 - 2 * s) := by
              rw [← Real.rpow_two |p.2|, ← Real.rpow_sub hh_pos]
              congr 1; ring
            rw [Real.rpow_neg ht21.le s, mul_inv]
            calc ((p.1 ^ 2 - 1) ^ s)⁻¹ *
                    ((2 * C_φ * (p.1 ^ 2 - r₁ ^ 2)⁻¹ * |p.2| ^ 2) / |p.2| ^ (1 + 2 * s))
                = (2 * C_φ * ((p.1 ^ 2 - r₁ ^ 2)⁻¹ * ((p.1 ^ 2 - 1) ^ s)⁻¹)) *
                    (|p.2| ^ 2 / |p.2| ^ (1 + 2 * s)) := by ring
              _ = (2 * C_φ * ((p.1 ^ 2 - r₁ ^ 2)⁻¹ * ((p.1 ^ 2 - 1) ^ s)⁻¹)) *
                    |p.2| ^ (1 - 2 * s) := by rw [hp_h]
    -- Region 2: `Ioi 1 × (ball 0 r)ᶜ` via Tonelli (`integrable_prod_iff'`):
    have hF_int_far : Integrable F (μ_t.prod (volume.restrict (ball (0 : ℝ) r)ᶜ)) := by
      have hmeas_far : AEStronglyMeasurable F (μ_t.prod (volume.restrict (ball (0 : ℝ) r)ᶜ)) :=
        hF_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      rw [integrable_prod_iff' hmeas_far]
      have hslice_eq : ∀ h t : ℝ, F (t, h) =
          (((t ^ 2 - 1) ^ (-s) * Q t (x + h) + (t ^ 2 - 1) ^ (-s) * Q t (x - h) -
            2 * ((t ^ 2 - 1) ^ (-s) * Q t x)) / |h| ^ (1 + 2 * s)) := fun h t ↦ by
        dsimp only [F]; ring
      refine ⟨.of_forall fun h ↦ ?_, ?_⟩
      · simp_rw [hslice_eq h]
        exact (((hQ_t_int (x + h)).1.add (hQ_t_int (x - h)).1).sub
          ((hQ_t_int x).1.const_mul 2)).div_const _
      · have hdom_ext : IntegrableOn
            (fun h : ℝ ↦ 4 * (oneDimPoissonConst s)⁻¹ * (|h| ^ (1 + 2 * s))⁻¹)
            (ball (0 : ℝ) r)ᶜ volume := by
          have hc := integrableOn_exterior_fracKernel hs₀ (V := ball (0 : ℝ) r) isOpen_ball
            (memWeightedLs_const (E := ℝ) hs₀ 1) (x := 0) (mem_ball_self hr_pos)
          refine (Integrable.const_mul hc (4 * (oneDimPoissonConst s)⁻¹)).congr
            (.of_forall fun h ↦ ?_)
          dsimp only
          rw [Module.finrank_self, Nat.cast_one, zero_sub, norm_neg, Real.norm_eq_abs, one_div]
        refine hdom_ext.mono'
          (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
            (hmeas_far.norm.comp_measurePreserving Measure.measurePreserving_swap)) ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with h _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hi1 := (hQ_t_int (x + h)).1.norm
        have hi2 := (hQ_t_int (x - h)).1.norm
        have hi3 := ((hQ_t_int x).1.norm).const_mul 2
        have hi12 : IntegrableOn
            (fun t : ℝ ↦ ‖(t ^ 2 - 1) ^ (-s) * Q t (x + h)‖ +
              ‖(t ^ 2 - 1) ^ (-s) * Q t (x - h)‖) (Ioi (1 : ℝ)) volume := hi1.add hi2
        have hle1 : (∫ t in Ioi (1 : ℝ), ‖F (t, h)‖) ≤
            (∫ t in Ioi (1 : ℝ),
              (‖(t ^ 2 - 1) ^ (-s) * Q t (x + h)‖ + ‖(t ^ 2 - 1) ^ (-s) * Q t (x - h)‖ +
                2 * ‖(t ^ 2 - 1) ^ (-s) * Q t x‖)) * (|h| ^ (1 + 2 * s))⁻¹ := by
          rw [← integral_mul_const]
          refine integral_mono (((((hQ_t_int (x + h)).1.add (hQ_t_int (x - h)).1).sub
            ((hQ_t_int x).1.const_mul 2)).div_const _).congr
              (.of_forall fun t ↦ (hslice_eq h t).symm)).norm
            ((hi12.add hi3).mul_const _) fun t ↦ ?_
          dsimp only
          rw [hslice_eq h t, div_eq_mul_inv, norm_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg h) _))]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ‖(t ^ 2 - 1) ^ (-s) * Q t (x + h) + (t ^ 2 - 1) ^ (-s) * Q t (x - h) -
                  2 * ((t ^ 2 - 1) ^ (-s) * Q t x)‖
              ≤ ‖(t ^ 2 - 1) ^ (-s) * Q t (x + h) + (t ^ 2 - 1) ^ (-s) * Q t (x - h)‖ +
                  ‖2 * ((t ^ 2 - 1) ^ (-s) * Q t x)‖ := norm_sub_le _ _
            _ ≤ ‖(t ^ 2 - 1) ^ (-s) * Q t (x + h)‖ + ‖(t ^ 2 - 1) ^ (-s) * Q t (x - h)‖ +
                  2 * ‖(t ^ 2 - 1) ^ (-s) * Q t x‖ := by
                rw [norm_mul, Real.norm_of_nonneg zero_le_two]
                exact add_le_add_left (norm_add_le _ _) _
        refine hle1.trans ?_
        rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
        have hb1 := (hQ_t_int (x + h)).2
        have hb2 := (hQ_t_int (x - h)).2
        have hb3 := (hQ_t_int x).2
        exact mul_le_mul_of_nonneg_right (by linarith only [hb1, hb2, hb3]) (by positivity)
    have hF_prod : Integrable F (μ_t.prod volume) := by
      have hunion : Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) =
          (Ioi (1 : ℝ) ×ˢ ball (0 : ℝ) r) ∪ (Ioi (1 : ℝ) ×ˢ (ball (0 : ℝ) r)ᶜ) := by
        rw [← prod_union, union_compl_self]
      have hnear' : IntegrableOn F (Ioi (1 : ℝ) ×ˢ ball (0 : ℝ) r) (volume.prod volume) := by
        rwa [IntegrableOn, ← Measure.prod_restrict]
      have hfar' : IntegrableOn F (Ioi (1 : ℝ) ×ˢ (ball (0 : ℝ) r)ᶜ) (volume.prod volume) := by
        rwa [IntegrableOn, ← Measure.prod_restrict]
      have hall := hnear'.union hfar'
      rwa [← hunion, IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hall
    -- Evaluate `fracLaplacianPointwise s ζ_int x` by swapping `∫_h` and `∫_{t > 1}`:
    rw [fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one]
    simp_rw [Real.norm_eq_abs]
    have h_inner_h : ∀ h : ℝ,
        (ζ_int (x + h) + ζ_int (x - h) - 2 * ζ_int x) / |h| ^ (1 + 2 * s) =
          oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), F (t, h) := fun h ↦ by
      rw [hζ_int_eq (x + h), hζ_int_eq (x - h), hζ_int_eq x]
      have hlin : (oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), (t ^ 2 - 1) ^ (-s) * Q t (x + h)) +
          (oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), (t ^ 2 - 1) ^ (-s) * Q t (x - h)) -
          2 * (oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), (t ^ 2 - 1) ^ (-s) * Q t x) =
          oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ),
            ((t ^ 2 - 1) ^ (-s) * Q t (x + h) + (t ^ 2 - 1) ^ (-s) * Q t (x - h) -
              2 * ((t ^ 2 - 1) ^ (-s) * Q t x)) := by
        have hq12 : IntegrableOn
            (fun t : ℝ ↦ (t ^ 2 - 1) ^ (-s) * Q t (x + h) + (t ^ 2 - 1) ^ (-s) * Q t (x - h))
            (Ioi (1 : ℝ)) volume := (hQ_t_int (x + h)).1.add (hQ_t_int (x - h)).1
        rw [integral_sub hq12 ((hQ_t_int x).1.const_mul 2),
          integral_add (hQ_t_int (x + h)).1 (hQ_t_int (x - h)).1, integral_const_mul]
        ring
      rw [hlin, mul_div_assoc, ← integral_div]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F]; ring
    simp_rw [h_inner_h]
    rw [integral_const_mul, ← (integral_integral_swap (f := fun t h ↦ F (t, h)) hF_prod)]
    have h_slice_t : ∀ t ∈ Ioi (1 : ℝ),
        -(c₁ / 2) * (oneDimPoissonConst s * ∫ h : ℝ, F (t, h)) =
          c₁ * ((t - x) ^ (-(1 + 2 * s)) - (t + x) ^ (-(1 + 2 * s))) := fun t ht ↦ by
      rw [mem_Ioi] at ht
      have hF_pull : (∫ h : ℝ, F (t, h)) = (t ^ 2 - 1) ^ (-s) *
          ∫ h : ℝ, (Q t (x + h) + Q t (x - h) - 2 * Q t x) / |h| ^ (1 + 2 * s) := by
        dsimp only [F]; exact integral_const_mul _ _
      have hP1_ls := memWeightedLs_oneDimPoissonPole hs₀ ht
      have hP1_c11 := isLocC11On_oneDimPoissonPole ht (s := s)
      let neg_iso : ℝ ≃ᵢ ℝ := (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
      have hpre_oo : neg_iso ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
        ext y
        change -y ∈ Ioo (-1 : ℝ) 1 ↔ y ∈ Ioo (-1 : ℝ) 1
        simp only [mem_Ioo]
        exact ⟨fun h ↦ ⟨by linarith only [h.2], by linarith only [h.1]⟩,
          fun h ↦ ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩
      have hP2_c11 : MeasureTheory.IsLocC11On (fun y ↦ oneDimPoissonPole s t (-y))
          (Ioo (-1 : ℝ) 1) := by
        have hc := hP1_c11.comp_isometryEquiv neg_iso
        rwa [hpre_oo] at hc
      have hP2_ls : MemWeightedLs s (fun y ↦ oneDimPoissonPole s t (-y)) :=
        memWeightedLs_of_memLp hs₀ one_le_two
          (((continuous_oneDimPoissonPole hs₀ ht).comp continuous_neg).memLp_of_hasCompactSupport
            ((hasCompactSupport_oneDimPoissonPole hs₀).comp_homeomorph (Homeomorph.neg ℝ))
            (μ := (volume : Measure ℝ)) (p := 2))
      have hlap_Q : -(c₁ / 2) *
          (∫ h : ℝ, (Q t (x + h) + Q t (x - h) - 2 * Q t x) / |h| ^ (1 + 2 * s)) =
          fracLaplacianPointwise s (Q t) x := by
        rw [fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one]
        simp_rw [Real.norm_eq_abs]
        dsimp only [c₁]
      have hQ_sub : fracLaplacianPointwise s (Q t) x =
          fracLaplacianPointwise s (oneDimPoissonPole s t) x -
            fracLaplacianPointwise s (fun y ↦ oneDimPoissonPole s t (-y)) x :=
        MeasureTheory.fracLaplacianPointwise_sub
          (MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁ hP1_c11 hP1_ls hx)
          (MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁ hP2_c11 hP2_ls hx)
      rw [hF_pull, show -(c₁ / 2) * (oneDimPoissonConst s * ((t ^ 2 - 1) ^ (-s) *
          ∫ h : ℝ, (Q t (x + h) + Q t (x - h) - 2 * Q t x) / |h| ^ (1 + 2 * s))) =
          oneDimPoissonConst s * (t ^ 2 - 1) ^ (-s) * (-(c₁ / 2) *
            ∫ h : ℝ, (Q t (x + h) + Q t (x - h) - 2 * Q t x) / |h| ^ (1 + 2 * s)) by ring,
        hlap_Q, hQ_sub, fracLaplacianPointwise_oneDimPoissonPole hs₀ hs₁ ht hx,
        fracLaplacianPointwise_oneDimPoissonPole_neg hs₀ hs₁ ht hx]
      have ht21 : 0 < t ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ ht two_ne_zero)
      have htx_m : 0 < t - x := by linarith [hx.2]
      have htx_p : 0 < t + x := by linarith [hx.1]
      rw [Real.rpow_neg ht21.le, Real.rpow_neg htx_m.le, Real.rpow_neg htx_p.le]
      field_simp [(oneDimPoissonConst_pos hs₀ hs₁).ne', (Real.rpow_pos_of_pos ht21 s).ne',
        (Real.rpow_pos_of_pos htx_m _).ne', (Real.rpow_pos_of_pos htx_p _).ne']
      dsimp only [c₁]; ring
    calc -(c₁ / 2) * (oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ), ∫ h : ℝ, F (t, h))
        = ∫ t in Ioi (1 : ℝ), -(c₁ / 2) * (oneDimPoissonConst s * ∫ h : ℝ, F (t, h)) := by
          rw [integral_const_mul, integral_const_mul]
      _ = ∫ t in Ioi (1 : ℝ), c₁ * ((t - x) ^ (-(1 + 2 * s)) - (t + x) ^ (-(1 + 2 * s))) :=
          setIntegral_congr_fun measurableSet_Ioi h_slice_t
      _ = c₁ * ∫ t in Ioi (1 : ℝ), ((t - x) ^ (-(1 + 2 * s)) - (t + x) ^ (-(1 + 2 * s))) :=
          integral_const_mul _ _
  rw [hlap_int, hlap_ext]
  linarith only

/-- Rescaled exterior value `oneDimStepHarmonic s R x = R` for `x ≥ R > 0`. -/
theorem oneDimStepHarmonic_of_le {s R x : ℝ} (hR : 0 < R) (hx : R ≤ x) :
    oneDimStepHarmonic s R x = R := by
  rw [oneDimStepHarmonic, oneDimStepHarmonicUnit_of_one_le ((one_le_div hR).mpr hx), mul_one]

/-- Rescaled exterior value `oneDimStepHarmonic s R x = -R` for `x ≤ -R` (`R > 0`). -/
theorem oneDimStepHarmonic_of_le_neg {s R x : ℝ} (hR : 0 < R) (hx : x ≤ -R) :
    oneDimStepHarmonic s R x = -R := by
  rw [oneDimStepHarmonic, oneDimStepHarmonicUnit_of_le_neg_one
    ((div_le_iff₀ hR).mpr (by linarith)), mul_neg_one]

/-- Oddness of `oneDimStepHarmonic s R`. -/
theorem oneDimStepHarmonic_neg (s R x : ℝ) :
    oneDimStepHarmonic s R (-x) = -oneDimStepHarmonic s R x := by
  rw [oneDimStepHarmonic, oneDimStepHarmonic, neg_div, oneDimStepHarmonicUnit_neg, mul_neg]

/-- Global uniform bound `|oneDimStepHarmonic s R x| ≤ R` for `R > 0`. -/
theorem abs_oneDimStepHarmonic_le {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (x : ℝ) :
    |oneDimStepHarmonic s R x| ≤ R := by
  rw [oneDimStepHarmonic, abs_mul, abs_of_pos hR]
  exact mul_le_of_le_one_right hR.le (abs_oneDimStepHarmonicUnit_le_one hs₀ hs₁ _)

/-- Global continuity of `oneDimStepHarmonic s R` on `ℝ` (`R > 0`). -/
theorem continuous_oneDimStepHarmonic {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Continuous (oneDimStepHarmonic s R) :=
  continuous_const.mul ((continuous_oneDimStepHarmonicUnit hs₀ hs₁).comp
    (continuous_id.div_const R))

/-- Local `C^{1,1}` regularity of `oneDimStepHarmonic s R` on `(-R, R)` (`R > 0`). -/
theorem isLocC11On_oneDimStepHarmonic {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    MeasureTheory.IsLocC11On (oneDimStepHarmonic s R) (Ioo (-R) R) := by
  rw [MeasureTheory.isLocC11On_iff]
  obtain ⟨hd1, hlip1⟩ :=
    (MeasureTheory.isLocC11On_iff _ _).mp (isLocC11On_oneDimStepHarmonicUnit hs₀ hs₁)
  have hmem_div : ∀ y ∈ Ioo (-R) R, y / R ∈ Ioo (-1 : ℝ) 1 := fun y hy ↦
    ⟨(lt_div_iff₀ hR).mpr (by linarith [hy.1]), (div_lt_one hR).mpr hy.2⟩
  refine ⟨fun y hy ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · have hda := ((hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ (hmem_div y hy)).comp y
      ((hasDerivAt_id' y).div_const R)).const_mul R
    exact hda.differentiableAt.differentiableWithinAt
  · obtain ⟨r, hr, L, hsub, hlip⟩ := hlip1 (x₀ / R) (hmem_div x₀ hx₀)
    have hball_sub : ball x₀ (r * R) ⊆ Ioo (-R) R := fun y hy ↦ by
      rw [mem_ball, Real.dist_eq] at hy
      have hy_b : y / R ∈ ball (x₀ / R) r := by
        rw [mem_ball, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
        exact hy
      have hy_oo := hsub hy_b
      exact ⟨by linarith [(lt_div_iff₀ hR).mp hy_oo.1], (div_lt_one hR).mp hy_oo.2⟩
    let R_nn : ℝ≥0 := ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
    refine ⟨r * R, mul_pos hr hR, L * R_nn, hball_sub,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have hy_b : y / R ∈ ball (x₀ / R) r := by
      rw [mem_ball, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
      exact mem_ball.mp hy
    have hz_b : z / R ∈ ball (x₀ / R) r := by
      rw [mem_ball, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
      exact mem_ball.mp hz
    have hfy : fderiv ℝ (oneDimStepHarmonic s R) y =
        fderiv ℝ (oneDimStepHarmonicUnit s) (y / R) := by
      let D_y : ℝ := oneDimPoissonConst s *
        ∫ u in Ioo (0 : ℝ) 1,
          u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * (y / R) ^ 2) ^ (-(3 / 2 : ℝ))
      have h1 : HasDerivAt (oneDimStepHarmonicUnit s) D_y (y / R) :=
        hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ (hsub hy_b)
      have h2 : HasDerivAt (oneDimStepHarmonic s R) D_y y := by
        have hc := (h1.comp y ((hasDerivAt_id' y).div_const R)).const_mul R
        exact (hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
          (by rw [one_div]; field_simp [hR.ne'])
      rw [h2.hasFDerivAt.fderiv, h1.hasFDerivAt.fderiv]
    have hfz : fderiv ℝ (oneDimStepHarmonic s R) z =
        fderiv ℝ (oneDimStepHarmonicUnit s) (z / R) := by
      let D_z : ℝ := oneDimPoissonConst s *
        ∫ u in Ioo (0 : ℝ) 1,
          u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * (z / R) ^ 2) ^ (-(3 / 2 : ℝ))
      have h1 : HasDerivAt (oneDimStepHarmonicUnit s) D_z (z / R) :=
        hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ (hsub hz_b)
      have h2 : HasDerivAt (oneDimStepHarmonic s R) D_z z := by
        have hc := (h1.comp z ((hasDerivAt_id' z).div_const R)).const_mul R
        exact (hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
          (by rw [one_div]; field_simp [hR.ne'])
      rw [h2.hasFDerivAt.fderiv, h1.hasFDerivAt.fderiv]
    rw [hfy, hfz]
    calc dist (fderiv ℝ (oneDimStepHarmonicUnit s) (y / R))
            (fderiv ℝ (oneDimStepHarmonicUnit s) (z / R))
        ≤ (L : ℝ) * dist (y / R) (z / R) := hlip.dist_le_mul _ hy_b _ hz_b
      _ = ((L * R_nn : ℝ≥0) : ℝ) * dist y z := by
          rw [show ((L * R_nn : ℝ≥0) : ℝ) = (L : ℝ) * R⁻¹ from NNReal.coe_mul L R_nn,
            Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR]; ring

/-- Weighted fractional integrability `oneDimStepHarmonic s R ∈ L^1_s(ℝ)` (`R > 0`). -/
theorem memWeightedLs_oneDimStepHarmonic {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    MemWeightedLs s (oneDimStepHarmonic s R) :=
  memWeightedLs_of_bounded_aestronglyMeasurable hs₀ hR.le
    (continuous_oneDimStepHarmonic hs₀ hs₁).aestronglyMeasurable
    (abs_oneDimStepHarmonic_le hs₀ hs₁ hR)

/-- **Pointwise `s`-harmonicity of `oneDimStepHarmonic s R` on `(-R, R)`** (`R > 0`). -/
theorem fracLaplacianPointwise_oneDimStepHarmonic {s R x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hR : 0 < R) (hx : x ∈ Ioo (-R) R) :
    fracLaplacianPointwise s (oneDimStepHarmonic s R) x = 0 := by
  have heq : oneDimStepHarmonic s R = fun y : ℝ ↦ R * oneDimStepHarmonicUnit s (R⁻¹ • y) := by
    ext y; simp [oneDimStepHarmonic, smul_eq_mul, div_eq_inv_mul]
  have hx_div : R⁻¹ • x ∈ Ioo (-1 : ℝ) 1 := by
    simp only [smul_eq_mul, ← div_eq_inv_mul]
    exact ⟨(lt_div_iff₀ hR).mpr (by linarith [hx.1]), (div_lt_one hR).mpr hx.2⟩
  rw [heq, MeasureTheory.fracLaplacianPointwise_const_mul,
    MeasureTheory.fracLaplacianPointwise_comp_inv_smul s hR,
    fracLaplacianPointwise_oneDimStepHarmonicUnit hs₀ hs₁ hx_div, mul_zero, mul_zero]

/-- Strict positivity of the asymptotic slope constant `c₀(s) > 0` for `0 < s < 1`. -/
theorem oneDimStepSlopeConst_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < oneDimStepSlopeConst s := by
  rw [oneDimStepSlopeConst]
  refine mul_pos (mul_pos two_pos (oneDimPoissonConst_pos hs₀ hs₁)) ?_
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ 2 * (t ^ 2 - 1) ^ s)⁻¹) (Ioi (1 : ℝ)) volume := by
    simpa using integrableOn_step_kernel hs₀ hs₁ le_rfl zero_lt_one
  have hsub : (∫ t in Ioo (1 : ℝ) 2, (4 * (3 : ℝ) ^ s)⁻¹) ≤
      ∫ t in Ioi (1 : ℝ), (t ^ 2 * (t ^ 2 - 1) ^ s)⁻¹ := by
    calc (∫ t in Ioo (1 : ℝ) 2, (4 * (3 : ℝ) ^ s)⁻¹)
        ≤ ∫ t in Ioo (1 : ℝ) 2, (t ^ 2 * (t ^ 2 - 1) ^ s)⁻¹ := by
          refine setIntegral_mono_on (integrableOn_const (hs := by simp))
            (hint.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun t ht ↦ ?_
          have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
          have ht21 : t ^ 2 - 1 ≤ 3 := by nlinarith [ht.1, ht.2]
          have ht21_pos : 0 < t ^ 2 - 1 := by nlinarith [ht.1]
          exact inv_anti₀ (mul_pos (by nlinarith [ht.1]) (Real.rpow_pos_of_pos ht21_pos _))
            (mul_le_mul ht2 (Real.rpow_le_rpow ht21_pos.le ht21 hs₀.le)
              (Real.rpow_nonneg ht21_pos.le _) (by norm_num))
      _ ≤ ∫ t in Ioi (1 : ℝ), (t ^ 2 * (t ^ 2 - 1) ^ s)⁻¹ :=
          setIntegral_mono_set hint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦
              inv_nonneg.mpr (mul_nonneg (sq_nonneg t)
                (Real.rpow_nonneg (by nlinarith [mem_Ioi.mp ht]) _))))
            (Eventually.of_forall Ioo_subset_Ioi_self)
  have hpos_const : 0 < ∫ _t in Ioo (1 : ℝ) 2, (4 * (3 : ℝ) ^ s)⁻¹ := by
    rw [setIntegral_const, Real.volume_real_Ioo, show (2 : ℝ) - 1 = 1 by norm_num, max_eq_left
      zero_le_one, one_smul]
    positivity
  exact lt_of_lt_of_le hpos_const hsub

private lemma oneDimStepSlope_scale {s R : ℝ} (hR : 0 < R) (x : ℝ) :
    oneDimStepSlope s R x = oneDimStepSlope s 1 (x / R) := by
  dsimp only [oneDimStepSlope, oneDimStepHarmonic]
  by_cases hx : x = 0
  · subst hx; simp
  · have hxR : x / R ≠ 0 := div_ne_zero hx hR.ne'
    rw [ite_eq_right hx, ite_eq_right hxR, one_mul, div_one]
    field_simp [hx, hR.ne']

private lemma oneDimStepSlope_unit_eq_on_Ioo {s y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    oneDimStepSlope s 1 y =
      2 * oneDimPoissonConst s * (1 - y ^ 2) ^ s *
        ∫ t in Ioi (1 : ℝ), ((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹ := by
  dsimp only [oneDimStepSlope, oneDimStepHarmonic, oneDimStepSlopeConst]
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [ite_eq_right hy0, one_mul, div_one, oneDimStepHarmonicUnit_def,
      ite_eq_left (abs_lt.mpr hy)]
    field_simp [hy0]

/-- Global continuity of `oneDimStepSlope s R` on `ℝ` (`R > 0`), showing in particular
`lim_{x → 0} oneDimStepHarmonic s R x / x = oneDimStepSlopeConst s`. -/
theorem continuous_oneDimStepSlope {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    Continuous (oneDimStepSlope s R) := by
  have hc1 : Continuous (oneDimStepSlope s 1) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ = 0
    · subst hy₀
      have hint_cont : ContinuousAt
          (fun y : ℝ ↦ ∫ t in Ioi (1 : ℝ), ((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) 0 := by
        refine continuousAt_of_dominated
          (bound := fun t : ℝ ↦ ((t ^ 2 - (1 / 2 : ℝ) ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) ?_ ?_
          (integrableOn_step_kernel hs₀ hs₁ (by norm_num) (by norm_num)) ?_
        · filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) by norm_num)]
            with y hy
          refine ContinuousOn.aestronglyMeasurable (s := Ioi (1 : ℝ)) ?_ measurableSet_Ioi
          refine ContinuousOn.inv₀ (ContinuousOn.mul
            ((continuousOn_id.pow 2).sub continuousOn_const)
            (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t ht ↦
              Or.inl (by
                change (t ^ 2 - 1 : ℝ) ≠ 0
                exact (by nlinarith [mem_Ioi.mp ht] : 0 < t ^ 2 - 1).ne'))) fun t ht ↦
            mul_ne_zero (by nlinarith [mem_Ioi.mp ht, hy.1, hy.2] : 0 < t ^ 2 - y ^ 2).ne'
              (Real.rpow_pos_of_pos (by nlinarith [mem_Ioi.mp ht]) _).ne'
        · filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) by norm_num)]
            with y hy
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [mem_Ioi] at ht
          have hy2 : y ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hy.1, hy.2]
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (by nlinarith)
            (Real.rpow_nonneg (by nlinarith) _)))]
          exact inv_anti₀ (mul_pos (by nlinarith) (Real.rpow_pos_of_pos (by nlinarith) _))
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by nlinarith) _))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [mem_Ioi] at ht
          exact ContinuousAt.inv₀ (ContinuousAt.mul
            ((continuousAt_const.sub (continuousAt_id.pow 2))) continuousAt_const)
            (mul_ne_zero (by nlinarith)
              (Real.rpow_pos_of_pos (by nlinarith) _).ne')
      have hc_form : ContinuousAt (fun y : ℝ ↦
          2 * oneDimPoissonConst s * (1 - y ^ 2) ^ s *
            ∫ t in Ioi (1 : ℝ), ((t ^ 2 - y ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) 0 :=
        ((continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
          (Or.inl (by change (1 - 0 ^ 2 : ℝ) ≠ 0; norm_num)))).mul hint_cont)
      exact hc_form.congr (Filter.Eventually.mono
        (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num))
        fun y hy ↦ (oneDimStepSlope_unit_eq_on_Ioo hy).symm)
    · have hev : oneDimStepSlope s 1 =ᶠ[𝓝 y₀] fun y ↦ oneDimStepHarmonicUnit s y / y := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy₀] with y hy
        dsimp [oneDimStepSlope, oneDimStepHarmonic]
        rw [ite_eq_right (mem_compl_singleton_iff.mp hy), one_mul, div_one]
      exact (((continuous_oneDimStepHarmonicUnit hs₀ hs₁).continuousAt).div
        continuousAt_id hy₀).congr hev.symm
  have heq : oneDimStepSlope s R = fun x ↦ oneDimStepSlope s 1 (x / R) :=
    funext (oneDimStepSlope_scale hR)
  rw [heq]
  exact hc1.comp (continuous_id.div_const R)

/-- **Locally uniform convergence `oneDimStepSlope s R → oneDimStepSlopeConst s` in `C_loc(ℝ)`**
as `R → +∞` on every compact subset `K ⊆ ℝ`. -/
theorem tendsto_oneDimStepSlope_uniformOn_compact {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun R x ↦ oneDimStepSlope s R x)
      (fun _ ↦ oneDimStepSlopeConst s) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc0 : ContinuousAt (oneDimStepSlope s 1) 0 :=
    (continuous_oneDimStepSlope hs₀ hs₁ zero_lt_one).continuousAt
  have h0_val : oneDimStepSlope s 1 0 = oneDimStepSlopeConst s := by simp [oneDimStepSlope]
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc0 ε hε
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set R₀ : ℝ := max 1 ((max M 0 + 1) / δ)
  filter_upwards [Filter.eventually_ge_atTop R₀] with R hR x hx
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have hx_le : |x| ≤ max M 0 := by
    have := hM hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact this.trans (le_max_left M 0)
  have hxR_lt : dist (x / R) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos]
    have hR_ge : (max M 0 + 1) / δ ≤ R := (le_max_right _ _).trans hR
    have hmul : max M 0 + 1 ≤ δ * R := by
      have := (div_le_iff₀ hδ).mp hR_ge; linarith
    linarith
  rw [oneDimStepSlope_scale hR_pos, ← h0_val, dist_comm]
  exact hclose hxR_lt

/-- Non-uniformity on all of `ℝ`: `oneDimStepSlope s R` does NOT converge uniformly on `univ` to
`oneDimStepSlopeConst s` as `R → +∞`. -/
theorem not_tendstoUniformly_oneDimStepSlope_univ {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ¬ TendstoUniformly (fun R x ↦ oneDimStepSlope s R x)
      (fun _ ↦ oneDimStepSlopeConst s) atTop := by
  intro htu
  set c₀ : ℝ := oneDimStepSlopeConst s
  have hc₀ : 0 < c₀ := oneDimStepSlopeConst_pos hs₀ hs₁
  have hev := (Metric.tendstoUniformly_iff.mp htu) (c₀ / 2) (half_pos hc₀)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  set x : ℝ := (2 / c₀ + 1) * R
  have hx_ge_R : R ≤ x := by
    dsimp [x]; nlinarith [div_pos two_pos hc₀]
  have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hx_ge_R
  have hval : oneDimStepSlope s R x = (2 / c₀ + 1)⁻¹ := by
    dsimp only [oneDimStepSlope]
    rw [ite_eq_right hx_pos.ne', oneDimStepHarmonic_of_le hR_pos hx_ge_R]
    dsimp [x]
    field_simp [hR_pos.ne', (by positivity : 2 / c₀ + 1 ≠ 0)]
  have hlt : (2 / c₀ + 1)⁻¹ < c₀ / 2 := by
    have h1 : 2 / c₀ < 2 / c₀ + 1 := by linarith
    have h2 := inv_strictAnti₀ (div_pos two_pos hc₀) h1
    rwa [inv_div] at h2
  have hdist := hR₀ R (le_max_right 1 R₀) x
  rw [hval, Real.dist_eq, abs_of_pos (by linarith)] at hdist
  linarith

end StepHarmonic

end TauCeti.RealFracSobolev
