module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Weighted Pinsker and Bolley–Villani Transportation–Entropy Inequalities

This module develops weighted total-variation and `p`-Wasserstein bounds in terms of
Kullback–Leibler divergence `InformationTheory.klDiv μ ν` under exponential integrability
assumptions, following Bolley and Villani (2005):

* **Bolley–Villani Theorem 2.1 (`fVariationDist_le_klDiv`, `ofReal_fVariationDist_le_klDiv`)**:
  for a measurable function `φ : X → ℝ` with `0 ≤ φ` and `Integrable (fun x ↦ Real.exp (φ x)) ν`,
  the weighted total variation `MeasureTheory.fVariationDist φ μ ν` is bounded by
  `(4 + 2 * Real.log (∫ x, Real.exp (φ x) ∂ν)) * ((klDiv μ ν).toReal + √((klDiv μ ν).toReal / 2))`.
* **Bolley–Villani Corollary 2.3 (`wassersteinDist_le_klDiv`)**:
  for `1 ≤ p`, `0 < ε`, and `Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ p)) ν`,
  `(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal` is controlled by
  `((klDiv μ ν).toReal ^ (1 / p) + ((klDiv μ ν).toReal / 2) ^ (1 / (2 * p)))`.
* **Bolley–Villani Lemma 2.2 (`tvDist_sq_mul_klDiv_le_ten_mul_klDiv`)**:
  for probability measures `μ ≪ ν` with `0 < tvDist μ ν` and `klDiv μ ν ≠ ∞`, the normalized
  total-variation difference measure `η` (`dη/dν = |dμ/dν - 1| / tvDist μ ν`) satisfies
  `tvDist μ ν ^ 2 * (klDiv η ν).toReal ≤ 10 * (klDiv μ ν).toReal`.

## Main declarations

* `InformationTheory.fVariationDist_le_klDiv`,
  `InformationTheory.ofReal_fVariationDist_le_klDiv`: weighted Pinsker inequality under
  `exp ∘ φ` integrability.
* `InformationTheory.wassersteinDist_le_klDiv`: `p`-Wasserstein bound under `p`-exponential
  integrability.
* `InformationTheory.tvDist_sq_mul_klDiv_le_ten_mul_klDiv`: Bolley–Villani entropy bound for the
  normalized total-variation difference measure.
* `InformationTheory.fVariationDist_eq_zero_of_klDiv_eq_zero`,
  `InformationTheory.wassersteinDist_eq_zero_of_klDiv_eq_zero`: zero-divergence sharpness
  specializations.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Elementary scalar inequalities for `klFun` -/

section ScalarBounds

private lemma sq_le_seven_tenths_mul_exp_sub_one {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 ≤ (7 / 10 : ℝ) * (Real.exp z - 1) := by
  have hid : (7 / 10 : ℝ) * (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 - 1) - z ^ 2 =
      z * (7 * (z - 2) ^ 2 * (z + 11 / 2) + (35 / 2) * (z - 6 / 7) ^ 2 + 8 / 7) / 240 := by
    ring
  have hpos : 0 ≤
      z * (7 * (z - 2) ^ 2 * (z + 11 / 2) + (35 / 2) * (z - 6 / 7) ^ 2 + 8 / 7) / 240 := by
    positivity
  have hsum := Real.sum_le_exp_of_nonneg hz 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  linarith

private lemma deriv_four_klFun_sub_sq {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ 4 * klFun t - (t - 1) ^ 2) (4 * Real.log u - 2 * (u - 1)) u := by
  have h1 := hasDerivAt_klFun hu.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (u - 1)) u := by
    have hsub := (hasDerivAt_id u).sub_const (1 : ℝ)
    have hmul := hsub.mul hsub
    have hfn : ((fun x : ℝ ↦ id x - 1) * fun x : ℝ ↦ id x - 1) = fun t : ℝ ↦ (t - 1) ^ 2 := by
      ext t; simp [pow_two]
    rw [hfn] at hmul
    convert hmul using 1
    simp; ring
  convert (h1.const_mul 4).sub h2 using 1

private lemma deriv2_four_klFun_sub_sq {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ 4 * Real.log t - 2 * (t - 1)) (4 / u - 2) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 4 * Real.log y) (4 * u⁻¹) u :=
    (Real.hasDerivAt_log hu.ne').const_mul 4
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) (2 * 1) u :=
    ((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul 2
  convert h1.sub h2 using 1
  ring

private lemma sq_sub_one_le_four_mul_klFun {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    (u - 1) ^ 2 ≤ 4 * klFun u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp [klFun_zero]
  · let g : ℝ → ℝ := fun t ↦ 4 * klFun t - (t - 1) ^ 2
    suffices hg : 0 ≤ g u by dsimp [g] at hg; linarith
    have hcont : ContinuousOn g (Icc 0 4) :=
      ((continuous_const.mul continuous_klFun).sub
        ((continuous_id.sub continuous_const).pow 2)).continuousOn
    have hdiff : ∀ x ∈ interior (Icc (0 : ℝ) 4),
        HasDerivAt g (4 * Real.log x - 2 * (x - 1)) x := fun x hx ↦ by
      rw [interior_Icc] at hx
      exact deriv_four_klFun_sub_sq hx.1
    by_cases hu1 : u = 1
    · subst hu1; simp [g, klFun_one]
    · rcases lt_or_gt_of_ne hu1 with hu_lt | hu_gt
      · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope g
          (fun x ↦ 4 * Real.log x - 2 * (x - 1))
          hu_lt (hcont.mono (Icc_subset_Icc hu0 (by linarith)))
          (fun x hx ↦ hdiff x (by
            rw [interior_Icc]
            exact ⟨hu_pos.trans hx.1, hx.2.trans (by norm_num)⟩))
        have hneg : 4 * Real.log c - 2 * (c - 1) < 0 := by
          have hlog : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (hu_pos.trans hc.1)
          have hc1 : c < 1 := hc.2
          linarith
        have hg1 : g 1 = 0 := by simp [g, klFun_one]
        rw [hg1] at hderiv
        have hslope : (0 - g u) / (1 - u) < 0 := hderiv ▸ hneg
        have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
        have hnum : 0 - g u < 0 := (div_neg_iff.mp hslope).resolve_left
          (fun h ↦ not_lt.mpr h1u.le h.2) |>.1
        linarith
      · have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have hg2 : 0 < g 2 := by
          dsimp [g]; rw [klFun_apply]; linarith
        by_cases hu2 : u ≤ 2
        · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope g
            (fun x ↦ 4 * Real.log x - 2 * (x - 1))
            hu_gt (hcont.mono (Icc_subset_Icc (by norm_num) (hu2.trans (by norm_num))))
            (fun x hx ↦ hdiff x (by
              rw [interior_Icc]
              exact ⟨(by norm_num : (0 : ℝ) < 1).trans hx.1, hx.2.trans_le (by linarith)⟩))
          have hpos : 0 < 4 * Real.log c - 2 * (c - 1) := by
            have h1c : 1 < c := hc.1
            have hc2 : c ≤ 2 := hc.2.le.trans hu2
            have hlog_inv : Real.log c⁻¹ < c⁻¹ - 1 := Real.log_lt_sub_one_of_pos
              (inv_pos.mpr (zero_lt_one.trans h1c)) (inv_ne_one.mpr h1c.ne')
            rw [Real.log_inv] at hlog_inv
            have hsq_c : (c - 3 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
            have hinv : c⁻¹ ≤ 1 - (c - 1) / 2 := by
              rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans h1c)]
              nlinarith
            have hhalf : (c - 1) / 2 ≤ 1 - c⁻¹ := by linarith
            have h4 : 2 * (c - 1) ≤ 4 * (1 - c⁻¹) := by
              have := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 4)
              linarith
            have h4log : 4 * (1 - c⁻¹) < 4 * Real.log c :=
              mul_lt_mul_of_pos_left (by linarith) (by norm_num)
            have hstrict : 2 * (c - 1) < 4 * Real.log c := h4.trans_lt h4log
            linarith
          have hg1 : g 1 = 0 := by simp [g, klFun_one]
          rw [hg1] at hderiv
          have hslope : (g u - 0) / (u - 1) > 0 := hderiv ▸ hpos
          have hu1' : 0 < u - 1 := sub_pos.mpr hu_gt
          have hnum : 0 < g u - 0 := (div_pos_iff.mp hslope).resolve_right
            (fun h ↦ not_lt.mpr hu1'.le h.2) |>.1
          linarith
        · push Not at hu2
          have hg4 : 0 < g 4 := by
            dsimp [g]; rw [klFun_apply]
            have h4 : Real.log 4 = 2 * Real.log 2 := by
              have : (4 : ℝ) = 2 ^ 2 := by norm_num
              rw [this, Real.log_pow]; ring
            linarith
          have hconc : ConcaveOn ℝ (Icc (2 : ℝ) 4) g := by
            refine concaveOn_of_deriv2_nonpos (convex_Icc 2 4)
              (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl))
              (fun x hx ↦ (hdiff x (by
                rw [interior_Icc] at hx ⊢
                exact ⟨by linarith [hx.1], hx.2⟩)).differentiableAt.differentiableWithinAt)
              (fun x hx ↦ ?_)
              (fun x hx ↦ ?_)
            · rw [interior_Icc] at hx
              have h_eq : Set.EqOn (deriv g) (fun t ↦ 4 * Real.log t - 2 * (t - 1)) (Ioo 2 4) :=
                fun t ht ↦ (hdiff t (by rw [interior_Icc]; exact ⟨by linarith [ht.1], ht.2⟩)).deriv
              exact ((deriv2_four_klFun_sub_sq
                (by linarith [hx.1])).differentiableAt.congr_of_eventuallyEq
                (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) h_eq)).differentiableWithinAt
            · rw [interior_Icc] at hx
              have h_eq : Set.EqOn (deriv g) (fun t ↦ 4 * Real.log t - 2 * (t - 1)) (Ioo 2 4) :=
                fun t ht ↦ (hdiff t (by rw [interior_Icc]; exact ⟨by linarith [ht.1], ht.2⟩)).deriv
              have hd2 : deriv (deriv g) x = 4 / x - 2 := by
                rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) h_eq).deriv_eq]
                exact (deriv2_four_klFun_sub_sq (by linarith [hx.1])).deriv
              change deriv (deriv g) x ≤ 0
              rw [hd2]
              have hx2 : 2 < x := hx.1
              rw [sub_nonpos, div_le_iff₀ (by linarith)]
              linarith
          have hu_comb : u = ((4 - u) / 2) * 2 + ((u - 2) / 2) * 4 := by ring
          have ha : 0 ≤ (4 - u) / 2 := by linarith
          have hb : 0 ≤ (u - 2) / 2 := by linarith
          have hab : (4 - u) / 2 + (u - 2) / 2 = 1 := by ring
          have hcomb := hconc.2 (by norm_num : (2 : ℝ) ∈ Icc 2 4)
            (by norm_num : (4 : ℝ) ∈ Icc 2 4) ha hb hab
          simp only [smul_eq_mul] at hcomb
          rw [← hu_comb] at hcomb
          nlinarith

private lemma mul_log_tangent_lower {s s₀ : ℝ} (hs : 0 < s) (hs₀ : 0 < s₀) :
    s₀ * Real.log s₀ + (Real.log s₀ + 1) * (s - s₀) ≤ s * Real.log s := by
  have hlog : Real.log (s₀ / s) ≤ s₀ / s - 1 := Real.log_le_sub_one_of_pos (div_pos hs₀ hs)
  rw [Real.log_div hs₀.ne' hs.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hs.le
  have hdiv : s * (s₀ / s) = s₀ := mul_div_cancel₀ _ hs.ne'
  linear_combination hmul + hdiv

private lemma le_eight_fifths_mul_klFun {u : ℝ} (hu : 4 < u) :
    u ≤ (8 / 5 : ℝ) * klFun u := by
  rw [klFun_apply]
  have htang := mul_log_tangent_lower (by linarith : (0 : ℝ) < u) (by norm_num : (0 : ℝ) < 4)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; ring
  have hlog2 := Real.log_two_gt_d9
  rw [h4] at htang
  nlinarith

private lemma mul_log_le_five_halves_mul_klFun {u : ℝ} (hu : 4 < u) :
    u * Real.log u ≤ (5 / 2 : ℝ) * klFun u := by
  rw [klFun_apply]
  have htang := mul_log_tangent_lower (by linarith : (0 : ℝ) < u) (by norm_num : (0 : ℝ) < 4)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; ring
  have hlog2 := Real.log_two_gt_d9
  rw [h4] at htang
  nlinarith

private lemma neg_mul_log_le_two_div_exp_mul_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -p * Real.log p ≤ (2 / Real.exp 1) * Real.sqrt p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hlogp : Real.log p = 2 * Real.log (Real.sqrt p) := by
      conv_lhs => rw [← Real.sq_sqrt hp0, Real.log_pow]
      ring
    have hexp : Real.exp 1 * (-Real.log (Real.sqrt p)) ≤ (Real.sqrt p)⁻¹ := by
      have h := Real.exp_one_mul_le_exp (x := -Real.log (Real.sqrt p))
      rwa [Real.exp_neg, Real.exp_log hsqrt_pos] at h
    have hmul : Real.exp 1 * (-Real.log (Real.sqrt p)) * Real.sqrt p ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hexp hsqrt_pos.le
      rwa [inv_mul_cancel₀ hsqrt_pos.ne'] at this
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [hlogp]
    have h1 : -p * (2 * Real.log (Real.sqrt p)) =
        2 * (Real.exp 1 * (-Real.log (Real.sqrt p)) * Real.sqrt p) *
          (Real.sqrt p / Real.exp 1) := by
      calc -p * (2 * Real.log (Real.sqrt p))
          = -(Real.sqrt p ^ 2) * (2 * Real.log (Real.sqrt p)) := by rw [hsq]
        _ = 2 * (Real.exp 1 * (-Real.log (Real.sqrt p)) * Real.sqrt p) *
              (Real.sqrt p / Real.exp 1) := by field_simp [hexp_pos.ne']
    rw [h1]
    have hnonneg : 0 ≤ Real.sqrt p / Real.exp 1 := div_nonneg hsqrt_pos.le hexp_pos.le
    calc 2 * (Real.exp 1 * (-Real.log (Real.sqrt p)) * Real.sqrt p) * (Real.sqrt p / Real.exp 1)
        ≤ 2 * 1 * (Real.sqrt p / Real.exp 1) := by gcongr
      _ = (2 / Real.exp 1) * Real.sqrt p := by ring

private lemma sq_sub_one_le_two_mul_add_one_mul_klFun {u : ℝ} (hu0 : 0 ≤ u) :
    (u - 1) ^ 2 ≤ 2 * (u + 1) * klFun u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp [klFun_zero]
  · let g : ℝ → ℝ := fun t ↦ 2 * (t + 1) * klFun t - (t - 1) ^ 2
    suffices hg : 0 ≤ g u by dsimp [g] at hg; linarith
    have hderiv1 : ∀ t > 0, HasDerivAt g (2 * (2 * t + 1) * Real.log t - 4 * (t - 1)) t := by
      intro t ht
      have hk := hasDerivAt_klFun ht.ne'
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)) 2 t := by
        simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul 2
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
        have hsub := (hasDerivAt_id t).sub_const (1 : ℝ)
        have hmul := hsub.mul hsub
        have hfn : ((fun x : ℝ ↦ id x - 1) * fun x : ℝ ↦ id x - 1) = fun s : ℝ ↦ (s - 1) ^ 2 := by
          ext s; simp [pow_two]
        rw [hfn] at hmul
        convert hmul using 1
        simp; ring
      convert (hlin.mul hk).sub hsq using 1
      rw [klFun_apply]; ring
    have hderiv2 : ∀ t > 0,
        HasDerivAt (fun s : ℝ ↦ 2 * (2 * s + 1) * Real.log s - 4 * (s - 1))
          (4 * Real.log t + 2 / t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (2 * s + 1)) 4 t := by
        simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
          (((hasDerivAt_id t).const_mul 2).add_const (1 : ℝ)).const_mul 2
      have h2 := Real.hasDerivAt_log ht.ne'
      have h3 : HasDerivAt (fun s : ℝ ↦ 4 * (s - 1)) 4 t := by
        simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul 4
      convert (h1.mul h2).sub h3 using 1
      field_simp [ht.ne']; ring
    have hd2_pos : ∀ t > 0, 0 < 4 * Real.log t + 2 / t := by
      intro t ht
      have hlog : 1 - (2 * t)⁻¹ ≤ Real.log (2 * t) :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      have hlog2t : Real.log (2 * t) = Real.log 2 + Real.log t :=
        Real.log_mul (by norm_num) ht.ne'
      have hlog2_lt : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hinv_pos : 0 < (2 * t)⁻¹ := inv_pos.mpr (by positivity)
      have h2t : 2 / t = 4 * (2 * t)⁻¹ := by field_simp [ht.ne']; ring
      linarith
    have hmono1 : StrictMonoOn (fun s : ℝ ↦ 2 * (2 * s + 1) * Real.log s - 4 * (s - 1)) (Ioi 0) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
        (fun t ht ↦ (((continuous_const.mul ((continuous_const.mul continuous_id).add
          continuous_const)).continuousOn.mul
          (Real.continuousOn_log.mono (fun _ hx ↦ ne_of_gt hx))).sub
          (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) t ht)
        (fun t ht ↦ (hderiv2 t (by rwa [interior_Ioi] at ht)).hasDerivWithinAt)
        (fun t ht ↦ hd2_pos t (by rwa [interior_Ioi] at ht))
    have hd1_zero : 2 * (2 * (1 : ℝ) + 1) * Real.log 1 - 4 * ((1 : ℝ) - 1) = 0 := by simp
    have hg1 : g 1 = 0 := by simp [g, klFun_one]
    by_cases hu1 : u = 1
    · subst hu1; exact hg1.ge
    · rcases lt_or_gt_of_ne hu1 with hu_lt | hu_gt
      · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope g
          (fun t ↦ 2 * (2 * t + 1) * Real.log t - 4 * (t - 1)) hu_lt
          (fun t ht ↦ (((continuous_const.mul (continuous_id.add continuous_const)).mul
            continuous_klFun).sub ((continuous_id.sub continuous_const).pow 2)).continuousOn t ht)
          (fun t ht ↦ hderiv1 t (hu_pos.trans ht.1))
        have hd1_neg : 2 * (2 * c + 1) * Real.log c - 4 * (c - 1) < 0 := by
          rw [← hd1_zero]
          exact hmono1 (hu_pos.trans hc.1) zero_lt_one hc.2
        rw [hg1] at hderiv
        have hslope : (0 - g u) / (1 - u) < 0 := hderiv ▸ hd1_neg
        have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
        have hnum : 0 - g u < 0 := (div_neg_iff.mp hslope).resolve_left
          (fun h ↦ not_lt.mpr h1u.le h.2) |>.1
        linarith
      · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope g
          (fun t ↦ 2 * (2 * t + 1) * Real.log t - 4 * (t - 1)) hu_gt
          (fun t ht ↦ (((continuous_const.mul (continuous_id.add continuous_const)).mul
            continuous_klFun).sub ((continuous_id.sub continuous_const).pow 2)).continuousOn t ht)
          (fun t ht ↦ hderiv1 t (zero_lt_one.trans ht.1))
        have hd1_pos : 0 < 2 * (2 * c + 1) * Real.log c - 4 * (c - 1) := by
          rw [← hd1_zero]
          exact hmono1 zero_lt_one (zero_lt_one.trans hc.1) hc.1
        rw [hg1] at hderiv
        have hslope : (g u - 0) / (u - 1) > 0 := hderiv ▸ hd1_pos
        have hu1' : 0 < u - 1 := sub_pos.mpr hu_gt
        have hnum : 0 < g u - 0 := (div_pos_iff.mp hslope).resolve_right
          (fun h ↦ not_lt.mpr hu1'.le h.2) |>.1
        linarith

private lemma two_add_mul_log_ge_two_mul {v : ℝ} (hv : 0 ≤ v) :
    2 * v ≤ (2 + v) * Real.log (1 + v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · let g : ℝ → ℝ := fun t ↦ (2 + t) * Real.log (1 + t) - 2 * t
    suffices hg : 0 ≤ g v by dsimp [g] at hg; linarith
    have hderiv : ∀ t > 0, HasDerivAt g (Real.log (1 + t) - t / (1 + t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := (hasDerivAt_id t).const_add 2
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (by simp; linarith)
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      convert (h1.mul h2).sub h3 using 1
      field_simp [show (1 + t : ℝ) ≠ 0 by linarith]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ Real.log (1 + t) - t / (1 + t)) hv_pos
      (fun t ht ↦ (((continuous_const.add continuous_id).continuousOn.mul
        (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
          (fun s hs ↦ by simp; linarith [hs.1]))).sub
        (continuous_const.mul continuous_id).continuousOn) t ht)
      (fun t ht ↦ hderiv t ht.1)
    have hpos : 0 < Real.log (1 + c) - c / (1 + c) := by
      have hc0 : 0 < c := hc.1
      have hne : (1 + c)⁻¹ ≠ 1 := by
        intro h
        have h1 := congrArg Inv.inv h
        simp at h1
        linarith
      have hlog : Real.log ((1 + c)⁻¹) < (1 + c)⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (by positivity) hne
      rw [Real.log_inv] at hlog
      have heq : 1 - (1 + c)⁻¹ = c / (1 + c) := by
        field_simp [show (1 + c : ℝ) ≠ 0 by linarith]; ring
      linarith
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero] at hslope
    have hdiv : 0 < g v / v := hslope ▸ hpos
    exact (div_pos_iff.mp hdiv).resolve_right (fun h ↦ not_lt.mpr hv_pos.le h.2) |>.1.le

private lemma mul_log_le_two_mul_klFun_one_add {v : ℝ} (hv : 0 ≤ v) :
    v * Real.log v ≤ 2 * klFun (1 + v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [klFun_one]
  · rw [klFun_apply]
    have hlog : Real.log v ≤ Real.log (1 + v) := Real.log_le_log hv_pos (by linarith)
    have h1 : v * Real.log v ≤ v * Real.log (1 + v) := mul_le_mul_of_nonneg_left hlog hv
    have h2 := two_add_mul_log_ge_two_mul hv
    linarith

private lemma bolley_villani_lem22_pointwise {T u : ℝ} (hT0 : 0 < T) (hT2 : T ≤ 2) (hu : 0 ≤ u) :
    T ^ 2 * klFun (|u - 1| / T) ≤ 8 * klFun u + T ^ 2 := by
  have hkl_nonneg : 0 ≤ 8 * klFun u := mul_nonneg (by norm_num) (klFun_nonneg hu)
  by_cases hleT : |u - 1| ≤ T
  · have hy0 : 0 ≤ |u - 1| / T := div_nonneg (abs_nonneg _) hT0.le
    have hy1 : |u - 1| / T ≤ 1 := (div_le_one hT0).2 hleT
    have hkl1 : klFun (|u - 1| / T) ≤ 1 := by
      rw [klFun_apply]
      have hnonpos : (|u - 1| / T) * Real.log (|u - 1| / T) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy0 (Real.log_nonpos hy0 hy1)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hkl1 (sq_nonneg T)
    linarith
  · push Not at hleT
    have hy_pos : 0 < |u - 1| := hT0.trans hleT
    have hcalc : T ^ 2 * klFun (|u - 1| / T) =
        T * |u - 1| * Real.log (|u - 1| / T) + T ^ 2 - T * |u - 1| := by
      rw [klFun_apply]; field_simp [hT0.ne']
    rw [hcalc]
    have hT_abs_nonneg : 0 ≤ T * |u - 1| := mul_nonneg hT0.le hy_pos.le
    by_cases hu4 : u ≤ 4
    · have hlog : Real.log (|u - 1| / T) ≤ |u - 1| / T - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy_pos hT0)
      have hmul : T * |u - 1| * Real.log (|u - 1| / T) ≤ |u - 1| ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hlog hT_abs_nonneg
        have h2 : T * |u - 1| * (|u - 1| / T - 1) = |u - 1| ^ 2 - T * |u - 1| := by
          field_simp [hT0.ne']
        linarith
      have hsq : |u - 1| ^ 2 ≤ 4 * klFun u := by
        rw [sq_abs]; exact sq_sub_one_le_four_mul_klFun hu hu4
      linarith
    · push Not at hu4
      set v : ℝ := u - 1
      have hv : 3 < v := by dsimp [v]; linarith
      have huv : u = 1 + v := by dsimp [v]; ring
      rw [abs_of_pos (by linarith : 0 < u - 1)]
      change T * v * Real.log (v / T) + T ^ 2 - T * v ≤ 8 * klFun u + T ^ 2
      rw [huv]
      set s : ℝ := T / 2
      set w : ℝ := v / 2
      have hs0 : 0 < s := half_pos hT0
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have hw1 : 1 < w := by dsimp [w]; linarith
      have hratio : v / T = w / s := by dsimp [w, s]; ring
      rw [hratio, Real.log_div (by positivity : 0 < w).ne' hs0.ne']
      have hdecomp : T * v * (Real.log w - Real.log s) =
          4 * (s * (w * Real.log w)) + 4 * w * (-s * Real.log s) := by
        dsimp [w, s]; ring
      rw [hdecomp]
      have hlog_le : Real.log w ≤ Real.log v :=
        Real.log_le_log (by positivity) (by dsimp [w]; linarith)
      have hwlog_pos : 0 ≤ w * Real.log w :=
        mul_nonneg (by positivity) (Real.log_nonneg hw1.le)
      have hterm1 : 4 * (s * (w * Real.log w)) ≤ 4 * klFun (1 + v) := by
        calc 4 * (s * (w * Real.log w)) ≤ 4 * (1 * (w * Real.log w)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 hwlog_pos) (by norm_num)
          _ = 2 * (v * Real.log w) := by dsimp [w]; ring
          _ ≤ 2 * (v * Real.log v) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
                (by norm_num)
          _ ≤ 2 * (2 * klFun (1 + v)) :=
              mul_le_mul_of_nonneg_left (mul_log_le_two_mul_klFun_one_add (by positivity))
                (by norm_num)
          _ = 4 * klFun (1 + v) := by ring
      have hs_log_le : -s * Real.log s ≤ 1 / 2 := by
        have h1 : Real.exp 1 * (-Real.log s) ≤ s⁻¹ := by
          have := Real.exp_one_mul_le_exp (x := -Real.log s)
          rwa [Real.exp_neg, Real.exp_log hs0] at this
        have h2 : Real.exp 1 * (-s * Real.log s) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right h1 hs0.le
          have heq : Real.exp 1 * (-Real.log s) * s = Real.exp 1 * (-s * Real.log s) := by ring
          rw [heq, inv_mul_cancel₀ hs0.ne'] at this
          exact this
        have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        have hnonneg : 0 ≤ -s * Real.log s :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hs0.le hs1)
        nlinarith
      have hv_kl : v ≤ (8 / 5 : ℝ) * klFun (1 + v) := by
        have hu_le : u ≤ (8 / 5 : ℝ) * klFun u := le_eight_fifths_mul_klFun hu4
        rw [huv] at hu_le
        linarith
      have hterm2 : 4 * w * (-s * Real.log s) ≤ 4 * klFun (1 + v) := by
        calc 4 * w * (-s * Real.log s) ≤ 4 * w * (1 / 2) :=
              mul_le_mul_of_nonneg_left hs_log_le (by positivity)
          _ = v := by dsimp [w]; ring
          _ ≤ (8 / 5 : ℝ) * klFun (1 + v) := hv_kl
          _ ≤ 4 * klFun (1 + v) :=
              mul_le_mul_of_nonneg_right (by norm_num) (klFun_nonneg (by positivity))
      have hTv : 0 ≤ T * v := mul_nonneg hT0.le (by linarith)
      linarith

end ScalarBounds

/-! ### Radon–Nikodym representation of weighted total variation -/

section WeightedVariationRN

variable {X : Type*} [MeasurableSpace X]

private lemma posPart_add_right_eq_left_add_negPart (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart + ν =
      μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
  let η := μ.toSignedMeasure - ν.toSignedMeasure
  have hj := SignedMeasure.toSignedMeasure_toJordanDecomposition η
  refine Measure.ext fun s hs ↦ ?_
  have h1 := congr_arg (fun m : SignedMeasure X ↦ m s) hj
  dsimp [η] at h1
  rw [Measure.toSignedMeasure_sub_apply hs] at h1
  simp only [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply, hs, ↓reduceIte] at h1
  simp only [FunLike.coe_add, Pi.add_apply]
  have hp_fin : η.toJordanDecomposition.posPart s ≠ ∞ := measure_ne_top _ _
  have hn_fin : η.toJordanDecomposition.negPart s ≠ ∞ := measure_ne_top _ _
  have hμ_fin : μ s ≠ ∞ := measure_ne_top _ _
  have hν_fin : ν s ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hp_fin, hν_fin⟩),
    ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hμ_fin, hn_fin⟩),
    ENNReal.toReal_add hp_fin hν_fin, ENNReal.toReal_add hμ_fin hn_fin]
  congr 1
  simp only [Measure.real] at h1
  linarith

private lemma integral_posPart_sub_negPart_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {g : X → ℝ} (hgμ : Integrable g μ) (hgν : Integrable g ν) :
    ∫ x, g x ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart -
      ∫ x, g x ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
      ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
  let η := μ.toSignedMeasure - ν.toSignedMeasure
  have hpos_int : Integrable g η.toJordanDecomposition.posPart :=
    hgμ.mono_measure (MeasureTheory.posPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)
  have hneg_int : Integrable g η.toJordanDecomposition.negPart :=
    hgν.mono_measure (MeasureTheory.negPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)
  have hmeas_eq := posPart_add_right_eq_left_add_negPart μ ν
  have hint_eq : ∫ x, g x ∂(η.toJordanDecomposition.posPart + ν) =
      ∫ x, g x ∂(μ + η.toJordanDecomposition.negPart) := by rw [hmeas_eq]
  rw [integral_add_measure hpos_int hgν, integral_add_measure hgμ hneg_int] at hint_eq
  linarith

private lemma efVariationDist_eq_lintegral_rnDeriv_of_bdd {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {C : ℝ} (hφC : ∀ x, φ x ≤ C)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    MeasureTheory.efVariationDist φ μ ν =
      ∫⁻ x, ENNReal.ofReal (φ x * |(μ.rnDeriv ν x).toReal - 1|) ∂ν := by
  classical
  have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have habs_int : Integrable (fun x ↦ φ x * |(μ.rnDeriv ν x).toReal - 1|) ν := by
    refine Integrable.mono' ((hf_int.norm.add (integrable_const 1)).const_mul (max C 0))
      (hφ.mul (hf_meas.sub measurable_const).norm).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hφ0 x)]
    exact mul_le_mul ((hφC x).trans (le_max_left _ _)) ((abs_sub _ _).trans (by simp))
      (abs_nonneg _) (le_max_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal habs_int
    (.of_forall fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _)), MeasureTheory.efVariationDist_def]
  refine le_antisymm ?_ ?_
  · refine MeasureTheory.efVariationNorm_le fun g hg hgle _ ↦ ?_
    have hgμ : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable (max C 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hgle x).trans ((hφC x).trans (le_max_left _ _)))
    have hgν : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable (max C 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hgle x).trans ((hφC x).trans (le_max_left _ _)))
    rw [integral_posPart_sub_negPart_eq hgμ hgν,
      ← integral_rnDeriv_smul hμν,
      ← integral_sub ((integrable_rnDeriv_smul_iff hμν).2 hgμ) hgν]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : ∫ x, ((μ.rnDeriv ν x).toReal • g x - g x) ∂ν =
        ∫ x, g x * ((μ.rnDeriv ν x).toReal - 1) ∂ν := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [smul_eq_mul]; ring
    rw [hsub]
    calc |∫ x, g x * ((μ.rnDeriv ν x).toReal - 1) ∂ν|
        ≤ ∫ x, |g x * ((μ.rnDeriv ν x).toReal - 1)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
          refine integral_mono (((integrable_rnDeriv_smul_iff hμν).2 hgμ).sub hgν |>.congr
            (.of_forall fun x ↦ by simp [smul_eq_mul]; ring)).abs habs_int fun x ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hgle x) (abs_nonneg _)
  · let g : X → ℝ := fun x ↦ (if 1 ≤ (μ.rnDeriv ν x).toReal then 1 else -1) * φ x
    have hg_meas : Measurable g :=
      (Measurable.ite (measurableSet_le measurable_const hf_meas)
        measurable_const measurable_const).mul hφ
    have hg_le : ∀ x, |g x| ≤ φ x := fun x ↦ by
      dsimp [g]; split_ifs <;> simp [abs_of_nonneg (hφ0 x)]
    have hgμ : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hg_le x).trans ((hφC x).trans (le_max_left _ _)))
    have hgν : Integrable g ν := Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hg_le x).trans ((hφC x).trans (le_max_left _ _)))
    have hg_tv : Integrable g (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hg_le x).trans ((hφC x).trans (le_max_left _ _)))
    have hdiff :
        ∫ x, g x ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart -
          ∫ x, g x ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
          ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
      rw [integral_posPart_sub_negPart_eq hgμ hgν,
        ← integral_rnDeriv_smul hμν,
        ← integral_sub ((integrable_rnDeriv_smul_iff hμν).2 hgμ) hgν]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, g]
      split_ifs with hx
      · rw [abs_of_nonneg (sub_nonneg.mpr hx)]; ring
      · push Not at hx
        rw [abs_of_neg (sub_neg.mpr hx)]; ring
    have hnonneg : 0 ≤ ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν :=
      integral_nonneg fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _)
    rw [← hdiff] at hnonneg
    rw [← hdiff, ← abs_of_nonneg hnonneg]
    exact MeasureTheory.le_efVariationNorm hg_meas hg_le hg_tv

private lemma efVariationDist_eq_lintegral_rnDeriv {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    MeasureTheory.efVariationDist φ μ ν =
      ∫⁻ x, ENNReal.ofReal (φ x * |(μ.rnDeriv ν x).toReal - 1|) ∂ν := by
  have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hsup1 : MeasureTheory.efVariationDist φ μ ν =
      ⨆ n : ℕ, MeasureTheory.efVariationDist (fun x ↦ min (φ x) n) μ ν := by
    rw [MeasureTheory.efVariationDist_eq_lintegral hφ hφ0]
    have h_meas1 : ∀ n : ℕ, Measurable fun x ↦ ENNReal.ofReal (min (φ x) n) :=
      fun n ↦ (hφ.min measurable_const).ennreal_ofReal
    have h_mono1 : Monotone fun (n : ℕ) (x : X) ↦ ENNReal.ofReal (min (φ x) (n : ℝ)) := by
      intro m n hmn x
      exact ENNReal.ofReal_le_ofReal (min_le_min_left (φ x) (Nat.cast_le.2 hmn))
    have hfn : (fun x ↦ ENNReal.ofReal (φ x)) =
        fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (min (φ x) n) := by
      funext x
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨n, hn⟩ := exists_nat_ge (φ x)
      exact le_iSup_of_le n (by simp [min_eq_left hn])
    rw [hfn, lintegral_iSup h_meas1 h_mono1]
    congr 1; funext n
    exact (MeasureTheory.efVariationDist_eq_lintegral (hφ.min measurable_const)
      (fun x ↦ le_min (hφ0 x) (Nat.cast_nonneg n)) μ ν).symm
  have hsup2 : (∫⁻ x, ENNReal.ofReal (φ x * |(μ.rnDeriv ν x).toReal - 1|) ∂ν) =
      ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (φ x) n * |(μ.rnDeriv ν x).toReal - 1|) ∂ν := by
    let gseq : ℕ → X → ℝ := fun n x ↦ min (φ x) n * |(μ.rnDeriv ν x).toReal - 1|
    have h_meas2 : ∀ n : ℕ, Measurable fun x ↦ ENNReal.ofReal (gseq n x) :=
      fun n ↦ ((hφ.min measurable_const).mul (hf_meas.sub measurable_const).norm).ennreal_ofReal
    have h_mono2 : Monotone fun n x ↦ ENNReal.ofReal (gseq n x) := by
      intro m n hmn x
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left (φ x) (Nat.cast_le.2 hmn)) (abs_nonneg _))
    have hfn : (fun x ↦ ENNReal.ofReal (φ x * |(μ.rnDeriv ν x).toReal - 1|)) =
        fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (gseq n x) := by
      funext x
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)))
      obtain ⟨n, hn⟩ := exists_nat_ge (φ x)
      exact le_iSup_of_le n (by simp [gseq, min_eq_left hn])
    rw [hfn, lintegral_iSup h_meas2 h_mono2]
  rw [hsup1, hsup2]
  congr 1; funext n
  exact efVariationDist_eq_lintegral_rnDeriv_of_bdd (hφ.min measurable_const)
    (fun x ↦ le_min (hφ0 x) (Nat.cast_nonneg n)) (fun x ↦ min_le_right _ _) hμν

private lemma tvDist_eq_integral_abs_rnDeriv_sub_one {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    MeasureTheory.tvDist μ ν = ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have habs_int : Integrable (fun x ↦ |(μ.rnDeriv ν x).toReal - 1|) ν :=
    (hf_int.sub (integrable_const 1)).abs
  have h1 := efVariationDist_eq_lintegral_rnDeriv (φ := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ ↦ zero_le_one) hμν
  simp only [one_mul] at h1
  rw [MeasureTheory.efVariationDist_const_one_eq_etvDist,
    ← ofReal_integral_eq_lintegral_ofReal habs_int (.of_forall fun _ ↦ abs_nonneg _)] at h1
  rw [MeasureTheory.tvDist, h1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

private lemma tvDist_le_two_of_ac {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    MeasureTheory.tvDist μ ν ≤ 2 := by
  rw [tvDist_eq_integral_abs_rnDeriv_sub_one hμν]
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  calc ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν
      ≤ ∫ x, ((μ.rnDeriv ν x).toReal + 1) ∂ν :=
        integral_mono (hf_int.sub (integrable_const 1)).abs (hf_int.add (integrable_const 1))
          fun x ↦ (abs_sub _ _).trans (by simp [abs_of_nonneg ENNReal.toReal_nonneg])
    _ = (∫ x, (μ.rnDeriv ν x).toReal ∂ν) + ∫ _ : X, (1 : ℝ) ∂ν :=
        integral_add hf_int (integrable_const 1)
    _ = 1 + 1 := by simpa using Measure.integral_toReal_rnDeriv hμν
    _ = 2 := by norm_num

/-- Radon–Nikodym integral formula for the `φ`-weighted total-variation distance when `μ ≪ ν`
and `x ↦ φ x * |(μ.rnDeriv ν x).toReal - 1|` is `ν`-integrable. -/
theorem fVariationDist_eq_rnDeriv_integral {φ : X → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ φ x * |(μ.rnDeriv ν x).toReal - 1|) ν) :
    MeasureTheory.fVariationDist φ μ ν =
      ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
  rw [MeasureTheory.fVariationDist_def, efVariationDist_eq_lintegral_rnDeriv hφ hφ0 hμν,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _))]

end WeightedVariationRN

section BolleyVillaniMain

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_of_integrable_exp_of_klDiv_ne_top {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x)) ν) (hkl : klDiv μ ν ≠ ∞) :
    Integrable φ (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_nonneg : ∀ x, 0 ≤ (μ.rnDeriv ν x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hklFun_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hllr
  have hφν : Integrable φ ν :=
    Integrable.mono' hexp hφ.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]
      linarith [Real.add_one_le_exp (φ x)])
  have hprod_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal • φ x) ν := by
    refine Integrable.mono' (hklFun_int.add (hexp.sub (integrable_const 1)))
      (hf_meas.mul hφ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hf_nonneg x) (hφ0 x)), Pi.add_apply, Pi.sub_apply]
    have hmul := TauCeti.mul_sub_exp_sub_one_le_klFun (hf_nonneg x) (φ x)
    linarith
  have hφμ : Integrable φ μ := (integrable_rnDeriv_smul_iff hμν).1 hprod_int
  exact MeasureTheory.integrable_totalVariation_toSignedMeasure_sub_of_integrable hφμ hφν

/-- **Bolley–Villani Theorem 2.1 (weighted Pinsker inequality)**: if `μ` and `ν` are probability
measures with finite Kullback–Leibler divergence `klDiv μ ν ≠ ∞`, and `φ : X → ℝ` is a
nonnegative measurable function such that `x ↦ Real.exp (φ x)` is `ν`-integrable, then
`MeasureTheory.fVariationDist φ μ ν ≤
  (4 + 2 * Real.log (∫ x, Real.exp (φ x) ∂ν)) * ((klDiv μ ν).toReal + √((klDiv μ ν).toReal / 2))`.
-/
theorem fVariationDist_le_klDiv {φ : X → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x)) ν) (hkl : klDiv μ ν ≠ ∞) :
    MeasureTheory.fVariationDist φ μ ν ≤
      (4 + 2 * Real.log (∫ x, Real.exp (φ x) ∂ν)) *
        ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
  classical
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hf_nonneg : ∀ x, 0 ≤ (μ.rnDeriv ν x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hkl_eq : (klDiv μ ν).toReal = ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν :=
    toReal_klDiv_eq_integral_klFun hμν
  have hkl_nonneg : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  have hklFun_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hllr
  set I : ℝ := ∫ x, Real.exp (φ x) ∂ν
  have hI_ge_one : 1 ≤ I := by
    have h1 : (∫ _ : X, (1 : ℝ) ∂ν) ≤ I :=
      integral_mono (integrable_const 1) hexp fun x ↦ Real.one_le_exp (hφ0 x)
    simpa using h1
  have hI_pos : 0 < I := zero_lt_one.trans_le hI_ge_one
  set L : ℝ := Real.log I
  have hL_nonneg : 0 ≤ L := Real.log_nonneg hI_ge_one
  let Z : X → ℝ := fun x ↦ max (φ x - L) 0
  have hZ_meas : Measurable Z := (hφ.sub measurable_const).max measurable_const
  have hZ_nonneg : ∀ x, 0 ≤ Z x := fun x ↦ le_max_right _ _
  have hφ_le_LZ : ∀ x, φ x ≤ L + Z x := fun x ↦ by
    dsimp [Z]; linarith [le_max_left (φ x - L) 0]
  have hexpZ_le : ∀ x, Real.exp (Z x) ≤ Real.exp (φ x) / I + 1 := fun x ↦ by
    dsimp [Z]
    rcases le_total (φ x - L) 0 with hle | hge
    · rw [max_eq_right hle, Real.exp_zero]
      have : 0 ≤ Real.exp (φ x) / I := div_nonneg (Real.exp_nonneg _) hI_pos.le
      linarith
    · rw [max_eq_left hge, Real.exp_sub, Real.exp_log hI_pos]
      linarith
  have hexpZ_int : Integrable (fun x ↦ Real.exp (Z x)) ν :=
    Integrable.mono' ((hexp.div_const I).add (integrable_const 1))
      (Real.measurable_exp.comp hZ_meas).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hexpZ_le x)
  have hexpZ_bound : ∫ x, Real.exp (Z x) ∂ν ≤ 2 := by
    calc ∫ x, Real.exp (Z x) ∂ν
        ≤ ∫ x, (Real.exp (φ x) / I + 1) ∂ν :=
          integral_mono hexpZ_int ((hexp.div_const I).add (integrable_const 1)) hexpZ_le
      _ = (∫ x, Real.exp (φ x) / I ∂ν) + ∫ _ : X, (1 : ℝ) ∂ν :=
          integral_add (hexp.div_const I) (integrable_const 1)
      _ = I / I + 1 := by simp [integral_div, I]
      _ = 2 := by rw [div_self hI_pos.ne']; norm_num
  have hZ_sq_le : ∀ x, Z x ^ 2 ≤ (7 / 10 : ℝ) * (Real.exp (Z x) - 1) :=
    fun x ↦ sq_le_seven_tenths_mul_exp_sub_one (hZ_nonneg x)
  have hZ_sq_int : Integrable (fun x ↦ Z x ^ 2) ν :=
    Integrable.mono' ((hexpZ_int.sub (integrable_const 1)).const_mul (7 / 10 : ℝ))
      (hZ_meas.pow_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hZ_sq_le x)
  have hZ_sq_bound : ∫ x, Z x ^ 2 ∂ν ≤ 7 / 10 := by
    have h1 : ∫ x, (Real.exp (Z x) - 1) ∂ν ≤ 1 := by
      rw [integral_sub hexpZ_int (integrable_const 1), integral_const]
      simp only [probReal_univ, one_smul]
      linarith
    calc ∫ x, Z x ^ 2 ∂ν
        ≤ ∫ x, (7 / 10 : ℝ) * (Real.exp (Z x) - 1) ∂ν :=
          integral_mono hZ_sq_int ((hexpZ_int.sub (integrable_const 1)).const_mul _) hZ_sq_le
      _ = (7 / 10 : ℝ) * ∫ x, (Real.exp (Z x) - 1) ∂ν := integral_const_mul _ _
      _ ≤ (7 / 10 : ℝ) * 1 := by gcongr
      _ = 7 / 10 := mul_one _
  let A : Set X := {x | (μ.rnDeriv ν x).toReal ≤ 4}
  let B : Set X := {x | 4 < (μ.rnDeriv ν x).toReal}
  have hA_meas : MeasurableSet A := measurableSet_le hf_meas measurable_const
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hf_meas
  have hAB_disj : Disjoint A B := Set.disjoint_left.2 fun _ (hxA : _ ≤ 4) (hxB : 4 < _) ↦
    not_lt.mpr hxA hxB
  have hAB_univ : A ∪ B = univ := by ext x; simp [A, B, le_or_gt]
  have hA_bound : ∫ x in A, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
      Real.sqrt ((14 / 5 : ℝ) * (klDiv μ ν).toReal) := by
    have hU_sq_le : ∀ x ∈ A, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ≤ 4 * klFun (μ.rnDeriv ν x).toReal :=
      fun x hx ↦ sq_sub_one_le_four_mul_klFun (hf_nonneg x) hx
    have hU_sq_int : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) (ν.restrict A) :=
      Integrable.mono' (hklFun_int.restrict.const_mul 4)
        ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((ae_restrict_mem hA_meas).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hU_sq_le x hx)
    have hZ_A_le : ∫ x in A, Z x ^ 2 ∂ν ≤ 7 / 10 :=
      (setIntegral_le_integral hZ_sq_int (.of_forall fun _ ↦ sq_nonneg _)).trans hZ_sq_bound
    have hU_A_le : ∫ x in A, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν ≤ 4 * (klDiv μ ν).toReal := by
      calc ∫ x in A, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν
          ≤ ∫ x in A, 4 * klFun (μ.rnDeriv ν x).toReal ∂ν :=
            setIntegral_mono_on hU_sq_int (hklFun_int.restrict.const_mul 4) hA_meas hU_sq_le
        _ = 4 * ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν := integral_const_mul _ _
        _ ≤ 4 * ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hklFun_int (.of_forall fun x ↦ klFun_nonneg (hf_nonneg x)))
              (by norm_num)
        _ = 4 * (klDiv μ ν).toReal := by rw [hkl_eq]
    rcases eq_or_lt_of_le hkl_nonneg with hkl0 | hkl_pos
    · have hSU0 : ∫ x in A, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν = 0 :=
        le_antisymm (hU_A_le.trans (by rw [← hkl0]; norm_num))
          (setIntegral_nonneg hA_meas fun _ _ ↦ sq_nonneg _)
      have hae0 : ∀ᵐ x ∂(ν.restrict A), ((μ.rnDeriv ν x).toReal - 1) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem hA_meas fun _ _ ↦ sq_nonneg _) hU_sq_int).1 hSU0
      have hzero : ∫ x in A, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν = 0 := by
        refine integral_eq_zero_of_ae (hae0.mono fun x hx ↦ ?_)
        have hsub0 : (μ.rnDeriv ν x).toReal - 1 = 0 := sq_eq_zero_iff.1 hx
        simp [hsub0]
      rw [hzero]
      exact Real.sqrt_nonneg _
    · set t : ℝ := Real.sqrt (7 / (40 * (klDiv μ ν).toReal))
      have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
      have ht_sq : t ^ 2 = 7 / (40 * (klDiv μ ν).toReal) := Real.sq_sqrt (by positivity)
      have hamgm_pt : ∀ x, Z x * |(μ.rnDeriv ν x).toReal - 1| ≤
          Z x ^ 2 / (2 * t) + (t / 2) * ((μ.rnDeriv ν x).toReal - 1) ^ 2 := by
        intro x
        have hsq : 0 ≤ (Z x - t * |(μ.rnDeriv ν x).toReal - 1|) ^ 2 := sq_nonneg _
        have habs_sq : |(μ.rnDeriv ν x).toReal - 1| ^ 2 = ((μ.rnDeriv ν x).toReal - 1) ^ 2 :=
          sq_abs _
        have hmul : 2 * t * (Z x * |(μ.rnDeriv ν x).toReal - 1|) ≤
            Z x ^ 2 + t ^ 2 * ((μ.rnDeriv ν x).toReal - 1) ^ 2 := by
          nlinarith [habs_sq]
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * t)
        have hlhs : 2 * t * (Z x * |(μ.rnDeriv ν x).toReal - 1|) / (2 * t) =
            Z x * |(μ.rnDeriv ν x).toReal - 1| := by field_simp [ht_pos.ne']
        have hrhs : (Z x ^ 2 + t ^ 2 * ((μ.rnDeriv ν x).toReal - 1) ^ 2) / (2 * t) =
            Z x ^ 2 / (2 * t) + (t / 2) * ((μ.rnDeriv ν x).toReal - 1) ^ 2 := by
          field_simp [ht_pos.ne']
        linarith
      have hrhs_int : Integrable
          (fun x ↦ Z x ^ 2 / (2 * t) + (t / 2) * ((μ.rnDeriv ν x).toReal - 1) ^ 2)
          (ν.restrict A) :=
        (hZ_sq_int.restrict.div_const (2 * t)).add (hU_sq_int.const_mul (t / 2))
      have hlhs_int : Integrable (fun x ↦ Z x * |(μ.rnDeriv ν x).toReal - 1|) (ν.restrict A) :=
        Integrable.mono' hrhs_int
          (hZ_meas.mul (hf_meas.sub measurable_const).norm).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZ_nonneg x) (abs_nonneg _))]
            exact hamgm_pt x)
      have h_alg : (7 / 10 : ℝ) / (2 * t) + (t / 2) * (4 * (klDiv μ ν).toReal) =
          Real.sqrt ((14 / 5 : ℝ) * (klDiv μ ν).toReal) := by
        have h1 : (7 / 10 : ℝ) / (2 * t) + (t / 2) * (4 * (klDiv μ ν).toReal) =
            (7 / 20 + 2 * (klDiv μ ν).toReal * t ^ 2) / t := by
          field_simp [ht_pos.ne']; ring
        rw [h1, ht_sq]
        have h2 : 7 / 20 + 2 * (klDiv μ ν).toReal * (7 / (40 * (klDiv μ ν).toReal)) = 7 / 10 := by
          field_simp [hkl_pos.ne']; norm_num
        rw [h2]
        have h3 : ((7 / 10 : ℝ) / t) ^ 2 = (14 / 5 : ℝ) * (klDiv μ ν).toReal := by
          rw [div_pow, ht_sq]
          field_simp [hkl_pos.ne']; norm_num
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (7 / 10 : ℝ) / t), h3]
      calc ∫ x in A, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν
          ≤ ∫ x in A, (Z x ^ 2 / (2 * t) + (t / 2) * ((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν :=
            integral_mono hlhs_int hrhs_int hamgm_pt
        _ = (∫ x in A, Z x ^ 2 ∂ν) / (2 * t) +
              (t / 2) * ∫ x in A, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν := by
            rw [integral_add (hZ_sq_int.restrict.div_const _) (hU_sq_int.const_mul _),
              integral_div, integral_const_mul]
        _ ≤ (7 / 10 : ℝ) / (2 * t) + (t / 2) * (4 * (klDiv μ ν).toReal) := by
            gcongr
        _ = Real.sqrt ((14 / 5 : ℝ) * (klDiv μ ν).toReal) := h_alg
  set M_B : ℝ := ∫ x in B, (μ.rnDeriv ν x).toReal ∂ν
  have hMB0 : 0 ≤ M_B := setIntegral_nonneg hB_meas fun x _ ↦ hf_nonneg x
  have hMB1 : M_B ≤ 1 := by
    calc M_B ≤ ∫ x, (μ.rnDeriv ν x).toReal ∂ν :=
          setIntegral_le_integral hf_int (.of_forall hf_nonneg)
      _ = 1 := by simpa using Measure.integral_toReal_rnDeriv hμν
  have hf_B_le : M_B ≤ (8 / 5 : ℝ) * (klDiv μ ν).toReal := by
    have hpt : ∀ x ∈ B, (μ.rnDeriv ν x).toReal ≤ (8 / 5 : ℝ) * klFun (μ.rnDeriv ν x).toReal :=
      fun _ hx ↦ le_eight_fifths_mul_klFun hx
    calc M_B ≤ ∫ x in B, (8 / 5 : ℝ) * klFun (μ.rnDeriv ν x).toReal ∂ν :=
          setIntegral_mono_on hf_int.restrict (hklFun_int.restrict.const_mul _) hB_meas hpt
      _ = (8 / 5 : ℝ) * ∫ x in B, klFun (μ.rnDeriv ν x).toReal ∂ν := integral_const_mul _ _
      _ ≤ (8 / 5 : ℝ) * ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hklFun_int (.of_forall fun x ↦ klFun_nonneg (hf_nonneg x)))
            (by norm_num)
      _ = (8 / 5 : ℝ) * (klDiv μ ν).toReal := by rw [hkl_eq]
  have hflogf_int_B : Integrable
      (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) (ν.restrict B) := by
    have h1 : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal - 1)
        (ν.restrict B) :=
      (hklFun_int.restrict.add hf_int.restrict).sub (integrable_const 1)
    refine h1.congr ((ae_restrict_mem hB_meas).mono fun x _ ↦ ?_)
    dsimp only; rw [klFun_apply]; ring
  have hflogf_B_le :
      ∫ x in B, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν ≤
        (5 / 2 : ℝ) * (klDiv μ ν).toReal := by
    have hpt : ∀ x ∈ B,
        (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ≤
          (5 / 2 : ℝ) * klFun (μ.rnDeriv ν x).toReal :=
      fun _ hx ↦ mul_log_le_five_halves_mul_klFun hx
    calc ∫ x in B, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν
        ≤ ∫ x in B, (5 / 2 : ℝ) * klFun (μ.rnDeriv ν x).toReal ∂ν :=
          setIntegral_mono_on hflogf_int_B (hklFun_int.restrict.const_mul _) hB_meas hpt
      _ = (5 / 2 : ℝ) * ∫ x in B, klFun (μ.rnDeriv ν x).toReal ∂ν := integral_const_mul _ _
      _ ≤ (5 / 2 : ℝ) * ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hklFun_int (.of_forall fun x ↦ klFun_nonneg (hf_nonneg x)))
            (by norm_num)
      _ = (5 / 2 : ℝ) * (klDiv μ ν).toReal := by rw [hkl_eq]
  have hB_bound : ∫ x in B, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
      (5 / 2 + (8 / 5 : ℝ) * Real.log 2) * (klDiv μ ν).toReal +
        (Real.sqrt (32 / 5 : ℝ) / Real.exp 1) * Real.sqrt (klDiv μ ν).toReal := by
    rcases eq_or_lt_of_le hMB0 with hMB_zero | hMB_pos
    · have hae_zero : ∀ᵐ x ∂(ν.restrict B), (μ.rnDeriv ν x).toReal = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem hB_meas fun x _ ↦ hf_nonneg x) hf_int.restrict).1
          hMB_zero.symm
      have hzero : ∫ x in B, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' hB_meas).1 ?_)
        filter_upwards [hae_zero, ae_restrict_mem hB_meas] with _ _ hxB
        exfalso; linarith [show 4 < (μ.rnDeriv ν _).toReal from hxB]
      rw [hzero]
      positivity
    · have hpt_B : ∀ x ∈ B, Z x * |(μ.rnDeriv ν x).toReal - 1| ≤
          (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal +
            (Real.log 2 - Real.log M_B - 1) * (μ.rnDeriv ν x).toReal +
            M_B * (Real.exp (Z x) / 2) := by
        intro x hx
        have hfx : 4 < (μ.rnDeriv ν x).toReal := hx
        have hfx_pos : 0 < (μ.rnDeriv ν x).toReal := by linarith
        rw [abs_of_pos (by linarith)]
        have hle_f : Z x * ((μ.rnDeriv ν x).toReal - 1) ≤ (μ.rnDeriv ν x).toReal * Z x := by
          nlinarith [hZ_nonneg x]
        have hmul := TauCeti.mul_sub_exp_sub_one_le_klFun
          (div_nonneg hfx_pos.le hMB_pos.le) (Z x - Real.log 2)
        rw [klFun_apply, Real.log_div hfx_pos.ne' hMB_pos.ne',
          Real.exp_sub, Real.exp_log (by norm_num)] at hmul
        have hmul' := mul_le_mul_of_nonneg_left hmul hMB_pos.le
        field_simp [hMB_pos.ne'] at hmul'
        have hexp_ge : 1 ≤ Real.exp (Z x) := Real.one_le_exp (hZ_nonneg x)
        have hMB_le : M_B ≤ M_B * Real.exp (Z x) := by nlinarith
        linarith
      have hrhs_int : Integrable (fun x ↦
          (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal +
            (Real.log 2 - Real.log M_B - 1) * (μ.rnDeriv ν x).toReal +
            M_B * (Real.exp (Z x) / 2)) (ν.restrict B) :=
        (hflogf_int_B.add (hf_int.restrict.const_mul _)).add
          ((hexpZ_int.restrict.div_const 2).const_mul M_B)
      have hlhs_int : Integrable (fun x ↦ Z x * |(μ.rnDeriv ν x).toReal - 1|) (ν.restrict B) :=
        Integrable.mono' hrhs_int
          (hZ_meas.mul (hf_meas.sub measurable_const).norm).aestronglyMeasurable
          ((ae_restrict_mem hB_meas).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZ_nonneg x) (abs_nonneg _))]
            exact hpt_B x hx)
      have hexpZ_B_le : ∫ x in B, Real.exp (Z x) ∂ν ≤ 2 :=
        (setIntegral_le_integral hexpZ_int (.of_forall fun _ ↦ Real.exp_nonneg _)).trans
          hexpZ_bound
      have hlog_MB := neg_mul_log_le_two_div_exp_mul_sqrt hMB0 hMB1
      have hsqrt_MB : Real.sqrt M_B ≤ Real.sqrt ((8 / 5 : ℝ) * (klDiv μ ν).toReal) :=
        Real.sqrt_le_sqrt hf_B_le
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hint_B_expand : ∫ x in B,
          ((μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal +
            (Real.log 2 - Real.log M_B - 1) * (μ.rnDeriv ν x).toReal +
            M_B * (Real.exp (Z x) / 2)) ∂ν =
          (∫ x in B, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν) +
            (Real.log 2 - Real.log M_B - 1) * M_B +
            M_B * ((∫ x in B, Real.exp (Z x) ∂ν) / 2) := by
        have h_1 : Integrable (fun x ↦
            (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) (ν.restrict B) :=
          hflogf_int_B
        have h_2 : Integrable (fun x ↦
            (Real.log 2 - Real.log M_B - 1) * (μ.rnDeriv ν x).toReal) (ν.restrict B) :=
          hf_int.restrict.const_mul _
        have h_3 : Integrable (fun x ↦ M_B * (Real.exp (Z x) / 2)) (ν.restrict B) :=
          (hexpZ_int.restrict.div_const 2).const_mul M_B
        have ha1 := integral_add (h_1.add h_2) h_3
        have ha2 := integral_add h_1 h_2
        simp only [Pi.add_apply] at ha1 ha2
        rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_div]
      calc ∫ x in B, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν
          ≤ ∫ x in B, ((μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal +
              (Real.log 2 - Real.log M_B - 1) * (μ.rnDeriv ν x).toReal +
              M_B * (Real.exp (Z x) / 2)) ∂ν :=
            setIntegral_mono_on hlhs_int hrhs_int hB_meas hpt_B
        _ = (∫ x in B, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν) +
              (Real.log 2 - Real.log M_B - 1) * M_B +
              M_B * ((∫ x in B, Real.exp (Z x) ∂ν) / 2) := hint_B_expand
        _ ≤ (5 / 2 : ℝ) * (klDiv μ ν).toReal + (Real.log 2 * M_B + (-M_B * Real.log M_B) - M_B) +
              M_B * (2 / 2) := by
            have h1 : (Real.log 2 - Real.log M_B - 1) * M_B =
                Real.log 2 * M_B + (-M_B * Real.log M_B) - M_B := by ring
            rw [h1]
            gcongr
        _ = (5 / 2 : ℝ) * (klDiv μ ν).toReal + Real.log 2 * M_B + (-M_B * Real.log M_B) := by ring
        _ ≤ (5 / 2 : ℝ) * (klDiv μ ν).toReal + Real.log 2 * ((8 / 5 : ℝ) * (klDiv μ ν).toReal) +
              (2 / Real.exp 1) * Real.sqrt ((8 / 5 : ℝ) * (klDiv μ ν).toReal) := by
            have h1 : Real.log 2 * M_B ≤ Real.log 2 * ((8 / 5 : ℝ) * (klDiv μ ν).toReal) :=
              mul_le_mul_of_nonneg_left hf_B_le hlog2_pos
            have h2 : -M_B * Real.log M_B ≤
                (2 / Real.exp 1) * Real.sqrt ((8 / 5 : ℝ) * (klDiv μ ν).toReal) :=
              hlog_MB.trans (mul_le_mul_of_nonneg_left hsqrt_MB (by positivity))
            linarith
        _ = (5 / 2 + (8 / 5 : ℝ) * Real.log 2) * (klDiv μ ν).toReal +
              (Real.sqrt (32 / 5 : ℝ) / Real.exp 1) * Real.sqrt (klDiv μ ν).toReal := by
            have hsqrt32 : (2 : ℝ) * Real.sqrt (8 / 5 : ℝ) = Real.sqrt (32 / 5 : ℝ) := by
              rw [show (2 : ℝ) = Real.sqrt 4 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                ← Real.sqrt_mul (by norm_num)]
              norm_num
            have hsqrt5 : Real.sqrt ((8 / 5 : ℝ) * (klDiv μ ν).toReal) =
                Real.sqrt (8 / 5 : ℝ) * Real.sqrt (klDiv μ ν).toReal :=
              Real.sqrt_mul (by norm_num) _
            rw [hsqrt5, ← hsqrt32]; ring
  have hZ_abs_int : Integrable (fun x ↦ Z x * |(μ.rnDeriv ν x).toReal - 1|) ν := by
    have hA_int : Integrable (fun x ↦ Z x * |(μ.rnDeriv ν x).toReal - 1|) (ν.restrict A) := by
      have hZ_memLp : MemLp Z 2 (ν.restrict A) :=
        (memLp_two_iff_integrable_sq hZ_meas.aestronglyMeasurable).2 hZ_sq_int.restrict
      have hU_sq_int : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) (ν.restrict A) :=
        Integrable.mono' (hklFun_int.restrict.const_mul 4)
          ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
          ((ae_restrict_mem hA_meas).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_sub_one_le_four_mul_klFun (hf_nonneg x) hx)
      have hU_memLp : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal - 1) 2 (ν.restrict A) :=
        (memLp_two_iff_integrable_sq
          (hf_meas.sub measurable_const).aestronglyMeasurable).2 hU_sq_int
      exact hZ_memLp.integrable_mul hU_memLp.norm
    have hB_int : Integrable (fun x ↦ Z x * |(μ.rnDeriv ν x).toReal - 1|) (ν.restrict B) := by
      rcases eq_or_lt_of_le hMB0 with hMB_zero | hMB_pos
      · have hae_zero : ∀ᵐ x ∂(ν.restrict B), (μ.rnDeriv ν x).toReal = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem hB_meas fun x _ ↦ hf_nonneg x) hf_int.restrict).1
            hMB_zero.symm
        refine (integrable_zero _ _ _).congr ?_
        filter_upwards [hae_zero, ae_restrict_mem hB_meas] with x hx0 hxB
        exfalso
        have hfx : 4 < (μ.rnDeriv ν x).toReal := hxB
        linarith
      · refine Integrable.mono' ((hflogf_int_B.add (hf_int.restrict.const_mul
            (Real.log 2 - Real.log M_B - 1))).add
            ((hexpZ_int.restrict.div_const 2).const_mul M_B))
          (hZ_meas.mul (hf_meas.sub measurable_const).norm).aestronglyMeasurable
          ((ae_restrict_mem hB_meas).mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZ_nonneg x) (abs_nonneg _))]
        have hfx : 4 < (μ.rnDeriv ν x).toReal := hx
        have hfx_pos : 0 < (μ.rnDeriv ν x).toReal := by linarith
        rw [abs_of_pos (by linarith)]
        have hle_f : Z x * ((μ.rnDeriv ν x).toReal - 1) ≤ (μ.rnDeriv ν x).toReal * Z x := by
          nlinarith [hZ_nonneg x]
        have hmul := TauCeti.mul_sub_exp_sub_one_le_klFun
          (div_nonneg hfx_pos.le hMB_pos.le) (Z x - Real.log 2)
        rw [klFun_apply, Real.log_div hfx_pos.ne' hMB_pos.ne',
          Real.exp_sub, Real.exp_log (by norm_num)] at hmul
        have hmul' := mul_le_mul_of_nonneg_left hmul hMB_pos.le
        field_simp [hMB_pos.ne'] at hmul'
        have hexp_ge : 1 ≤ Real.exp (Z x) := Real.one_le_exp (hZ_nonneg x)
        have hMB_le : M_B ≤ M_B * Real.exp (Z x) := by nlinarith
        simp only [Pi.add_apply]
        linarith
    have huniv : IntegrableOn (fun x ↦ Z x * |(μ.rnDeriv ν x).toReal - 1|) (A ∪ B) ν :=
      integrableOn_union.2 ⟨hA_int, hB_int⟩
    rwa [hAB_univ, integrableOn_univ] at huniv
  have hZ_total : ∫ x, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
      4 * ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hc_kl : 5 / 2 + (8 / 5 : ℝ) * Real.log 2 ≤ 4 := by linarith
    have hc_sqrt : Real.sqrt (14 / 5 : ℝ) + Real.sqrt (32 / 5 : ℝ) / Real.exp 1 ≤
        4 * Real.sqrt (1 / 2 : ℝ) := by
      have hs1 : Real.sqrt (14 / 5 : ℝ) ≤ 168 / 100 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hs2 : Real.sqrt (32 / 5 : ℝ) ≤ 253 / 100 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hs3 : (7 / 10 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hdiv : Real.sqrt (32 / 5 : ℝ) / Real.exp 1 ≤ (253 / 100 : ℝ) / (27 / 10 : ℝ) := by
        calc Real.sqrt (32 / 5 : ℝ) / Real.exp 1 ≤ (253 / 100 : ℝ) / Real.exp 1 :=
              div_le_div_of_nonneg_right hs2 (Real.exp_pos 1).le
          _ ≤ (253 / 100 : ℝ) / (27 / 10 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_gt.le
      linarith
    have hsqrt_split1 : Real.sqrt ((14 / 5 : ℝ) * (klDiv μ ν).toReal) =
        Real.sqrt (14 / 5 : ℝ) * Real.sqrt (klDiv μ ν).toReal :=
      Real.sqrt_mul (by norm_num) _
    have hsqrt_split2 : Real.sqrt ((klDiv μ ν).toReal / 2) =
        Real.sqrt (1 / 2 : ℝ) * Real.sqrt (klDiv μ ν).toReal := by
      rw [div_eq_mul_inv, mul_comm, Real.sqrt_mul (by norm_num), one_div]
    calc ∫ x, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν
        = (∫ x in A, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν) +
            ∫ x in B, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
          rw [← setIntegral_union hAB_disj hB_meas hZ_abs_int.integrableOn hZ_abs_int.integrableOn,
            hAB_univ, setIntegral_univ]
      _ ≤ Real.sqrt ((14 / 5 : ℝ) * (klDiv μ ν).toReal) +
            ((5 / 2 + (8 / 5 : ℝ) * Real.log 2) * (klDiv μ ν).toReal +
              (Real.sqrt (32 / 5 : ℝ) / Real.exp 1) * Real.sqrt (klDiv μ ν).toReal) :=
          add_le_add hA_bound hB_bound
      _ = (5 / 2 + (8 / 5 : ℝ) * Real.log 2) * (klDiv μ ν).toReal +
            (Real.sqrt (14 / 5 : ℝ) + Real.sqrt (32 / 5 : ℝ) / Real.exp 1) *
              Real.sqrt (klDiv μ ν).toReal := by
          rw [hsqrt_split1]; ring
      _ ≤ 4 * (klDiv μ ν).toReal +
            (4 * Real.sqrt (1 / 2 : ℝ)) * Real.sqrt (klDiv μ ν).toReal := by
          gcongr
      _ = 4 * ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
          rw [hsqrt_split2]; ring
  have hpinsker : MeasureTheory.tvDist μ ν ≤ 2 * Real.sqrt ((klDiv μ ν).toReal / 2) := by
    have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
    have htv_nonneg : 0 ≤ MeasureTheory.tvDist μ ν := ENNReal.toReal_nonneg
    have htv_sq : MeasureTheory.tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
      have hp' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hkl) hp
      simpa [MeasureTheory.tvDist, ENNReal.toReal_pow] using hp'
    rw [← Real.sqrt_sq htv_nonneg]
    calc Real.sqrt (MeasureTheory.tvDist μ ν ^ 2)
        ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := Real.sqrt_le_sqrt htv_sq
      _ = 2 * Real.sqrt ((klDiv μ ν).toReal / 2) := by
          have hsqrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have : 2 * (klDiv μ ν).toReal = 4 * ((klDiv μ ν).toReal / 2) := by ring
          rw [this, Real.sqrt_mul (by norm_num), hsqrt4]
  have habs_rn_int : Integrable (fun x ↦ |(μ.rnDeriv ν x).toReal - 1|) ν :=
    (hf_int.sub (integrable_const 1)).abs
  have hφ_abs_int : Integrable (fun x ↦ φ x * |(μ.rnDeriv ν x).toReal - 1|) ν := by
    refine Integrable.mono' ((habs_rn_int.const_mul L).add hZ_abs_int)
      (hφ.mul (hf_meas.sub measurable_const).norm).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hφ0 x)]
    have hmul := mul_le_mul_of_nonneg_right (hφ_le_LZ x) (abs_nonneg ((μ.rnDeriv ν x).toReal - 1))
    simp only [Pi.add_apply]; linarith
  rw [MeasureTheory.fVariationDist_def, efVariationDist_eq_lintegral_rnDeriv hφ hφ0 hμν,
    ← ofReal_integral_eq_lintegral_ofReal hφ_abs_int
      (.of_forall fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _))]
  calc ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν
      ≤ ∫ x, (L * |(μ.rnDeriv ν x).toReal - 1| + Z x * |(μ.rnDeriv ν x).toReal - 1|) ∂ν :=
        integral_mono hφ_abs_int ((habs_rn_int.const_mul L).add hZ_abs_int) fun x ↦ by
          have hmul := mul_le_mul_of_nonneg_right (hφ_le_LZ x)
            (abs_nonneg ((μ.rnDeriv ν x).toReal - 1))
          linarith
    _ = L * (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) +
          ∫ x, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
        rw [integral_add (habs_rn_int.const_mul L) hZ_abs_int, integral_const_mul]
    _ = L * MeasureTheory.tvDist μ ν + ∫ x, Z x * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
        rw [tvDist_eq_integral_abs_rnDeriv_sub_one hμν]
    _ ≤ L * (2 * Real.sqrt ((klDiv μ ν).toReal / 2)) +
          4 * ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
        gcongr
    _ ≤ L * (2 * ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) +
          4 * ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
        gcongr; linarith
    _ = (4 + 2 * L) * ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by ring

/-- Extended-nonnegative version of `fVariationDist_le_klDiv`. -/
theorem ofReal_fVariationDist_le_klDiv {φ : X → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x)) ν) (hkl : klDiv μ ν ≠ ∞) :
    ENNReal.ofReal (MeasureTheory.fVariationDist φ μ ν) ≤
      ENNReal.ofReal ((4 + 2 * Real.log (∫ x, Real.exp (φ x) ∂ν)) *
        ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) :=
  ENNReal.ofReal_le_ofReal (fVariationDist_le_klDiv hφ hφ0 hexp hkl)

/-- **Bolley–Villani Corollary 2.3 (`p`-Wasserstein bound under `p`-exponential integrability)**:
for a second-countable pseudometric space `Y` with measurable open sets, `x₀ : Y`, `1 ≤ p`,
`0 < ε`, and `Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ p)) ν`,
`(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
  2 * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (ε * dist x x₀ ^ p) ∂ν))) ^ (1 / p) *
    ((klDiv μ ν).toReal ^ (1 / p) + ((klDiv μ ν).toReal / 2) ^ (1 / (2 * p)))`. -/
theorem wassersteinDist_le_klDiv {Y : Type*} [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (x₀ : Y) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ p)) ν) (hkl : klDiv μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      2 * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (ε * dist x x₀ ^ p) ∂ν))) ^ (1 / p) *
        ((klDiv μ ν).toReal ^ (1 / p) + ((klDiv μ ν).toReal / 2) ^ (1 / (2 * p))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hx₀ : Measurable fun x : Y ↦ dist x x₀ := (continuous_id.dist continuous_const).measurable
  let φ : Y → ℝ := fun x ↦ ε * dist x x₀ ^ p
  have hφ_meas : Measurable φ := measurable_const.mul (hx₀.pow measurable_const)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg p)
  have htv := fVariationDist_le_klDiv hφ_meas hφ0 hexp hkl
  have hint_tv := integrable_of_integrable_exp_of_klDiv_ne_top hφ_meas hφ0 hexp hkl
  have hdom : ∀ x, dist x x₀ ^ p ≤ ε⁻¹ * φ x := fun x ↦ by
    dsimp [φ]; rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have hw := MeasureTheory.generalWassersteinDist_rpow_max_one_le_fVariationDist
    hp_pos (μ := μ) (ν := ν) (by simp) x₀ hφ_meas hφ0 hdom hint_tv
  rw [max_eq_left hp] at hw
  have hgw_eq : MeasureTheory.generalWassersteinDist p μ ν =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := by
    rw [MeasureTheory.generalWassersteinDist_def,
      MeasureTheory.generalWassersteinEDist_eq_wassersteinEDist_of_one_le
        continuous_edist.measurable hp]
  rw [hgw_eq] at hw
  have hI_ge_one : 1 ≤ ∫ x, Real.exp (φ x) ∂ν := by
    have h1 : (∫ _ : Y, (1 : ℝ) ∂ν) ≤ ∫ x, Real.exp (φ x) ∂ν :=
      integral_mono (integrable_const 1) hexp fun x ↦ Real.one_le_exp (hφ0 x)
    simpa using h1
  have hL_nonneg : 0 ≤ Real.log (∫ x, Real.exp (φ x) ∂ν) := Real.log_nonneg hI_ge_one
  have hkl_nonneg : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  have hbound_p : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
      2 ^ p * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν))) *
        ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
    calc (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p
        ≤ 2 ^ (p - 1) * ε⁻¹ * MeasureTheory.fVariationDist φ μ ν := hw
      _ ≤ 2 ^ (p - 1) * ε⁻¹ *
            ((4 + 2 * Real.log (∫ x, Real.exp (φ x) ∂ν)) *
              ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) := by
            gcongr
      _ = 2 ^ p * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν))) *
            ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
            have h2p : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
              conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add zero_lt_two,
                Real.rpow_one]
            rw [h2p]; ring
  have hw_nonneg : 0 ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal :=
    ENNReal.toReal_nonneg
  have hC_nonneg : 0 ≤ ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν)) := by positivity
  calc (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal
      = ((TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p) ^ (1 / p) := by
        rw [one_div]; exact (Real.rpow_rpow_inv hw_nonneg hp_pos.ne').symm
    _ ≤ (2 ^ p * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν))) *
          ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hw_nonneg p) hbound_p (by positivity)
    _ = ((2 : ℝ) ^ p) ^ (1 / p) *
          (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν))) ^ (1 / p) *
          ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hC_nonneg]
    _ = 2 * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν))) ^ (1 / p) *
          ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) ^ (1 / p) := by
        rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ 2 * (ε⁻¹ * (2 + Real.log (∫ x, Real.exp (φ x) ∂ν))) ^ (1 / p) *
          ((klDiv μ ν).toReal ^ (1 / p) + ((klDiv μ ν).toReal / 2) ^ (1 / (2 * p))) := by
        gcongr
        have hsubadd : ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) ^ (1 / p) ≤
            (klDiv μ ν).toReal ^ (1 / p) + Real.sqrt ((klDiv μ ν).toReal / 2) ^ (1 / p) :=
          Real.rpow_add_le_add_rpow hkl_nonneg (Real.sqrt_nonneg _) (by positivity)
            ((one_div_le_one_div_of_le zero_lt_one hp).trans_eq (div_one (1 : ℝ)))
        have hsqrt_pow : Real.sqrt ((klDiv μ ν).toReal / 2) ^ (1 / p) =
            ((klDiv μ ν).toReal / 2) ^ (1 / (2 * p)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rwa [hsqrt_pow] at hsubadd

/-- **Bolley–Villani Lemma 2.2 (entropy of the normalized total-variation difference measure)**:
for probability measures `μ` and `ν` with `klDiv μ ν ≠ ∞` and `0 < MeasureTheory.tvDist μ ν`,
the normalized total-variation difference measure `η := ν.withDensity
(fun x ↦ ENNReal.ofReal (|(μ.rnDeriv ν x).toReal - 1| / MeasureTheory.tvDist μ ν))`
is a probability measure with `klDiv η ν ≠ ∞` satisfying
`MeasureTheory.tvDist μ ν ^ 2 * (klDiv η ν).toReal ≤ 10 * (klDiv μ ν).toReal`. -/
theorem tvDist_sq_mul_klDiv_le_ten_mul_klDiv {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞) (htv : 0 < MeasureTheory.tvDist μ ν) :
    let η : Measure X := ν.withDensity
      (fun x ↦ ENNReal.ofReal (|(μ.rnDeriv ν x).toReal - 1| / MeasureTheory.tvDist μ ν))
    IsProbabilityMeasure η ∧ klDiv η ν ≠ ∞ ∧
      MeasureTheory.tvDist μ ν ^ 2 * (klDiv η ν).toReal ≤ 10 * (klDiv μ ν).toReal := by
  classical
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hf_nonneg : ∀ x, 0 ≤ (μ.rnDeriv ν x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  set T : ℝ := MeasureTheory.tvDist μ ν
  have hT_eq : T = ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν :=
    tvDist_eq_integral_abs_rnDeriv_sub_one hμν
  have hT_le_two : T ≤ 2 := tvDist_le_two_of_ac hμν
  have hT_sq_le : T ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
    have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
    have hp' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hkl) hp
    simpa [T, MeasureTheory.tvDist, ENNReal.toReal_pow] using hp'
  let g : X → ℝ := fun x ↦ |(μ.rnDeriv ν x).toReal - 1| / T
  have hg_meas : Measurable g := ((hf_meas.sub measurable_const).norm).div_const T
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (abs_nonneg _) htv.le
  have hg_int : Integrable g ν := ((hf_int.sub (integrable_const 1)).abs).div_const T
  have hg_integral_one : ∫ x, g x ∂ν = 1 := by
    rw [integral_div, ← hT_eq, div_self htv.ne']
  let η : Measure X := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hη_prob : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    dsimp [η]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg),
      hg_integral_one, ENNReal.ofReal_one]
  have hην : η ≪ ν := withDensity_absolutelyContinuous _ _
  have hrn_η : η.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity ν hg_meas.ennreal_ofReal
  have hrn_η_real : (fun x ↦ (η.rnDeriv ν x).toReal) =ᵐ[ν] g :=
    hrn_η.mono fun x hx ↦ by dsimp only; rw [hx, ENNReal.toReal_ofReal (hg_nonneg x)]
  have hklFun_μ_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hllr
  have hpt : ∀ x, T ^ 2 * klFun (g x) ≤ 8 * klFun (μ.rnDeriv ν x).toReal + T ^ 2 := fun x ↦
    bolley_villani_lem22_pointwise htv hT_le_two (hf_nonneg x)
  have hrhs_int : Integrable (fun x ↦ 8 * klFun (μ.rnDeriv ν x).toReal + T ^ 2) ν :=
    (hklFun_μ_int.const_mul 8).add (integrable_const (T ^ 2))
  have hklFun_g_int : Integrable (fun x ↦ klFun (g x)) ν := by
    have hlow : ∀ x, 0 ≤ T ^ 2 * klFun (g x) := fun x ↦
      mul_nonneg (sq_nonneg T) (klFun_nonneg (hg_nonneg x))
    have h1 : Integrable (fun x ↦ T ^ 2 * klFun (g x)) ν :=
      Integrable.mono' hrhs_int
        ((continuous_const.mul continuous_klFun).measurable.comp hg_meas).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hlow x)]; exact hpt x)
    have h1' := h1.const_mul (T ^ 2)⁻¹
    refine h1'.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 htv.ne'), one_mul]
  have hklFun_η_int : Integrable (fun x ↦ klFun (η.rnDeriv ν x).toReal) ν :=
    hklFun_g_int.congr (hrn_η_real.symm.mono fun x hx ↦ congrArg klFun hx)
  have hkl_η_ne_top : klDiv η ν ≠ ∞ :=
    klDiv_ne_top_iff.2 ⟨hην, (integrable_klFun_rnDeriv_iff hην).1 hklFun_η_int⟩
  refine ⟨hη_prob, hkl_η_ne_top, ?_⟩
  change T ^ 2 * (klDiv η ν).toReal ≤ 10 * (klDiv μ ν).toReal
  rw [toReal_klDiv_eq_integral_klFun hην, toReal_klDiv_eq_integral_klFun hμν]
  have hkl_η_eq : ∫ x, klFun (η.rnDeriv ν x).toReal ∂ν = ∫ x, klFun (g x) ∂ν :=
    integral_congr_ae (hrn_η_real.mono fun x hx ↦ congrArg klFun hx)
  rw [hkl_η_eq]
  have hint_expand : ∫ x, (8 * klFun (μ.rnDeriv ν x).toReal + T ^ 2) ∂ν =
      8 * (∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν) + T ^ 2 := by
    rw [integral_add (hklFun_μ_int.const_mul 8) (integrable_const (T ^ 2)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
  have hkl_μ_eq : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν = (klDiv μ ν).toReal :=
    (toReal_klDiv_eq_integral_klFun hμν).symm
  calc T ^ 2 * ∫ x, klFun (g x) ∂ν
      = ∫ x, T ^ 2 * klFun (g x) ∂ν := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (8 * klFun (μ.rnDeriv ν x).toReal + T ^ 2) ∂ν :=
        integral_mono (hklFun_g_int.const_mul _) hrhs_int hpt
    _ = 8 * (∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν) + T ^ 2 := hint_expand
    _ = 8 * (klDiv μ ν).toReal + T ^ 2 := by rw [hkl_μ_eq]
    _ ≤ 8 * (klDiv μ ν).toReal + 2 * (klDiv μ ν).toReal := by linarith
    _ = 10 * (klDiv μ ν).toReal := by ring
    _ = 10 * ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν := by rw [hkl_μ_eq]

/-- Zero Kullback–Leibler divergence forces the weighted total-variation distance
`MeasureTheory.fVariationDist φ μ ν` to vanish for every exponentially integrable weight `φ`. -/
theorem fVariationDist_eq_zero_of_klDiv_eq_zero {φ : X → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x)) ν) (hkl : klDiv μ ν = 0) :
    MeasureTheory.fVariationDist φ μ ν = 0 := by
  have hne : klDiv μ ν ≠ ∞ := by rw [hkl]; exact ENNReal.zero_ne_top
  have hle := fVariationDist_le_klDiv hφ hφ0 hexp hne
  rw [hkl, ENNReal.toReal_zero, zero_div, Real.sqrt_zero, add_zero, mul_zero] at hle
  exact le_antisymm hle ENNReal.toReal_nonneg

/-- Zero Kullback–Leibler divergence forces the `p`-Wasserstein distance
`(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal` to vanish under `p`-exponential
integrability. -/
theorem wassersteinDist_eq_zero_of_klDiv_eq_zero {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (x₀ : Y) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ p)) ν) (hkl : klDiv μ ν = 0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hne : klDiv μ ν ≠ ∞ := by rw [hkl]; exact ENNReal.zero_ne_top
  have hle := wassersteinDist_le_klDiv x₀ hp hε hexp hne
  rw [hkl, ENNReal.toReal_zero, zero_div, Real.zero_rpow (by positivity),
    Real.zero_rpow (by positivity), add_zero, mul_zero] at hle
  exact le_antisymm hle ENNReal.toReal_nonneg

end BolleyVillaniMain

end InformationTheory
