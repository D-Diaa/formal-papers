/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.RealPrincipalValue
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Real Archimedean Weil Distribution and Fourier Transform of `log |·|`

Main theorems for the real Archimedean logarithmic Weil distribution on `𝓢(ℝ, ℂ)`, proved via the
heat-kernel Frullani method on top of `RealPrincipalValue`, together with specialization to real
infinite places of a number field.

## Main declarations

* `TauCeti.HeckeAnalytic.realLogFourierPairing_eq_principalValue`,
  `TauCeti.HeckeAnalytic.two_mul_realLogFourierPairing_eq`:
  for every `f : 𝓢(ℝ, ℂ)`,
  `realLogFourierPairing f = -(1 / 2) * realPrincipalValue f - (log (2π) + γ) * f 0`.
* `TauCeti.HeckeAnalytic.tendsto_neg_realPrincipalValue_sub_eq_two_mul_realLogFourierPairing`,
  `TauCeti.HeckeAnalytic.tendsto_neg_half_realPrincipalValue_sub_eq_realLogFourierPairing`:
  `ε → 0⁺` cutoff-limit forms with Lebesgue measure `dx` and Connes' measure `dx / (2 |x|)`.
* `TauCeti.HeckeAnalytic.realLogFourierPairing_of_apply_zero`: global `f x / |x|` formula when
  `f 0 = 0`.
* `TauCeti.HeckeAnalytic.realPlaceNormedSpace`, `TauCeti.HeckeAnalytic.realPlaceEquivReal`,
  `TauCeti.HeckeAnalytic.realPlaceToSchwartzReal`, `TauCeti.HeckeAnalytic.realPlacePrincipalValue`,
  `TauCeti.HeckeAnalytic.realPlacePrincipalValue_def`,
  `TauCeti.HeckeAnalytic.realPlaceLogFourierPairing`,
  `TauCeti.HeckeAnalytic.realPlaceLogFourierPairing_def`,
  `TauCeti.HeckeAnalytic.realPlaceLogFourierPairing_eq_principalValue`,
  `TauCeti.HeckeAnalytic.tendsto_realPlaceLogFourierPairing`:
  specialization to a real infinite place `v : NumberField.InfinitePlace F`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap

namespace TauCeti.HeckeAnalytic

private lemma ae_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

private lemma integral_even_Icc_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : 0 ≤ a) (hf : ∀ x, f (-x) = f x)
    (hint : IntegrableOn f (Set.Ioc a b)) :
    ∫ x in {x : ℝ | a ≤ |x| ∧ |x| ≤ b}, f x = (2 : ℝ) • ∫ x in Set.Ioc a b, f x := by
  have hae :
      ({x : ℝ | a ≤ |x| ∧ |x| ≤ b} : Set ℝ) =ᵐ[volume] Set.Ico (-b) (-a) ∪ Set.Ioc a b := by
    have h1 : (Set.Ico (-b) (-a) ∪ Set.Ioc a b : Set ℝ) \ {x : ℝ | a ≤ |x| ∧ |x| ≤ b} = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
      · exact hnot (by rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩)
      · exact hnot (by rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, h2⟩)
    have h2 :
        {x : ℝ | a ≤ |x| ∧ |x| ≤ b} \ (Set.Ico (-b) (-a) ∪ Set.Ioc a b) ⊆ ({-a, a} : Set ℝ) := by
      intro x ⟨hx, hnot⟩
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_or, not_and_or,
        not_le, not_lt] at hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx; rcases hnot.2 with h | h <;> [right; exfalso] <;> linarith
      · rw [abs_of_nonpos h0] at hx; rcases hnot.1 with h | h <;> [exfalso; left] <;> linarith
    exact (ae_eq_set.mpr ⟨by rw [h1]; simp,
      measure_mono_null h2 (Set.Finite.measure_zero (Set.toFinite _) volume)⟩).symm
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
  have hIco : IntegrableOn f (Set.Ico (-b) (-a)) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint
    rw [hpre] at h; exact h.congr_fun (fun x _ ↦ hf x) measurableSet_Ico
  have hneg : ∫ x in Set.Ico (-b) (-a), f x = ∫ x in Set.Ioc a b, f x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Set.Ioc a b)
    rw [hpre] at h; simpa only [hf] using h
  rw [setIntegral_congr_set hae, setIntegral_union
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioc hIco hint,
    hneg, ← two_smul ℝ]

private lemma integral_even_abs_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x, f (-x) = f x)
    (hint : IntegrableOn f (Set.Ioi a)) :
    ∫ x in {x : ℝ | a < |x|}, f x = (2 : ℝ) • ∫ x in Set.Ioi a, f x := by
  have hset : {x : ℝ | a < |x|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl h]
  have hIio : IntegrableOn f (Set.Iio (-a)) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre] at h; exact h.congr_fun (fun x _ ↦ hf x) measurableSet_Iio
  have hneg : ∫ x in Set.Iio (-a), f x = ∫ x in Set.Ioi a, f x := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    simpa only [hf] using (integral_comp_neg_Ioi a f).symm
  rw [hset, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.out, h2.out])
    measurableSet_Ioi hIio hint, hneg, ← two_smul ℝ]

private lemma tendsto_const_mul_sq_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc0 : Continuous (fun ε : ℝ ↦ c * ε ^ 2) := by fun_prop
  have h0 : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝 0) (𝓝 0) := by simpa using hc0.tendsto 0
  exact tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
    mem_of_superset self_mem_nhdsWithin fun _ hε ↦ mul_pos hc (sq_pos_of_pos hε)⟩

private lemma integrableOn_exp_neg_sub_one_div_Ioc (b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - 1) / u) (Set.Ioc (0 : ℝ) b) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    ((((Real.continuous_exp.comp continuous_neg).measurable.sub measurable_const).div
      measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_one hu.1]
  have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
  have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonpos (by linarith)]; linarith

private lemma integrableOn_exp_neg_div_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / u) (Set.Ioi c) := by
  refine ((integrableOn_exp_neg_Ioi c).const_mul c⁻¹).mono'
    (((Real.continuous_exp.comp continuous_neg).measurable.div
      measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hcu : c < u := hu; have hup : 0 < u := lt_trans hc hcu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hup,
    div_eq_inv_mul]; gcongr

private lemma tendsto_intervalIntegral_left_of_integrableOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Set.Ioc (0 : ℝ) b)) :
    Tendsto (fun δ : ℝ ↦ ∫ x in δ..b, f x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..b, f x)) := by
  have hIcc : IntegrableOn f (Set.uIcc (0 : ℝ) b) := by
    rw [Set.uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf
  exact (intervalIntegral.continuousOn_primitive_interval_left hIcc 0 Set.left_mem_uIcc).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hb)
      (fun x hx ↦ Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩))))

/-! ### Heat-kernel proof of the main theorem -/

/-- The Frullani-type identity on `[δ, R]`:
`∫ t in δ..R, (exp (-π t x²) - exp (-π t)) / t`
`= (∫ u in (π δ x²)..(π δ), exp (-u) / u) - (∫ u in (π R x²)..(π R), exp (-u) / u)`. -/
private lemma intervalIntegral_heatDiff_eq {δ R x : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hx : x ≠ 0) :
    ∫ t in δ..R, (Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t =
      (∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u) -
        ∫ u in (Real.pi * R * x ^ 2)..(Real.pi * R), Real.exp (-u) / u := by
  have ha : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_exp_div : ∀ {p q : ℝ}, 0 < p → 0 < q →
      IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) / u) volume p q := by
    intro p q hp hq
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_
    intro u hu
    exact (lt_of_lt_of_le (lt_min hp hq) hu.1).ne'
  have hsub_mul : ∀ {c : ℝ}, 0 < c →
      ∫ t in δ..R, Real.exp (-(c * t)) / t = ∫ u in (c * δ)..(c * R), Real.exp (-u) / u := by
    intro c hc
    have hcomp := intervalIntegral.integral_comp_mul_left (a := δ) (b := R)
      (f := fun u : ℝ ↦ Real.exp (-u) / u) hc.ne'
    rw [smul_eq_mul] at hcomp
    have hrew : (fun t : ℝ ↦ Real.exp (-(c * t)) / t) =
        fun t : ℝ ↦ c * (Real.exp (-(c * t)) / (c * t)) := by
      ext t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [hc.ne', ht]
    rw [hrew, intervalIntegral.integral_const_mul, hcomp, mul_inv_cancel_left₀ hc.ne']
  have hsplit : ∫ t in δ..R, (Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t =
      (∫ t in δ..R, Real.exp (-(Real.pi * x ^ 2 * t)) / t) -
        ∫ t in δ..R, Real.exp (-(Real.pi * t)) / t := by
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ Real.exp (-(Real.pi * x ^ 2 * t)) / t) volume δ R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht ↦
        (lt_of_lt_of_le (lt_min hδ hR) ht.1).ne'
    have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(Real.pi * t)) / t) volume δ R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht ↦
        (lt_of_lt_of_le (lt_min hδ hR) ht.1).ne'
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have e1 : -Real.pi * t * x ^ 2 = -(Real.pi * x ^ 2 * t) := by ring
    have e2 : -Real.pi * t = -(Real.pi * t) := by ring
    rw [e1, e2, sub_div]
  rw [hsplit, hsub_mul ha, hsub_mul hpi]
  have e3 : Real.pi * x ^ 2 * δ = Real.pi * δ * x ^ 2 := by ring
  have e4 : Real.pi * x ^ 2 * R = Real.pi * R * x ^ 2 := by ring
  rw [e3, e4]
  exact intervalIntegral.integral_interval_sub_interval_comm
    (hint_exp_div (mul_pos (mul_pos hpi hδ) (sq_pos_of_ne_zero hx))
      (mul_pos (mul_pos hpi hR) (sq_pos_of_ne_zero hx)))
    (hint_exp_div (mul_pos hpi hδ) (mul_pos hpi hR))
    (hint_exp_div (mul_pos (mul_pos hpi hδ) (sq_pos_of_ne_zero hx)) (mul_pos hpi hδ))

private lemma abs_integral_exp_neg_div_uIcc_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |∫ u in a..b, Real.exp (-u) / u| ≤ |Real.log (b / a)| := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_inv₀.mono fun u hu ↦ (lt_of_lt_of_le (lt_min ha hb) hu.1).ne'
  calc |∫ u in a..b, Real.exp (-u) / u|
      = ‖∫ u in a..b, Real.exp (-u) / u‖ := (Real.norm_eq_abs _).symm
    _ ≤ |∫ u in a..b, u⁻¹| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ hint
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        have hup : 0 < u := lt_of_lt_of_le (lt_min ha hb) (Set.uIoc_subset_uIcc hu).1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hup, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hup.le)
          (Real.exp_le_one_iff.mpr (by linarith))
    _ = |Real.log (b / a)| := by rw [integral_inv_of_pos ha hb]

private lemma abs_intervalIntegral_heatDiff_le {δ R x : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hx : x ≠ 0) :
    |∫ t in δ..R, (Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t| ≤
      4 * |Real.log (|x|)| := by
  rw [intervalIntegral_heatDiff_eq hδ hR hx]
  have h1 := abs_integral_exp_neg_div_uIcc_le
    (mul_pos (mul_pos Real.pi_pos hδ) (sq_pos_of_ne_zero hx)) (mul_pos Real.pi_pos hδ)
  have h2 := abs_integral_exp_neg_div_uIcc_le
    (mul_pos (mul_pos Real.pi_pos hR) (sq_pos_of_ne_zero hx)) (mul_pos Real.pi_pos hR)
  have hlog : ∀ {c : ℝ}, 0 < c →
      |Real.log (Real.pi * c / (Real.pi * c * x ^ 2))| = 2 * |Real.log (|x|)| := by
    intro c hc
    have hpc : Real.pi * c ≠ 0 := (mul_pos Real.pi_pos hc).ne'
    have hdiv : Real.pi * c / (Real.pi * c * x ^ 2) = (x ^ 2)⁻¹ := by
      field_simp [hpc, hx]
    rw [hdiv, Real.log_inv, abs_neg, ← sq_abs x, Real.log_pow]
    push_cast
    rw [abs_mul, abs_of_pos two_pos]
  rw [hlog hδ] at h1
  rw [hlog hR] at h2
  calc |(∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u) -
          ∫ u in (Real.pi * R * x ^ 2)..(Real.pi * R), Real.exp (-u) / u|
      ≤ |∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u| +
          |∫ u in (Real.pi * R * x ^ 2)..(Real.pi * R), Real.exp (-u) / u| := abs_sub _ _
    _ ≤ 2 * |Real.log (|x|)| + 2 * |Real.log (|x|)| := add_le_add h1 h2
    _ = 4 * |Real.log (|x|)| := by ring

private lemma tendsto_integral_exp_neg_div_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ ∫ u in (a * R)..(b * R), Real.exp (-u) / u) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun R : ℝ ↦ Real.exp (-(min a b * R)) * |Real.log (b / a)|) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos (lt_min ha hb)).mpr
        tendsto_id))).mul_const |Real.log (b / a)|
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(min a b * R)) * u⁻¹) volume (a * R) (b * R) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun u hu ↦
      (lt_of_lt_of_le (lt_min (mul_pos ha hR) (mul_pos hb hR)) hu.1).ne')
  calc ‖∫ u in (a * R)..(b * R), Real.exp (-u) / u‖
      ≤ |∫ u in (a * R)..(b * R), Real.exp (-(min a b * R)) * u⁻¹| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ hint
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        have hmin : min a b * R ≤ u := by
          have := (Set.uIoc_subset_uIcc hu).1
          rwa [min_mul_of_nonneg _ _ hR.le]
        have hup : 0 < u := lt_of_lt_of_le (mul_pos (lt_min ha hb) hR) hmin
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hup, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg hmin)) (inv_nonneg.mpr hup.le)
    _ = Real.exp (-(min a b * R)) * |Real.log (b / a)| := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (mul_pos ha hR) (mul_pos hb hR),
          mul_div_mul_right b a hR.ne', abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma tendsto_integral_exp_neg_div_nhdsGT {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun δ : ℝ ↦ ∫ u in (a * δ)..(b * δ), Real.exp (-u) / u)
      (𝓝[>] 0) (𝓝 (Real.log (b / a))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Tendsto (fun δ : ℝ ↦ max a b * δ * |Real.log (b / a)|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ max a b * δ * |Real.log (b / a)|) := by fun_prop
    have h0 : Tendsto (fun δ : ℝ ↦ max a b * δ * |Real.log (b / a)|) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hcont.eventually (Iio_mem_nhds hε)] with δ hδ hbound
  rw [Real.dist_eq]
  have hlog : Real.log (b / a) = ∫ u in (a * δ)..(b * δ), u⁻¹ := by
    rw [integral_inv_of_pos (mul_pos ha hδ) (mul_pos hb hδ), mul_div_mul_right b a hδ.ne']
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) / u) volume (a * δ) (b * δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun u hu ↦
      (lt_of_lt_of_le (lt_min (mul_pos ha hδ) (mul_pos hb hδ)) hu.1).ne'
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (a * δ) (b * δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_inv₀.mono fun u hu ↦
      (lt_of_lt_of_le (lt_min (mul_pos ha hδ) (mul_pos hb hδ)) hu.1).ne'
  have hsub : (∫ u in (a * δ)..(b * δ), Real.exp (-u) / u) - Real.log (b / a) =
      ∫ u in (a * δ)..(b * δ), (Real.exp (-u) - 1) / u := by
    rw [hlog, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun u _ ↦ by rw [sub_div, one_div]
  rw [hsub]
  have hle : |∫ u in (a * δ)..(b * δ), (Real.exp (-u) - 1) / u| ≤
      max a b * δ * |Real.log (b / a)| := by
    calc |∫ u in (a * δ)..(b * δ), (Real.exp (-u) - 1) / u|
        = ‖∫ u in (a * δ)..(b * δ), (Real.exp (-u) - 1) / u‖ := (Real.norm_eq_abs _).symm
      _ ≤ |∫ u in (a * δ)..(b * δ), max a b * δ * u⁻¹| := by
          refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ (hint2.const_mul _)
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
          have hu_le : u ≤ max a b * δ := by
            have := (Set.uIoc_subset_uIcc hu).2
            rwa [max_mul_of_nonneg _ _ hδ.le]
          have hup : 0 < u := lt_of_lt_of_le (lt_min (mul_pos ha hδ) (mul_pos hb hδ))
            (Set.uIoc_subset_uIcc hu).1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hup, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hup.le)
          have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          rw [abs_of_nonpos (by linarith)]
          linarith
      _ = max a b * δ * |Real.log (b / a)| := by
          rw [intervalIntegral.integral_const_mul,
            integral_inv_of_pos (mul_pos ha hδ) (mul_pos hb hδ),
            mul_div_mul_right b a hδ.ne', abs_mul,
            abs_of_pos (mul_pos (lt_max_of_lt_left ha) hδ)]
  exact hle.trans_lt hbound

/-- Error-function profile `Φ(y) = (2 / √π) ∫_0^y exp (-w²) dw`. -/
private def erfProfile (y : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ w in (0 : ℝ)..y, Real.exp (-w ^ 2)

private lemma erfProfile_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ erfProfile y := by
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hy fun w _ ↦ (Real.exp_pos _).le

private lemma erfProfile_le_one {y : ℝ} (hy : 0 ≤ y) : erfProfile y ≤ 1 := by
  unfold erfProfile
  have hint : IntegrableOn (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun w _ ↦ by simp) measurableSet_Ioi
  have hle : ∫ w in (0 : ℝ)..y, Real.exp (-w ^ 2) ≤ ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2) := by
    rw [intervalIntegral.integral_of_le hy]
    exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Set.Ioc_subset_Ioi_self.eventuallySubset)
  have hval : ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa [one_mul, div_one] using integral_gaussian_Ioi 1
  rw [hval] at hle
  calc (2 / Real.sqrt Real.pi) * ∫ w in (0 : ℝ)..y, Real.exp (-w ^ 2)
      ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma erfProfile_le_const_mul {y : ℝ} (hy : 0 ≤ y) :
    erfProfile y ≤ (2 / Real.sqrt Real.pi) * y := by
  unfold erfProfile
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ w in (0 : ℝ)..y, Real.exp (-w ^ 2)
      ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hy
          ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable _ _)
          intervalIntegrable_const fun w _ ↦ Real.exp_le_one_iff.mpr (by nlinarith)
    _ = y := by simp

private lemma one_sub_erfProfile_eq {y : ℝ} (hy : 0 ≤ y) :
    1 - erfProfile y = (2 / Real.sqrt Real.pi) * ∫ w in Set.Ioi y, Real.exp (-w ^ 2) := by
  unfold erfProfile
  have hint : IntegrableOn (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun w _ ↦ by simp) measurableSet_Ioi
  have hsplit : ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2) =
      (∫ w in Set.Ioc (0 : ℝ) y, Real.exp (-w ^ 2)) + ∫ w in Set.Ioi y, Real.exp (-w ^ 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi hy))]
  have hval : ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa [one_mul, div_one] using integral_gaussian_Ioi 1
  rw [intervalIntegral.integral_of_le hy]
  have hsub : ∫ w in Set.Ioi y, Real.exp (-w ^ 2) =
      Real.sqrt Real.pi / 2 - ∫ w in Set.Ioc (0 : ℝ) y, Real.exp (-w ^ 2) := by linarith
  rw [hsub]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma one_sub_erfProfile_le_exp {y : ℝ} (hy : 0 ≤ y) :
    1 - erfProfile y ≤ Real.exp (-y ^ 2) := by
  rw [one_sub_erfProfile_eq hy]
  have hint : IntegrableOn (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Set.Ioi y) :=
    ((integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun w _ ↦ by simp) measurableSet_Ioi).mono_set (Set.Ioi_subset_Ioi hy)
  have hint_shift : IntegrableOn (fun u : ℝ ↦ Real.exp (-y ^ 2) * Real.exp (-u ^ 2))
      (Set.Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun w _ ↦ by simp) measurableSet_Ioi).const_mul _
  have hmp : MeasurePreserving (· + y) volume volume := measurePreserving_add_right volume y
  have hpre : (fun u : ℝ ↦ u + y) ⁻¹' Set.Ioi y = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have hshift : ∫ w in Set.Ioi y, Real.exp (-w ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + y) ^ 2) := by
    have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight y)
      (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Set.Ioi y)
    rw [hpre] at h; exact h.symm
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u + y) ^ 2)) (Set.Ioi (0 : ℝ)) := by
    have h := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight y)
      (s := Set.Ioi y) (f := fun w : ℝ ↦ Real.exp (-w ^ 2))).mpr hint
    rwa [hpre] at h
  have hle : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + y) ^ 2) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2) * Real.exp (-u ^ 2) :=
    setIntegral_mono_on hint_lhs hint_shift measurableSet_Ioi fun u hu ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hu.out])
  have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2) * Real.exp (-u ^ 2) =
      Real.exp (-y ^ 2) * (Real.sqrt Real.pi / 2) := by
    rw [integral_const_mul]; congr 1
    simpa [one_mul, div_one] using integral_gaussian_Ioi 1
  rw [hshift]
  calc (2 / Real.sqrt Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + y) ^ 2)
      ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-y ^ 2) * (Real.sqrt Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq hval) (by positivity)
    _ = Real.exp (-y ^ 2) := by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma integral_rpow_neg_three_halves_exp_Ioi {δ ξ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0) :
    ∫ t in Set.Ioi δ, t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / t) =
      erfProfile (Real.sqrt Real.pi * |ξ| / Real.sqrt δ) / |ξ| := by
  let a : ℝ := Real.sqrt Real.pi * |ξ|
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (abs_pos.mpr hξ)
  have ha_sq : a ^ 2 = Real.pi * ξ ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]
  let F : ℝ → ℝ := fun t ↦ -(2 / a) * ∫ w in (0 : ℝ)..(a / Real.sqrt t), Real.exp (-w ^ 2)
  have hderiv : ∀ t ∈ Set.Ici δ, HasDerivAt F
      (t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / t)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hδ ht
    have h1 : HasDerivAt (fun s : ℝ ↦ a / Real.sqrt s)
        (-(a / 2) * t ^ (-(3 / 2 : ℝ))) t := by
      have hpow : (fun s : ℝ ↦ a / Real.sqrt s) =ᶠ[𝓝 t] fun s : ℝ ↦ a * s ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_nhds htpos] with s hs
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hs.le]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hpow
      convert (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl htpos.ne')).const_mul a
        using 1
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp]; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ ∫ w in (0 : ℝ)..y, Real.exp (-w ^ 2))
        (Real.exp (-(a / Real.sqrt t) ^ 2)) (a / Real.sqrt t) :=
      intervalIntegral.integral_hasDerivAt_right
        ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable _ _)
        ((Real.continuous_exp.comp (continuous_pow 2).neg).stronglyMeasurableAtFilter _ _)
        (Real.continuous_exp.comp (continuous_pow 2).neg).continuousAt
    refine ((h2.comp t h1).const_mul (-(2 / a))).congr_deriv ?_
    have hsq : (a / Real.sqrt t) ^ 2 = Real.pi * ξ ^ 2 / t := by
      rw [div_pow, ha_sq, Real.sq_sqrt htpos.le]
    have hneg : -(Real.pi * ξ ^ 2 / t) = -Real.pi * ξ ^ 2 / t := by ring
    rw [hsq, hneg]; field_simp [ha.ne']
  have hint : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / t)) (Set.Ioi δ) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hδ).mono' ?_ ?_
    · exact ((continuousOn_id.rpow_const fun t ht ↦
        Or.inl (lt_trans hδ ht).ne').mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun t ht ↦
            (lt_trans hδ ht).ne'))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htp : 0 < t := lt_trans hδ ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos htp _).le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg ξ)) htp.le))
  have htop : Tendsto F atTop (𝓝 0) := by
    have hdiv0 : Tendsto (fun t : ℝ ↦ a / Real.sqrt t) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦
          (Real.sqrt_eq_rpow t).symm)
    have hcont : Continuous (fun y : ℝ ↦ ∫ w in (0 : ℝ)..y, Real.exp (-w ^ 2)) :=
      intervalIntegral.continuous_primitive (fun a b ↦
        (Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable a b) 0
    have hint0 : Tendsto (fun t : ℝ ↦ ∫ w in (0 : ℝ)..(a / Real.sqrt t), Real.exp (-w ^ 2))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, intervalIntegral.integral_same] using
        (hcont.tendsto 0).comp hdiv0
    simpa only [mul_zero] using hint0.const_mul (-(2 / a))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  simp only [F, zero_sub, neg_mul, neg_neg, erfProfile, a]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (abs_pos.mpr hξ).ne']

/-- Step 2 of the heat-kernel proof: for `0 < δ ≤ R`, Fubini + Fourier self-adjointness on
`[δ, R] × ℝ`. -/
private lemma heatKernel_fubini_interval (f : 𝓢(ℝ, ℂ)) {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) :
    ∫ x : ℝ, ((∫ t in δ..R,
          (Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t : ℝ) : ℂ) * 𝓕 f x =
      ∫ t in δ..R,
        ((((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            (∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ) -
          ((Real.exp (-Real.pi * t) / t : ℝ) : ℂ) * f 0) := by
  have hinv_f0 : ∫ x : ℝ, 𝓕 f x = f 0 := by
    have h0 := congrArg (fun h : 𝓢(ℝ, ℂ) ↦ h 0)
      (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) f)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h0
    simpa [Real.fourierChar_apply] using h0
  let K : ℝ → ℝ → ℂ := fun t x ↦
    (((Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t : ℝ) : ℂ) * 𝓕 f x
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioc δ R)).prod volume) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦
        (Real.exp (-Real.pi * p.1 * p.2 ^ 2) - Real.exp (-Real.pi * p.1)) / p.1) := by fun_prop
    exact ((Complex.measurable_ofReal.comp h1).mul
      ((𝓕 f).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Set.Ioc δ R)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (2 / δ : ℝ) * ‖𝓕 f p.2‖)
        ((volume.restrict (Set.Ioc δ R)).prod volume) :=
      Integrable.mul_prod (integrableOn_const (C := 2 / δ) (hs := measure_Ioc_lt_top.ne))
        (𝓕 f).integrable.norm
    refine hdom.mono' hK_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p ht
    rcases p with ⟨t, x⟩
    have htp : 0 < t := lt_trans hδ ht.1
    simp only [Function.uncurry, K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos htp]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : Real.exp (-Real.pi * t * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) htp.le) (sq_nonneg x))
    have h2 : Real.exp (-Real.pi * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) htp.le)
    have hnum : |Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)| ≤ 2 := by
      calc |Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)|
          ≤ |Real.exp (-Real.pi * t * x ^ 2)| + |Real.exp (-Real.pi * t)| := abs_sub _ _
        _ = Real.exp (-Real.pi * t * x ^ 2) + Real.exp (-Real.pi * t) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    exact (div_le_div_of_nonneg_right hnum htp.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hδ ht.1.le)
  have hLHS : ∫ x : ℝ, ((∫ t in δ..R, (Real.exp (-Real.pi * t * x ^ 2) -
        Real.exp (-Real.pi * t)) / t : ℝ) : ℂ) * 𝓕 f x =
      ∫ x : ℝ, ∫ t in Set.Ioc δ R, K t x := by
    congr 1 with x
    rw [intervalIntegral.integral_of_le hR, ← integral_complex_ofReal, ← integral_mul_const]
  rw [hLHS, ← MeasureTheory.integral_integral_swap hK_int, intervalIntegral.integral_of_le hR]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have htp : 0 < t := lt_trans hδ ht.1
  have hpi_t : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
    simpa only [Complex.ofReal_re] using mul_pos Real.pi_pos htp
  let gt : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := ((Real.pi * t : ℝ) : ℂ)) hpi_t
  have hgt_val : ∀ x : ℝ, gt x = (Real.exp (-Real.pi * t * x ^ 2) : ℂ) := fun x ↦ by
    simp only [gt, SchwartzMap.gaussian_apply]
    have hsq : ((‖x‖ : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
    rw [hsq]; simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow]; congr 1; ring
  have hFgt : ∀ ξ : ℝ, 𝓕 gt ξ =
      (((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ)) := fun ξ ↦ by
    have hfg : ((gt : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun x : ℝ ↦ Complex.exp (-Real.pi * (t : ℂ) * x ^ 2) := by
      ext x; rw [hgt_val x, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [SchwartzMap.fourier_coe, hfg, congrFun (fourier_gaussian_pi (b := (t : ℂ)) (by simpa)) ξ]
    have hpow : (1 : ℂ) / (t : ℂ) ^ (1 / 2 : ℂ) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have hcp : (t : ℂ) ^ (1 / 2 : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow htp.le]; push_cast; rfl
      rw [one_div, hcp, Real.rpow_neg htp.le, Complex.ofReal_inv]
    rw [hpow, Complex.ofReal_exp]; congr 2; push_cast; ring
  have hselfadj : ∫ x : ℝ, (Real.exp (-Real.pi * t * x ^ 2) : ℂ) * 𝓕 f x =
      ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ := by
    have h1 := SchwartzMap.integral_fourier_mul_eq f gt
    have hlhs : ∫ x : ℝ, 𝓕 f x * gt x =
        ∫ x : ℝ, (Real.exp (-Real.pi * t * x ^ 2) : ℂ) * 𝓕 f x :=
      integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hgt_val x, mul_comm])
    have hrhs : ∫ ξ : ℝ, f ξ * 𝓕 gt ξ =
        ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ := by
      rw [← integral_const_mul]; congr 1 with ξ; rw [hFgt ξ]; ring
    rw [← hlhs, h1, hrhs]
  have hK_eq : (fun x : ℝ ↦ K t x) =
      fun x : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) * ((Real.exp (-Real.pi * t * x ^ 2) : ℂ) * 𝓕 f x) -
        ((Real.exp (-Real.pi * t) / t : ℝ) : ℂ) * 𝓕 f x := by
    ext x; simp only [K, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv]; ring
  have hint_t1 : Integrable (fun x : ℝ ↦ (Real.exp (-Real.pi * t * x ^ 2) : ℂ) * 𝓕 f x) := by
    refine ((𝓕 f).integrable.norm).mono'
      (((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (𝓕 f).continuous).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) htp.le) (sq_nonneg x)))
  rw [hK_eq, integral_sub (hint_t1.const_mul _) ((𝓕 f).integrable.const_mul _),
    integral_const_mul, integral_const_mul, hselfadj, hinv_f0]
  have htpow : ((t⁻¹ : ℝ) : ℂ) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_neg_one, ← Real.rpow_add htp]; norm_num
  rw [← mul_assoc, htpow]

/-- Step 2+3 combined: sending `R → ∞` and swapping `t ∈ (δ, ∞)` with `ξ ∈ ℝ`. -/
private lemma heatKernel_Ioi_identity (f : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, ((∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u : ℝ) : ℂ) *
        𝓕 f x =
      (∫ ξ : ℝ, ((erfProfile (Real.sqrt Real.pi * |ξ| / Real.sqrt δ) / |ξ| : ℝ) : ℂ) * f ξ) -
        ((∫ u in Set.Ioi (Real.pi * δ), Real.exp (-u) / u : ℝ) : ℂ) * f 0 := by
  have hLHS_lim : Tendsto
      (fun R : ℝ ↦ ∫ x : ℝ, ((∫ t in δ..R,
          (Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t : ℝ) : ℂ) * 𝓕 f x)
      atTop
      (𝓝 (∫ x : ℝ, ((∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ),
          Real.exp (-u) / u : ℝ) : ℂ) * 𝓕 f x)) := by
    have hdom : Integrable (fun x : ℝ ↦ 4 * |Real.log (|x|)| * ‖𝓕 f x‖) := by
      have hrew : (fun x : ℝ ↦ 4 * |Real.log (|x|)| * ‖𝓕 f x‖) =
          fun x : ℝ ↦ 4 * ‖(Real.log |x| : ℂ) * 𝓕 f x‖ := by
        ext x; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
      rw [hrew]; exact (integrable_log_abs_mul_schwartz (𝓕 f)).norm.const_mul 4
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : ℝ ↦ 4 * |Real.log (|x|)| * ‖𝓕 f x‖) ?_ ?_ hdom ?_
    · filter_upwards [eventually_ge_atTop δ] with R hR
      have h2 : Measurable (fun p : ℝ × ℝ ↦
          (Real.exp (-Real.pi * p.2 * p.1 ^ 2) - Real.exp (-Real.pi * p.2)) / p.2) := by fun_prop
      have hcongr : (fun x : ℝ ↦ ((∫ t in δ..R, (Real.exp (-Real.pi * t * x ^ 2) -
            Real.exp (-Real.pi * t)) / t : ℝ) : ℂ) * 𝓕 f x) =
          fun x : ℝ ↦ ((∫ t in Set.Ioc δ R, (Real.exp (-Real.pi * t * x ^ 2) -
            Real.exp (-Real.pi * t)) / t : ℝ) : ℂ) * 𝓕 f x := by
        ext x; rw [intervalIntegral.integral_of_le hR]
      rw [hcongr]
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        h2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).mul
        (𝓕 f).continuous.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_intervalIntegral_heatDiff_le hδ hR hx) (norm_nonneg _)
    · have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      have hlim_sub := tendsto_integral_exp_neg_div_atTop
        (mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)) Real.pi_pos
      have hlim_real : Tendsto (fun R : ℝ ↦ ∫ t in δ..R,
          (Real.exp (-Real.pi * t * x ^ 2) - Real.exp (-Real.pi * t)) / t) atTop
          (𝓝 (∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u)) := by
        have h1 : Tendsto (fun R : ℝ ↦
            (∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u) -
              ∫ u in (Real.pi * x ^ 2 * R)..(Real.pi * R), Real.exp (-u) / u) atTop
            (𝓝 ((∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ), Real.exp (-u) / u) - 0)) :=
          tendsto_const_nhds.sub hlim_sub
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [intervalIntegral_heatDiff_eq hδ hR hx]
        have e1 : Real.pi * x ^ 2 * R = Real.pi * R * x ^ 2 := by ring
        rw [e1]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real).mul_const _
  have hint_t1 : IntegrableOn (fun t : ℝ ↦
      (((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ) (Set.Ioi δ) := by
    have hK2_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (Real.exp (-Real.pi * p.2 ^ 2 / p.1) : ℂ) * f p.2)
        ((volume.restrict (Set.Ioi δ)).prod volume) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-Real.pi * p.2 ^ 2 / p.1)) := by fun_prop
      exact ((Complex.measurable_ofReal.comp hm).mul
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    have hmeas_pow : AEStronglyMeasurable (fun t : ℝ ↦ (((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi δ)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((continuousOn_id.rpow_const fun t ht ↦
          Or.inl (lt_trans hδ ht).ne').aestronglyMeasurable measurableSet_Ioi)
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hδ).mul_const
      (∫ ξ : ℝ, ‖f ξ‖)).mono' (hmeas_pow.mul hK2_meas.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := lt_trans hδ ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos htp _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos htp _).le
    calc ‖∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ‖
        ≤ ∫ ξ : ℝ, ‖(Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, ‖f ξ‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            f.integrable.norm (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg ξ))
              htp.le))
  have hint_t2 : IntegrableOn (fun t : ℝ ↦ ((Real.exp (-Real.pi * t) / t : ℝ) : ℂ) * f 0)
      (Set.Ioi δ) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t) / t) (Set.Ioi δ) := by
      have h : IntegrableOn (fun t : ℝ ↦ Real.pi * (Real.exp (-(Real.pi * t)) / (Real.pi * t)))
          (Set.Ioi δ) :=
        ((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ ↦ Real.exp (-u) / u) δ Real.pi_pos).mpr
          (integrableOn_exp_neg_div_Ioi (mul_pos Real.pi_pos hδ))).const_mul Real.pi
      refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have hneg : -(Real.pi * t) = -Real.pi * t := by ring
      dsimp only; rw [hneg]; field_simp [Real.pi_ne_zero, (lt_trans hδ ht).ne']
    exact (Complex.ofRealCLM.integrable_comp hreal).mul_const (f 0)
  have hRHS_lim : Tendsto (fun R : ℝ ↦ ∫ t in δ..R,
        ((((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            (∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ) -
          ((Real.exp (-Real.pi * t) / t : ℝ) : ℂ) * f 0)) atTop
      (𝓝 ((∫ t in Set.Ioi δ, (((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            (∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ)) -
          ∫ t in Set.Ioi δ, ((Real.exp (-Real.pi * t) / t : ℝ) : ℂ) * f 0)) := by
    rw [← integral_sub hint_t1 hint_t2]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi δ (hint_t1.sub hint_t2) tendsto_id
  have heq_Ioi : ∫ x : ℝ, ((∫ u in (Real.pi * δ * x ^ 2)..(Real.pi * δ),
        Real.exp (-u) / u : ℝ) : ℂ) * 𝓕 f x =
      (∫ t in Set.Ioi δ, (((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          (∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ)) -
        ∫ t in Set.Ioi δ, ((Real.exp (-Real.pi * t) / t : ℝ) : ℂ) * f 0 :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' <|
      (eventually_ge_atTop δ).mono fun R hR ↦ (heatKernel_fubini_interval f hδ hR).symm)
  rw [heq_Ioi]
  congr 1
  · let G : ℝ → ℝ → ℂ := fun t ξ ↦
      (((t : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / t) : ℝ) : ℂ) * f ξ
    have hG_meas : AEStronglyMeasurable (Function.uncurry G)
        ((volume.restrict (Set.Ioi δ)).prod volume) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦
          p.1 ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * p.2 ^ 2 / p.1)) := by fun_prop
      exact ((Complex.measurable_ofReal.comp hm).mul
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    have hG_int : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioi δ)).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ (-(3 / 2 : ℝ)) * ‖f p.2‖)
          ((volume.restrict (Set.Ioi δ)).prod volume) :=
        Integrable.mul_prod (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hδ)
          f.integrable.norm
      refine hdom.mono' hG_meas ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
        with p ht
      rcases p with ⟨t, ξ⟩
      have htp : 0 < t := lt_trans hδ ht
      simp only [Function.uncurry, G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos htp _), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos htp _).le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg ξ)) htp.le))
    have h1 : ∫ t in Set.Ioi δ, (((t : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          (∫ ξ : ℝ, (Real.exp (-Real.pi * ξ ^ 2 / t) : ℂ) * f ξ) =
        ∫ t in Set.Ioi δ, ∫ ξ : ℝ, G t ξ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_const_mul]; congr 1 with ξ; simp only [G, Complex.ofReal_mul, mul_assoc]
    rw [h1, MeasureTheory.integral_integral_swap hG_int]
    have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    refine integral_congr_ae ?_
    filter_upwards [hne0] with ξ hξ
    simp only [G]
    rw [integral_mul_const, integral_complex_ofReal,
      integral_rpow_neg_three_halves_exp_Ioi hδ hξ]
  · rw [integral_mul_const, integral_complex_ofReal]
    congr 2
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-u) / u) δ Real.pi_pos
    have heq : ∫ t in Set.Ioi δ, Real.exp (-Real.pi * t) / t =
        Real.pi * ∫ t in Set.Ioi δ, Real.exp (-(Real.pi * t)) / (Real.pi * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hneg : -(Real.pi * t) = -Real.pi * t := by ring
      rw [hneg]; field_simp [Real.pi_ne_zero, (lt_trans hδ ht).ne']
    rw [heq, hmul, smul_eq_mul, mul_inv_cancel_left₀ Real.pi_ne_zero]

private lemma tendsto_heatKernel_LHS (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
      ∫ x : ℝ, ((∫ u in (Real.pi ^ 2 * ε ^ 2 * x ^ 2)..(Real.pi ^ 2 * ε ^ 2),
          Real.exp (-u) / u : ℝ) : ℂ) * 𝓕 g x)
      (𝓝[>] 0) (𝓝 (-(2 : ℂ) * realLogFourierPairing g)) := by
  have htarget : -(2 : ℂ) * realLogFourierPairing g =
      ∫ x : ℝ, (((-(2 : ℝ) * Real.log |x|) : ℝ) : ℂ) * 𝓕 g x := by
    rw [realLogFourierPairing_def, ← integral_const_mul]
    congr 1 with x
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, mul_assoc]
  rw [htarget]
  have hdom : Integrable (fun x : ℝ ↦ 2 * |Real.log (|x|)| * ‖𝓕 g x‖) := by
    have hrew : (fun x : ℝ ↦ 2 * |Real.log (|x|)| * ‖𝓕 g x‖) =
        fun x : ℝ ↦ 2 * ‖(Real.log |x| : ℂ) * 𝓕 g x‖ :=
      funext fun _ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    rw [hrew]; exact (integrable_log_abs_mul_schwartz (𝓕 g)).norm.const_mul 2
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : ℝ ↦ 2 * |Real.log (|x|)| * ‖𝓕 g x‖) ?_ ?_ hdom ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpe : 0 < Real.pi ^ 2 * ε ^ 2 := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hε)
    have hcont_x : ContinuousOn (fun x : ℝ ↦
        ((∫ u in (Real.pi ^ 2 * ε ^ 2 * x ^ 2)..(Real.pi ^ 2 * ε ^ 2),
          Real.exp (-u) / u : ℝ) : ℂ) * 𝓕 g x) {0}ᶜ := by
      refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
        (𝓕 g).continuous.continuousOn
      intro x hx
      have hpos : 0 < Real.pi ^ 2 * ε ^ 2 * x ^ 2 := mul_pos hpe (sq_pos_of_ne_zero hx)
      let lo := Real.pi ^ 2 * ε ^ 2 * x ^ 2 / 2
      let hi := max (Real.pi ^ 2 * ε ^ 2) (2 * (Real.pi ^ 2 * ε ^ 2 * x ^ 2))
      have hint_loc : ∀ a b : ℝ, 0 < a → 0 < b →
          IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) / u) volume a b := fun a b ha hb ↦
        ContinuousOn.intervalIntegrable ((Real.continuous_exp.comp continuous_neg).continuousOn.div
          continuousOn_id fun u hu ↦ (lt_of_lt_of_le (lt_min ha hb) hu.1).ne')
      have hI : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / u) (Set.uIcc lo hi) :=
        ContinuousOn.integrableOn_Icc ((Real.continuous_exp.comp continuous_neg).continuousOn.div
          continuousOn_id fun u hu ↦
            (lt_of_lt_of_le (lt_min (half_pos hpos) (lt_max_of_lt_left hpe)) hu.1).ne')
      have hca := (intervalIntegral.continuousOn_primitive_interval_left hI).continuousAt
        (Filter.mem_of_superset (Icc_mem_nhds (half_lt_self hpos)
          (lt_max_of_lt_right (by linarith))) Set.Icc_subset_uIcc)
      have hev : (fun a : ℝ ↦ ∫ u in a..(Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u) =ᶠ[
          𝓝 (Real.pi ^ 2 * ε ^ 2 * x ^ 2)]
          fun a : ℝ ↦ (∫ u in a..hi, Real.exp (-u) / u) -
            ∫ u in (Real.pi ^ 2 * ε ^ 2)..hi, Real.exp (-u) / u := by
        filter_upwards [eventually_gt_nhds hpos] with a ha
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint_loc a _ ha hpe) (hint_loc _ hi hpe (lt_max_of_lt_left hpe))]
      have hcomp : ContinuousAt (fun y : ℝ ↦
          ∫ u in (Real.pi ^ 2 * ε ^ 2 * y ^ 2)..(Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u) x :=
        ContinuousAt.comp (f := fun y : ℝ ↦ Real.pi ^ 2 * ε ^ 2 * y ^ 2)
          ((hca.sub continuousAt_const).congr hev.symm)
          (by fun_prop : Continuous fun y : ℝ ↦ Real.pi ^ 2 * ε ^ 2 * y ^ 2).continuousAt
      exact hcomp.continuousWithinAt
    have hmeas := hcont_x.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
    have hae : (volume.restrict ({0}ᶜ : Set ℝ)) = volume := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      rw [ae_iff]; simp
    rwa [hae] at hmeas
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpe : 0 < Real.pi ^ 2 * ε ^ 2 := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hε)
    filter_upwards [ae_ne_zero] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := abs_integral_exp_neg_div_uIcc_le (mul_pos hpe (sq_pos_of_ne_zero hx)) hpe
    have hdiv : Real.pi ^ 2 * ε ^ 2 / (Real.pi ^ 2 * ε ^ 2 * x ^ 2) = (x ^ 2)⁻¹ := by
      rw [mul_comm (Real.pi ^ 2 * ε ^ 2) (x ^ 2), div_mul_cancel_right₀ hpe.ne']
    exact h1.trans_eq (by
      rw [hdiv, Real.log_inv, abs_neg, ← sq_abs x, Real.log_pow]
      push_cast; rw [abs_mul, abs_of_pos two_pos])
  · filter_upwards [ae_ne_zero] with x hx
    have hlim := (tendsto_integral_exp_neg_div_nhdsGT
      (mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)) Real.pi_pos).comp
      (tendsto_const_mul_sq_nhdsGT Real.pi_pos)
    have hlog_eq : Real.log (Real.pi / (Real.pi * x ^ 2)) = -(2 : ℝ) * Real.log |x| := by
      have hdiv : Real.pi / (Real.pi * x ^ 2) = (x ^ 2)⁻¹ := by
        rw [mul_comm Real.pi (x ^ 2), div_mul_cancel_right₀ Real.pi_ne_zero]
      rw [hdiv, Real.log_inv, ← sq_abs x, Real.log_pow]; push_cast; ring
    rw [hlog_eq] at hlim
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim.congr fun ε ↦ ?_)).mul_const _
    have e1 : Real.pi * x ^ 2 * (Real.pi * ε ^ 2) = Real.pi ^ 2 * ε ^ 2 * x ^ 2 := by ring
    have e2 : Real.pi * (Real.pi * ε ^ 2) = Real.pi ^ 2 * ε ^ 2 := by ring
    simp only [Function.comp_apply, e1, e2]

private lemma tendsto_exp_neg_div_Ioi_add_two_log :
    Tendsto (fun ε : ℝ ↦
      -((∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) + 2 * Real.log ε))
      (𝓝[>] 0) (𝓝 (2 * Real.log Real.pi + Real.eulerMascheroniConstant)) := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -((∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) + 2 * Real.log ε) =
      (∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, (Real.exp (-u) - 1) / u) * (-1) +
        (-(∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u)) + 2 * Real.log Real.pi := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr Real.pi_pos)] with ε ⟨hε0, hε_lt⟩
    have hpe : Real.pi * ε < 1 := by
      have := mul_lt_mul_of_pos_left hε_lt Real.pi_pos
      rwa [mul_inv_cancel₀ Real.pi_ne_zero] at this
    have hlt1 : Real.pi ^ 2 * ε ^ 2 < 1 := by nlinarith [mul_pos Real.pi_pos hε0]
    have hpos : 0 < Real.pi ^ 2 * ε ^ 2 := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hε0)
    have hsplit : ∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u =
        (∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, Real.exp (-u) / u) +
          ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hlt1.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_exp_neg_div_Ioi hpos).mono_set Set.Ioc_subset_Ioi_self)
          ((integrableOn_exp_neg_div_Ioi hpos).mono_set (Set.Ioi_subset_Ioi hlt1.le))]
    have hinv_int : IntegrableOn (fun u : ℝ ↦ (u : ℝ)⁻¹) (Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1) :=
      (continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc (Real.pi ^ 2 * ε ^ 2) 1) ↦
        (lt_of_lt_of_le hpos hu.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsub : ∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, (Real.exp (-u) - 1) / u =
        (∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, Real.exp (-u) / u) -
          ∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, u⁻¹ := by
      rw [← integral_sub ((integrableOn_exp_neg_div_Ioi hpos).mono_set Set.Ioc_subset_Ioi_self)
        hinv_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [sub_div, one_div]
    have hlog_val : ∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, u⁻¹ =
        -(2 * Real.log Real.pi + 2 * Real.log ε) := by
      rw [← intervalIntegral.integral_of_le hlt1.le, integral_inv_of_pos hpos one_pos, one_div,
        Real.log_inv, Real.log_mul (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hε0.ne'),
        Real.log_pow, Real.log_pow]; push_cast; ring
    linarith
  rw [tendsto_congr' h1]
  have hlim_int : Tendsto (fun ε : ℝ ↦
      ∫ u in Set.Ioc (Real.pi ^ 2 * ε ^ 2) 1, (Real.exp (-u) - 1) / u)
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, (Real.exp (-u) - 1) / u)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine ((tendsto_intervalIntegral_left_of_integrableOn one_pos
      (integrableOn_exp_neg_sub_one_div_Ioc 1)).comp
      (tendsto_const_mul_sq_nhdsGT (sq_pos_of_pos Real.pi_pos))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr Real.pi_pos)] with ε ⟨hε0, hε_lt⟩
    have hpe : Real.pi * ε < 1 := by
      have := mul_lt_mul_of_pos_left hε_lt Real.pi_pos
      rwa [mul_inv_cancel₀ Real.pi_ne_zero] at this
    have hlt1 : Real.pi ^ 2 * ε ^ 2 ≤ 1 := by nlinarith [mul_pos Real.pi_pos hε0]
    simp only [Function.comp_apply, intervalIntegral.integral_of_le hlt1]
  have hsum_lim := ((hlim_int.mul_const (-1 : ℝ)).add_const
    (-(∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u))).add_const (2 * Real.log Real.pi)
  have htarget : (∫ u in Set.Ioc (0 : ℝ) 1, (Real.exp (-u) - 1) / u) * (-1) +
      -(∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u) + 2 * Real.log Real.pi =
      2 * Real.log Real.pi + Real.eulerMascheroniConstant := by
    linarith [integral_exp_neg_sub_one_div_add_Ioi]
  rwa [htarget] at hsum_lim

/-- Step 4: `-2 * realLogFourierPairing g - realPrincipalValue g = C * g 0` for a universal
constant `C`. -/
private lemma two_mul_neg_realLogFourierPairing_sub_principalValue :
    ∃ C : ℂ, ∀ g : 𝓢(ℝ, ℂ),
      -(2 : ℂ) * realLogFourierPairing g = realPrincipalValue g + C * g 0 := by
  have hcont_erf : Continuous erfProfile :=
    continuous_const.mul (intervalIntegral.continuous_primitive
      (fun a b ↦ (Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable a b) 0)
  have hint_Φ01 : IntegrableOn (fun y : ℝ ↦ erfProfile |y| / |y|) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := 2 / Real.sqrt Real.pi) (hs := measure_Ioc_lt_top.ne)).mono'
      (((hcont_erf.comp continuous_abs).measurable.div
        continuous_abs.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [abs_of_pos hy.1, Real.norm_eq_abs, abs_div, abs_of_nonneg (erfProfile_nonneg hy.1.le),
      abs_of_pos hy.1, div_le_iff₀ hy.1]
    exact erfProfile_le_const_mul hy.1.le
  have hint_Φ1inf : IntegrableOn (fun y : ℝ ↦ (1 - erfProfile |y|) / |y|) (Set.Ioi (1 : ℝ)) := by
    have hexp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Set.Ioi (1 : ℝ)) :=
      ((integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun (fun _ _ ↦ by simp)
        measurableSet_Ioi).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    refine hexp.mono'
      (((measurable_const.sub (hcont_erf.comp continuous_abs).measurable).div
        continuous_abs.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyp : 0 < y := lt_trans one_pos hy
    rw [abs_of_pos hyp, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sub_nonneg.mpr (erfProfile_le_one hyp.le)), abs_of_pos hyp]
    exact (div_le_self (sub_nonneg.mpr (erfProfile_le_one hyp.le)) hy.le).trans
      (one_sub_erfProfile_le_exp hyp.le)
  let c0 : ℝ :=
    2 * (∫ y in Set.Ioc (0 : ℝ) 1, erfProfile |y| / |y|) -
    2 * (∫ y in Set.Ioi (1 : ℝ), (1 - erfProfile |y|) / |y|) +
    (2 * Real.log Real.pi + Real.eulerMascheroniConstant)
  refine ⟨(c0 : ℂ), fun g ↦ ?_⟩
  have hTermA : Tendsto (fun ε : ℝ ↦
      ∫ ξ in {ξ : ℝ | |ξ| < ε}, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ)
      (𝓝[>] 0) (𝓝 (((2 * ∫ y in Set.Ioc (0 : ℝ) 1, erfProfile |y| / |y| : ℝ) : ℂ) * g 0)) := by
    have hcov : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ ξ in {ξ : ℝ | |ξ| < ε}, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ =
        ∫ y in Set.Ioo (-1 : ℝ) 1, ((erfProfile |y| / |y| : ℝ) : ℂ) * g (ε * y) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεp : 0 < ε := hε
      have hset : {ξ : ℝ | |ξ| < ε} = (fun y : ℝ ↦ ε * y) '' Set.Ioo (-1 : ℝ) 1 := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo]; constructor
        · intro hξ
          exact ⟨ξ / ε, ⟨(lt_div_iff₀ hεp).mpr (by linarith [(abs_lt.mp hξ).1]),
            (div_lt_iff₀ hεp).mpr (by linarith [(abs_lt.mp hξ).2])⟩, mul_div_cancel₀ ξ hεp.ne'⟩
        · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
          rw [abs_mul, abs_of_pos hεp]
          simpa only [mul_one] using mul_lt_mul_of_pos_left (abs_lt.mpr ⟨h1, h2⟩) hεp
      rw [hset, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun y _ ↦ (by simpa only [mul_one] using (hasDerivAt_id' y).const_mul ε :
          HasDerivAt (fun t : ℝ ↦ ε * t) ε y).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ hεp.ne' h)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      rw [abs_of_pos hεp, Complex.real_smul, abs_mul, abs_of_pos hεp,
        mul_div_cancel_left₀ _ hεp.ne']
      by_cases hy : y = 0
      · subst hy; simp [erfProfile]
      · rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; field_simp [hεp.ne', (abs_pos.mpr hy).ne']
    rw [tendsto_congr' hcov]
    have hlim_val : ∫ y in Set.Ioo (-1 : ℝ) 1, ((erfProfile |y| / |y| : ℝ) : ℂ) * g 0 =
        ((2 * ∫ y in Set.Ioc (0 : ℝ) 1, erfProfile |y| / |y| : ℝ) : ℂ) * g 0 := by
      rw [integral_mul_const, integral_complex_ofReal]; congr 2
      have hae : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] {y : ℝ | (0 : ℝ) ≤ |y| ∧ |y| ≤ 1} := by
        have hcc : ({y : ℝ | (0 : ℝ) ≤ |y| ∧ |y| ≤ 1} : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by
          ext y; simp [abs_le]
        rw [hcc]; exact Ioo_ae_eq_Icc
      rw [setIntegral_congr_set hae,
        integral_even_Icc_neg le_rfl (fun _ ↦ by simp) hint_Φ01, smul_eq_mul]
    rw [← hlim_val]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (2 / Real.sqrt Real.pi) * SchwartzMap.seminorm ℝ 0 0 g)
      (Filter.Eventually.of_forall fun ε ↦ ((Complex.measurable_ofReal.comp
        ((hcont_erf.comp continuous_abs).measurable.div continuous_abs.measurable)).mul
        (g.continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
      ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · refine Filter.Eventually.of_forall fun ε ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ (SchwartzMap.norm_le_seminorm ℝ g _) (norm_nonneg _) (by positivity)
      by_cases hy : y = 0
      · subst hy; simp only [abs_zero, div_zero]; positivity
      · rw [abs_div, abs_of_nonneg (erfProfile_nonneg (abs_nonneg y)),
          abs_of_pos (abs_pos.mpr hy), div_le_iff₀ (abs_pos.mpr hy)]
        exact erfProfile_le_const_mul (abs_nonneg y)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      have h0 : Tendsto (fun ε : ℝ ↦ ε * y) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun ε : ℝ ↦ ε * y).tendsto 0
      exact tendsto_const_nhds.mul
        (g.continuous.continuousAt.tendsto.comp (h0.mono_left nhdsWithin_le_nhds))
  have hTermB : Tendsto (fun ε : ℝ ↦
      ∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, (((1 - erfProfile (|ξ| / ε)) / |ξ| : ℝ) : ℂ) * g ξ)
      (𝓝[>] 0) (𝓝 (((2 * ∫ y in Set.Ioi (1 : ℝ), (1 - erfProfile |y|) / |y| : ℝ) : ℂ) * g 0)) := by
    have hcov : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, (((1 - erfProfile (|ξ| / ε)) / |ξ| : ℝ) : ℂ) * g ξ =
        ∫ y in {y : ℝ | 1 ≤ |y|}, (((1 - erfProfile |y|) / |y| : ℝ) : ℂ) * g (ε * y) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεp : 0 < ε := hε
      have hset : {ξ : ℝ | ε ≤ |ξ|} = (fun y : ℝ ↦ ε * y) '' {y : ℝ | 1 ≤ |y|} := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
        · intro hξ
          exact ⟨ξ / ε, by rwa [abs_div, abs_of_pos hεp, one_le_div hεp], mul_div_cancel₀ ξ hεp.ne'⟩
        · rintro ⟨y, hy, rfl⟩
          rw [abs_mul, abs_of_pos hεp]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hεp.le
      rw [hset, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (isClosed_le continuous_const continuous_abs).measurableSet
        (fun y _ ↦ (by simpa only [mul_one] using (hasDerivAt_id' y).const_mul ε :
          HasDerivAt (fun t : ℝ ↦ ε * t) ε y).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ hεp.ne' h)]
      refine setIntegral_congr_fun (isClosed_le continuous_const continuous_abs).measurableSet
        fun y hy ↦ ?_
      have hyp : 0 < |y| := lt_of_lt_of_le one_pos hy
      rw [abs_of_pos hεp, Complex.real_smul, abs_mul, abs_of_pos hεp,
        mul_div_cancel_left₀ _ hεp.ne', ← mul_assoc, ← Complex.ofReal_mul]
      congr 2; field_simp [hεp.ne', hyp.ne']
    rw [tendsto_congr' hcov]
    have hlim_val : ∫ y in {y : ℝ | 1 ≤ |y|}, (((1 - erfProfile |y|) / |y| : ℝ) : ℂ) * g 0 =
        ((2 * ∫ y in Set.Ioi (1 : ℝ), (1 - erfProfile |y|) / |y| : ℝ) : ℂ) * g 0 := by
      rw [integral_mul_const, integral_complex_ofReal]; congr 2
      have hae : ({y : ℝ | 1 ≤ |y|} : Set ℝ) =ᵐ[volume] {y : ℝ | 1 < |y|} := by
        have hdiff1 : ({y : ℝ | 1 < |y|} \ {y : ℝ | 1 ≤ |y|} : Set ℝ) = ∅ := by
          ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2⟩; exact h2 h1.le
        have hdiff2 : ({y : ℝ | 1 ≤ |y|} \ {y : ℝ | 1 < |y|} : Set ℝ) ⊆ ({-1, 1} : Set ℝ) := by
          intro y ⟨h1, h2⟩; simp only [Set.mem_ofPred_eq, not_lt] at h1 h2
          rcases eq_or_eq_neg_of_abs_eq (le_antisymm h2 h1) with rfl | rfl <;> simp
        exact ae_eq_set.mpr ⟨measure_mono_null hdiff2 (Set.Finite.measure_zero (Set.toFinite _) _),
          by rw [hdiff1]; exact measure_empty⟩
      rw [setIntegral_congr_set hae,
        integral_even_abs_gt zero_le_one (fun _ ↦ by simp) hint_Φ1inf, smul_eq_mul]
    rw [← hlim_val]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ Real.exp (-y ^ 2) * SchwartzMap.seminorm ℝ 0 0 g)
      (Filter.Eventually.of_forall fun ε ↦ ((Complex.measurable_ofReal.comp
        ((measurable_const.sub (hcont_erf.comp continuous_abs).measurable).div
          continuous_abs.measurable)).mul
        (g.continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
      ?_ (((integrable_exp_neg_mul_sq one_pos).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)).integrableOn.mul_const _) ?_
    · refine Filter.Eventually.of_forall fun ε ↦ ?_
      filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
        with y hy
      have hyp : 0 < |y| := lt_of_lt_of_le one_pos hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sub_nonneg.mpr (erfProfile_le_one hyp.le)), abs_of_pos hyp]
      refine mul_le_mul ?_ (SchwartzMap.norm_le_seminorm ℝ g _) (norm_nonneg _) (Real.exp_pos _).le
      have hle := (div_le_self (sub_nonneg.mpr (erfProfile_le_one hyp.le)) hy).trans
        (one_sub_erfProfile_le_exp hyp.le)
      rwa [sq_abs] at hle
    · filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
        with y _
      have h0 : Tendsto (fun ε : ℝ ↦ ε * y) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun ε : ℝ ↦ ε * y).tendsto 0
      exact tendsto_const_nhds.mul
        (g.continuous.continuousAt.tendsto.comp (h0.mono_left nhdsWithin_le_nhds))
  have hRHS_diff : Tendsto (fun ε : ℝ ↦
      ((∫ ξ : ℝ, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ) -
        ((∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) : ℂ) * g 0) -
      ((∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, g ξ / ((|ξ| : ℝ) : ℂ)) + 2 * g 0 * (Real.log ε : ℂ)))
      (𝓝[>] 0) (𝓝 ((c0 : ℂ) * g 0)) := by
    have hsplit_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ((∫ ξ : ℝ, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ) -
          ((∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) : ℂ) * g 0) -
        ((∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, g ξ / ((|ξ| : ℝ) : ℂ)) + 2 * g 0 * (Real.log ε : ℂ)) =
        (∫ ξ in {ξ : ℝ | |ξ| < ε}, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ) -
          (∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, (((1 - erfProfile (|ξ| / ε)) / |ξ| : ℝ) : ℂ) * g ξ) +
          ((-(∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) -
            2 * Real.log ε : ℝ) : ℂ) * g 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεp : 0 < ε := hε
      have hcompl : ({ξ : ℝ | |ξ| < ε} : Set ℝ)ᶜ = {ξ : ℝ | ε ≤ |ξ|} := by
        ext ξ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      have hInt_all : Integrable (fun ξ : ℝ ↦ ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ) := by
        refine (g.integrable.norm.const_mul (2 / (Real.sqrt Real.pi * ε))).mono'
          (((Complex.measurable_ofReal.comp
            ((hcont_erf.comp (continuous_abs.div_const ε)).measurable.div
              continuous_abs.measurable)).mul g.continuous.measurable).aestronglyMeasurable) ?_
        filter_upwards with ξ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hξ : ξ = 0
        · subst hξ; simp only [abs_zero, div_zero]; positivity
        · rw [abs_div, abs_of_nonneg (erfProfile_nonneg (div_nonneg (abs_nonneg ξ) hεp.le)),
            abs_of_pos (abs_pos.mpr hξ), div_le_iff₀ (abs_pos.mpr hξ)]
          calc erfProfile (|ξ| / ε) ≤ 2 / Real.sqrt Real.pi * (|ξ| / ε) :=
                erfProfile_le_const_mul (div_nonneg (abs_nonneg ξ) hεp.le)
            _ = 2 / (Real.sqrt Real.pi * ε) * |ξ| := by ring
      have hsplit_full := (integral_add_compl (s := {ξ : ℝ | |ξ| < ε})
        (isOpen_lt continuous_abs continuous_const).measurableSet hInt_all).symm
      rw [hcompl] at hsplit_full
      have hsub_ge : (∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ) -
            (∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, g ξ / ((|ξ| : ℝ) : ℂ)) =
          -(∫ ξ in {ξ : ℝ | ε ≤ |ξ|}, (((1 - erfProfile (|ξ| / ε)) / |ξ| : ℝ) : ℂ) * g ξ) := by
        rw [← integral_sub hInt_all.integrableOn (integrableOn_div_abs_of_pos g hεp),
          ← integral_neg]
        refine setIntegral_congr_fun (isClosed_le continuous_const continuous_abs).measurableSet
          fun _ _ ↦ by
            simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]; ring
      have hC_alg : ((-(∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) -
            2 * Real.log ε : ℝ) : ℂ) * g 0 =
          -((∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) : ℂ) * g 0 -
            2 * g 0 * (Real.log ε : ℂ) := by push_cast; ring
      rw [hsplit_full, hC_alg]; linear_combination hsub_ge
    rw [tendsto_congr' hsplit_eq]
    have hTermC_real : Tendsto (fun ε : ℝ ↦
        -(∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) - 2 * Real.log ε)
        (𝓝[>] 0) (𝓝 (2 * Real.log Real.pi + Real.eulerMascheroniConstant)) :=
      tendsto_exp_neg_div_Ioi_add_two_log.congr fun _ ↦ by ring
    have hTermC' :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hTermC_real).mul_const (g 0)
    have hcomb := (hTermA.sub hTermB).add hTermC'
    have htarget : (((2 * ∫ y in Set.Ioc (0 : ℝ) 1, erfProfile |y| / |y| : ℝ) : ℂ) * g 0) -
        (((2 * ∫ y in Set.Ioi (1 : ℝ), (1 - erfProfile |y|) / |y| : ℝ) : ℂ) * g 0) +
        (((2 * Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) * g 0) =
        (c0 : ℂ) * g 0 := by
      simp only [c0, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rwa [htarget] at hcomb
  have hRHS_lim : Tendsto (fun ε : ℝ ↦
      (∫ ξ : ℝ, ((erfProfile (|ξ| / ε) / |ξ| : ℝ) : ℂ) * g ξ) -
        ((∫ u in Set.Ioi (Real.pi ^ 2 * ε ^ 2), Real.exp (-u) / u : ℝ) : ℂ) * g 0)
      (𝓝[>] 0) (𝓝 (realPrincipalValue g + (c0 : ℂ) * g 0)) :=
    ((tendsto_realPrincipalValue g).add hRHS_diff).congr fun _ ↦ by ring
  refine tendsto_nhds_unique (tendsto_heatKernel_LHS g) (hRHS_lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεp : 0 < ε := hε
  have hid := heatKernel_Ioi_identity g (mul_pos Real.pi_pos (sq_pos_of_pos hεp))
  have hsqrt : ∀ ξ : ℝ, Real.sqrt Real.pi * |ξ| / Real.sqrt (Real.pi * ε ^ 2) = |ξ| / ε := by
    intro ξ; rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hεp.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hεp.ne']
  have hpi2 : Real.pi * (Real.pi * ε ^ 2) = Real.pi ^ 2 * ε ^ 2 := by ring
  simp_rw [hsqrt, hpi2] at hid
  exact hid.symm

/-- Exact identity for the logarithmic Fourier pairing on `𝓢(ℝ, ℂ)` (Proposition B.4.3.2 (1)):
`∫ x, log |x| * 𝓕 f x = -(1 / 2) * realPrincipalValue f - (log (2π) + γ) * f 0`. -/
theorem realLogFourierPairing_eq_principalValue (f : 𝓢(ℝ, ℂ)) :
    realLogFourierPairing f =
      -(1 / 2 : ℂ) * realPrincipalValue f -
        ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0 := by
  obtain ⟨C, hC⟩ := two_mul_neg_realLogFourierPairing_sub_principalValue
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hg0 : g 0 = 1 := by simp [g]
  have hFg : 𝓕 g = g := by
    ext x
    have hcoe : ((g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun t : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * t ^ 2) := by
      ext t; simp only [g, SchwartzMap.gaussian_apply, mul_one]
      have hsq : ((‖t‖ : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
      rw [hsq]
    rw [SchwartzMap.fourier_coe, hcoe, congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) x]
    simp only [Complex.one_cpow, div_one, one_mul, mul_one]
  have hLg : realLogFourierPairing g =
      -(((Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) := by
    rw [realLogFourierPairing_def, hFg]; exact integral_log_abs_mul_gaussian_pi
  have hCg := hC g
  rw [hLg, realPrincipalValue_gaussian_pi, hg0, mul_one] at hCg
  have hlog_id : Real.log (4 * Real.pi) + Real.log Real.pi = 2 * Real.log (2 * Real.pi) := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_mul two_ne_zero Real.pi_ne_zero,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hC_val : C = 2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    have h1 : C = (((Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) +
        (Real.log Real.pi + Real.eulerMascheroniConstant) : ℝ) : ℂ) := by
      push_cast at hCg ⊢; linear_combination -hCg
    rw [h1]
    have hreal : (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) +
        (Real.log Real.pi + Real.eulerMascheroniConstant) =
        2 * (Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) := by linarith
    rw [hreal]; push_cast; ring
  have hf := hC f; rw [hC_val] at hf
  linear_combination -(1 / 2 : ℂ) * hf

/-- Twice the logarithmic Fourier pairing on `𝓢(ℝ, ℂ)`:
`2 * realLogFourierPairing f = -realPrincipalValue f - 2 * (log (2π) + γ) * f 0`. -/
theorem two_mul_realLogFourierPairing_eq (f : 𝓢(ℝ, ℂ)) :
    2 * realLogFourierPairing f =
      -realPrincipalValue f -
        2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0 := by
  rw [realLogFourierPairing_eq_principalValue f]; ring

/-- Limit form of `two_mul_realLogFourierPairing_eq` as `ε → 0⁺`:
`-((∫_{|x| ≥ ε} f x / |x|) + 2 f(0) log ε) - 2 (log (2π) + γ) f(0) → 2 * ...`. -/
theorem tendsto_neg_realPrincipalValue_sub_eq_two_mul_realLogFourierPairing (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        -((∫ x in {x : ℝ | ε ≤ |x|}, f x / ((|x| : ℝ) : ℂ)) + 2 * f 0 * (Real.log ε : ℂ)) -
          2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0)
      (𝓝[>] 0) (𝓝 (2 * realLogFourierPairing f)) := by
  rw [two_mul_realLogFourierPairing_eq f]
  exact (tendsto_realPrincipalValue f).neg.sub_const _

/-- Limit form of `realLogFourierPairing_eq_principalValue` as `ε → 0⁺` with Connes' canonical
multiplicative measure `d^*x = dx / (2 |x|)`:
`-((∫_{|x| ≥ ε} f x / (2 |x|)) + f(0) log ε) - (log (2π) + γ) f(0) → realLogFourierPairing f`. -/
theorem tendsto_neg_half_realPrincipalValue_sub_eq_realLogFourierPairing (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        -((∫ x in {x : ℝ | ε ≤ |x|}, f x / (2 * ((|x| : ℝ) : ℂ))) + f 0 * (Real.log ε : ℂ)) -
          ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0)
      (𝓝[>] 0) (𝓝 (realLogFourierPairing f)) := by
  have hhalf := (tendsto_neg_realPrincipalValue_sub_eq_two_mul_realLogFourierPairing f).const_mul
    (1 / 2 : ℂ)
  have htarget : (1 / 2 : ℂ) * (2 * realLogFourierPairing f) = realLogFourierPairing f := by ring
  rw [htarget] at hhalf
  refine hhalf.congr fun ε ↦ ?_
  have hint : ∫ x in {x : ℝ | ε ≤ |x|}, f x / (2 * ((|x| : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * ∫ x in {x : ℝ | ε ≤ |x|}, f x / ((|x| : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (isClosed_le continuous_const continuous_abs).measurableSet
      fun _ _ ↦ by ring
  rw [hint]; ring

/-- When `f 0 = 0`, `x ↦ f x / |x|` is globally integrable on `ℝ` and
`realLogFourierPairing f = -(1 / 2) * ∫ x : ℝ, f x / |x|`. -/
theorem realLogFourierPairing_of_apply_zero {f : 𝓢(ℝ, ℂ)} (hf0 : f 0 = 0) :
    realLogFourierPairing f = -(1 / 2 : ℂ) * ∫ x : ℝ, f x / ((|x| : ℝ) : ℂ) := by
  rw [realLogFourierPairing_eq_principalValue f, hf0, mul_zero, sub_zero]
  congr 1; rw [realPrincipalValue_def]; simp only [hf0, sub_zero]
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = {x : ℝ | 1 < |x|} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, not_and_or, not_le, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
  have hInt : Integrable (fun x : ℝ ↦ f x / ((|x| : ℝ) : ℂ)) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1), hcompl]
    exact (by simpa [hf0] using integrableOn_sub_zero_div_abs f :
      IntegrableOn _ (Set.Icc (-1 : ℝ) 1)).union (integrableOn_div_abs_gt_one f)
  rw [← hcompl, integral_add_compl measurableSet_Icc hInt]

/-- **Concrete joint non-vacuity witness on `ℝ`:** on the self-dual Gaussian `g(x) = exp(-π x²)`,
`g 0 = 1`, `𝓕 g = g`, and both `realLogFourierPairing g` and `realPrincipalValue g` verify the
exact constant and sign of `realLogFourierPairing_eq_principalValue`. -/
theorem exists_prop_B_4_3_2_real_witness :
    ∃ g : 𝓢(ℝ, ℂ),
      g 0 = 1 ∧ 𝓕 g = g ∧
      realLogFourierPairing g =
        -(((Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) ∧
      realPrincipalValue g =
        -((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
      realLogFourierPairing g =
        -(1 / 2 : ℂ) * realPrincipalValue g -
          ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * g 0 := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hg0 : g 0 = 1 := by simp [g]
  have hFg : 𝓕 g = g := by
    ext x
    have hcoe : ((g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun t : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * t ^ 2) := by
      ext t; simp only [g, SchwartzMap.gaussian_apply, mul_one]
      have hsq : ((‖t‖ : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
      rw [hsq]
    rw [SchwartzMap.fourier_coe, hcoe, congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) x]
    simp only [Complex.one_cpow, div_one, one_mul, mul_one]
  refine ⟨g, hg0, hFg, ?_, realPrincipalValue_gaussian_pi,
    realLogFourierPairing_eq_principalValue g⟩
  rw [realLogFourierPairing_def, hFg]
  exact integral_log_abs_mul_gaussian_pi

/-! ### Specialization to real infinite places of a number field -/

section RealInfinitePlace

variable {F : Type*} [Field F]

/-- The `NormedSpace ℝ v.Completion` structure induced by the ring isometry
`NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv : v.Completion ≃ᵢ ℝ`. -/
@[instance_reducible]
def realPlaceNormedSpace {v : NumberField.InfinitePlace F} (hv : v.IsReal) :
    NormedSpace ℝ v.Completion :=
  { Module.compHom v.Completion
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom with
    norm_smul_le := fun r x ↦ by
      change ‖(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r * x‖ ≤
        ‖r‖ * ‖x‖
      rw [norm_mul]
      have hnorm : ‖(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r‖ =
          ‖r‖ :=
        (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal
          hv).symm.isometry.norm_map_of_map_zero
          (map_zero (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm) r
      rw [hnorm] }

/-- The continuous `ℝ`-linear isometry `v.Completion ≃L[ℝ] ℝ` at a real infinite place `v`,
whose underlying map is `NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv`. -/
def realPlaceEquivReal {v : NumberField.InfinitePlace F} (hv : v.IsReal) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    v.Completion ≃L[ℝ] ℝ :=
  let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let iso := NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun r x ↦ by
      change e (e.symm r * x) = r * e x
      rw [map_mul, e.apply_symm_apply]
    continuous_toFun := iso.continuous
    continuous_invFun := iso.symm.continuous }

@[simp]
theorem realPlaceEquivReal_apply {v : NumberField.InfinitePlace F} (hv : v.IsReal)
    (x : v.Completion) :
    realPlaceEquivReal hv x = NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv x :=
  rfl

theorem realPlaceEquivReal_symm_apply {v : NumberField.InfinitePlace F} (hv : v.IsReal) (y : ℝ) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    (realPlaceEquivReal hv).symm y =
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm y :=
  rfl

/-- Transfer of Schwartz functions from `v.Completion` (equipped with `realPlaceNormedSpace hv`)
to `ℝ` via `SchwartzMap.compCLMOfContinuousLinearEquiv`. -/
def realPlaceToSchwartzReal {v : NumberField.InfinitePlace F} (hv : v.IsReal) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    𝓢(v.Completion, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realPlaceEquivReal hv).symm

@[simp]
theorem realPlaceToSchwartzReal_apply {v : NumberField.InfinitePlace F} (hv : v.IsReal)
    (f : let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
         𝓢(v.Completion, ℂ)) (y : ℝ) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    realPlaceToSchwartzReal hv f y = f ((realPlaceEquivReal hv).symm y) :=
  rfl

/-- The principal-value functional on `𝓢(v.Completion, ℂ)` at a real infinite place `v`. -/
def realPlacePrincipalValue {v : NumberField.InfinitePlace F} (hv : v.IsReal) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    𝓢(v.Completion, ℂ) → ℂ :=
  fun f ↦ realPrincipalValue (realPlaceToSchwartzReal hv f)

/-- Definitional formula for `realPlacePrincipalValue`. -/
@[simp]
theorem realPlacePrincipalValue_def {v : NumberField.InfinitePlace F} (hv : v.IsReal)
    (f : let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
         𝓢(v.Completion, ℂ)) :
    realPlacePrincipalValue hv f = realPrincipalValue (realPlaceToSchwartzReal hv f) :=
  rfl

/-- The logarithmic Fourier pairing on `𝓢(v.Completion, ℂ)` at a real infinite place `v`. -/
def realPlaceLogFourierPairing {v : NumberField.InfinitePlace F} (hv : v.IsReal) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    𝓢(v.Completion, ℂ) → ℂ :=
  fun f ↦ realLogFourierPairing (realPlaceToSchwartzReal hv f)

/-- Definitional formula for `realPlaceLogFourierPairing`. -/
@[simp]
theorem realPlaceLogFourierPairing_def {v : NumberField.InfinitePlace F} (hv : v.IsReal)
    (f : let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
         𝓢(v.Completion, ℂ)) :
    realPlaceLogFourierPairing hv f = realLogFourierPairing (realPlaceToSchwartzReal hv f) :=
  rfl

/-- Proposition B.4.3.2 (1) specialized to a real infinite place `v` of a number field `F`:
`realPlaceLogFourierPairing hv f = -(1 / 2) * realPlacePrincipalValue hv f - ...`. -/
theorem realPlaceLogFourierPairing_eq_principalValue {v : NumberField.InfinitePlace F}
    (hv : v.IsReal)
    (f : let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
         𝓢(v.Completion, ℂ)) :
    realPlaceLogFourierPairing hv f =
      -(1 / 2 : ℂ) * realPlacePrincipalValue hv f -
        ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0 := by
  let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
  have h0 : realPlaceToSchwartzReal hv f 0 = f 0 := by
    change f ((realPlaceEquivReal hv).symm 0) = f 0
    rw [map_zero]
  simpa only [realPlaceLogFourierPairing_def, realPlacePrincipalValue_def, h0] using
    realLogFourierPairing_eq_principalValue (realPlaceToSchwartzReal hv f)

/-- Cutoff-limit form of Proposition B.4.3.2 (1) on `v.Completion` at a real infinite place `v`. -/
theorem tendsto_realPlaceLogFourierPairing {v : NumberField.InfinitePlace F}
    [MeasurableSpace v.Completion] [BorelSpace v.Completion] (hv : v.IsReal)
    (f : let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
         𝓢(v.Completion, ℂ)) :
    let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
    let μ : Measure v.Completion := Measure.map (realPlaceEquivReal hv).symm volume
    Tendsto (fun ε : ℝ ↦
        -((∫ x in
            {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x},
            f x / (2 * (NumberField.InfinitePlace.completionNormalizedAbsValue v x : ℂ)) ∂μ) +
            f 0 * (Real.log ε : ℂ)) -
          ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0)
      (𝓝[>] 0) (𝓝 (realPlaceLogFourierPairing hv f)) := by
  let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
  let μ : Measure v.Completion := Measure.map (realPlaceEquivReal hv).symm volume
  have hmp : MeasurePreserving (realPlaceEquivReal hv).symm volume μ :=
    ⟨(realPlaceEquivReal hv).symm.continuous.measurable, rfl⟩
  have h0 : realPlaceToSchwartzReal hv f 0 = f 0 := by
    change f ((realPlaceEquivReal hv).symm 0) = f 0
    rw [map_zero]
  rw [realPlaceLogFourierPairing_def]
  refine (tendsto_neg_half_realPrincipalValue_sub_eq_realLogFourierPairing
    (realPlaceToSchwartzReal hv f)).congr fun ε ↦ ?_
  have hnorm_symm (y : ℝ) : ‖(realPlaceEquivReal hv).symm y‖ = |y| := by
    change ‖(NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm y‖ = |y|
    simpa [Real.norm_eq_abs] using
      (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal
        hv).symm.isometry.norm_map_of_map_zero
        (map_zero (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm) y
  have hm_v : MeasurableSet
      {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x} :=
    (isClosed_le continuous_const
      (NumberField.InfinitePlace.continuous_completionNormalizedAbsValue v)).measurableSet
  have hm_r : MeasurableSet {y : ℝ | ε ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hset : (realPlaceEquivReal hv).symm ⁻¹'
      {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x} =
      {y : ℝ | ε ≤ |y|} := by
    ext y
    simp only [mem_preimage, Set.mem_ofPred_eq,
      NumberField.InfinitePlace.completionNormalizedAbsValue_of_isReal v hv, hnorm_symm]
  have hint : ∫ x in
      {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x},
        f x / (2 * (NumberField.InfinitePlace.completionNormalizedAbsValue v x : ℂ)) ∂μ =
      ∫ y in {y : ℝ | ε ≤ |y|}, realPlaceToSchwartzReal hv f y / (2 * ((|y| : ℝ) : ℂ)) := by
    rw [← integral_indicator hm_v, ← integral_indicator hm_r,
      ← hmp.integral_comp (realPlaceEquivReal hv).symm.toHomeomorph.measurableEmbedding]
    congr 1 with y
    by_cases hy : ε ≤ |y|
    · rw [Set.indicator_of_mem (by rw [← mem_preimage, hset]; exact hy),
        Set.indicator_of_mem hy, realPlaceToSchwartzReal_apply,
        NumberField.InfinitePlace.completionNormalizedAbsValue_of_isReal v hv, hnorm_symm]
    · rw [Set.indicator_of_notMem (by rw [← mem_preimage, hset]; exact hy),
        Set.indicator_of_notMem hy]
  rw [hint, h0]

end RealInfinitePlace

end TauCeti.HeckeAnalytic
