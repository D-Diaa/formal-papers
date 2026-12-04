module

public import PaperLib.Probability.RandomAssignment.Wastlund.CavityFixedPoint

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Tail and Entropy Bounds for Truncated Cavity Solutions

This module establishes sharp, dimension-uniform bounds for solutions of the truncated cavity
equation `IsTruncatedCavitySolution d lam f` for all `d ≥ 1` and `lam > 0`:

1. `half_add_endpoint_le_eval_zero`: the exact symmetry bound `(1 + f lam) / 2 ≤ f 0` (so
   `1 / 2 < f 0` for every `d ≥ 1` and `lam > 0`), proved by decomposing the symmetric quantile
   double integral at the zero level `p = f 0` and using `(a + b)^d ≥ a^d + b^d`.
2. `isTruncatedCavitySolution_right_tail_bound`: `f x ≤ exp (-(1 / 2) * x ^ d)` for all
   `x ∈ [0, lam]`.
3. `isTruncatedCavitySolution_left_tail_bound`: `- log (f x) ≤ 2 * exp (-(1 / 2) * (-x) ^ d)` and
   `1 - f x ≤ 2 * exp (-(1 / 2) * (-x) ^ d)` for all `x ∈ [-lam, 0]`.
4. `isTruncatedCavitySolution_tendsto_endpoint_zero` and
   `isTruncatedCavitySolution_tendsto_two_mul_endpoint_zero`: exponential decay of `f lam` and
   `2 * lam * f lam` as `lam → ∞`.
5. `truncatedCavityEntropy_le_uniform`: `truncatedCavityEntropy d lam f ≤ 16 * d` for all
   `lam > 0`.
-/

open MeasureTheory Set Filter Topology Real

namespace ProbabilityTheory

public section

/-- Superadditivity of `t ↦ t ^ d` on `[0, ∞)` for `d ≥ 1`. -/
lemma rpow_add_ge_rpow_add_rpow {d a b : ℝ} (hd : 1 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ d + b ^ d ≤ (a + b) ^ d := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, zero_rpow hd_pos.ne', add_zero]
  · have ha_le : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hb_le : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have ha_pow : (a / (a + b)) ^ d ≤ a / (a + b) := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_div, zero_rpow hd_pos.ne']
      · simpa only [rpow_one] using
          rpow_le_rpow_of_exponent_ge (div_pos ha_pos hpos) ha_le hd
    have hb_pow : (b / (a + b)) ^ d ≤ b / (a + b) := by
      rcases hb.eq_or_lt with rfl | hb_pos
      · rw [zero_div, zero_rpow hd_pos.ne']
      · simpa only [rpow_one] using
          rpow_le_rpow_of_exponent_ge (div_pos hb_pos hpos) hb_le hd
    have hsum : (a / (a + b)) ^ d + (b / (a + b)) ^ d ≤ 1 := by
      have : a / (a + b) + b / (a + b) = 1 := by
        rw [← add_div, div_self hpos.ne']
      linarith
    rw [div_rpow ha hpos.le, div_rpow hb hpos.le, ← add_div] at hsum
    exact (div_le_one (rpow_pos_of_pos hpos d)).mp hsum

/-- Helper FTC evaluation: $\int_p^1 (-\log u)\,du = 1 - p + p \log p$ for $0 < p < 1$. -/
private lemma setIntegral_neg_log_Ioo {p : ℝ} (hp_pos : 0 < p) (hp_lt1 : p < 1) :
    ∫ u in Ioo p 1, (- log u) = 1 - p + p * log p := by
  have hcont : ContinuousOn (fun u : ℝ ↦ - log u) (Icc p 1) :=
    (continuousOn_log.mono fun u (hu : u ∈ Icc p 1) ↦ (hp_pos.trans_le hu.1).ne').neg
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp_lt1.le]
  have hderiv : ∀ u ∈ uIcc p 1, HasDerivAt (fun w : ℝ ↦ w - w * log w) (- log u) u :=
    fun u hu ↦ by
      rw [uIcc_of_le hp_lt1.le] at hu
      have hu_ne : u ≠ 0 := (hp_pos.trans_le hu.1).ne'
      have hmul : HasDerivAt (fun w : ℝ ↦ w * log w) (1 * log u + u * u⁻¹) u :=
        (hasDerivAt_id u).mul (hasDerivAt_log hu_ne)
      have hsub : HasDerivAt (fun w : ℝ ↦ w - w * log w) (1 - (1 * log u + u * u⁻¹)) u :=
        (hasDerivAt_id u).sub hmul
      convert hsub using 1
      rw [one_mul, mul_inv_cancel₀ hu_ne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.mono (by rw [uIcc_of_le hp_lt1.le])).intervalIntegrable,
    log_one, mul_zero, sub_zero]
  ring

/-- **Zero-level symmetry bound**: every solution of `IsTruncatedCavitySolution d lam f` with
`d ≥ 1` and `lam > 0` satisfies `(1 + f lam) / 2 ≤ f 0` (with equality at `d = 1`). -/
theorem half_add_endpoint_le_eval_zero {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    (1 + f lam) / 2 ≤ f 0 := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hcont : ContinuousOn f (Icc (-lam) lam) := hf.continuousOn hd hlam.le
  have hstrict : StrictAntiOn f (Icc (-lam) lam) := hf.strictAntiOn hd
  have hneg_mem : -lam ∈ Icc (-lam) lam := ⟨le_rfl, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-lam) lam := ⟨by linarith, hlam.le⟩
  have hlam_mem : lam ∈ Icc (-lam) lam := ⟨by linarith, le_rfl⟩
  have hf_neg : f (-lam) = 1 :=
    (hf.fixed_point hneg_mem).trans (truncatedCavityOp_of_le_neg d lam f le_rfl)
  have hf_pos : 0 < f lam := (exp_pos _).trans_le
    ((hf.fixed_point hlam_mem).symm ▸
      exp_neg_two_mul_rpow_le_truncatedCavityOp hd hf.aestronglyMeasurable hf.2.1 hlam_mem)
  set p := f 0
  set q := f lam
  have hqp : q < p := hstrict h0_mem hlam_mem hlam
  have hp_pos : 0 < p := hf_pos.trans hqp
  have hp_lt1 : p < 1 := hf_neg ▸ hstrict hneg_mem h0_mem (by linarith)
  set X := invProfile lam f
  have hX_meas : Measurable X := (invProfile_antitone hlam hcont hstrict hf_neg hf_pos).measurable
  have hX_nonneg : ∀ v ∈ Ioo (0 : ℝ) p, 0 ≤ X v := fun v hv ↦ by
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hp_lt1⟩
    exact ((invProfile_spec hlam hcont hstrict hf_neg hv01).2.1 0 h0_mem).mpr hv.2.le
  have hX_nonpos : ∀ v ∈ Ico p 1, X v ≤ 0 := fun v hv ↦ by
    rcases hv.1.eq_or_lt with rfl | hlt
    · have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt1⟩
      have hspec := invProfile_spec hlam hcont hstrict hf_neg hp01
      have hfp : f (X p) = f 0 := hspec.2.2 hqp
      by_contra hgt
      push Not at hgt
      exact (hstrict h0_mem hspec.1 hgt).ne hfp
    · have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos.trans hlt, hv.2⟩
      by_contra hgt
      push Not at hgt
      have hle := ((invProfile_spec hlam hcont hstrict hf_neg hv01).2.1 0 h0_mem).mp hgt.le
      linarith
  set F : ℝ → ℝ → ℝ := fun u v ↦ (max (X u + X v) 0) ^ d
  have hF_meas : Measurable (Function.uncurry F) :=
    (((hX_meas.comp measurable_fst).add (hX_meas.comp measurable_snd)).max
      measurable_const).pow_const d
  have hF_int_all : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine (integrable_const ((2 * lam) ^ d)).mono' hF_meas.aestronglyMeasurable ?_
    have h1 := ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0 : ℝ) 1)
    have hprod_ae : ∀ᵐ z ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) 1))), z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (by filter_upwards [h1] with u hu; filter_upwards [h1] with v hv; exact ⟨hu, hv⟩)
    filter_upwards [hprod_ae] with ⟨u, v⟩ ⟨hu, hv⟩
    have hXu := (invProfile_spec hlam hcont hstrict hf_neg hu).1
    have hXv := (invProfile_spec hlam hcont hstrict hf_neg hv).1
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
    exact rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hXu.2, hXv.2]) (by linarith))
      hd_pos.le
  have hF_int_sub : ∀ {s t : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → t ⊆ Ioo (0 : ℝ) 1 →
      Integrable (Function.uncurry F) ((volume.restrict s).prod (volume.restrict t)) :=
    fun hs ht ↦ hF_int_all.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hs le_rfl) (Measure.restrict_mono ht le_rfl))
  have hF_int_row : ∀ u ∈ Ioo (0 : ℝ) 1, IntegrableOn (F u) (Ioo (0 : ℝ) 1) volume :=
    fun u hu ↦ by
      have hXu := (invProfile_spec hlam hcont hstrict hf_neg hu).1
      have hm : Measurable (F u) :=
        ((measurable_const.add hX_meas).max measurable_const).pow_const d
      refine ((continuousOn_const (c := (2 * lam) ^ d)).integrableOn_Icc (μ := volume)).mono_set
        Ioo_subset_Icc_self |>.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hXv := (invProfile_spec hlam hcont hstrict hf_neg hv).1
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
      exact rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hXu.2, hXv.2]) (by linarith))
        hd_pos.le
  have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 p ∪ Ico p 1 :=
    (Ioo_union_Ico_eq_Ioo hp_pos hp_lt1.le).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) p) (Ico p 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  -- Step 1: `∫ v in Ioo 0 p, X v ^ d = - log p`.
  have hX_pow_int : IntegrableOn (fun v ↦ X v ^ d) (Ioo (0 : ℝ) p) volume := by
    have hm : Measurable (fun v ↦ X v ^ d) := hX_meas.pow_const d
    refine ((continuousOn_const (c := lam ^ d)).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self |>.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hp_lt1⟩
    have hXv := (invProfile_spec hlam hcont hstrict hf_neg hv01).1
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hX_nonneg v hv) _)]
    exact rpow_le_rpow (hX_nonneg v hv) hXv.2 hd_pos.le
  have hstep1 : ∫ v in Ioo (0 : ℝ) p, X v ^ d = - log p := by
    have h0 := integral_rpow_max_invProfile hd hlam hcont hstrict hf_neg hf_pos hf.2.1
      (fun _ hx ↦ hf.fixed_point hx) h0_mem
    simp_rw [zero_add] at h0
    have hint0 : IntegrableOn (fun v ↦ (max (X v) 0) ^ d) (Ioo (0 : ℝ) 1) volume := by
      have hm : Measurable (fun v ↦ (max (X v) 0) ^ d) :=
        (hX_meas.max measurable_const).pow_const d
      refine ((continuousOn_const (c := lam ^ d)).integrableOn_Icc (μ := volume)).mono_set
        Ioo_subset_Icc_self |>.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hXv := (invProfile_spec hlam hcont hstrict hf_neg hv).1
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
      exact rpow_le_rpow (le_max_right _ _) (max_le hXv.2 hlam.le) hd_pos.le
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico
      (hint0.mono_set (Ioo_subset_Ioo_right hp_lt1.le))
      (hint0.mono_set (fun v hv ↦ ⟨hp_pos.trans_le hv.1, hv.2⟩))] at h0
    have hzero : EqOn (fun v ↦ (max (X v) 0) ^ d) (fun _ ↦ 0) (Ico p 1) := fun v hv ↦ by
      dsimp only; rw [max_eq_right (hX_nonpos v hv), zero_rpow hd_pos.ne']
    have heq : EqOn (fun v ↦ (max (X v) 0) ^ d) (fun v ↦ X v ^ d) (Ioo (0 : ℝ) p) :=
      fun v hv ↦ by dsimp only; rw [max_eq_left (hX_nonneg v hv)]
    rw [setIntegral_congr_fun measurableSet_Ico hzero, integral_zero, add_zero,
      setIntegral_congr_fun measurableSet_Ioo heq] at h0
    exact h0
  -- Step 2: Evaluate `I₁ := ∫ u in Ioo p 1, ∫ v in Ioo 0 1, F u v = 1 - p + p * log p`.
  have hI1 : ∫ u in Ioo p 1, ∫ v in Ioo (0 : ℝ) 1, F u v = 1 - p + p * log p := by
    have heq_u : EqOn (fun u ↦ ∫ v in Ioo (0 : ℝ) 1, F u v) (fun u ↦ - log u) (Ioo p 1) :=
      fun u hu ↦ by
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos.trans hu.1, hu.2⟩
        have hspec := invProfile_spec hlam hcont hstrict hf_neg hu01
        have h1 := integral_rpow_max_invProfile hd hlam hcont hstrict hf_neg hf_pos hf.2.1
          (fun _ hx ↦ hf.fixed_point hx) hspec.1
        rw [hspec.2.2 (hqp.trans hu.1)] at h1
        exact h1
    rw [setIntegral_congr_fun measurableSet_Ioo heq_u, setIntegral_neg_log_Ioo hp_pos hp_lt1]
  -- Step 3: On `Ioo p 1 × Ico p 1`, `F u v = 0`, so `I₁` restricts to `v ∈ Ioo 0 p`.
  have hI1_red : ∫ u in Ioo p 1, ∫ v in Ioo (0 : ℝ) p, F u v = 1 - p + p * log p := by
    rw [← hI1]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos.trans hu.1, hu.2⟩
    have hrow := hF_int_row u hu01
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico
      (hrow.mono_set (Ioo_subset_Ioo_right hp_lt1.le))
      (hrow.mono_set (fun v hv ↦ ⟨hp_pos.trans_le hv.1, hv.2⟩))]
    have hzero : EqOn (F u) (fun _ ↦ 0) (Ico p 1) := fun v hv ↦ by
      dsimp only [F]
      have hu_np : X u ≤ 0 := hX_nonpos u ⟨hu.1.le, hu.2⟩
      have hv_np : X v ≤ 0 := hX_nonpos v hv
      rw [max_eq_right (by linarith), zero_rpow hd_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ico hzero, integral_zero, add_zero]
  -- Step 4: By Tonelli symmetry, `∫ u in Ioo 0 p, ∫ v in Ioo p 1, F u v = 1 - p + p * log p`.
  have hI1_swap : ∫ u in Ioo (0 : ℝ) p, ∫ v in Ioo p 1, F u v = 1 - p + p * log p := by
    have hsub1 : Ioo (0 : ℝ) p ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hp_lt1.le
    have hsub2 : Ioo p 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hp_pos.le
    rw [integral_integral_swap (hF_int_sub hsub1 hsub2)]
    have hsym : ∀ v u, F u v = F v u := fun v u ↦ by dsimp only [F]; rw [add_comm]
    simp_rw [hsym]
    exact hI1_red
  -- Step 5: Total double integral `I₀ + I₁ = 1 - q`, giving `I₀ = p - q - p * log p`.
  have htotal : ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1, F u v = 1 - q :=
    double_integral_rpow_max_invProfile hd hlam hcont hstrict hf_neg hf_pos (hf.2.1 lam hlam_mem).2
      hcont hstrict hf_neg hf_pos hf.2.1 (fun _ hx ↦ hf.fixed_point hx)
  have houter_int :
      IntegrableOn (fun u ↦ ∫ v in Ioo (0 : ℝ) 1, F u v) (Ioo (0 : ℝ) 1) volume :=
    hF_int_all.integral_prod_left
  have hI0 : ∫ u in Ioo (0 : ℝ) p, ∫ v in Ioo (0 : ℝ) 1, F u v = p - q - p * log p := by
    have hadd := setIntegral_union hdisj measurableSet_Ico
      (houter_int.mono_set (Ioo_subset_Ioo_right hp_lt1.le))
      (houter_int.mono_set (fun u hu ↦ ⟨hp_pos.trans_le hu.1, hu.2⟩))
    rw [← hsplit, htotal, setIntegral_congr_set Ioo_ae_eq_Ico.symm, hI1] at hadd
    linarith
  -- Step 6: Split `I₀` into `(0, p) × (0, p)` and `(0, p) × (p, 1)` and apply superadditivity.
  have hI0_split : ∫ u in Ioo (0 : ℝ) p, ∫ v in Ioo (0 : ℝ) 1, F u v =
      (∫ u in Ioo (0 : ℝ) p, ∫ v in Ioo (0 : ℝ) p, F u v) +
        (∫ u in Ioo (0 : ℝ) p, ∫ v in Ioo p 1, F u v) := by
    have heq_row : EqOn (fun u ↦ ∫ v in Ioo (0 : ℝ) 1, F u v)
        (fun u ↦ (∫ v in Ioo (0 : ℝ) p, F u v) +
          (∫ v in Ioo p 1, F u v)) (Ioo (0 : ℝ) p) :=
      fun u hu ↦ by
        dsimp only
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hp_lt1⟩
        have hrow := hF_int_row u hu01
        rw [hsplit, setIntegral_union hdisj measurableSet_Ico
          (hrow.mono_set (Ioo_subset_Ioo_right hp_lt1.le))
          (hrow.mono_set (fun v hv ↦ ⟨hp_pos.trans_le hv.1, hv.2⟩)),
          setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    rw [setIntegral_congr_fun measurableSet_Ioo heq_row]
    have hint_pp :=
      (hF_int_sub (Ioo_subset_Ioo_right hp_lt1.le)
        (Ioo_subset_Ioo_right hp_lt1.le)).integral_prod_left
    have hint_p1 :=
      (hF_int_sub (Ioo_subset_Ioo_right hp_lt1.le)
        (Ioo_subset_Ioo_left hp_pos.le)).integral_prod_left
    exact integral_add hint_pp hint_p1
  have hblock_low :
      2 * p * (- log p) ≤ ∫ u in Ioo (0 : ℝ) p, ∫ v in Ioo (0 : ℝ) p, F u v := by
    have hlow_inner : ∀ u ∈ Ioo (0 : ℝ) p,
        p * X u ^ d + (- log p) ≤ ∫ v in Ioo (0 : ℝ) p, F u v := fun u hu ↦ by
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hp_lt1⟩
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ X u ^ d) (Ioo (0 : ℝ) p) volume :=
        (continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
      have hsum_eq : ∫ v in Ioo (0 : ℝ) p, (X u ^ d + X v ^ d) = p * X u ^ d + (- log p) := by
        rw [integral_add hconst_int hX_pow_int, setIntegral_const, Measure.real,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hp_pos.le, smul_eq_mul, hstep1]
      rw [← hsum_eq]
      refine setIntegral_mono_on (hconst_int.add hX_pow_int)
        ((hF_int_row u hu01).mono_set (Ioo_subset_Ioo_right hp_lt1.le))
        measurableSet_Ioo fun v hv ↦ ?_
      dsimp only [F]
      have hXu := hX_nonneg u hu
      have hXv := hX_nonneg v hv
      rw [max_eq_left (add_nonneg hXu hXv)]
      exact rpow_add_ge_rpow_add_rpow hd hXu hXv
    have hconst_outer : IntegrableOn (fun _ : ℝ ↦ - log p) (Ioo (0 : ℝ) p) volume :=
      (continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    have hleft_eq : ∫ u in Ioo (0 : ℝ) p, (p * X u ^ d + (- log p)) = 2 * p * (- log p) := by
      rw [integral_add (hX_pow_int.const_mul p) hconst_outer, integral_const_mul, hstep1,
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hp_pos.le, smul_eq_mul]
      ring
    rw [← hleft_eq]
    exact setIntegral_mono_on ((hX_pow_int.const_mul p).add hconst_outer)
      (hF_int_sub (Ioo_subset_Ioo_right hp_lt1.le)
        (Ioo_subset_Ioo_right hp_lt1.le)).integral_prod_left
      measurableSet_Ioo hlow_inner
  linarith

/-- Strict lower bound `1 / 2 < f 0` for every truncated cavity solution with `d ≥ 1`, `lam > 0`.
-/
theorem half_lt_eval_zero {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    1 / 2 < f 0 := by
  have hlam_mem : lam ∈ Icc (-lam) lam := ⟨by linarith, le_rfl⟩
  have hf_pos : 0 < f lam := (exp_pos _).trans_le
    ((hf.fixed_point hlam_mem).symm ▸
      exp_neg_two_mul_rpow_le_truncatedCavityOp hd hf.aestronglyMeasurable hf.2.1 hlam_mem)
  linarith [half_add_endpoint_le_eval_zero hd hlam hf]

/-- **Right tail bound**: for every `d ≥ 1`, `lam > 0`, and `x ∈ [0, lam]`,
`f x ≤ exp (-(1 / 2) * x ^ d)`. -/
theorem isTruncatedCavitySolution_right_tail_bound {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) {x : ℝ} (hx : x ∈ Icc 0 lam) :
    f x ≤ exp (- (1 / 2) * x ^ d) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hx_mem : x ∈ Icc (-lam) lam := ⟨by linarith [hx.1], hx.2⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-lam) lam := ⟨by linarith, hlam.le⟩
  have hf0 : 1 / 2 ≤ f 0 := (half_lt_eval_zero hd hlam hf).le
  have hanti : AntitoneOn f (Icc (-lam) lam) := (hf.strictAntiOn hd).antitoneOn
  rw [hf.fixed_point hx_mem,
    truncatedCavityOp_eq_setIntegral hd hf.aestronglyMeasurable hf.2.1 hx_mem]
  refine exp_le_exp.mpr ?_
  have hsub : Icc (-x) 0 ⊆ Icc (-x) lam := Icc_subset_Icc le_rfl hlam.le
  have hsub_all : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  have hint_full : IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y) (Icc (-x) lam) volume :=
    integrableOn_truncatedCavityKernel hd hf.aestronglyMeasurable hf.2.1 hx_mem
  have hnn_full : ∀ y ∈ Icc (-x) lam, 0 ≤ d * (x + y) ^ (d - 1) * f y := fun y hy ↦
    mul_nonneg (mul_nonneg hd_pos.le (rpow_nonneg (by linarith [hy.1]) _))
      (hf.2.1 y (hsub_all hy)).1
  have hmono_set := setIntegral_mono_set hint_full
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hnn_full))
    hsub.eventuallySubset
  have hcont_l : ContinuousOn (fun y : ℝ ↦ d * (x + y) ^ (d - 1) * (1 / 2)) (Icc (-x) 0) :=
    ((continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hd))).mul continuous_const).continuousOn
  have hmono_fn : ∫ y in Icc (-x) 0, d * (x + y) ^ (d - 1) * (1 / 2) ≤
      ∫ y in Icc (-x) 0, d * (x + y) ^ (d - 1) * f y := by
    refine setIntegral_mono_on (hcont_l.integrableOn_Icc (μ := volume))
      (hint_full.mono_set hsub) measurableSet_Icc fun y hy ↦ ?_
    have hy_mem : y ∈ Icc (-lam) lam := hsub_all (hsub hy)
    exact mul_le_mul_of_nonneg_left (hf0.trans (hanti hy_mem h0_mem hy.2))
      (mul_nonneg hd_pos.le (rpow_nonneg (by linarith [hy.1]) _))
  have heval : ∫ y in Icc (-x) 0, d * (x + y) ^ (d - 1) * (1 / 2) = (1 / 2) * x ^ d := by
    simp_rw [mul_comm _ (1 / 2 : ℝ)]
    rw [integral_const_mul, setIntegral_cavityKernel_Icc hd (by linarith [hx.1]),
      add_zero, add_neg_cancel, zero_rpow hd_pos.ne', sub_zero]
  linarith

/-- **Left log-tail bound**: for every `d ≥ 1`, `lam > 0`, and `x ∈ [-lam, 0]`,
`- log (f x) ≤ 2 * exp (-(1 / 2) * (-x) ^ d)`. -/
theorem isTruncatedCavitySolution_neg_log_left_bound {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) {x : ℝ} (hx : x ∈ Icc (-lam) 0) :
    - log (f x) ≤ 2 * exp (- (1 / 2) * (-x) ^ d) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hx_mem : x ∈ Icc (-lam) lam := ⟨hx.1, hx.2.trans hlam.le⟩
  rw [hf.fixed_point hx_mem,
    truncatedCavityOp_eq_setIntegral hd hf.aestronglyMeasurable hf.2.1 hx_mem, log_exp, neg_neg]
  have hle_ax : -x ≤ lam := by linarith [hx.1]
  have hcont_dom : ContinuousOn
      (fun y : ℝ ↦ d * y ^ (d - 1) * exp (- (1 / 2) * y ^ d)) (Icc (-x) lam) :=
    ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hd))).mul
      (continuous_exp.comp (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hd_pos.le)))).continuousOn
  have hle_int : ∫ y in Icc (-x) lam, d * (x + y) ^ (d - 1) * f y ≤
      ∫ y in Icc (-x) lam, d * y ^ (d - 1) * exp (- (1 / 2) * y ^ d) := by
    refine setIntegral_mono_on
      (integrableOn_truncatedCavityKernel hd hf.aestronglyMeasurable hf.2.1 hx_mem)
      (hcont_dom.integrableOn_Icc (μ := volume)) measurableSet_Icc fun y hy ↦ ?_
    have hy0 : y ∈ Icc 0 lam := ⟨by linarith [hx.2, hy.1], hy.2⟩
    have hker : d * (x + y) ^ (d - 1) ≤ d * y ^ (d - 1) :=
      mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by linarith [hy.1]) (by linarith [hx.2]) (sub_nonneg.mpr hd)) hd_pos.le
    have hfy : f y ≤ exp (- (1 / 2) * y ^ d) :=
      isTruncatedCavitySolution_right_tail_bound hd hlam hf hy0
    have hfy_nn : 0 ≤ f y := (hf.2.1 y ⟨by linarith [hy0.1], hy0.2⟩).1
    exact mul_le_mul hker hfy hfy_nn (mul_nonneg hd_pos.le (rpow_nonneg hy0.1 _))
  have heval : ∫ y in Icc (-x) lam, d * y ^ (d - 1) * exp (- (1 / 2) * y ^ d) =
      2 * exp (- (1 / 2) * (-x) ^ d) - 2 * exp (- (1 / 2) * lam ^ d) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_ax]
    have hderiv : ∀ y ∈ uIcc (-x) lam,
        HasDerivAt (fun w : ℝ ↦ - 2 * exp (- (1 / 2) * w ^ d))
          (d * y ^ (d - 1) * exp (- (1 / 2) * y ^ d)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ w ^ d) (d * y ^ (d - 1)) y := by
        simpa only [one_mul, id_eq] using (hasDerivAt_id y).rpow_const (Or.inr hd)
      have h2 : HasDerivAt (fun w : ℝ ↦ - (1 / 2) * w ^ d) (- (1 / 2) * (d * y ^ (d - 1))) y :=
        h1.const_mul (- (1 / 2))
      have h3 := (h2.exp).const_mul (-2 : ℝ)
      convert h3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_dom.mono (by rw [uIcc_of_le hle_ax])).intervalIntegrable]
    ring
  have hexp_pos : 0 < 2 * exp (- (1 / 2) * lam ^ d) := by positivity
  linarith

/-- **Left tail bound**: for every `d ≥ 1`, `lam > 0`, and `x ∈ [-lam, 0]`,
`1 - f x ≤ 2 * exp (-(1 / 2) * (-x) ^ d)`. -/
theorem isTruncatedCavitySolution_left_tail_bound {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) {x : ℝ} (hx : x ∈ Icc (-lam) 0) :
    1 - f x ≤ 2 * exp (- (1 / 2) * (-x) ^ d) := by
  have hx_mem : x ∈ Icc (-lam) lam := ⟨hx.1, hx.2.trans hlam.le⟩
  have hfx_pos : 0 < f x := (exp_pos _).trans_le
    ((hf.fixed_point hx_mem).symm ▸
      exp_neg_two_mul_rpow_le_truncatedCavityOp hd hf.aestronglyMeasurable hf.2.1 hx_mem)
  have hlog_le : 1 - f x ≤ - log (f x) := by
    have := log_le_sub_one_of_pos hfx_pos
    linarith
  exact hlog_le.trans (isTruncatedCavitySolution_neg_log_left_bound hd hlam hf hx)

/-- The endpoint value `sol lam lam` tends to `0` as `lam → ∞`. -/
theorem isTruncatedCavitySolution_tendsto_endpoint_zero {d : ℝ} (hd : 1 ≤ d)
    {sol : ℝ → ℝ → ℝ}
    (hsol : ∀ {lam : ℝ}, 0 < lam → IsTruncatedCavitySolution d lam (sol lam)) :
    Tendsto (fun lam ↦ sol lam lam) atTop (𝓝 0) := by
  have hdom : Tendsto (fun lam : ℝ ↦ exp (- (1 / 2) * lam)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun lam : ℝ ↦ - (1 / 2) * lam) atTop atBot := by
      have h1 : Tendsto (fun lam : ℝ ↦ (1 / 2 : ℝ) * lam) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_id
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun lam ↦ by
        dsimp only [Function.comp_apply]; ring
    exact tendsto_exp_atBot.comp hmul
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact ((hsol hlam).2.1 lam ⟨by linarith, le_rfl⟩).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hpow : lam ≤ lam ^ d := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hlam hd
    exact (isTruncatedCavitySolution_right_tail_bound hd hlam_pos (hsol hlam_pos)
      ⟨hlam_pos.le, le_rfl⟩).trans (exp_le_exp.mpr (by linarith))

/-- The boundary penalty `2 * lam * sol lam lam` tends to `0` as `lam → ∞`. -/
theorem isTruncatedCavitySolution_tendsto_two_mul_endpoint_zero {d : ℝ} (hd : 1 ≤ d)
    {sol : ℝ → ℝ → ℝ}
    (hsol : ∀ {lam : ℝ}, 0 < lam → IsTruncatedCavitySolution d lam (sol lam)) :
    Tendsto (fun lam ↦ 2 * lam * sol lam lam) atTop (𝓝 0) := by
  have hdom : Tendsto (fun lam : ℝ ↦ 2 * lam * exp (- (1 / 2) * lam)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * exp (-u)) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 :
        Tendsto (fun lam : ℝ ↦ ((1 / 2) * lam) * exp (- ((1 / 2) * lam))) atTop (𝓝 0) :=
      h1.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    have h3 : Tendsto (fun lam : ℝ ↦ 4 * (((1 / 2) * lam) * exp (- ((1 / 2) * lam))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using h2.const_mul 4
    refine h3.congr fun lam ↦ by ring_nf
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (by linarith) ((hsol hlam).2.1 lam ⟨by linarith, le_rfl⟩).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hpow : lam ≤ lam ^ d := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hlam hd
    have hbound : sol lam lam ≤ exp (- (1 / 2) * lam) :=
      (isTruncatedCavitySolution_right_tail_bound hd hlam_pos (hsol hlam_pos)
        ⟨hlam_pos.le, le_rfl⟩).trans (exp_le_exp.mpr (by linarith))
    exact mul_le_mul_of_nonneg_left hbound (by linarith)

/-- Helper bound: $\int_0^L \exp(-c t^d)\,dt \le 1 + c^{-1}$ for $d \ge 1$, $c > 0$, $L > 0$. -/
private lemma setIntegral_exp_neg_mul_rpow_le {d c L : ℝ}
    (hd : 1 ≤ d) (hc : 0 < c) (hL : 0 < L) :
    ∫ t in Icc 0 L, exp (-c * t ^ d) ≤ 1 + c⁻¹ := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hcont : ContinuousOn (fun t : ℝ ↦ exp (-c * t ^ d)) (Icc 0 L) :=
    (continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hd_pos.le))).continuousOn
  by_cases hL1 : L ≤ 1
  · calc ∫ t in Icc 0 L, exp (-c * t ^ d)
        ≤ ∫ _t in Icc 0 L, (1 : ℝ) := by
          refine setIntegral_mono_on (hcont.integrableOn_Icc (μ := volume))
            (continuousOn_const.integrableOn_Icc (μ := volume)) measurableSet_Icc fun t ht ↦ ?_
          exact exp_le_one_iff.mpr (by
            have := rpow_nonneg ht.1 d; nlinarith)
      _ = L := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hL.le, smul_eq_mul, mul_one]
      _ ≤ 1 + c⁻¹ := by have := inv_pos.mpr hc; linarith
  · push Not at hL1
    have hsplit : Icc 0 L = Icc 0 1 ∪ Ioc 1 L := (Icc_union_Ioc_eq_Icc zero_le_one hL1.le).symm
    have hdisj : Disjoint (Icc (0 : ℝ) 1) (Ioc 1 L) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      ((hcont.integrableOn_Icc (μ := volume)).mono_set (Icc_subset_Icc_right hL1.le))
      ((hcont.integrableOn_Icc (μ := volume)).mono_set
        (fun t ht ↦ ⟨zero_le_one.trans ht.1.le, ht.2⟩))]
    have hpart1 : ∫ t in Icc (0 : ℝ) 1, exp (-c * t ^ d) ≤ 1 := by
      calc ∫ t in Icc (0 : ℝ) 1, exp (-c * t ^ d)
          ≤ ∫ _t in Icc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on
              ((hcont.integrableOn_Icc (μ := volume)).mono_set (Icc_subset_Icc_right hL1.le))
              (continuousOn_const.integrableOn_Icc (μ := volume)) measurableSet_Icc fun t ht ↦ ?_
            exact exp_le_one_iff.mpr (by have := rpow_nonneg ht.1 d; nlinarith)
        _ = 1 := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
    have hcont_e : ContinuousOn (fun t : ℝ ↦ exp (-c * t)) (Icc 1 L) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hpart2 : ∫ t in Ioc 1 L, exp (-c * t ^ d) ≤ c⁻¹ := by
      calc ∫ t in Ioc 1 L, exp (-c * t ^ d)
          ≤ ∫ t in Ioc 1 L, exp (-c * t) := by
            refine setIntegral_mono_on
              ((hcont.integrableOn_Icc (μ := volume)).mono_set
                (fun t ht ↦ ⟨zero_le_one.trans ht.1.le, ht.2⟩))
              ((hcont_e.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
              measurableSet_Ioc fun t ht ↦ ?_
            have hpow : t ≤ t ^ d := by
              simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht.1.le hd
            exact exp_le_exp.mpr (by nlinarith)
        _ = c⁻¹ * exp (-c * 1) - c⁻¹ * exp (-c * L) := by
            rw [← intervalIntegral.integral_of_le hL1.le]
            have hderiv : ∀ t ∈ uIcc 1 L,
                HasDerivAt (fun w : ℝ ↦ - c⁻¹ * exp (-c * w)) (exp (-c * t)) t :=
              fun t _ ↦ by
                have h1 : HasDerivAt (fun w : ℝ ↦ -c * w) (-c) t := by
                  have h0 : HasDerivAt (fun w : ℝ ↦ -c * w) (-c * 1) t :=
                    (hasDerivAt_id t).const_mul (-c)
                  simpa only [mul_one] using h0
                convert (h1.exp).const_mul (-c⁻¹) using 1
                field_simp [hc.ne']
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (hcont_e.mono (by rw [uIcc_of_le hL1.le])).intervalIntegrable]
            ring
        _ ≤ c⁻¹ := by
            have h1 : exp (-c * 1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
            have h2 : 0 < c⁻¹ * exp (-c * L) := by positivity
            have h3 : c⁻¹ * exp (-c * 1) ≤ c⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
            linarith
    linarith

/-- **Uniform entropy bound**: for every `d ≥ 1`, `lam > 0`, and truncated cavity solution `f`,
`truncatedCavityEntropy d lam f ≤ 16 * d`. -/
theorem truncatedCavityEntropy_le_uniform {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    truncatedCavityEntropy d lam f ≤ 16 * d := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  rw [truncatedCavityEntropy_apply]
  suffices h : ∫ x in Icc (-lam) lam, negMulLog (f x) ≤ 16 by nlinarith
  have hcont_f : ContinuousOn f (Icc (-lam) lam) := hf.continuousOn hd hlam.le
  have hcont_nml : ContinuousOn (fun x ↦ negMulLog (f x)) (Icc (-lam) lam) :=
    continuous_negMulLog.comp_continuousOn hcont_f
  have hint_all : IntegrableOn (fun x ↦ negMulLog (f x)) (Icc (-lam) lam) volume :=
    hcont_nml.integrableOn_Icc (μ := volume)
  have hsplit : Icc (-lam) lam = Icc (-lam) 0 ∪ Ioc 0 lam :=
    (Icc_union_Ioc_eq_Icc (by linarith) hlam.le).symm
  have hdisj : Disjoint (Icc (-lam) 0) (Ioc 0 lam) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    (hint_all.mono_set (Icc_subset_Icc_right hlam.le))
    (hint_all.mono_set (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩))]
  -- Left half `[-lam, 0]`: `negMulLog (f x) ≤ - log (f x) ≤ 2 * exp (-(1/2) * (-x)^d)`.
  have hcont_left : ContinuousOn (fun x : ℝ ↦ 2 * exp (- (1 / 2) * (-x) ^ d)) (Icc (-lam) 0) :=
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul
      (continuous_neg.rpow_const fun _ ↦ Or.inr hd_pos.le)))).continuousOn
  have hleft : ∫ x in Icc (-lam) 0, negMulLog (f x) ≤ 6 := by
    calc ∫ x in Icc (-lam) 0, negMulLog (f x)
        ≤ ∫ x in Icc (-lam) 0, 2 * exp (- (1 / 2) * (-x) ^ d) := by
          refine setIntegral_mono_on (hint_all.mono_set (Icc_subset_Icc_right hlam.le))
            (hcont_left.integrableOn_Icc (μ := volume)) measurableSet_Icc fun x hx ↦ ?_
          have hx_mem : x ∈ Icc (-lam) lam := ⟨hx.1, hx.2.trans hlam.le⟩
          have hfx := hf.2.1 x hx_mem
          have hfx_pos : 0 < f x := (exp_pos _).trans_le
            ((hf.fixed_point hx_mem).symm ▸
              exp_neg_two_mul_rpow_le_truncatedCavityOp hd hf.aestronglyMeasurable hf.2.1 hx_mem)
          have hlog_nn : 0 ≤ - log (f x) := neg_nonneg.mpr (log_nonpos hfx_pos.le hfx.2)
          calc negMulLog (f x) = f x * (- log (f x)) := by rw [negMulLog_def]; ring
            _ ≤ 1 * (- log (f x)) := mul_le_mul_of_nonneg_right hfx.2 hlog_nn
            _ = - log (f x) := one_mul _
            _ ≤ 2 * exp (- (1 / 2) * (-x) ^ d) :=
                isTruncatedCavitySolution_neg_log_left_bound hd hlam hf hx
      _ = 2 * ∫ x in Icc (-lam) 0, exp (- (1 / 2) * (-x) ^ d) := integral_const_mul 2 _
      _ = 2 * ∫ t in Icc 0 lam, exp (- (1 / 2) * t ^ d) := by
          congr 1
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_comp_neg (fun t : ℝ ↦ exp (- (1 / 2) * t ^ d)),
            neg_zero, neg_neg,
            intervalIntegral.integral_of_le hlam.le, ← integral_Icc_eq_integral_Ioc]
      _ ≤ 2 * (1 + (1 / 2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_exp_neg_mul_rpow_le hd (by norm_num) hlam) (by norm_num)
      _ = 6 := by norm_num
  -- Right half `(0, lam]`: `negMulLog (f x) ≤ 2 * √(f x) ≤ 2 * exp (-(1/4) * x^d)`.
  have hcont_right : ContinuousOn (fun x : ℝ ↦ 2 * exp (- (1 / 4) * x ^ d)) (Icc 0 lam) :=
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hd_pos.le)))).continuousOn
  have hright : ∫ x in Ioc 0 lam, negMulLog (f x) ≤ 10 := by
    calc ∫ x in Ioc 0 lam, negMulLog (f x)
        ≤ ∫ x in Ioc 0 lam, 2 * exp (- (1 / 4) * x ^ d) := by
          refine setIntegral_mono_on
            (hint_all.mono_set (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩))
            ((hcont_right.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
            measurableSet_Ioc fun x hx ↦ ?_
          have hx0 : x ∈ Icc 0 lam := ⟨hx.1.le, hx.2⟩
          have hfx := hf.2.1 x ⟨by linarith [hx.1], hx.2⟩
          calc negMulLog (f x) ≤ 2 * √(f x) := negMulLog_le_two_mul_sqrt hfx.1
            _ ≤ 2 * √(exp (- (1 / 2) * x ^ d)) :=
                mul_le_mul_of_nonneg_left
                  (sqrt_le_sqrt (isTruncatedCavitySolution_right_tail_bound hd hlam hf hx0))
                  (by norm_num)
            _ = 2 * exp (- (1 / 4) * x ^ d) := by
                rw [← exp_half]; congr 2; ring
      _ = 2 * ∫ x in Icc 0 lam, exp (- (1 / 4) * x ^ d) := by
          rw [← integral_Icc_eq_integral_Ioc, integral_const_mul]
      _ ≤ 2 * (1 + (1 / 4 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_exp_neg_mul_rpow_le hd (by norm_num) hlam) (by norm_num)
      _ = 10 := by norm_num
  linarith

end

end ProbabilityTheory
