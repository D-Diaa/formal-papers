module

public import PaperLib.Dynamics.Birkhoff.RatioErgodic.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Function

/-!
# Hopf's Ratio Ergodic Theorem, Conservative Ergodic Collapse, and Infinite-Measure Witnesses

This module proves Hopf's ratio ergodic theorem on arbitrary (not necessarily finite or
$\sigma$-finite) measure spaces, defines the canonical invariant ratio limit
`MeasureTheory.hopfRatioLimit`, deduces the ergodic collapse of Birkhoff ratios on conservative
ergodic spaces, and provides infinite-measure dissipative versus conservative separation witnesses
on $(\mathbb{Z}, \mathrm{count})$.

## Main declarations

- `MeasureTheory.hopfRatioLimit`, `MeasureTheory.MeasurePreserving.exists_hopf_ratio_limit`,
  `MeasureTheory.MeasurePreserving.hopfRatioLimit_spec`: Hopf's ratio ergodic theorem and canonical
  invariant ratio limit on arbitrary measure spaces.
- `MeasureTheory.Conservative.ae_tendsto_birkhoffRatio`,
  `MeasureTheory.Conservative.ae_tendsto_birkhoffSum_div`: conservative ergodic ratio collapse.
- `MeasureTheory.birkhoffDivergenceLocus_int_add_one_singleton_zero`,
  `MeasureTheory.not_conservative_int_add_one_count`, `MeasureTheory.conservative_int_neg_count`,
  `MeasureTheory.birkhoffDivergenceLocus_int_neg_singleton_zero`,
  `MeasureTheory.birkhoffRatio_int_neg_singleton_zero`: infinite-measure separation witnesses on
  $(\mathbb{Z}, \mathrm{count})$.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section HopfRatioErgodic

private lemma partition_floor_iUnion {Ω : Type*} (S : Set Ω) (r : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Pairwise (Disjoint on fun k : ℤ ↦ {x ∈ S | (k : ℝ) * ε ≤ r x ∧ r x < ((k : ℝ) + 1) * ε}) ∧
      (⋃ k : ℤ, {x ∈ S | (k : ℝ) * ε ≤ r x ∧ r x < ((k : ℝ) + 1) * ε}) = S := by
  refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_, ?_⟩
  · have hi : i < j + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hε).mp (hxi.2.1.trans_lt hxj.2.2)
    have hj : j < i + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hε).mp (hxj.2.1.trans_lt hxi.2.2)
    omega
  · ext x; simp only [mem_iUnion, mem_sep_iff]
    exact ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ ⟨⌊r x / ε⌋, hxS,
      (le_div_iff₀ hε).mp (Int.floor_le (r x / ε)),
      (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (r x / ε))⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurePreserving_restrict_of_invariants {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {C : Set Ω} (hC : MeasurableSet[MeasurableSpace.invariants T] C) :
    MeasurePreserving T (μ.restrict C) (μ.restrict C) := by
  refine ⟨hT.measurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hT.measurable hB, Measure.restrict_apply (hB.preimage hT.measurable),
    Measure.restrict_apply hB]
  conv_lhs => rw [← hC.2]
  rw [← preimage_inter, hT.measure_preimage (hB.inter hC.1).nullMeasurableSet]

private lemma hopf_limsup_gt_bound {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {C : Set Ω}
    (hC : MeasurableSet[MeasurableSpace.invariants T] C) (hCD : C ⊆ birkhoffDivergenceLocus T g)
    {c : ℝ} (hc : ∀ x ∈ C, (c : EReal) < limsup (fun n ↦ (birkhoffRatio T f g n x : EReal)) atTop) :
    c * ∫ x in C, g x ∂μ ≤ ∫ x in C, f x ∂μ := by
  let h : Ω → ℝ := fun x ↦ f x - c * g x
  have hsub : C ⊆ maximalExceedanceSet T h := fun x hxC ↦ by
    have hpos_ev : ∀ᶠ n in atTop, 1 ≤ n ∧ 0 < birkhoffSum T g n x :=
      (eventually_ge_atTop 1).and (tendsto_atTop.mp (hCD hxC) 1 |>.mono fun _ hn ↦ by linarith)
    obtain ⟨n, hlt, hn1, hg_pos⟩ :=
      ((frequently_lt_of_lt_limsup (by isBoundedDefault) (hc x hxC)).and_eventually hpos_ev).exists
    rw [EReal.coe_lt_coe_iff, birkhoffRatio_apply, lt_div_iff₀ hg_pos] at hlt
    have hsum : birkhoffSum T h n x = birkhoffSum T f n x - c * birkhoffSum T g n x := by
      simp [h, birkhoffSum, sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact ⟨n, hn1, by linarith⟩
  have hTC := measurePreserving_restrict_of_invariants hT hC
  have hhopf := hTC.setIntegral_maximalExceedanceSet_nonneg
    (f := h) (hf.sub (hg.const_mul c)).integrableOn
  have hr : (μ.restrict C).restrict (maximalExceedanceSet T h) = μ.restrict C := by
    rw [Measure.restrict_restrict' hC.1, inter_eq_self_of_subset_right hsub]
  rwa [hr, integral_sub hf.integrableOn (hg.const_mul c).integrableOn,
    integral_const_mul, sub_nonneg] at hhopf

private lemma hopf_liminf_lt_bound {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {C : Set Ω}
    (hC : MeasurableSet[MeasurableSpace.invariants T] C) (hCD : C ⊆ birkhoffDivergenceLocus T g)
    {d : ℝ} (hd : ∀ x ∈ C, liminf (fun n ↦ (birkhoffRatio T f g n x : EReal)) atTop < (d : EReal)) :
    ∫ x in C, f x ∂μ ≤ d * ∫ x in C, g x ∂μ := by
  have hneg : (-d) * ∫ x in C, g x ∂μ ≤ ∫ x in C, (-f) x ∂μ := by
    refine hopf_limsup_gt_bound hT hf.neg hg hC hCD fun x hxC ↦ ?_
    have h1 : (fun n : ℕ ↦ (birkhoffRatio T (-f) g n x : EReal)) =
        -(fun n : ℕ ↦ (birkhoffRatio T f g n x : EReal)) := by
      ext n; simp [birkhoffRatio_apply, birkhoffSum_neg_apply, neg_div, EReal.coe_neg]
    rw [h1, EReal.limsup_neg, EReal.coe_neg]; exact EReal.neg_lt_neg_iff.mpr (hd x hxC)
  simp only [Pi.neg_apply, integral_neg, neg_mul] at hneg; linarith

private lemma measure_eq_zero_of_setIntegral_eq_zero_of_subset_divergenceLocus
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ} (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) {C : Set Ω} (hC : MeasurableSet[MeasurableSpace.invariants T] C)
    (hCD : C ⊆ birkhoffDivergenceLocus T g) (hint : ∫ x in C, g x ∂μ = 0) : μ C = 0 := by
  have hTC := measurePreserving_restrict_of_invariants hT hC
  have hg_ae : g =ᵐ[μ.restrict C] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ hg0 x) hg.integrableOn).mp hint
  have hsum_ae : ∀ᵐ x ∂(μ.restrict C), ∀ n : ℕ, birkhoffSum T g n x = 0 :=
    ae_all_iff.mpr fun n ↦ (hTC.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hg_ae n).mono
      fun _ hx ↦ by simpa [birkhoffSum] using hx
  have hnot_div : ∀ᵐ x ∂(μ.restrict C), x ∉ birkhoffDivergenceLocus T g :=
    hsum_ae.mono fun _ hx hmem ↦ let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hmem 1;
      by linarith [hx N, hN N le_rfl]
  rw [ae_restrict_iff' hC.1] at hnot_div
  exact measure_eq_zero_iff_ae_notMem.mpr (hnot_div.mono fun _ hx hxC ↦ hx hxC (hCD hxC))

private lemma hopf_step_bounds_of_limit {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f g r : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) {C : Set Ω}
    (hC : MeasurableSet[MeasurableSpace.invariants T] C) (hCD : C ⊆ birkhoffDivergenceLocus T g)
    (hlim : ∀ x ∈ C, Tendsto (fun n ↦ birkhoffRatio T f g n x) atTop (𝓝 (r x)))
    {a b : ℝ} (ha : ∀ x ∈ C, a ≤ r x) (hb : ∀ x ∈ C, r x < b) :
    a * ∫ x in C, g x ∂μ ≤ ∫ x in C, f x ∂μ ∧ ∫ x in C, f x ∂μ ≤ b * ∫ x in C, g x ∂μ := by
  have hsup : ∀ x ∈ C, limsup (fun n ↦ (birkhoffRatio T f g n x : EReal)) atTop = (r x : EReal) :=
    fun x hxC ↦ (EReal.tendsto_coe.mpr (hlim x hxC)).limsup_eq
  have hinf : ∀ x ∈ C, liminf (fun n ↦ (birkhoffRatio T f g n x : EReal)) atTop = (r x : EReal) :=
    fun x hxC ↦ (EReal.tendsto_coe.mpr (hlim x hxC)).liminf_eq
  refine ⟨?_, hopf_liminf_lt_bound hT hf hg hC hCD fun x hxC ↦ by
    rw [hinf x hxC, EReal.coe_lt_coe_iff]; exact hb x hxC⟩
  have h_delta : ∀ δ > 0, (a - δ) * ∫ x in C, g x ∂μ ≤ ∫ x in C, f x ∂μ := fun δ hδ ↦
    hopf_limsup_gt_bound hT hf hg hC hCD fun x hxC ↦ by
      rw [hsup x hxC, EReal.coe_lt_coe_iff]; linarith [ha x hxC]
  by_contra hlt; push Not at hlt
  rcases (integral_nonneg fun x ↦ hg0 x : 0 ≤ ∫ x in C, g x ∂μ).eq_or_lt with hg_zero | hg_pos
  · have h1 := h_delta 1 zero_lt_one; rw [← hg_zero, mul_zero] at hlt h1; linarith
  · set δ : ℝ := (a * ∫ x in C, g x ∂μ - ∫ x in C, f x ∂μ) / (2 * ∫ x in C, g x ∂μ)
    have h1 := h_delta δ (div_pos (sub_pos.mpr hlt) (by positivity))
    have h2 : δ * ∫ x in C, g x ∂μ = (a * ∫ x in C, g x ∂μ - ∫ x in C, f x ∂μ) / 2 := by
      have hg_ne : ∫ x in C, g x ∂μ ≠ 0 := hg_pos.ne'; dsimp [δ]; field_simp
    linarith

private lemma measurable_invariants_of_comp_eq {T : Ω → Ω} {r : Ω → ℝ}
    (hr_meas : Measurable r) (hr_inv : r ∘ T = r) : Measurable[MeasurableSpace.invariants T] r :=
  MeasurableSpace.measurable_invariants_dom.mpr
    ⟨hr_meas, fun s _ ↦ congrArg (fun q : Ω → ℝ ↦ q ⁻¹' s) hr_inv⟩

private lemma measurableSet_invariants_inter_of_iff {T : Ω → Ω} {D S : Set Ω}
    (hD : MeasurableSet[MeasurableSpace.invariants T] D) (hS : MeasurableSet S)
    (hiff : ∀ x ∈ D, T x ∈ S ↔ x ∈ S) :
    MeasurableSet[MeasurableSpace.invariants T] (D ∩ S) := by
  refine ⟨hD.1.inter hS, ?_⟩; ext x; simp only [mem_preimage, mem_inter_iff]
  exact ⟨fun ⟨hxTD, hxTS⟩ ↦
      have hxD : x ∈ D := by change x ∈ T ⁻¹' D at hxTD; rwa [hD.2] at hxTD
      ⟨hxD, (hiff x hxD).mp hxTS⟩,
    fun ⟨hxD, hxS⟩ ↦ ⟨by change x ∈ T ⁻¹' D; rwa [hD.2], (hiff x hxD).mpr hxS⟩⟩

private lemma integrableOn_of_disjoint_iUnion_bound {h : Ω → ℝ} (hh_meas : Measurable h)
    {A : ℤ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k)) (hA_disj : Pairwise (Disjoint on A))
    (h_int : ∀ k : ℤ, IntegrableOn h (A k) μ)
    (h_summ : Summable (fun k : ℤ ↦ ∫ x in A k, |h x| ∂μ)) :
    IntegrableOn h (⋃ k : ℤ, A k) μ := by
  refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]; simp only [Real.norm_eq_abs]
  rw [Measure.restrict_iUnion hA_disj hA_meas, lintegral_sum_measure]
  simp_rw [fun k : ℤ ↦ (ofReal_integral_eq_lintegral_ofReal (h_int k).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_summ]
  exact ENNReal.ofReal_lt_top

private lemma integrable_and_setIntegral_of_good_limit {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f₀ g₀ r : Ω → ℝ}
    (hf₀_int : Integrable f₀ μ) (hg₀_meas : Measurable g₀) (hg₀_int : Integrable g₀ μ)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x) {S_good : Set Ω}
    (hS_good_inv : MeasurableSet[MeasurableSpace.invariants T] S_good)
    (hS_sub_D₀ : S_good ⊆ birkhoffDivergenceLocus T g₀)
    (hr_inv : Measurable[MeasurableSpace.invariants T] r) (hr_zero_S : ∀ x ∉ S_good, r x = 0)
    (h_conv_f₀ : ∀ x ∈ S_good, Tendsto (fun n ↦ birkhoffRatio T f₀ g₀ n x) atTop (𝓝 (r x))) :
    Integrable (fun x ↦ r x * g₀ x) μ ∧
      ∀ ⦃B : Set Ω⦄, MeasurableSet[MeasurableSpace.invariants T] B → B ⊆ S_good →
        ∫ x in B, f₀ x ∂μ = ∫ x in B, r x * g₀ x ∂μ := by
  have hr_meas_amb : Measurable r := hr_inv.mono (MeasurableSpace.invariants_le T) le_rfl
  have hr_comp : r ∘ T = r := MeasurableSpace.comp_eq_of_measurable_invariants hr_inv
  have h_part_inv : ∀ {X : Set Ω}, MeasurableSet[MeasurableSpace.invariants T] X →
      ∀ (ε : ℝ) (k : ℤ), MeasurableSet[MeasurableSpace.invariants T]
        {x ∈ X | (k : ℝ) * ε ≤ r x ∧ r x < ((k : ℝ) + 1) * ε} := fun {X} hX ε k ↦ by
    have h_set : {x ∈ X | (k : ℝ) * ε ≤ r x ∧ r x < ((k : ℝ) + 1) * ε} =
        X ∩ (r ⁻¹' Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε)) := by
      ext x; simp only [mem_sep_iff, mem_inter_iff, mem_preimage, mem_Ico]
    rw [h_set]; exact ⟨hX.1.inter (measurableSet_Ico.preimage hr_meas_amb),
      by rw [preimage_inter, hX.2, ← preimage_comp, hr_comp]⟩
  have hr_g₀_int : Integrable (fun x ↦ r x * g₀ x) μ := by
    let A1 : ℤ → Set Ω := fun k ↦ {x ∈ S_good | (k : ℝ) * 1 ≤ r x ∧ r x < ((k : ℝ) + 1) * 1}
    have h_part1 := partition_floor_iUnion S_good r zero_lt_one
    have hA1_inv := h_part_inv hS_good_inv 1
    have h_int_A1 : ∀ k : ℤ, IntegrableOn (fun x ↦ r x * g₀ x) (A1 k) μ := fun k ↦ by
      refine Integrable.mono' (hg₀_int.integrableOn.const_mul (|(k : ℝ)| + 1))
        (hr_meas_amb.mul hg₀_meas).aestronglyMeasurable
        (ae_restrict_of_forall_mem (hA1_inv k).1 fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg₀_nonneg x)]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (hg₀_nonneg x) <;>
        linarith [hx.2.1, hx.2.2, le_abs_self (k : ℝ), neg_abs_le (k : ℝ)]
    have h_bound_k : ∀ k : ℤ, ∫ x in A1 k, |r x * g₀ x| ∂μ ≤
        ∫ x in A1 k, |f₀ x| ∂μ + ∫ x in A1 k, g₀ x ∂μ := fun k ↦ by
      have hstep := hopf_step_bounds_of_limit hT hf₀_int hg₀_int hg₀_nonneg (hA1_inv k)
        (fun _ hx ↦ hS_sub_D₀ hx.1) (fun x hx ↦ h_conv_f₀ x hx.1)
        (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
      have hf_le_abs := setIntegral_mono_on hf₀_int.integrableOn hf₀_int.abs.integrableOn
        (hA1_inv k).1 fun _ _ ↦ le_abs_self _
      have hneg_f_le_abs : -∫ x in A1 k, f₀ x ∂μ ≤ ∫ x in A1 k, |f₀ x| ∂μ := by
        rw [← integral_neg]; exact setIntegral_mono_on hf₀_int.neg.integrableOn
          hf₀_int.abs.integrableOn (hA1_inv k).1 fun _ _ ↦ neg_le_abs _
      by_cases hk : 0 ≤ k
      · have h_mono :
            ∫ x in A1 k, |r x * g₀ x| ∂μ ≤ (((k : ℝ) + 1) * 1) * ∫ x in A1 k, g₀ x ∂μ := by
          rw [← integral_const_mul]; refine setIntegral_mono_on (h_int_A1 k).abs
            (hg₀_int.const_mul _).integrableOn (hA1_inv k).1 fun x hx ↦ ?_
          rw [abs_mul, abs_of_nonneg (hg₀_nonneg x),
            abs_of_nonneg ((by simp [hk] : (0 : ℝ) ≤ (k : ℝ) * 1).trans hx.2.1)]
          exact mul_le_mul_of_nonneg_right hx.2.2.le (hg₀_nonneg x)
        linarith [hstep.1]
      · have hk1 : ((k : ℝ) + 1) * 1 ≤ 0 := by rw [mul_one]; exact_mod_cast (by omega : k + 1 ≤ 0)
        have h_mono : ∫ x in A1 k, |r x * g₀ x| ∂μ ≤ (-(k : ℝ)) * ∫ x in A1 k, g₀ x ∂μ := by
          rw [← integral_const_mul]; refine setIntegral_mono_on (h_int_A1 k).abs
            (hg₀_int.const_mul _).integrableOn (hA1_inv k).1 fun x hx ↦ ?_
          rw [abs_mul, abs_of_nonneg (hg₀_nonneg x), abs_of_neg (hx.2.2.trans_le hk1)]
          exact mul_le_mul_of_nonneg_right (by linarith [hx.2.1]) (hg₀_nonneg x)
        linarith [hstep.2]
    have h_summ_f :=
      (hasSum_integral_iUnion (fun k ↦ (hA1_inv k).1) h_part1.1 hf₀_int.abs.integrableOn).summable
    have h_summ_g :=
      (hasSum_integral_iUnion (fun k ↦ (hA1_inv k).1) h_part1.1 hg₀_int.integrableOn).summable
    have h_on_S : IntegrableOn (fun x ↦ r x * g₀ x) S_good μ := by
      rw [← h_part1.2]
      exact integrableOn_of_disjoint_iUnion_bound (hr_meas_amb.mul hg₀_meas)
        (fun k ↦ (hA1_inv k).1) h_part1.1 h_int_A1
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_bound_k
          (h_summ_f.add h_summ_g))
    have h_ind : (fun x ↦ r x * g₀ x) = S_good.indicator (fun x ↦ r x * g₀ x) := by
      ext x; by_cases hx : x ∈ S_good <;> simp [hx, hr_zero_S]
    rw [h_ind]; exact (integrable_indicator_iff hS_good_inv.1).mpr h_on_S
  refine ⟨hr_g₀_int, fun B hB_inv hBS ↦ sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  rw [zero_add]
  have hBg_nonneg : 0 ≤ ∫ x in B, g₀ x ∂μ := integral_nonneg fun x ↦ hg₀_nonneg x
  set ε : ℝ := δ / (∫ x in B, g₀ x ∂μ + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  let Ak : ℤ → Set Ω := fun k ↦ {x ∈ B | (k : ℝ) * ε ≤ r x ∧ r x < ((k : ℝ) + 1) * ε}
  have h_part := partition_floor_iUnion B r hε
  have hAk_inv := h_part_inv hB_inv ε
  have h_step_k : ∀ k : ℤ,
      |∫ x in Ak k, f₀ x ∂μ - ∫ x in Ak k, r x * g₀ x ∂μ| ≤ ε * ∫ x in Ak k, g₀ x ∂μ := fun k ↦ by
    have h_f := hopf_step_bounds_of_limit hT hf₀_int hg₀_int hg₀_nonneg (hAk_inv k)
      (fun _ hx ↦ hS_sub_D₀ (hBS hx.1)) (fun x hx ↦ h_conv_f₀ x (hBS hx.1))
      (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
    have h_rg_lo : ((k : ℝ) * ε) * ∫ x in Ak k, g₀ x ∂μ ≤ ∫ x in Ak k, r x * g₀ x ∂μ := by
      rw [← integral_const_mul]; exact setIntegral_mono_on (hg₀_int.const_mul _).integrableOn
        hr_g₀_int.integrableOn (hAk_inv k).1
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.2.1 (hg₀_nonneg x)
    have h_rg_hi : ∫ x in Ak k, r x * g₀ x ∂μ ≤ (((k : ℝ) + 1) * ε) * ∫ x in Ak k, g₀ x ∂μ := by
      rw [← integral_const_mul]; exact setIntegral_mono_on hr_g₀_int.integrableOn
        (hg₀_int.const_mul _).integrableOn (hAk_inv k).1
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.2.2.le (hg₀_nonneg x)
    rw [abs_le]; constructor <;> linarith [h_f.1, h_f.2]
  have h_has_f :=
    hasSum_integral_iUnion (s := Ak) (fun k ↦ (hAk_inv k).1) h_part.1 hf₀_int.integrableOn
  have h_has_rg :=
    hasSum_integral_iUnion (s := Ak) (fun k ↦ (hAk_inv k).1) h_part.1 hr_g₀_int.integrableOn
  have h_has_g :=
    hasSum_integral_iUnion (s := Ak) (fun k ↦ (hAk_inv k).1) h_part.1 hg₀_int.integrableOn
  have h_union_eq : (⋃ k : ℤ, Ak k) = B := h_part.2
  rw [h_union_eq] at h_has_f h_has_rg h_has_g
  have h_summ_abs : Summable (fun k : ℤ ↦ ‖∫ x in Ak k, f₀ x ∂μ - ∫ x in Ak k, r x * g₀ x ∂μ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact h_step_k k) (h_has_g.summable.mul_left ε)
  calc |∫ x in B, f₀ x ∂μ - ∫ x in B, r x * g₀ x ∂μ|
      = ‖∑' k : ℤ, (∫ x in Ak k, f₀ x ∂μ - ∫ x in Ak k, r x * g₀ x ∂μ)‖ := by
        rw [← Real.norm_eq_abs, (h_has_f.sub h_has_rg).tsum_eq]
    _ ≤ ∑' k : ℤ, ‖∫ x in Ak k, f₀ x ∂μ - ∫ x in Ak k, r x * g₀ x ∂μ‖ :=
        norm_tsum_le_tsum_norm h_summ_abs
    _ ≤ ∑' k : ℤ, ε * ∫ x in Ak k, g₀ x ∂μ := Summable.tsum_le_tsum
        (fun k ↦ by rw [Real.norm_eq_abs]; exact h_step_k k)
        h_summ_abs (h_has_g.summable.mul_left ε)
    _ = ε * ∫ x in B, g₀ x ∂μ := by rw [tsum_mul_left, h_has_g.tsum_eq]
    _ ≤ δ := by dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith

private lemma construct_good_ratio_limit {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f₀ g₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ μ)
    (hg₀_meas : Measurable g₀) (hg₀_int : Integrable g₀ μ) (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    {Z_io : Set Ω} (hZ_io_inv : MeasurableSet[MeasurableSpace.invariants T] Z_io)
    (hZ_io_null : μ Z_io = 0) :
    ∃ (S_good : Set Ω) (r : Ω → ℝ),
      MeasurableSet[MeasurableSpace.invariants T] S_good ∧
      S_good ⊆ birkhoffDivergenceLocus T g₀ \ Z_io ∧
      μ (birkhoffDivergenceLocus T g₀ \ S_good) = 0 ∧
      Measurable[MeasurableSpace.invariants T] r ∧ (∀ x ∉ S_good, r x = 0) ∧
      ∀ x ∈ S_good, Tendsto (fun n ↦ birkhoffRatio T f₀ g₀ n x) atTop (𝓝 (r x)) := by
  let D₀ : Set Ω := birkhoffDivergenceLocus T g₀
  have hD₀_inv := measurableSet_invariants_birkhoffDivergenceLocus hT.measurable hg₀_meas
  have hR_meas : ∀ (h : Ω → ℝ), Measurable h → ∀ n : ℕ, Measurable (birkhoffRatio T h g₀ n) :=
    fun _ hh n ↦ measurable_birkhoffRatio hT.measurable hh hg₀_meas n
  let L_sup : Ω → EReal := fun x ↦ limsup (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop
  let L_inf : Ω → EReal := fun x ↦ liminf (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop
  let L_abs : Ω → EReal :=
    fun x ↦ limsup (fun n ↦ (birkhoffRatio T (fun y ↦ |f₀ y|) g₀ n x : EReal)) atTop
  have hL_sup_meas : Measurable L_sup :=
    Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp (hR_meas f₀ hf₀_meas n)
  have hL_inf_meas : Measurable L_inf :=
    Measurable.liminf fun n ↦ measurable_coe_real_ereal.comp (hR_meas f₀ hf₀_meas n)
  have hL_abs_meas : Measurable L_abs := Measurable.limsup fun n ↦
    measurable_coe_real_ereal.comp (hR_meas _ (continuous_abs.measurable.comp hf₀_meas) n)
  let E_pq : ℚ → ℚ → Set Ω := fun p q ↦
    if p < q then D₀ ∩ ({x | L_inf x < ((p : ℝ) : EReal)} ∩ {x | ((q : ℝ) : EReal) < L_sup x})
    else ∅
  have hE_pq_inv : ∀ p q : ℚ, MeasurableSet[MeasurableSpace.invariants T] (E_pq p q) := fun p q ↦ by
    dsimp only [E_pq]; split_ifs with hpq
    · refine measurableSet_invariants_inter_of_iff hD₀_inv
        ((measurableSet_Iio.preimage hL_inf_meas).inter (measurableSet_Ioi.preimage hL_sup_meas))
        fun x hxD ↦ ?_
      simp only [L_inf, L_sup, mem_inter_iff, Set.mem_ofPred_eq,
        ereal_liminf_birkhoffRatio_comp hxD, ereal_limsup_birkhoffRatio_comp hxD]
    · exact ⟨MeasurableSet.empty, preimage_empty⟩
  have hE_pq_null : ∀ p q : ℚ, μ (E_pq p q) = 0 := fun p q ↦ by
    by_cases hpq : p < q
    · have hsub : E_pq p q ⊆ D₀ := by simp [E_pq, hpq]
      have h_upper := hopf_liminf_lt_bound hT hf₀_int hg₀_int (hE_pq_inv p q) hsub (d := (p : ℝ))
        fun x hx ↦ by
          simp only [E_pq, hpq, ↓reduceIte, mem_inter_iff, Set.mem_ofPred_eq] at hx; exact hx.2.1
      have h_lower := hopf_limsup_gt_bound hT hf₀_int hg₀_int (hE_pq_inv p q) hsub (c := (q : ℝ))
        fun x hx ↦ by
          simp only [E_pq, hpq, ↓reduceIte, mem_inter_iff, Set.mem_ofPred_eq] at hx; exact hx.2.2
      have hpq_real : (p : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hpq
      have hg_nonneg_int : 0 ≤ ∫ x in E_pq p q, g₀ x ∂μ := integral_nonneg fun x ↦ hg₀_nonneg x
      exact measure_eq_zero_of_setIntegral_eq_zero_of_subset_divergenceLocus hT hg₀_int
        hg₀_nonneg (hE_pq_inv p q) hsub (by nlinarith)
    · simp [E_pq, hpq]
  let F_M : ℕ → Set Ω := fun M ↦ D₀ ∩ {x | (((M : ℝ) + 1 : ℝ) : EReal) < L_abs x}
  have hF_M_inv : ∀ M : ℕ, MeasurableSet[MeasurableSpace.invariants T] (F_M M) := fun M ↦
    measurableSet_invariants_inter_of_iff hD₀_inv (measurableSet_Ioi.preimage hL_abs_meas)
      fun x hxD ↦ by simp only [L_abs, Set.mem_ofPred_eq, ereal_limsup_birkhoffRatio_comp hxD]
  let F_inf : Set Ω := ⋂ M : ℕ, F_M M
  have hF_inf_inv : MeasurableSet[MeasurableSpace.invariants T] F_inf :=
    ⟨MeasurableSet.iInter fun M ↦ (hF_M_inv M).1,
      by simp only [F_inf, preimage_iInter, (hF_M_inv _).2]⟩
  have hF_inf_null : μ F_inf = 0 := by
    have hsub : F_inf ⊆ D₀ := (iInter_subset F_M 0).trans inter_subset_left
    refine measure_eq_zero_of_setIntegral_eq_zero_of_subset_divergenceLocus hT hg₀_int
      hg₀_nonneg hF_inf_inv hsub (le_antisymm ?_ (integral_nonneg fun x ↦ hg₀_nonneg x))
    by_contra hpos; push Not at hpos
    obtain ⟨M, hM⟩ := exists_nat_gt ((∫ x, |f₀ x| ∂μ) / (∫ x in F_inf, g₀ x ∂μ))
    have hFM_bound := hopf_limsup_gt_bound hT hf₀_int.abs hg₀_int (hF_M_inv M) inter_subset_left
      (c := (M : ℝ) + 1) fun _ hx ↦ hx.2
    have h_mono_g := setIntegral_mono_set hg₀_int.integrableOn
      (Eventually.of_forall fun x ↦ (hg₀_nonneg x : (0 : Ω → ℝ) x ≤ g₀ x))
      (Eventually.of_forall (iInter_subset F_M M))
    have h_mono_f := setIntegral_le_integral (s := F_M M) hf₀_int.abs
      (Eventually.of_forall fun x ↦ (abs_nonneg (f₀ x) : (0 : Ω → ℝ) x ≤ |f₀ x|))
    have hdiv_lt := (div_lt_iff₀ hpos).mp hM
    have hg_FM_nonneg : 0 ≤ ∫ x in F_M M, g₀ x ∂μ := integral_nonneg fun x ↦ hg₀_nonneg x
    nlinarith
  let E_all : Set Ω := ⋃ p : ℚ, ⋃ q : ℚ, E_pq p q
  have hE_all_inv : MeasurableSet[MeasurableSpace.invariants T] E_all :=
    ⟨MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ (hE_pq_inv p q).1,
      by simp only [E_all, preimage_iUnion, (hE_pq_inv _ _).2]⟩
  let N_tot : Set Ω := (F_inf ∪ E_all) ∪ Z_io
  have hN_tot_null := measure_union_null (measure_union_null hF_inf_null
    (measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦ hE_pq_null p q)) hZ_io_null
  let S_good : Set Ω := D₀ \ N_tot
  have hS_good_inv : MeasurableSet[MeasurableSpace.invariants T] S_good :=
    ⟨hD₀_inv.1.diff ((hF_inf_inv.1.union hE_all_inv.1).union hZ_io_inv.1), by
      have hd : T ⁻¹' D₀ = D₀ := hD₀_inv.2; have hz : T ⁻¹' Z_io = Z_io := hZ_io_inv.2
      rw [preimage_sdiff, preimage_union, preimage_union, hd, hF_inf_inv.2, hE_all_inv.2, hz]⟩
  let r : Ω → ℝ := S_good.indicator (fun x ↦ (L_sup x).toReal)
  have hr_comp : r ∘ T = r := by
    funext x; simp only [r, comp_apply]
    by_cases hx : x ∈ S_good
    · have hTx : T x ∈ S_good := by change x ∈ T ⁻¹' S_good; rwa [hS_good_inv.2]
      rw [indicator_of_mem hTx, indicator_of_mem hx]
      exact congrArg EReal.toReal (ereal_limsup_birkhoffRatio_comp hx.1)
    · have hTx : T x ∉ S_good := by change x ∉ T ⁻¹' S_good; rwa [hS_good_inv.2]
      rw [indicator_of_notMem hTx, indicator_of_notMem hx]
  refine ⟨S_good, r, hS_good_inv, fun _ ⟨hxD₀, hxN⟩ ↦ ⟨hxD₀, fun hz ↦ hxN (Or.inr hz)⟩,
    measure_mono_null (s := D₀ \ S_good) (t := N_tot)
      (fun _ ⟨hxD, hxS⟩ ↦ by by_contra hxN; exact hxS ⟨hxD, hxN⟩) hN_tot_null,
    measurable_invariants_of_comp_eq
      ((measurable_ereal_toReal.comp hL_sup_meas).indicator hS_good_inv.1) hr_comp,
    fun _ hx ↦ indicator_of_notMem hx _, fun x ⟨hxD₀, hxN⟩ ↦ ?_⟩
  obtain ⟨M, hM_not⟩ := not_forall.mp (mt mem_iInter.mpr (fun h ↦ hxN (Or.inl (Or.inl h))))
  have hxS_mem : x ∈ S_good := ⟨hxD₀, hxN⟩
  rw [show r x = (L_sup x).toReal from indicator_of_mem hxS_mem _]
  exact tendsto_birkhoffRatio_of_no_oscillation hxD₀
    (not_lt.mp fun hgt ↦ hM_not ⟨hxD₀, hgt⟩) fun p q hpq ⟨hp_lt, hq_lt⟩ ↦
    hxN (Or.inl (Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q, by
      simp only [E_pq, hpq, ↓reduceIte]; exact ⟨hxD₀, hp_lt, hq_lt⟩⟩⟩)))

/-- **Hopf's Ratio Ergodic Theorem**: on an arbitrary measure space $(\Omega, \mathcal{F}, \mu)$,
for every $\mu$-preserving self-map $T : \Omega \to \Omega$ and integrable observables
$f, g \in L^1(\mu; \mathbb{R})$ with $g \ge 0$ $\mu$-almost everywhere, there exists an
$\mathcal{I}_T$-measurable function $r : \Omega \to \mathbb{R}$ vanishing outside
`birkhoffDivergenceLocus T g` such that $R_n^T(f, g)(x) \to r(x)$ for $\mu$-almost every
$x \in D_\infty(T, g)$, $r \cdot g \in L^1(\mu)$, and
$\int_A f\,\mathrm{d}\mu = \int_A r g\,\mathrm{d}\mu$ for every $\mathcal{I}_T$-measurable
$A \subseteq D_\infty(T, g)$. -/
theorem MeasurePreserving.exists_hopf_ratio_limit {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    ∃ r : Ω → ℝ,
      Measurable[MeasurableSpace.invariants T] r ∧
      (∀ x ∉ birkhoffDivergenceLocus T g, r x = 0) ∧
      (∀ᵐ x ∂μ, x ∈ birkhoffDivergenceLocus T g →
        Tendsto (fun n ↦ birkhoffRatio T f g n x) atTop (𝓝 (r x))) ∧
      Integrable (fun x ↦ r x * g x) μ ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[MeasurableSpace.invariants T] A →
        A ⊆ birkhoffDivergenceLocus T g →
        ∫ x in A, f x ∂μ = ∫ x in A, r x * g x ∂μ := by
  let f₀ : Ω → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let g₀ : Ω → ℝ := fun x ↦ max (hg.aestronglyMeasurable.mk g x) 0
  have hg₀_meas : Measurable g₀ :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hg₀_nonneg : ∀ x, 0 ≤ g₀ x := fun _ ↦ le_max_right _ _
  have hg₀_ae : g =ᵐ[μ] g₀ := by
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk, hg0] with x hx hx0
    change g x = max (hg.aestronglyMeasurable.mk g x) 0
    change 0 ≤ g x at hx0; rw [← hx, max_eq_left hx0]
  obtain ⟨Z₀, hZ₀_sub, hZ₀_meas, hZ₀_null⟩ := exists_measurable_superset_of_null
    (measure_union_null (s := {x | f x ≠ f₀ x}) (t := {x | g x ≠ g₀ x}) hf₀_ae hg₀_ae)
  have hf_eq_Z₀ : ∀ y ∉ Z₀, f y = f₀ y := fun y hy ↦ by by_contra h; exact hy (hZ₀_sub (Or.inl h))
  have hg_eq_Z₀ : ∀ y ∉ Z₀, g y = g₀ y := fun y hy ↦ by by_contra h; exact hy (hZ₀_sub (Or.inr h))
  set Z_io : Set Ω := orbitLimsupSet T Z₀
  have hZ_io_null := measure_orbitLimsupSet_eq_zero hT.quasiMeasurePreserving hZ₀_null
  obtain ⟨S_good, r, hS_good_inv, hS_sub, hD₀_diff_null, hr_inv, hr_zero_S, h_conv⟩ :=
    construct_good_ratio_limit hT hf₀_meas (hf.congr hf₀_ae) hg₀_meas (hg.congr hg₀_ae)
      hg₀_nonneg (measurableSet_invariants_orbitLimsupSet hT.measurable hZ₀_meas) hZ_io_null
  have hS_sub_D : S_good ⊆ birkhoffDivergenceLocus T g := fun _ hxS ↦
    (mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet hg_eq_Z₀ (hS_sub hxS).2).mpr
      (hS_sub hxS).1
  have h_bad_null := measure_union_null hD₀_diff_null hZ_io_null
  have h_ae_conv : ∀ᵐ x ∂μ, x ∈ birkhoffDivergenceLocus T g →
      Tendsto (fun n ↦ birkhoffRatio T f g n x) atTop (𝓝 (r x)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h_bad_null] with x hx_not hxD
    have hxZ : x ∉ Z_io := fun hz ↦ hx_not (Or.inr hz)
    have hxD₀ := (mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet hg_eq_Z₀ hxZ).mp hxD
    have hxS : x ∈ S_good := by by_contra hns; exact hx_not (Or.inl ⟨hxD₀, hns⟩)
    exact tendsto_birkhoffRatio_congr_of_notMem_orbitLimsupSet
      (fun y hy ↦ (hf_eq_Z₀ y hy).symm) (fun y hy ↦ (hg_eq_Z₀ y hy).symm) hxZ hxD₀ (h_conv x hxS)
  obtain ⟨hr_g₀_int, h_setInt_good⟩ := integrable_and_setIntegral_of_good_limit hT
    (hf.congr hf₀_ae) hg₀_meas (hg.congr hg₀_ae) hg₀_nonneg hS_good_inv
    (fun _ hx ↦ (hS_sub hx).1) hr_inv hr_zero_S h_conv
  have hr_g_ae : (fun x ↦ r x * g₀ x) =ᵐ[μ] (fun x ↦ r x * g x) :=
    hg₀_ae.mono fun x hx ↦ by dsimp only; rw [hx]
  refine ⟨r, hr_inv, fun x hx ↦ hr_zero_S x (fun hxS ↦ hx (hS_sub_D hxS)),
    h_ae_conv, hr_g₀_int.congr hr_g_ae, fun A hA hAD ↦ ?_⟩
  have hA_diff_null : μ (A \ S_good) = 0 := measure_mono_null (fun x ⟨hxA, hxS⟩ ↦ by
    by_cases hxZ : x ∈ Z_io
    · exact Or.inr hxZ
    · exact Or.inl ⟨(mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet
        hg_eq_Z₀ hxZ).mp (hAD hxA), hxS⟩) h_bad_null
  let B : Set Ω := A ∩ S_good
  have hB_inv : MeasurableSet[MeasurableSpace.invariants T] B :=
    ⟨hA.1.inter hS_good_inv.1, by simp only [B, preimage_inter, hA.2, hS_good_inv.2]⟩
  have hAB_ae : (B : Set Ω) =ᵐ[μ] A := ae_eq_set.mpr ⟨by
      rw [show B \ A = ∅ by
        ext x; simp only [B, Set.mem_sdiff, mem_inter_iff, mem_empty_iff_false]; tauto]
      exact measure_empty,
    by
      rw [show A \ B = A \ S_good by
        ext x; simp only [B, Set.mem_sdiff, mem_inter_iff]; tauto]
      exact hA_diff_null⟩
  rw [← setIntegral_congr_set hAB_ae,
    setIntegral_congr_ae hB_inv.1 (hf₀_ae.mono fun _ hx _ ↦ hx),
    ← setIntegral_congr_set hAB_ae,
    setIntegral_congr_ae hB_inv.1 (hr_g_ae.symm.mono fun _ hx _ ↦ hx)]
  exact h_setInt_good hB_inv inter_subset_right

/-- The **Hopf ratio limit** `hopfRatioLimit μ T f g` on an arbitrary measure space: an
$\mathcal{I}_T$-measurable limit of `birkhoffRatio T f g n` on `birkhoffDivergenceLocus T g`
vanishing outside `birkhoffDivergenceLocus T g` when $T$ preserves $\mu$,
$f, g \in L^1(\mu; \mathbb{R})$, and $g \ge 0$ $\mu$-almost everywhere (and $0$ otherwise). -/
noncomputable def hopfRatioLimit (μ : Measure Ω) (T : Ω → Ω) (f g : Ω → ℝ) : Ω → ℝ := by
  classical
  exact if h : MeasurePreserving T μ μ ∧ Integrable f μ ∧ Integrable g μ ∧ (0 ≤ᵐ[μ] g) then
    (h.1.exists_hopf_ratio_limit h.2.1 h.2.2.1 h.2.2.2).choose else 0

/-- Definitional characterization of `MeasureTheory.hopfRatioLimit` under valid hypotheses. -/
lemma hopfRatioLimit_def {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    hopfRatioLimit μ T f g = (hT.exists_hopf_ratio_limit hf hg hg0).choose := by
  classical simp [hopfRatioLimit, hT, hf, hg, hg0]

/-- Combined specification for `MeasureTheory.hopfRatioLimit`. -/
theorem MeasurePreserving.hopfRatioLimit_spec {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    Measurable[MeasurableSpace.invariants T] (hopfRatioLimit μ T f g) ∧
      (∀ x ∉ birkhoffDivergenceLocus T g, hopfRatioLimit μ T f g x = 0) ∧
      (∀ᵐ x ∂μ, x ∈ birkhoffDivergenceLocus T g →
        Tendsto (fun n ↦ birkhoffRatio T f g n x) atTop (𝓝 (hopfRatioLimit μ T f g x))) ∧
      Integrable (fun x ↦ hopfRatioLimit μ T f g x * g x) μ ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[MeasurableSpace.invariants T] A →
        A ⊆ birkhoffDivergenceLocus T g →
        ∫ x in A, f x ∂μ = ∫ x in A, hopfRatioLimit μ T f g x * g x ∂μ := by
  rw [hopfRatioLimit_def hT hf hg hg0]; exact (hT.exists_hopf_ratio_limit hf hg hg0).choose_spec

/-- `hopfRatioLimit μ T f g` is measurable with respect to `MeasurableSpace.invariants T`. -/
theorem MeasurePreserving.measurable_invariants_hopfRatioLimit {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) : Measurable[MeasurableSpace.invariants T] (hopfRatioLimit μ T f g) :=
  (hT.hopfRatioLimit_spec hf hg hg0).1

/-- `hopfRatioLimit μ T f g` vanishes identically outside `birkhoffDivergenceLocus T g`. -/
theorem MeasurePreserving.hopfRatioLimit_eq_zero_of_notMem {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) {x : Ω} (hx : x ∉ birkhoffDivergenceLocus T g) :
    hopfRatioLimit μ T f g x = 0 := (hT.hopfRatioLimit_spec hf hg hg0).2.1 x hx

/-- Almost-everywhere convergence of `birkhoffRatio T f g n x` to `hopfRatioLimit μ T f g x` on
`birkhoffDivergenceLocus T g`. -/
theorem MeasurePreserving.ae_tendsto_birkhoffRatio_hopfRatioLimit {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) : ∀ᵐ x ∂μ, x ∈ birkhoffDivergenceLocus T g →
      Tendsto (fun n ↦ birkhoffRatio T f g n x) atTop (𝓝 (hopfRatioLimit μ T f g x)) :=
  (hT.hopfRatioLimit_spec hf hg hg0).2.2.1

/-- Integrability of the weighted product `x ↦ hopfRatioLimit μ T f g x * g x`. -/
theorem MeasurePreserving.integrable_hopfRatioLimit_mul {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) : Integrable (fun x ↦ hopfRatioLimit μ T f g x * g x) μ :=
  (hT.hopfRatioLimit_spec hf hg hg0).2.2.2.1

/-- Set-integral characterization of `hopfRatioLimit μ T f g` on invariant subsets of
`birkhoffDivergenceLocus T g`. -/
theorem MeasurePreserving.setIntegral_eq_setIntegral_hopfRatioLimit_mul {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.invariants T] A)
    (hAD : A ⊆ birkhoffDivergenceLocus T g) :
    ∫ x in A, f x ∂μ = ∫ x in A, hopfRatioLimit μ T f g x * g x ∂μ :=
  (hT.hopfRatioLimit_spec hf hg hg0).2.2.2.2 hA hAD

end HopfRatioErgodic

section ConservativeErgodicAndWitnesses

section Collapse
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Conservative Ergodic Ratio Theorem**: on an arbitrary measure space
$(\Omega, \mathcal{F}, \mu)$, for every conservative ergodic $\mu$-preserving self-map
$T : \Omega \to \Omega$ and integrable observables $f, g \in L^1(\mu; \mathbb{R})$ with $g \ge 0$
$\mu$-almost everywhere and $\int_\Omega g\,\mathrm{d}\mu > 0$, the Birkhoff ratios
$R_n^T(f, g)(x)$ converge $\mu$-almost everywhere to
$(\int_\Omega f\,\mathrm{d}\mu) / (\int_\Omega g\,\mathrm{d}\mu)$. -/
theorem Conservative.ae_tendsto_birkhoffRatio {T : Ω → Ω} (herg : Ergodic T μ)
    (hcons : Conservative T μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) (hg_pos : 0 < ∫ x, g x ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffRatio T f g n x) atTop
      (𝓝 ((∫ y, f y ∂μ) / (∫ y, g y ∂μ))) := by
  let hT := herg.toMeasurePreserving
  let r := hopfRatioLimit μ T f g
  have hr_inv := hT.measurable_invariants_hopfRatioLimit hf hg hg0
  have hr_amb : Measurable r := hr_inv.mono (MeasurableSpace.invariants_le T) le_rfl
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hr_amb.aestronglyMeasurable
    (EventuallyEq.of_eq (MeasurableSpace.comp_eq_of_measurable_invariants hr_inv))
  obtain ⟨A, hA_inv, hAD, hA_diff⟩ := exists_invariants_subset_birkhoffDivergenceLocus
    hT.quasiMeasurePreserving hT.measurable hg.aestronglyMeasurable.aemeasurable hg0
  have h_div_ae := hcons.ae_mem_birkhoffDivergenceLocus_of_integral_pos herg hg hg0 hg_pos
  have hA_ae_univ : (A : Set Ω) =ᵐ[μ] univ := by
    filter_upwards [h_div_ae, measure_eq_zero_iff_ae_notMem.mp hA_diff] with x hxD hx_not
    exact ⟨fun _ ↦ trivial, fun _ ↦ by by_contra hxA; exact hx_not ⟨hxD, hxA⟩⟩
  have hint_eq : ∫ y, f y ∂μ = c * ∫ y, g y ∂μ :=
    calc ∫ y, f y ∂μ = ∫ y in A, f y ∂μ := by
            rw [← setIntegral_univ, setIntegral_congr_set hA_ae_univ]
      _ = ∫ y in A, r y * g y ∂μ :=
            hT.setIntegral_eq_setIntegral_hopfRatioLimit_mul hf hg hg0 hA_inv hAD
      _ = ∫ y, r y * g y ∂μ := by rw [setIntegral_congr_set hA_ae_univ, setIntegral_univ]
      _ = ∫ y, c * g y ∂μ := integral_congr_ae (hc.mono fun _ hx ↦ by
            change r _ * g _ = c * g _; dsimp [const] at hx; rw [hx])
      _ = c * ∫ y, g y ∂μ := integral_const_mul c g
  have hc_val : c = (∫ y, f y ∂μ) / (∫ y, g y ∂μ) := by
    rw [hint_eq, mul_div_cancel_right₀ c hg_pos.ne']
  filter_upwards [hT.ae_tendsto_birkhoffRatio_hopfRatioLimit hf hg hg0, h_div_ae, hc]
    with x hconv hxD hcx
  dsimp [r, const] at hconv hcx; rw [← hc_val, ← hcx]; exact hconv hxD

/-- Unpacked quotient form of `MeasureTheory.Conservative.ae_tendsto_birkhoffRatio`:
$\lim_{n \to \infty} S_n^T f(x) / S_n^T g(x) = (\int_\Omega f\,\mathrm{d}\mu) /
(\int_\Omega g\,\mathrm{d}\mu)$ $\mu$-almost everywhere. -/
theorem Conservative.ae_tendsto_birkhoffSum_div {T : Ω → Ω} (herg : Ergodic T μ)
    (hcons : Conservative T μ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) (hg_pos : 0 < ∫ x, g x ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffSum T f n x / birkhoffSum T g n x) atTop
      (𝓝 ((∫ y, f y ∂μ) / (∫ y, g y ∂μ))) :=
  hcons.ae_tendsto_birkhoffRatio herg hf hg hg0 hg_pos

end Collapse

private lemma measurePreserving_count_of_equiv {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (e : α ≃ α) :
    MeasurePreserving (⇑e) (Measure.count : Measure α) Measure.count := by
  have he : Measurable (⇑e) := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  refine ⟨he, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply he hs, ← e.image_symm_eq_preimage]
  exact Measure.count_injective_image e.symm.injective s

private lemma iterate_int_add_one (k : ℕ) (z : ℤ) : ((fun w : ℤ ↦ w + 1)^[k]) z = z + k := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; push_cast; ring

private lemma iterate_int_neg (k : ℕ) (z : ℤ) : ((fun w : ℤ ↦ -w)^[k]) z = (-1 : ℤ) ^ k * z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; ring

/-- The unit shift $T(z) = z + 1$ on $\mathbb{Z}$ preserves counting measure. -/
theorem measurePreserving_int_add_one_count :
    MeasurePreserving (fun z : ℤ ↦ z + 1) Measure.count Measure.count :=
  measurePreserving_count_of_equiv (Equiv.addRight (1 : ℤ))

/-- The singleton indicator $\mathbf{1}_{\{0\}} : \mathbb{Z} \to \mathbb{R}$ is integrable with
respect to counting measure on $\mathbb{Z}$. -/
theorem integrable_indicator_singleton_zero_int :
    Integrable (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) Measure.count := by
  rw [integrable_indicator_iff (measurableSet_singleton (0 : ℤ)), integrableOn_singleton_iff]
  exact Or.inr (by simp)

/-- The integral of $\mathbf{1}_{\{0\}} : \mathbb{Z} \to \mathbb{R}$ against counting measure on
$\mathbb{Z}$ equals $1$. -/
theorem integral_indicator_singleton_zero_int :
    ∫ z : ℤ, ({(0 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ)) z ∂Measure.count = 1 := by
  rw [integral_indicator (measurableSet_singleton (0 : ℤ)), setIntegral_const,
    count_real_singleton (0 : ℤ), smul_eq_mul, mul_one]

/-- Under the dissipative shift $T(z) = z + 1$ on $\mathbb{Z}$ and reference observable
$g = \mathbf{1}_{\{0\}}$, `birkhoffDivergenceLocus` is empty even though
$\int_{\mathbb{Z}} g\,\mathrm{d}\mu = 1 > 0$. -/
theorem birkhoffDivergenceLocus_int_add_one_singleton_zero :
    birkhoffDivergenceLocus (fun z : ℤ ↦ z + 1)
      (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) = ∅ := by
  ext z; simp only [mem_birkhoffDivergenceLocus_iff, mem_empty_iff_false, iff_false]
  intro hdiv
  have hle : ∀ n : ℕ, birkhoffSum (fun w : ℤ ↦ w + 1)
      (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) n z ≤ 1 := fun n ↦ by
    rw [birkhoffSum]; simp_rw [iterate_int_add_one]
    by_cases hz : z ≤ 0
    · lift -z to ℕ using neg_nonneg.mpr hz with m hm
      have h_eq : ∀ k : ℕ, k ≠ m →
          ({(0 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ)) (z + (k : ℤ)) = 0 := fun k hkm ↦
        indicator_of_notMem (by rw [mem_singleton_iff]; omega) _
      by_cases hmn : m ∈ Finset.range n
      · rw [Finset.sum_eq_single m (fun k _ hk ↦ h_eq k hk) (fun h ↦ (h hmn).elim)]
        by_cases h0 : z + (m : ℤ) = 0 <;> simp [h0]
      · rw [Finset.sum_eq_zero fun k hk ↦ h_eq k (fun h ↦ hmn (h ▸ hk))]; norm_num
    · rw [Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (by rw [mem_singleton_iff]; omega) _]
      norm_num
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdiv 2; linarith [hle N, hN N le_rfl]

/-- The unit shift $T(z) = z + 1$ on $(\mathbb{Z}, \mathrm{count})$ is not conservative. -/
theorem not_conservative_int_add_one_count :
    ¬ Conservative (fun z : ℤ ↦ z + 1) Measure.count := by
  intro hcons
  let g : ℤ → ℝ := ({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)
  have hg_meas : Measurable g := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hnull := hcons.measure_pos_diff_birkhoffDivergenceLocus_eq_zero
    measurePreserving_int_add_one_count hg_meas
    (Eventually.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  rw [birkhoffDivergenceLocus_int_add_one_singleton_zero, sdiff_empty,
    Measure.count_eq_zero_iff] at hnull
  have hmem : (0 : ℤ) ∈ {z : ℤ | 0 < g z} := by simp [g]
  rw [hnull] at hmem; exact hmem

/-- The sign involution $S(z) = -z$ on $\mathbb{Z}$ preserves counting measure. -/
theorem measurePreserving_int_neg_count :
    MeasurePreserving (fun z : ℤ ↦ -z) Measure.count Measure.count :=
  measurePreserving_count_of_equiv (Equiv.neg ℤ)

/-- The sign involution $S(z) = -z$ on $(\mathbb{Z}, \mathrm{count})$ is conservative. -/
theorem conservative_int_neg_count : Conservative (fun z : ℤ ↦ -z) Measure.count := by
  refine ⟨measurePreserving_int_neg_count.quasiMeasurePreserving, fun s _ hs0 ↦ ?_⟩
  obtain ⟨z, hz⟩ := Measure.count_ne_zero_iff.mp hs0
  exact ⟨z, hz, 2, two_ne_zero, by simpa [Function.iterate_succ_apply'] using hz⟩

/-- Under the conservative involution $S(z) = -z$ on $\mathbb{Z}$ and $g = \mathbf{1}_{\{0\}}$,
the Birkhoff divergence locus equals $\{0\}$. -/
theorem birkhoffDivergenceLocus_int_neg_singleton_zero :
    birkhoffDivergenceLocus (fun z : ℤ ↦ -z)
      (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) = {0} := by
  ext z; simp only [mem_birkhoffDivergenceLocus_iff, mem_singleton_iff]
  refine ⟨fun hdiv ↦ ?_, ?_⟩
  · by_contra hz
    have hzero : ∀ n : ℕ, birkhoffSum (fun w : ℤ ↦ -w)
        (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) n z = 0 := fun n ↦ by
      rw [birkhoffSum]; simp_rw [iterate_int_neg]
      refine Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem ?_ _
      rw [mem_singleton_iff, mul_eq_zero, not_or]; exact ⟨pow_ne_zero k (by decide), hz⟩
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdiv 1; linarith [hzero N, hN N le_rfl]
  · rintro rfl
    have hfix : IsFixedPt (fun w : ℤ ↦ -w) 0 := by simp [IsFixedPt]
    have hsum : (fun n : ℕ ↦ birkhoffSum (fun w : ℤ ↦ -w)
        (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) n 0) = fun n : ℕ ↦ (n : ℝ) := by
      ext n; rw [hfix.birkhoffSum_eq]; simp
    rw [hsum]; exact tendsto_natCast_atTop_atTop

/-- Under $S(z) = -z$ and $g = \mathbf{1}_{\{0\}}$, for every $f : \mathbb{Z} \to \mathbb{R}$ and
$n \ge 1$, `birkhoffRatio (fun z ↦ -z) f g n 0 = f 0`. -/
theorem birkhoffRatio_int_neg_singleton_zero (f : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    birkhoffRatio (fun z : ℤ ↦ -z) f (({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ)) n 0 = f 0 := by
  have hfix : IsFixedPt (fun w : ℤ ↦ -w) 0 := by simp [IsFixedPt]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [birkhoffRatio_apply, hfix.birkhoffSum_eq, hfix.birkhoffSum_eq]
  simp [nsmul_eq_mul, mul_div_cancel_left₀ (f 0) hn_ne]

/-- Nontrivial positive witness for `MeasureTheory.birkhoffDivergenceLocus` on $\mathbb{Z}$. -/
theorem exists_nontrivial_mem_birkhoffDivergenceLocus :
    ∃ (T : ℤ → ℤ) (g : ℤ → ℝ) (x : ℤ), Nontrivial ℤ ∧ x ∈ birkhoffDivergenceLocus T g :=
  ⟨fun z ↦ -z, ({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ), 0, inferInstance, by
    rw [birkhoffDivergenceLocus_int_neg_singleton_zero]; exact mem_singleton 0⟩

/-- Nontrivial negative witness for `MeasureTheory.birkhoffDivergenceLocus` on $\mathbb{Z}$. -/
theorem exists_nontrivial_notMem_birkhoffDivergenceLocus :
    ∃ (T : ℤ → ℤ) (g : ℤ → ℝ) (x : ℤ), Nontrivial ℤ ∧ x ∉ birkhoffDivergenceLocus T g :=
  ⟨fun z ↦ -z, ({(0 : ℤ)} : Set ℤ).indicator fun _ ↦ (1 : ℝ), 1, inferInstance, by
    rw [birkhoffDivergenceLocus_int_neg_singleton_zero]; simp⟩

end ConservativeErgodicAndWitnesses
end MeasureTheory
