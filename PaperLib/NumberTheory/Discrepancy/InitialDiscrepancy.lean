module

public import PaperLib.NumberTheory.Discrepancy.WeightedLp

import PaperLib.NumberTheory.Discrepancy.WeightedLevShift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Initial Weighted $L_p$ Discrepancies and $L_1$-Curse Open Conjectures

Exact initial discrepancy evaluations $\mathrm{disc}_p(0, d)$ at $N = 0$ points for the weighted
star, extreme, and periodic $L_p$-discrepancies ($p \in [1, \infty]$), star-versus-periodic
minimal and inverse discrepancy comparison via the weighted Lev shift, and canonical domain `Prop`
definitions for the open $L_1$-discrepancy curse-of-dimensionality questions.

## Main declarations

* `NumberTheory.Discrepancy.initWeightedLpStarDiscrepancy_eq`,
  `NumberTheory.Discrepancy.initWeightedLpStarDiscrepancy_top_eq`:
  exact initial star $L_p$ discrepancy $(p + 1)^{-d/p}$ for finite $p > 0$ and $1$ for $p = \infty$.
* `NumberTheory.Discrepancy.initWeightedLpExtremeDiscrepancy_eq`,
  `NumberTheory.Discrepancy.initWeightedLpExtremeDiscrepancy_top_eq`:
  exact initial extreme $L_p$ discrepancy $((p + 1)(p + 2))^{-d/p}$ for finite $p > 0$ and $1$ for
  $p = \infty$.
* `NumberTheory.Discrepancy.initWeightedLpPeriodicDiscrepancy_eq`,
  `NumberTheory.Discrepancy.initWeightedLpPeriodicDiscrepancy_top_eq`:
  exact initial periodic $L_p$ discrepancy $(p + 1)^{-d/p}$ for $p \in [1, \infty)$ and $1$ for
  $p = \infty$.
* `NumberTheory.Discrepancy.minWeightedLpStarDiscrepancy_le_periodic`,
  `NumberTheory.Discrepancy.invWeightedLpStarDiscrepancy_le_periodic`:
  comparison of minimal and inverse star versus periodic discrepancies across all weight classes
  and exponents $p \in [1, \infty]$.
* `NumberTheory.Discrepancy.StarL1DiscrepancyCurseConjecture`,
  `NumberTheory.Discrepancy.ExtremeL1DiscrepancyCurseConjecture`,
  `NumberTheory.Discrepancy.PeriodicL1DiscrepancyCurseConjecture`,
  `NumberTheory.Discrepancy.periodicL1DiscrepancyCurseConjecture_of_star`:
  open conjectures on the curse of dimensionality for star, extreme, and periodic
  $L_1$-discrepancies and the conditional implication from star to periodic $L_1$-discrepancy.
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NumberTheory.Discrepancy

/-! ### 1. Initial Star and Extreme $L_p$ Discrepancies -/

private lemma measurable_unitCube_axisBox_zero_volume (d : ℕ) :
    Measurable fun t : Fin d → ℝ ↦ volume.real (axisBox 0 t) := by
  let S : Set (Fin d → ℝ) := {t | ∀ i, 0 ≤ t i}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin d, {t : Fin d → ℝ | 0 ≤ t i} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hEq : (fun t : Fin d → ℝ ↦ volume.real (axisBox 0 t)) =
      fun t ↦ if t ∈ S then ∏ i : Fin d, t i else 0 := by
    ext t; split_ifs with ht
    · exact volume_real_axisBox_zero ht
    · have hnot : ∃ i, t i < 0 := by by_contra! hall; exact ht hall
      obtain ⟨i, hi⟩ := hnot
      rw [BracketingCover.axisBox_eq_empty_iff.mpr ⟨i, hi.le⟩, measureReal_empty]
  rw [hEq]
  exact Measurable.ite hS (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i)
    measurable_const

private lemma isFiniteMeasure_unitCube_restrict (d : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩

private lemma isFiniteMeasure_orderedBoxDomain_restrict (d : ℕ) :
    IsFiniteMeasure (volume.restrict (orderedBoxDomain d)) := by
  have hsub : orderedBoxDomain d ⊆
      BracketingCover.closedUnitCube d ×ˢ BracketingCover.closedUnitCube d :=
    fun q hq ↦ ⟨(mem_orderedBoxDomain_iff.mp hq).1, (mem_orderedBoxDomain_iff.mp hq).2.1⟩
  refine ⟨lt_of_le_of_lt (Measure.restrict_apply_univ _ ▸ measure_mono hsub) ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod, BracketingCover.volume_closedUnitCube, one_mul]
  exact ENNReal.one_lt_top

private lemma eLpNorm_top_eq_one_of_unitCube_box {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf_meas : Measurable f)
    (hf_le : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1)
    (hf_near : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ S : Set α, MeasurableSet S ∧ μ S ≠ 0 ∧
      ∀ x ∈ S, 1 - ε ≤ f x) :
    (eLpNorm f ⊤ μ).toReal = 1 := by
  have hle : eLpNorm f ⊤ μ ≤ ENNReal.ofReal 1 := by
    have hb : eLpNorm f ⊤ μ ≤ (μ Set.univ) ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
      eLpNorm_le_of_ae_bound hf_meas.aestronglyMeasurable (C := 1) <| by
        filter_upwards [hf_le] with x ⟨hx0, hx1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hx0]
        exact hx1
    simpa using hb
  have hge_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ε) ≤ eLpNorm f ⊤ μ := by
    intro ε hε
    obtain ⟨S, _, hS0, hS⟩ := hf_near ε hε
    have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
      rw [eLpNorm_exponent_top hf_meas.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hex : ∃ x ∈ S, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
      by_contra! hall
      have hsub : S ⊆ {x | ¬ ‖f x‖ₑ ≤ eLpNorm f ⊤ μ} := fun x hx ↦ (hall x hx).not_ge
      have h0 : μ {x | ¬ ‖f x‖ₑ ≤ eLpNorm f ⊤ μ} = 0 := ae_iff.mp hae
      exact hS0 (le_antisymm ((measure_mono hsub).trans h0.le) zero_le)
    obtain ⟨x, hxS, hxbd⟩ := hex
    have h1ε : 1 - ε ≤ f x := hS x hxS
    have hnn : 0 ≤ 1 - ε := by linarith [hε.2]
    have hfx_nonneg : 0 ≤ f x := hnn.trans h1ε
    have hof : ENNReal.ofReal (1 - ε) ≤ ‖f x‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hfx_nonneg]
      exact ENNReal.ofReal_le_ofReal h1ε
    exact hof.trans hxbd
  have htoReal_le : (eLpNorm f ⊤ μ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have htoReal_ge : 1 ≤ (eLpNorm f ⊤ μ).toReal := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (1 / 2 : ℝ) δ
    have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) hδ, (min_le_left _ _).trans_lt (by norm_num)⟩
    have h1 : 1 - ε ≤ (eLpNorm f ⊤ μ).toReal := by
      have hne_top : eLpNorm f ⊤ μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      simpa [ENNReal.toReal_ofReal (by linarith [hε.2] : 0 ≤ 1 - ε)] using
        ENNReal.toReal_mono hne_top (hge_eps ε hε)
    linarith [min_le_right (1 / 2 : ℝ) δ]
  exact le_antisymm htoReal_le htoReal_ge

/-- Initial weighted star $L_p$ discrepancy at $N = 0$ points for finite $p > 0$:
$\mathrm{disc}_p^*(0, d) = (p + 1)^{-d/p}$. -/
theorem initWeightedLpStarDiscrepancy_eq {d : ℕ} {p : ℝ} (hp : 0 < p) :
    initWeightedDiscrepancy (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N)
      (ENNReal.ofReal p)) d = (p + 1) ^ (-(d : ℝ) / p) := by
  let μ := volume.restrict (unitCube d)
  have : IsFiniteMeasure μ := isFiniteMeasure_unitCube_restrict d
  have hm : AEStronglyMeasurable
      (fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ)
        Fin.elim0 (axisBox 0 t)) μ := by
    have hfn : (fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ)
        Fin.elim0 (axisBox 0 t)) = fun t ↦ -volume.real (axisBox 0 t) := by
      ext t; exact weightedLocalDiscrepancy_zero_points _ _ _
    rw [hfn]
    exact (measurable_unitCube_axisBox_zero_volume d).neg.aestronglyMeasurable
  have hint : Integrable (fun t : Fin d → ℝ ↦
      |weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ)
        Fin.elim0 (axisBox 0 t)| ^ p) μ := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp.le)).comp_aestronglyMeasurable hm) 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
    have hnn : 0 ≤ ∏ i : Fin d, t i :=
      Finset.prod_nonneg fun i _ ↦ (mem_unitCube.mp ht i).1
    rw [weightedLocalDiscrepancy_zero_points, abs_neg, abs_of_nonneg measureReal_nonneg,
      volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hnn p)]
    have hprod_le : ∏ i : Fin d, t i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp ht i).1)
        fun i _ ↦ (mem_unitCube.mp ht i).2.le
    exact Real.rpow_le_one hnn hprod_le hp.le
  rw [initWeightedDiscrepancy_def, weightedLpStarDiscrepancy_def,
    weightedLpDiscrepancy_eq_rpow hp _ _ hm hint]
  have hcongr : ∫ t : Fin d → ℝ,
      |weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ) Fin.elim0 (axisBox 0 t)| ^ p ∂μ =
      ∫ t in unitCube d, ∏ i : Fin d, (t i) ^ p := by
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t ht ↦ ?_
    rw [weightedLocalDiscrepancy_zero_points, abs_neg, abs_of_nonneg measureReal_nonneg,
      volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]
    exact (Real.finsetProd_rpow _ _ (fun i _ ↦ (mem_unitCube.mp ht i).1) p).symm
  have h1d : ∫ u in Set.Ico (0 : ℝ) 1, u ^ p = (p + 1)⁻¹ := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, one_div]
  rw [hcongr, unitCube_def, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_pow (fun u : ℝ ↦ u ^ p), h1d,
    ← Real.rpow_natCast, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1; simp [Fintype.card_fin]; ring

/-- Initial weighted star $L_\infty$ discrepancy at $N = 0$ points equals $1$. -/
theorem initWeightedLpStarDiscrepancy_top_eq (d : ℕ) :
    initWeightedDiscrepancy (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) ⊤) d = 1 := by
  rw [initWeightedDiscrepancy_def, weightedLpStarDiscrepancy_def, weightedLpDiscrepancy_zero_points]
  refine eLpNorm_top_eq_one_of_unitCube_box (volume.restrict (unitCube d)) _
    (measurable_unitCube_axisBox_zero_volume d) ?_ ?_
  · filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
    refine ⟨measureReal_nonneg, ?_⟩
    rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]
    exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp ht i).1)
      fun i _ ↦ (mem_unitCube.mp ht i).2.le
  · intro ε hε
    cases d with
    | zero =>
      refine ⟨Set.univ, MeasurableSet.univ, ?_, fun t _ ↦ ?_⟩
      · rw [Measure.restrict_apply_univ, volume_unitCube]; exact one_ne_zero
      · rw [volume_real_axisBox_zero (fun i ↦ Fin.elim0 i)]; simp [hε.1.le]
    | succ d' =>
      let d := d' + 1
      let δ : ℝ := 1 - (1 - ε) ^ (1 / (d : ℝ))
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.succ_pos d')
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
      have hroot_lt : (1 - ε) ^ (1 / (d : ℝ)) < 1 :=
        Real.rpow_lt_one h1ε_pos.le (by linarith [hε.1]) (by positivity)
      have hδ_pos : 0 < δ := sub_pos.mpr hroot_lt
      have hδ_lt : δ < 1 := by linarith [Real.rpow_pos_of_pos h1ε_pos (1 / (d : ℝ))]
      let S : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (1 - δ) 1
      have hS_sub : S ⊆ unitCube d := fun t ht ↦ mem_unitCube.mpr fun i ↦
        ⟨by linarith [(ht i (Set.mem_univ i)).1], (ht i (Set.mem_univ i)).2⟩
      refine ⟨S, MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo, ?_, fun t ht ↦ ?_⟩
      · rw [Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
          Set.inter_eq_left.mpr hS_sub, volume_pi_pi]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        rw [Real.volume_Ioo]; simp [hδ_pos]
      · rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp (hS_sub ht) i).1]
        have hpow : (1 - δ) ^ d = 1 - ε := by
          dsimp only [δ]
          rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h1ε_pos.le,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        have hprod_le : (1 - δ) ^ d ≤ ∏ i : Fin d, t i := by
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
              (f := fun _ ↦ 1 - δ) (g := t) (fun _ _ ↦ by linarith)
              fun i _ ↦ (ht i (Set.mem_univ i)).1.le
        linarith

private noncomputable def orderedTriangle1D : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}

private lemma measurableSet_orderedTriangle1D : MeasurableSet orderedTriangle1D := by
  have hEq : orderedTriangle1D =
      ({q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | q.1 ≤ q.2}) ∩ {q : ℝ × ℝ | q.2 ≤ 1} := by
    ext q; simp [orderedTriangle1D, and_assoc]
  rw [hEq]
  exact ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)).inter
    (measurableSet_le measurable_snd measurable_const)

private lemma setIntegral_orderedTriangle1D_rpow {p : ℝ} (hp : 0 < p) :
    ∫ q in orderedTriangle1D, (q.2 - q.1) ^ p = ((p + 1) * (p + 2))⁻¹ := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let f : ℝ × ℝ → ℝ := orderedTriangle1D.indicator fun q ↦ (q.2 - q.1) ^ p
  have hf_meas : Measurable f :=
    (((continuous_snd.sub continuous_fst).measurable.pow_const p).indicator
      measurableSet_orderedTriangle1D)
  have hf_int : Integrable f volume := by
    have hsupp : Function.support f ⊆ S := fun q hq ↦ by
      by_contra hnot
      apply hq
      have hnot_T : q ∉ orderedTriangle1D := fun hT ↦
        hnot ⟨⟨hT.1, hT.2.1.trans hT.2.2⟩, ⟨hT.1.trans hT.2.1, hT.2.2⟩⟩
      simp [f, hnot_T]
    have hvolS : volume S < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
    refine (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (IntegrableOn.of_bound hvolS hf_meas.aestronglyMeasurable 1 ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
    by_cases hT : q ∈ orderedTriangle1D
    · simp only [f, Set.indicator_of_mem hT, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hT.2.1) p)]
      exact Real.rpow_le_one (sub_nonneg.mpr hT.2.1) (by linarith [hT.1, hT.2.2]) hp.le
    · simp [f, hT]
  have hswap : ∫ q in orderedTriangle1D, (q.2 - q.1) ^ p =
      ∫ x : ℝ, ∫ y : ℝ, f (x, y) := by
    rw [← integral_indicator measurableSet_orderedTriangle1D, Measure.volume_eq_prod,
      integral_prod f (Measure.volume_eq_prod ℝ ℝ ▸ hf_int)]
  rw [hswap]
  have hinner (x : ℝ) : ∫ y : ℝ, f (x, y) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ (1 - x) ^ (p + 1) / (p + 1)) x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hcongr : (fun y : ℝ ↦ f (x, y)) = (Set.Icc x 1).indicator fun y ↦ (y - x) ^ p := by
        ext y
        have hiff : (x, y) ∈ orderedTriangle1D ↔ y ∈ Set.Icc x 1 := by
          simp [orderedTriangle1D, hx.1]
        by_cases hy : y ∈ Set.Icc x 1 <;> simp [f, hy, hiff]
      rw [hcongr, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hx.2,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ p) x, sub_self,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
    · rw [Set.indicator_of_notMem hx]
      refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
      have hnot : (x, y) ∉ orderedTriangle1D := fun hT ↦ hx ⟨hT.1, hT.2.1.trans hT.2.2⟩
      simp [f, hnot]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (p + 1)) 1,
    sub_self, sub_zero, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    show (0 : ℝ) ^ (p + 1 + 1) = 0 from Real.zero_rpow (by linarith : p + 1 + 1 ≠ 0),
    sub_zero, div_div, one_div]
  ring_nf

/-- Initial weighted extreme $L_p$ discrepancy at $N = 0$ points for finite $p > 0$:
$\mathrm{disc}_p^{\mathrm{ex}}(0, d) = ((p + 1)(p + 2))^{-d/p}$. -/
theorem initWeightedLpExtremeDiscrepancy_eq {d : ℕ} {p : ℝ} (hp : 0 < p) :
    initWeightedDiscrepancy (fun d N ↦ weightedLpExtremeDiscrepancy (d := d) (N := N)
      (ENNReal.ofReal p)) d = ((p + 1) * (p + 2)) ^ (-(d : ℝ) / p) := by
  let μ := volume.restrict (orderedBoxDomain d)
  have : IsFiniteMeasure μ := isFiniteMeasure_orderedBoxDomain_restrict d
  let volBox : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q ↦ ∏ i : Fin d, (q.2 i - q.1 i)
  have hm_vol : Measurable volBox :=
    Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply i).comp measurable_fst)
  have hm : AEStronglyMeasurable
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ)
          Fin.elim0 (axisBox q.1 q.2)) μ := by
    refine hm_vol.neg.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_orderedBoxDomain d)] with q hq
    simp only [Pi.neg_apply, volBox]
    rw [weightedLocalDiscrepancy_zero_points,
      volume_real_axisBox (mem_orderedBoxDomain_iff.mp hq).2.2]
  have hint : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      |weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ)
        Fin.elim0 (axisBox q.1 q.2)| ^ p) μ := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp.le)).comp_aestronglyMeasurable hm) 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_orderedBoxDomain d)] with q hq
    have hle := (mem_orderedBoxDomain_iff.mp hq).2.2
    have hx1 := (mem_orderedBoxDomain_iff.mp hq).1
    have hy1 := (mem_orderedBoxDomain_iff.mp hq).2.1
    have hnn : 0 ≤ ∏ i : Fin d, (q.2 i - q.1 i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)
    rw [weightedLocalDiscrepancy_zero_points, abs_neg, abs_of_nonneg measureReal_nonneg,
      volume_real_axisBox hle, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
    have hprod_le : ∏ i : Fin d, (q.2 i - q.1 i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hle i)) fun i _ ↦ by
        linarith [(BracketingCover.mem_closedUnitCube_iff.mp hx1 i).1,
          (BracketingCover.mem_closedUnitCube_iff.mp hy1 i).2]
    exact Real.rpow_le_one hnn hprod_le hp.le
  rw [initWeightedDiscrepancy_def, weightedLpExtremeDiscrepancy_def,
    weightedLpDiscrepancy_eq_rpow hp _ _ hm hint]
  have hcongr : ∫ q : (Fin d → ℝ) × (Fin d → ℝ),
      |weightedLocalDiscrepancy (Fin.elim0 : Fin 0 → Fin d → ℝ) Fin.elim0 (axisBox q.1 q.2)| ^ p
      ∂μ = ∫ q in orderedBoxDomain d, ∏ i : Fin d, (q.2 i - q.1 i) ^ p := by
    refine setIntegral_congr_fun (measurableSet_orderedBoxDomain d) fun q hq ↦ ?_
    have hle := (mem_orderedBoxDomain_iff.mp hq).2.2
    rw [weightedLocalDiscrepancy_zero_points, abs_neg, abs_of_nonneg measureReal_nonneg,
      volume_real_axisBox hle]
    exact (Real.finsetProd_rpow _ _ (fun i _ ↦ sub_nonneg.mpr (hle i)) p).symm
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have hemp : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have hemp_symm : MeasurePreserving e.symm volume volume := hemp.symm
  have himage : e.symm ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ orderedTriangle1D) =
      orderedBoxDomain d := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_orderedBoxDomain_iff, BracketingCover.mem_closedUnitCube_iff, orderedTriangle1D,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun i ↦ ⟨(h i).1, (h i).2.1.trans (h i).2.2⟩,
        fun i ↦ ⟨(h i).1.trans (h i).2.1, (h i).2.2⟩, fun i ↦ (h i).2.1⟩
    · intro ⟨hx, hy, hxy⟩ i
      exact ⟨(hx i).1, hxy i, (hy i).2⟩
  have htri_int : ∫ q in orderedBoxDomain d, ∏ i : Fin d, (q.2 i - q.1 i) ^ p =
      (∫ z in orderedTriangle1D, (z.2 - z.1) ^ p) ^ d := by
    let T_pi : Set (Fin d → ℝ × ℝ) := Set.pi Set.univ fun _ ↦ orderedTriangle1D
    have hT_meas : MeasurableSet T_pi :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_orderedTriangle1D
    have hmp_res : MeasurePreserving e.symm (volume.restrict (orderedBoxDomain d))
        (volume.restrict T_pi) := by
      rw [← himage]
      exact hemp_symm.restrict_preimage hT_meas
    have hcomp : ∫ z in T_pi, ∏ i : Fin d, ((z i).2 - (z i).1) ^ p =
        ∫ q in orderedBoxDomain d, ∏ i : Fin d, (q.2 i - q.1 i) ^ p := by
      rw [← hmp_res.integral_comp'
        (g := fun z : Fin d → ℝ × ℝ ↦ ∏ i : Fin d, ((z i).2 - (z i).1) ^ p)]
      rfl
    rw [← hcomp, show T_pi = Set.pi Set.univ fun _ : Fin d ↦ orderedTriangle1D from rfl,
      volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_pow (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ p), Fintype.card_fin]
  rw [hcongr, htri_int, setIntegral_orderedTriangle1D_rpow hp,
    ← Real.rpow_natCast, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1

/-- Initial weighted extreme $L_\infty$ discrepancy at $N = 0$ points equals $1$. -/
theorem initWeightedLpExtremeDiscrepancy_top_eq (d : ℕ) :
    initWeightedDiscrepancy (fun d N ↦ weightedLpExtremeDiscrepancy (d := d) (N := N) ⊤) d =
      1 := by
  let μ := volume.restrict (orderedBoxDomain d)
  have : IsFiniteMeasure μ := isFiniteMeasure_orderedBoxDomain_restrict d
  let volBox : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q ↦ ∏ i : Fin d, (q.2 i - q.1 i)
  have hm_vol : Measurable volBox :=
    Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply i).comp measurable_fst)
  have hae_eq : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      volume.real (axisBox q.1 q.2)) =ᵐ[μ] volBox := by
    filter_upwards [ae_restrict_mem (measurableSet_orderedBoxDomain d)] with q hq
    exact volume_real_axisBox (mem_orderedBoxDomain_iff.mp hq).2.2
  rw [initWeightedDiscrepancy_def, weightedLpExtremeDiscrepancy_def,
    weightedLpDiscrepancy_zero_points, eLpNorm_congr_ae hae_eq]
  have hord_vol : volume (orderedBoxDomain d) = (1 / 2 : ℝ≥0∞) ^ d := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
    have hemp : MeasurePreserving e volume volume :=
      volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    have himage : e.symm ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ orderedTriangle1D) =
        orderedBoxDomain d := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        mem_orderedBoxDomain_iff, BracketingCover.mem_closedUnitCube_iff, orderedTriangle1D,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.1.trans (h i).2.2⟩,
          fun i ↦ ⟨(h i).1.trans (h i).2.1, (h i).2.2⟩, fun i ↦ (h i).2.1⟩,
        fun ⟨hx, hy, hxy⟩ i ↦ ⟨(hx i).1, hxy i, (hy i).2⟩⟩
    have htri1 : volume orderedTriangle1D = (1 / 2 : ℝ≥0∞) := by
      have hreal : volume.real orderedTriangle1D = 1 / 2 := by
        let f : ℝ × ℝ → ℝ := orderedTriangle1D.indicator 1
        have hvol_real : volume.real orderedTriangle1D =
            ∫ x : ℝ, ∫ y : ℝ, f (x, y) := by
          have hf_int : Integrable f (volume.prod volume) := by
            have hsub : orderedTriangle1D ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
              fun q hq ↦ ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, ⟨hq.1.trans hq.2.1, hq.2.2⟩⟩
            have hvolS : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ⊤ := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
            have hfinT : volume orderedTriangle1D < ⊤ := (measure_mono hsub).trans_lt hvolS
            rw [← Measure.volume_eq_prod]
            exact (integrable_indicator_iff measurableSet_orderedTriangle1D).mpr
              (integrableOn_const (hs := hfinT.ne))
          rw [← integral_indicator_one measurableSet_orderedTriangle1D, Measure.volume_eq_prod,
            integral_prod f hf_int]
        rw [hvol_real]
        have hinner (x : ℝ) : ∫ y : ℝ, f (x, y) =
            (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ 1 - x) x := by
          by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hx]
            have hcongr' : (fun y ↦ f (x, y)) = (Set.Icc x 1).indicator (fun _ ↦ (1 : ℝ)) := by
              ext y
              have hiff : (x, y) ∈ orderedTriangle1D ↔ y ∈ Set.Icc x 1 := by
                simp [orderedTriangle1D, hx.1]
              by_cases hy : y ∈ Set.Icc x 1 <;> simp [f, hy, hiff]
            rw [hcongr', integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              mul_one, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
          · rw [Set.indicator_of_notMem hx]
            refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
            have hnot : (x, y) ∉ orderedTriangle1D := fun hT ↦ hx ⟨hT.1, hT.2.1.trans hT.2.2⟩
            simp [f, hnot]
        simp_rw [hinner]
        rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) 1, sub_self, sub_zero,
          integral_id]
        norm_num
      have hne_top : volume orderedTriangle1D ≠ ⊤ := by
        have hsub : orderedTriangle1D ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
          fun q hq ↦ ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, ⟨hq.1.trans hq.2.1, hq.2.2⟩⟩
        refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; simp
      rw [← ENNReal.ofReal_toReal hne_top, ← measureReal_def, hreal, one_div,
        ENNReal.ofReal_inv_of_pos zero_lt_two]
      norm_num
    rw [← himage, hemp.symm.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_orderedTriangle1D).nullMeasurableSet,
      volume_pi_pi, htri1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle : eLpNorm volBox ⊤ μ ≤ ENNReal.ofReal 1 := by
    have hb : eLpNorm volBox ⊤ μ ≤ (μ Set.univ) ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 := by
      refine eLpNorm_le_of_ae_bound hm_vol.aestronglyMeasurable (C := 1) ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedBoxDomain d)] with q hq
      have hle := (mem_orderedBoxDomain_iff.mp hq).2.2
      have hx1 := (mem_orderedBoxDomain_iff.mp hq).1
      have hy1 := (mem_orderedBoxDomain_iff.mp hq).2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hle i))]
      exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hle i)) fun i _ ↦ by
        linarith [(BracketingCover.mem_closedUnitCube_iff.mp hx1 i).1,
          (BracketingCover.mem_closedUnitCube_iff.mp hy1 i).2]
    simpa using hb
  have hge_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ε) ≤ eLpNorm volBox ⊤ μ := by
    intro ε hε
    cases d with
    | zero =>
      have hpos : μ Set.univ ≠ 0 := by
        rw [Measure.restrict_apply_univ, hord_vol]; simp
      have hae : ∀ᵐ q ∂μ, ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ := by
        rw [eLpNorm_exponent_top hm_vol.aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      obtain ⟨q, hq⟩ : ∃ q, ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ := by
        by_contra! hall
        have h0 : μ {q | ¬ ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ} = 0 := ae_iff.mp hae
        have huniv : {q | ¬ ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun q ↦ (hall q).not_ge
        rw [huniv] at h0
        exact hpos h0
      have h1ε : 1 - ε ≤ volBox q := by simp [volBox, hε.1.le]
      exact (ENNReal.ofReal_le_ofReal h1ε).trans
        (by simpa [Real.eNorm_eq_ofReal_abs, volBox] using hq)
    | succ d' =>
      let d := d' + 1
      let δ : ℝ := (1 - (1 - ε) ^ (1 / (d : ℝ))) / 2
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.succ_pos d')
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
      have hroot_lt : (1 - ε) ^ (1 / (d : ℝ)) < 1 :=
        Real.rpow_lt_one h1ε_pos.le (by linarith [hε.1]) (by positivity)
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      have hδ_half : δ < 1 / 2 := by
        dsimp only [δ]
        linarith [Real.rpow_pos_of_pos h1ε_pos (1 / (d : ℝ))]
      let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
        (Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) δ) ×ˢ
          (Set.pi Set.univ fun _ ↦ Set.Ioo (1 - δ) 1)
      have hS_meas : MeasurableSet S :=
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).prod
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      have hS_sub : S ⊆ orderedBoxDomain d := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
        refine mem_orderedBoxDomain_iff.mpr ⟨?_, ?_, fun i ↦ ?_⟩
        · exact BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
            ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2.le.trans (by linarith)⟩
        · exact BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
            ⟨by linarith [(hy i (Set.mem_univ i)).1], (hy i (Set.mem_univ i)).2.le⟩
        · linarith [(hx i (Set.mem_univ i)).2, (hy i (Set.mem_univ i)).1]
      have hS0 : μ S ≠ 0 := by
        rw [Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub, Measure.volume_eq_prod,
          Measure.prod_prod, volume_pi_pi, volume_pi_pi]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) <;> rw [Real.volume_Ioo] <;> simp [hδ_pos]
      have hae : ∀ᵐ q ∂μ, ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ := by
        rw [eLpNorm_exponent_top hm_vol.aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      obtain ⟨q, hqS, hqbd⟩ : ∃ q ∈ S, ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ := by
        by_contra! hall
        have hsub : S ⊆ {q | ¬ ‖volBox q‖ₑ ≤ eLpNorm volBox ⊤ μ} := fun q hq ↦ (hall q hq).not_ge
        exact hS0 (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) zero_le)
      have hbd_val : 1 - ε ≤ volBox q := by
        have hpow : (1 - 2 * δ) ^ d = 1 - ε := by
          dsimp only [δ]
          rw [show 1 - 2 * ((1 - (1 - ε) ^ (1 / (d : ℝ))) / 2) = (1 - ε) ^ (1 / (d : ℝ)) by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul h1ε_pos.le,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        have hle_prod : (1 - 2 * δ) ^ d ≤ volBox q := by
          have hnn : 0 ≤ 1 - 2 * δ := by
            dsimp only [δ]
            linarith [h1ε_pos, Real.rpow_nonneg h1ε_pos.le (1 / (d : ℝ))]
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
              (f := fun _ ↦ 1 - 2 * δ) (g := fun i ↦ q.2 i - q.1 i) (fun _ _ ↦ hnn)
              fun i _ ↦ by linarith [(hqS.1 i (Set.mem_univ i)).2, (hqS.2 i (Set.mem_univ i)).1]
        linarith
      have hof : ENNReal.ofReal (1 - ε) ≤ ‖volBox q‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ((sub_nonneg.mpr hε.2.le).trans hbd_val)]
        exact ENNReal.ofReal_le_ofReal hbd_val
      exact hof.trans hqbd
  have htoReal_le : (eLpNorm volBox ⊤ μ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have htoReal_ge : 1 ≤ (eLpNorm volBox ⊤ μ).toReal := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (1 / 2 : ℝ) δ
    have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) hδ, (min_le_left _ _).trans_lt (by norm_num)⟩
    have h1 : 1 - ε ≤ (eLpNorm volBox ⊤ μ).toReal := by
      have hne_top : eLpNorm volBox ⊤ μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      simpa [ENNReal.toReal_ofReal (by linarith [hε.2] : 0 ≤ 1 - ε)] using
        ENNReal.toReal_mono hne_top (hge_eps ε hε)
    linarith [min_le_right (1 / 2 : ℝ) δ]
  exact le_antisymm htoReal_le htoReal_ge

/-! ### 2. Initial Periodic $L_p$ Discrepancy and Star-vs-Periodic Domination -/

/-- Initial weighted periodic $L_p$ discrepancy at $N = 0$ points for $p \in [1, \infty)$ equals
the initial star $L_p$ discrepancy $(p + 1)^{-d/p}$. -/
theorem initWeightedLpPeriodicDiscrepancy_eq {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    initWeightedDiscrepancy (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N)
      (ENNReal.ofReal p)) d = (p + 1) ^ (-(d : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have hshift := weightedLpPeriodicDiscrepancy_rpow_eq_integral_geomShift
    (d := d) (N := 0) (P := Fin.elim0) (fun k ↦ Fin.elim0 k) Fin.elim0 hp
  have heq : ∀ δ : Fin d → ℝ,
      weightedLpStarDiscrepancy (ENNReal.ofReal p) (geomShift Fin.elim0 δ) Fin.elim0 =
        (p + 1) ^ (-(d : ℝ) / p) := fun δ ↦ by
    rw [Subsingleton.elim (geomShift (Fin.elim0 : Fin 0 → Fin d → ℝ) δ) Fin.elim0,
      ← initWeightedDiscrepancy_def (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N)
        (ENNReal.ofReal p)) d]
    exact initWeightedLpStarDiscrepancy_eq hp0
  have hint_const : ∫ δ in unitCube d,
      (weightedLpStarDiscrepancy (ENNReal.ofReal p) (geomShift Fin.elim0 δ) Fin.elim0) ^ p =
      ((p + 1) ^ (-(d : ℝ) / p)) ^ p := by
    simp_rw [heq]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_unitCube, ENNReal.toReal_one,
      one_mul]
  rw [hint_const] at hshift
  rw [initWeightedDiscrepancy_def]
  have h1 := Real.rpow_left_inj
    (weightedLpPeriodicDiscrepancy_nonneg (d := d) (N := 0) (ENNReal.ofReal p) Fin.elim0 Fin.elim0)
    (by positivity : (0 : ℝ) ≤ (p + 1) ^ (-(d : ℝ) / p)) hp0.ne'
  exact h1.mp hshift

/-- Initial weighted periodic $L_\infty$ discrepancy at $N = 0$ points equals $1$. -/
theorem initWeightedLpPeriodicDiscrepancy_top_eq (d : ℕ) :
    initWeightedDiscrepancy (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) ⊤) d =
      1 := by
  obtain ⟨δ, _, hδ⟩ := exists_geomShift_weightedLpStarDiscrepancy_le_periodic
    (d := d) (N := 0) (P := Fin.elim0) (fun k ↦ Fin.elim0 k) Fin.elim0 (p := ⊤) le_top
  rw [Subsingleton.elim (geomShift (Fin.elim0 : Fin 0 → Fin d → ℝ) δ) Fin.elim0] at hδ
  have hstar : weightedLpStarDiscrepancy (d := d) ⊤ Fin.elim0 Fin.elim0 = 1 := by
    rw [← initWeightedDiscrepancy_def (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) ⊤) d]
    exact initWeightedLpStarDiscrepancy_top_eq d
  have hge : 1 ≤ initWeightedDiscrepancy
      (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) ⊤) d := by
    rw [initWeightedDiscrepancy_def]
    exact hstar ▸ hδ
  have hle : initWeightedDiscrepancy
      (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) ⊤) d ≤ 1 := by
    let μ := volume.restrict (unitCube d)
    have : IsFiniteMeasure μ := isFiniteMeasure_unitCube_restrict d
    have hprod : (μ.prod μ) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, volume_unitCube,
        mul_one]
    have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d :=
      (Measure.ae_prod_iff_ae_ae
        (((measurableSet_unitCube d).preimage measurable_fst).inter
          ((measurableSet_unitCube d).preimage measurable_snd))).mpr
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
          (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)
    have hm : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        volume.real (weightedPeriodicBox q.1 q.2)) (μ.prod μ) := by
      let len : ℝ × ℝ → ℝ := fun q ↦ if q.1 ≤ q.2 then q.2 - q.1 else 1 - (q.1 - q.2)
      have hlen : Measurable len := Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (measurable_snd.sub measurable_fst)
        (measurable_const.sub (measurable_fst.sub measurable_snd))
      have hm_prod : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
          ∏ i : Fin d, len (q.1 i, q.2 i) :=
        Finset.measurable_prod _ fun i _ ↦
          hlen.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
      refine hm_prod.aestronglyMeasurable.congr (hmem.mono fun q ⟨hx, hy⟩ ↦ ?_)
      symm
      exact volume_real_weightedPeriodicBox
        (BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
          ⟨(mem_unitCube.mp hx i).1, (mem_unitCube.mp hx i).2.le⟩)
        (BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
          ⟨(mem_unitCube.mp hy i).1, (mem_unitCube.mp hy i).2.le⟩)
    have hb : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        volume.real (weightedPeriodicBox q.1 q.2)) ⊤ (μ.prod μ) ≤ ENNReal.ofReal 1 := by
      have hb0 : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
          volume.real (weightedPeriodicBox q.1 q.2)) ⊤ (μ.prod μ) ≤
          ((μ.prod μ) Set.univ) ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
        eLpNorm_le_of_ae_bound hm (C := 1) <| by
          filter_upwards [hmem] with q ⟨hx, hy⟩
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, volume_real_weightedPeriodicBox
            (BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
              ⟨(mem_unitCube.mp hx i).1, (mem_unitCube.mp hx i).2.le⟩)
            (BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
              ⟨(mem_unitCube.mp hy i).1, (mem_unitCube.mp hy i).2.le⟩)]
          refine Finset.prod_le_one₀ ?_ ?_ <;> intro i _ <;>
            [have h1 := mem_unitCube.mp hx i; have h1 := mem_unitCube.mp hx i] <;>
            [have h2 := mem_unitCube.mp hy i; have h2 := mem_unitCube.mp hy i] <;>
            split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]
      simpa [hprod] using hb0
    rw [initWeightedDiscrepancy_def, weightedLpPeriodicDiscrepancy_def,
      weightedLpDiscrepancy_zero_points]
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  exact le_antisymm hle hge

/-- For every weight constraint `w`, exponent `p ≥ 1`, dimension `d`, and sample size `N`, the
minimal weighted star $L_p$ discrepancy is bounded above by the minimal weighted periodic $L_p$
discrepancy. -/
theorem minWeightedLpStarDiscrepancy_le_periodic {d N : ℕ} (w : WeightConstraint)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    minWeightedDiscrepancy w (fun N ↦ weightedLpStarDiscrepancy (d := d) (N := N) p) N ≤
      minWeightedDiscrepancy w (fun N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) p) N := by
  rw [minWeightedDiscrepancy_def (D := fun N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) p)]
  refine le_csInf ?_ ?_
  · refine ⟨_, fun _ ↦ 0, fun _ ↦ mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩,
      qmcWeights N, ?_, rfl⟩
    cases w <;> simp [inv_nonneg]
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    obtain ⟨δ, _, hδ⟩ := exists_geomShift_weightedLpStarDiscrepancy_le_periodic hP A hp
    exact (minWeightedDiscrepancy_le (fun _ _ _ ↦ weightedLpStarDiscrepancy_nonneg _ _ _)
      (fun k ↦ geomShift_mem_unitCube P δ k) hA).trans hδ

/-- For every weight constraint `w`, exponent `p ∈ [1, ∞]`, error tolerance `ε : ℝ`, and
dimension `d : ℕ`, the inverse weighted star $L_p$ discrepancy is at most the inverse weighted
periodic $L_p$ discrepancy. -/
theorem invWeightedLpStarDiscrepancy_le_periodic (w : WeightConstraint) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ε : ℝ) (d : ℕ) :
    invWeightedDiscrepancy w (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) p) ε d ≤
      invWeightedDiscrepancy w (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) p)
        ε d := by
  have hinit : initWeightedDiscrepancy
      (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) p) d =
      initWeightedDiscrepancy
      (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) p) d := by
    by_cases htop : p = ⊤
    · subst htop
      rw [initWeightedLpPeriodicDiscrepancy_top_eq, initWeightedLpStarDiscrepancy_top_eq]
    · have hp_pos : 0 < p.toReal := by
        have : 1 ≤ p.toReal := by
          rw [show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
          exact ENNReal.toReal_mono htop hp
        linarith
      have h1 : 1 ≤ p.toReal := by
        rw [show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
        exact ENNReal.toReal_mono htop hp
      have heq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
      rw [← heq, initWeightedLpPeriodicDiscrepancy_eq h1, initWeightedLpStarDiscrepancy_eq hp_pos]
  rw [invWeightedDiscrepancy_def (D := fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) p)]
  refine le_sInf fun _ ⟨N, hN, hm, hmin⟩ ↦ hm ▸ invWeightedDiscrepancy_le hN ?_
  rw [← hinit]
  exact (minWeightedLpStarDiscrepancy_le_periodic w hp).trans hmin

/-! ### 3. Open Conjectures for $L_1$-Discrepancy -/

/-- **Open Question (Star $L_1$ Discrepancy Curse Conjecture)**:
the weighted star $L_1$ discrepancy under weight constraint `w` suffers from the curse of
dimensionality (Novak--Pillichshammer 2026). -/
def StarL1DiscrepancyCurseConjecture (w : WeightConstraint) : Prop :=
  SuffersCurseOfDimensionality w
    (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞))

theorem starL1DiscrepancyCurseConjecture_def (w : WeightConstraint) :
    StarL1DiscrepancyCurseConjecture w =
      SuffersCurseOfDimensionality w
        (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞)) := by rfl

@[simp]
theorem starL1DiscrepancyCurseConjecture_iff (w : WeightConstraint) :
    StarL1DiscrepancyCurseConjecture w ↔
      SuffersCurseOfDimensionality w
        (fun d N ↦ weightedLpStarDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞)) := by rfl

/-- **Open Question (Extreme $L_1$ Discrepancy Curse Conjecture)**:
the weighted extreme $L_1$ discrepancy under weight constraint `w` suffers from the curse of
dimensionality (Novak--Pillichshammer 2026). -/
def ExtremeL1DiscrepancyCurseConjecture (w : WeightConstraint) : Prop :=
  SuffersCurseOfDimensionality w
    (fun d N ↦ weightedLpExtremeDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞))

theorem extremeL1DiscrepancyCurseConjecture_def (w : WeightConstraint) :
    ExtremeL1DiscrepancyCurseConjecture w =
      SuffersCurseOfDimensionality w
        (fun d N ↦ weightedLpExtremeDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞)) := by rfl

@[simp]
theorem extremeL1DiscrepancyCurseConjecture_iff (w : WeightConstraint) :
    ExtremeL1DiscrepancyCurseConjecture w ↔
      SuffersCurseOfDimensionality w
        (fun d N ↦ weightedLpExtremeDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞)) := by rfl

/-- **Open Question (Periodic $L_1$ Discrepancy Curse Conjecture)**:
the weighted periodic $L_1$ discrepancy under weight constraint `w` suffers from the curse of
dimensionality (Novak--Pillichshammer 2026). -/
def PeriodicL1DiscrepancyCurseConjecture (w : WeightConstraint) : Prop :=
  SuffersCurseOfDimensionality w
    (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞))

theorem periodicL1DiscrepancyCurseConjecture_def (w : WeightConstraint) :
    PeriodicL1DiscrepancyCurseConjecture w =
      SuffersCurseOfDimensionality w
        (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞)) := by rfl

@[simp]
theorem periodicL1DiscrepancyCurseConjecture_iff (w : WeightConstraint) :
    PeriodicL1DiscrepancyCurseConjecture w ↔
      SuffersCurseOfDimensionality w
        (fun d N ↦ weightedLpPeriodicDiscrepancy (d := d) (N := N) (1 : ℝ≥0∞)) := by rfl

/-- Conditional implication: if the star $L_1$ discrepancy suffers from the curse of
dimensionality under weight constraint `w`, then so does the periodic $L_1$ discrepancy under
`w`. -/
theorem periodicL1DiscrepancyCurseConjecture_of_star {w : WeightConstraint}
    (h : StarL1DiscrepancyCurseConjecture w) : PeriodicL1DiscrepancyCurseConjecture w := by
  rw [starL1DiscrepancyCurseConjecture_iff, suffersCurseOfDimensionality_iff] at h
  rw [periodicL1DiscrepancyCurseConjecture_iff, suffersCurseOfDimensionality_iff]
  rcases h with ⟨ε, hε, C, hC, hinf⟩
  refine ⟨ε, hε, C, hC, hinf.mono fun d hd ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hd ⊢
  exact hd.trans (by exact_mod_cast invWeightedLpStarDiscrepancy_le_periodic w le_rfl ε d)

end NumberTheory.Discrepancy
