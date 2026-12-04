module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Dyadic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Logarithmic $A_\infty$ Constant and Weighted BMO Oscillation of $\log w$

This module proves the ball-wise and global logarithmic $A_\infty$ estimates in terms of the
Fujii–Wilson constant, local `L¹(w dx)` integrability of `log w`, and weighted $\mathrm{BMO}$
oscillation bounds for $\log w$ on `(ι → ℝ)` with Lebesgue measure.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section LogAinftyAndWeightedBMO

variable {ι : Type*} [Fintype ι]

private lemma ofReal_max_zero_log_div_eq_lintegral {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ENNReal.ofReal (max 0 (Real.log (b / a))) =
      ∫⁻ t in Ioi a, (ENNReal.ofReal t)⁻¹ * (if ENNReal.ofReal t < ENNReal.ofReal b then 1 else 0)
        ∂volume := by
  rcases le_or_gt b a with hba | hab
  · have hlog : Real.log (b / a) ≤ 0 := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · exact Real.log_nonpos (div_nonneg hb ha.le) ((div_le_one ha).mpr hba)
    rw [max_eq_left hlog, ENNReal.ofReal_zero]
    symm
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
    have hnot : ¬ (ENNReal.ofReal t < ENNReal.ofReal b) := by
      rw [not_lt]; exact ENNReal.ofReal_le_ofReal (hba.trans (le_of_lt ht))
    simp [hnot]
  · have hpos_b : 0 < b := ha.trans hab
    have hlog : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab.le)
    rw [max_eq_right hlog]
    have hIoo : ∫⁻ t in Ioi a,
          (ENNReal.ofReal t)⁻¹ * (if ENNReal.ofReal t < ENNReal.ofReal b then 1 else 0) ∂volume =
        ∫⁻ t in Ioo a b, ENNReal.ofReal t⁻¹ ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases hta : a < t
      · have ht0 : 0 < t := ha.trans hta
        have hiff : ENNReal.ofReal t < ENNReal.ofReal b ↔ t < b :=
          ENNReal.ofReal_lt_ofReal_iff hpos_b
        rw [indicator_of_mem hta, ← ENNReal.ofReal_inv_of_pos ht0]
        by_cases htb : t < b
        · simp [hiff.mpr htb, hta, htb]
        · simp [mt hiff.mp htb, htb]
      · have hnot : t ∉ Ioo a b := fun h ↦ hta h.1
        simp [hta, hnot]
    rw [hIoo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc a b) volume :=
      (ContinuousOn.integrableOn_Icc (f := fun t : ℝ ↦ t⁻¹)
        (continuousOn_inv₀.mono fun t ht h0 ↦ by
          rw [Set.mem_singleton_iff] at h0; linarith [ht.1, h0])).mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ inv_nonneg.mpr (ha.le.trans ht.1.le)),
      ← intervalIntegral.integral_of_le hab.le, integral_inv (fun h0 ↦ by
        rw [Set.uIcc_of_le hab.le] at h0; linarith [h0.1])]

private lemma lintegral_Ioi_lt_eq_sub {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (M : α → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) {s : Set α} (hs : MeasurableSet s)
    (hM_ge : ∀ y ∈ s, ENNReal.ofReal a ≤ M y) (hM : Measurable M) :
    ∫⁻ t in Ioi a, μ {y ∈ s | ENNReal.ofReal t < M y} ∂volume =
      ∫⁻ y in s, (M y - ENNReal.ofReal a) ∂μ := by
  let F : α × ℝ → ℝ≥0∞ := fun p ↦ if ENNReal.ofReal p.2 < M p.1 then 1 else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hM.comp measurable_fst)) measurable_const measurable_const
  calc ∫⁻ t in Ioi a, μ {y ∈ s | ENNReal.ofReal t < M y} ∂volume
    _ = ∫⁻ t in Ioi a, ∫⁻ y in s, F (y, t) ∂μ ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have hm : MeasurableSet {y | ENNReal.ofReal t < M y} :=
          measurableSet_lt measurable_const hM
        rw [show {y ∈ s | ENNReal.ofReal t < M y} = {y | ENNReal.ofReal t < M y} ∩ s from
            Set.inter_comm s {y | ENNReal.ofReal t < M y},
          ← Measure.restrict_apply' hs, ← setLIntegral_one, ← lintegral_indicator hm]
        exact setLIntegral_congr_fun hs fun y _ ↦
          by by_cases h : ENNReal.ofReal t < M y <;> simp [F, h]
    _ = ∫⁻ y in s, ∫⁻ t in Ioi a, F (y, t) ∂volume ∂μ :=
        (lintegral_lintegral_swap hF.aemeasurable).symm
    _ = ∫⁻ y in s, (M y - ENNReal.ofReal a) ∂μ := by
        refine setLIntegral_congr_fun hs fun y hy ↦ ?_
        have hM_ge_y := hM_ge y hy
        rcases eq_or_ne (M y) ∞ with htop | hfin
        · have h1 : ∫⁻ t in Ioi a, F (y, t) ∂volume = ∫⁻ _ in Ioi a, (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [F, htop]
          rw [h1, setLIntegral_one, Real.volume_Ioi, htop, ENNReal.top_sub ENNReal.ofReal_ne_top]
        · have hset : {t : ℝ | ENNReal.ofReal t < M y} ∩ Ioi a = Ioo a (M y).toReal := by
            ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
            refine ⟨fun ⟨htM, hta⟩ ↦ ⟨hta, (ENNReal.ofReal_lt_iff_lt_toReal (ha.trans hta.le)
                hfin).mp htM⟩,
              fun ⟨hta, htM⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal (ha.trans hta.le) hfin).mpr htM,
                hta⟩⟩
          have h1 : ∫⁻ t in Ioi a, F (y, t) ∂volume =
              volume ({t : ℝ | ENNReal.ofReal t < M y} ∩ Ioi a) := by
            rw [← setLIntegral_one, ← lintegral_indicator measurableSet_Ioi,
              ← lintegral_indicator ((measurableSet_lt ENNReal.measurable_ofReal
                measurable_const).inter measurableSet_Ioi)]
            refine lintegral_congr fun t ↦ ?_
            by_cases hta : a < t <;> by_cases htM : ENNReal.ofReal t < M y <;>
              simp [F, hta, htM]
          rw [h1, hset, Real.volume_Ioo, ENNReal.ofReal_sub _ ha,
            ENNReal.ofReal_toReal hfin]

/-- Ball-wise logarithmic $A_\infty$ inequality on `ball c r` (`0 < r`) in `(ι → ℝ)`:
`∫_B log⁺(w / w_B) w dx ≤ 2^n * (fujiiWilsonTerm volume c r w - 1) * w(B)`. -/
theorem setLIntegral_log_pos_div_le_fujiiWilsonTerm_sub_one {w : (ι → ℝ) → ℝ≥0∞}
    (hw : AEMeasurable w volume) (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hwB_pos : 0 < (volume.withDensity w) (ball c r))
    (hwB_top : (volume.withDensity w) (ball c r) < ∞) :
    ∫⁻ y in ball c r,
        ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in ball c r, w z ∂volume).toReal))) *
          w y ∂volume ≤
      2 ^ Fintype.card ι * (fujiiWilsonTerm volume c r w - 1) *
        (volume.withDensity w) (ball c r) := by
  let B := ball c r
  let wB := ⨍⁻ z in B, w z ∂volume
  have hvol_pos : 0 < volume B := Metric.measure_ball_pos volume c hr
  have hvol_top : volume B < ∞ := measure_ball_lt_top
  have hwB_pos' : 0 < wB := by
    rw [show wB = (volume.withDensity w) B / volume B by
      dsimp only [wB]; rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]]
    exact ENNReal.div_pos hwB_pos.ne' hvol_top.ne
  have hwB_top' : wB < ∞ := by
    rw [show wB = (volume.withDensity w) B / volume B by
      dsimp only [wB]; rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]]
    exact ENNReal.div_lt_top hwB_top.ne hvol_pos.ne'
  have hwB_real_pos : 0 < wB.toReal := ENNReal.toReal_pos hwB_pos'.ne' hwB_top'.ne
  have hw_ae_lt : ∀ᵐ y ∂volume.restrict B, w y < ∞ := by
    refine ae_lt_top' hw.restrict ?_
    rw [← withDensity_apply _ measurableSet_ball]
    exact hwB_top.ne
  let w₀ : (ι → ℝ) → ℝ≥0∞ := hw.mk w
  have hw₀_meas : Measurable w₀ := hw.measurable_mk
  have hw_eq : w =ᵐ[volume] w₀ := hw.ae_eq_mk
  have hw₀_ae_lt : ∀ᵐ y ∂volume.restrict B, w₀ y < ∞ := by
    filter_upwards [hw_ae_lt, ae_restrict_of_ae hw_eq] with y hy hyw; rwa [← hyw]
  have hcongr_lhs :
      ∫⁻ y in B, ENNReal.ofReal (max 0 (Real.log ((w y).toReal / wB.toReal))) * w y ∂volume =
        ∫⁻ y in B,
          (∫⁻ t in Ioi wB.toReal,
            (ENNReal.ofReal t)⁻¹ * (if ENNReal.ofReal t < w₀ y then w₀ y else 0) ∂volume)
          ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw_eq, hw₀_ae_lt] with y hy hytop
    rw [hy]
    nth_rw 2 [← ENNReal.ofReal_toReal hytop.ne]
    rw [ofReal_max_zero_log_div_eq_lintegral hwB_real_pos ENNReal.toReal_nonneg,
      mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ENNReal.ofReal_toReal hytop.ne]
    by_cases h : ENNReal.ofReal t < w₀ y <;> simp [h, mul_comm]
  let F : (ι → ℝ) × ℝ → ℝ≥0∞ := fun p ↦
    (ENNReal.ofReal p.2)⁻¹ * (if ENNReal.ofReal p.2 < w₀ p.1 then w₀ p.1 else 0)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp measurable_snd).inv.mul
      (Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hw₀_meas.comp measurable_fst)) (hw₀_meas.comp measurable_fst) measurable_const)
  have hswap : ∫⁻ y in B, ∫⁻ t in Ioi wB.toReal, F (y, t) ∂volume ∂volume =
      ∫⁻ t in Ioi wB.toReal, (ENNReal.ofReal t)⁻¹ *
        ∫⁻ y in {y ∈ B | ENNReal.ofReal t < w₀ y}, w₀ y ∂volume ∂volume := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : wB.toReal < t) ↦ ?_
    have hm : MeasurableSet {y | ENNReal.ofReal t < w₀ y} :=
      measurableSet_lt measurable_const hw₀_meas
    have hinv_top : (ENNReal.ofReal t)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hwB_real_pos.trans ht)).ne'
    dsimp only [F]
    rw [lintegral_const_mul' _ _ hinv_top]
    congr 1
    rw [show (fun a ↦ if ENNReal.ofReal t < w₀ a then w₀ a else 0) =
        {y | ENNReal.ofReal t < w₀ y}.indicator w₀ from
      funext fun a ↦ by by_cases h : ENNReal.ofReal t < w₀ a <;> simp [h]]
    rw [setLIntegral_indicator hm, Set.inter_comm]
    rfl
  let M := TauCeti.uncenteredMaximalFunction volume (B.indicator w)
  have hM_eq : M = TauCeti.uncenteredMaximalFunction volume (B.indicator w₀) := by
    ext y
    dsimp only [M]
    rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
    refine iSup_congr fun a ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ laverage_congr ?_
    exact (ae_restrict_of_ae hw_eq).mono fun u hu ↦ by by_cases huB : u ∈ B <;> simp [huB, hu]
  have hM_bound :
      ∫⁻ t in Ioi wB.toReal, (ENNReal.ofReal t)⁻¹ *
          ∫⁻ y in {y ∈ B | ENNReal.ofReal t < w₀ y}, w₀ y ∂volume ∂volume ≤
        2 ^ Fintype.card ι * ∫⁻ t in Ioi wB.toReal, volume {y ∈ B | ENNReal.ofReal t < M y}
          ∂volume := by
    have hφ_meas : Measurable fun t : ℝ ↦ volume {y ∈ B | ENNReal.ofReal t < M y} :=
      Antitone.measurable fun a b hab ↦ measure_mono
        (s := {y ∈ B | ENNReal.ofReal b < M y}) (t := {y ∈ B | ENNReal.ofReal a < M y})
        fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hab).trans_lt hx.2⟩
    rw [← lintegral_const_mul _ hφ_meas]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : wB.toReal < t) ↦ ?_
    have ht0 : 0 < t := hwB_real_pos.trans ht
    have hge : ⨍⁻ y in B, w₀ y ∂volume ≤ ENNReal.ofReal t := by
      have havg : ⨍⁻ y in B, w₀ y ∂volume = wB := laverage_congr (ae_restrict_of_ae hw_eq.symm)
      rw [havg, ← ENNReal.ofReal_toReal hwB_top'.ne]
      exact ENNReal.ofReal_le_ofReal ht.le
    simpa only [hM_eq] using
      reverse_weak_type_one_one_ball_ofReal hw₀_meas.aemeasurable c hr ht0 hge
  have hM_ge : ∀ y ∈ B, ENNReal.ofReal wB.toReal ≤ M y := fun y hy ↦ by
    rw [ENNReal.ofReal_toReal hwB_top'.ne]
    calc wB = ⨍⁻ z in B, ‖B.indicator w z‖ₑ ∂volume := by
          refine laverage_congr ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ ?_)
          change z ∈ B at hz
          dsimp only
          rw [Set.indicator_of_mem hz, eNorm_eq_self]
      _ ≤ M y := TauCeti.setLAverage_le_uncenteredMaximalFunction volume _ hy
  have hlayer : ∫⁻ t in Ioi wB.toReal, volume {y ∈ B | ENNReal.ofReal t < M y} ∂volume =
      ∫⁻ y in B, (M y - wB) ∂volume := by
    rw [lintegral_Ioi_lt_eq_sub volume M hwB_real_pos.le measurableSet_ball hM_ge
        (TauCeti.measurable_uncenteredMaximalFunction _ _),
      ENNReal.ofReal_toReal hwB_top'.ne]
  have hdiff_le : ∫⁻ y in B, (M y - wB) ∂volume ≤
      (fujiiWilsonTerm volume c r w - 1) * (volume.withDensity w) B := by
    have hle_M : ∫⁻ y in B, M y ∂volume ≤ fujiiWilsonTerm volume c r w * (volume.withDensity w) B :=
      setLIntegral_uncenteredMaximalFunction_le_fujiiWilsonTerm_mul hw c r
    have hwB_int : ∫⁻ _ in B, wB ∂volume = (volume.withDensity w) B := by
      rw [setLIntegral_const, mul_comm, withDensity_apply _ measurableSet_ball,
        measure_mul_setLAverage _ hvol_top.ne]
    have hadd_eq : ∫⁻ y in B, (M y - wB) ∂volume + (volume.withDensity w) B =
        ∫⁻ y in B, M y ∂volume := by
      rw [← hwB_int, ← lintegral_add_right _ measurable_const]
      exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦
        tsub_add_cancel_of_le ((ENNReal.ofReal_toReal hwB_top'.ne) ▸ hM_ge y hy)
    have hsum : ∫⁻ y in B, (M y - wB) ∂volume + (volume.withDensity w) B ≤
        (fujiiWilsonTerm volume c r w - 1) * (volume.withDensity w) B +
          (volume.withDensity w) B := by
      rw [hadd_eq]
      refine hle_M.trans ?_
      rw [← add_one_mul]
      gcongr
      exact le_tsub_add
    exact (ENNReal.add_le_add_iff_right hwB_top.ne).mp hsum
  calc ∫⁻ y in B, ENNReal.ofReal (max 0 (Real.log ((w y).toReal / wB.toReal))) * w y ∂volume
    _ = ∫⁻ y in B, ∫⁻ t in Ioi wB.toReal, F (y, t) ∂volume ∂volume := hcongr_lhs
    _ = ∫⁻ t in Ioi wB.toReal, (ENNReal.ofReal t)⁻¹ *
          ∫⁻ y in {y ∈ B | ENNReal.ofReal t < w₀ y}, w₀ y ∂volume ∂volume := hswap
    _ ≤ 2 ^ Fintype.card ι *
          ∫⁻ t in Ioi wB.toReal, volume {y ∈ B | ENNReal.ofReal t < M y} ∂volume := hM_bound
    _ = 2 ^ Fintype.card ι * ∫⁻ y in B, (M y - wB) ∂volume := by rw [hlayer]
    _ ≤ 2 ^ Fintype.card ι * ((fujiiWilsonTerm volume c r w - 1) * (volume.withDensity w) B) := by
        gcongr
    _ = 2 ^ Fintype.card ι * (fujiiWilsonTerm volume c r w - 1) * (volume.withDensity w) B := by
        ring

/-- Logarithmic $A_\infty$ comparison on `(ι → ℝ)`:
`logAinftyConst volume w - 1 ≤ 2^n * (fujiiWilsonConst volume w - 1)`. -/
theorem logAinftyConst_sub_one_le {w : (ι → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) :
    logAinftyConst volume w - 1 ≤ 2 ^ Fintype.card ι * (fujiiWilsonConst volume w - 1) := by
  refine tsub_le_iff_left.mpr ?_
  rw [add_comm]
  rcases eq_or_ne (fujiiWilsonConst volume w) ∞ with htop | hfin
  · rw [htop, ENNReal.top_sub ENNReal.one_ne_top, ENNReal.mul_top (pow_ne_zero _ two_ne_zero),
      top_add]
    exact le_top
  have hw_fw : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → (volume.withDensity w) (ball c r) < ∞ :=
    fun c r hr ↦ by
      by_contra hnt; rw [not_lt, top_le_iff] at hnt
      have hle := fujiiWilsonTerm_le_fujiiWilsonConst volume c hr w
      rw [fujiiWilsonTerm_def, hnt] at hle
      exact hfin (top_le_iff.mp hle)
  rw [logAinftyConst_def]
  refine iSup₂_le fun c r ↦ iSup_le fun hr ↦ ?_
  have hB0 : volume (ball c r) ≠ 0 := (Metric.measure_ball_pos volume c hr).ne'
  have hBtop : volume (ball c r) < ∞ := measure_ball_lt_top
  have hwB_pos : 0 < (volume.withDensity w) (ball c r) :=
    MeasureTheory.withDensity_ball_pos hw_meas hw_pos (pos_iff_ne_zero.mpr hB0)
  have hwB_top : (volume.withDensity w) (ball c r) < ∞ := hw_fw c hr
  have havg_pos : ⨍⁻ z in ball c r, w z ∂volume ≠ 0 := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact (ENNReal.div_pos hwB_pos.ne' hBtop.ne).ne'
  have havg_top : ⨍⁻ z in ball c r, w z ∂volume ≠ ∞ := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact (ENNReal.div_lt_top hwB_top.ne hB0).ne
  simp only [hB0, hwB_top.ne, havg_pos, havg_top, or_self, ↓reduceIte]
  refine ENNReal.div_le_of_le_mul ?_
  have hsplit : ∀ y,
      ENNReal.ofReal
          (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in ball c r, w z ∂volume).toReal))) * w y =
        w y + ENNReal.ofReal (max 0 (Real.log ((w y).toReal /
          (⨍⁻ z in ball c r, w z ∂volume).toReal))) * w y := fun y ↦ by
    rw [ENNReal.ofReal_add zero_le_one (le_max_left _ _), ENNReal.ofReal_one, add_mul, one_mul]
  simp_rw [hsplit]
  have hmeas_log : AEMeasurable (fun y ↦ ENNReal.ofReal
      (max 0 (Real.log ((w y).toReal / (⨍⁻ z in ball c r, w z ∂volume).toReal))) * w y)
      (volume.restrict (ball c r)) := by fun_prop
  rw [lintegral_add_left' hw_meas.restrict, ← withDensity_apply _ measurableSet_ball,
    add_mul, one_mul, add_comm ((volume.withDensity w) (ball c r))]
  gcongr
  refine (setLIntegral_log_pos_div_le_fujiiWilsonTerm_sub_one hw_meas c hr hwB_pos hwB_top).trans ?_
  gcongr
  exact fujiiWilsonTerm_le_fujiiWilsonConst volume c hr w

/-- Local weighted `L¹(w dx)` integrability of `log w` on every open ball `ball c r` (`0 < r`)
for a Fujii–Wilson weight `w` on `(ι → ℝ)`. -/
theorem IsFujiiWilsonWeight.integrableOn_log_withDensity {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ Real.log (w y).toReal) (ball c r) (volume.withDensity w) := by
  let B := ball c r
  let μw := volume.withDensity w
  have hwB_pos : 0 < μw B := hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hwB_top : μw B < ∞ := hw.withDensity_ball_lt_top hr
  let wB := ⨍⁻ z in B, w z ∂volume
  have hwB_avg_pos : 0 < wB := by
    dsimp only [wB]; rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_pos hwB_pos.ne' measure_ball_lt_top.ne
  have hwB_avg_top : wB < ∞ := by
    dsimp only [wB]; rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_lt_top hwB_top.ne (Metric.measure_ball_pos volume c hr).ne'
  have hwB_real_pos : 0 < wB.toReal := ENNReal.toReal_pos hwB_avg_pos.ne' hwB_avg_top.ne
  have hshift_eq : (fun y ↦ Real.log (w y).toReal) =ᵐ[μw.restrict B]
      fun y ↦ Real.log ((w y).toReal / wB.toReal) + Real.log wB.toReal := by
    refine ((withDensity_absolutelyContinuous volume w).restrict B).ae_le ?_
    filter_upwards [hw.ae_ball_pos_lt_top c r] with y ⟨hy0, hytop⟩
    rw [Real.log_div (ENNReal.toReal_pos hy0.ne' hytop.ne).ne' hwB_real_pos.ne', sub_add_cancel]
  have hfin_int :
      ∫⁻ y in B, ENNReal.ofReal |Real.log ((w y).toReal / wB.toReal)| ∂μw < ∞ := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict _
      measurableSet_ball (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
    have hsplit : ∫⁻ y in B, w y * ENNReal.ofReal |Real.log ((w y).toReal / wB.toReal)| ∂volume =
        ∫⁻ y in B,
          (ENNReal.ofReal (max 0 (Real.log ((w y).toReal / wB.toReal))) * w y +
            ENNReal.ofReal (max 0 (-Real.log ((w y).toReal / wB.toReal))) * w y) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw.ae_ball_pos_lt_top c r] with y _
      rw [← add_mul, ← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _), mul_comm]
      congr 2; exact abs_eq_max_neg_max (Real.log ((w y).toReal / wB.toReal))
    have hpos_part : ∫⁻ y in B,
        ENNReal.ofReal (max 0 (Real.log ((w y).toReal / wB.toReal))) * w y ∂volume < ∞ := by
      refine (setLIntegral_log_pos_div_le_fujiiWilsonTerm_sub_one hw.1 c hr hwB_pos hwB_top
        ).trans_lt ?_
      have hterm_lt : fujiiWilsonTerm volume c r w < ∞ :=
        (fujiiWilsonTerm_le_fujiiWilsonConst volume c hr w).trans_lt hw.2.2
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (tsub_le_self.trans_lt hterm_lt))
        hwB_top
    have hneg_part : ∫⁻ y in B,
        ENNReal.ofReal (max 0 (-Real.log ((w y).toReal / wB.toReal))) * w y ∂volume ≤ μw B := by
      have hpt : ∀ᵐ y ∂volume.restrict B,
          ENNReal.ofReal (max 0 (-Real.log ((w y).toReal / wB.toReal))) * w y ≤ wB := by
        filter_upwards [hw.ae_ball_pos_lt_top c r] with y ⟨hy0, hytop⟩
        have hy_pos : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
        have hdiv_pos : 0 < (w y).toReal / wB.toReal := div_pos hy_pos hwB_real_pos
        have hbound : max 0 (-Real.log ((w y).toReal / wB.toReal)) * (w y).toReal ≤ wB.toReal := by
          rcases le_or_gt 1 ((w y).toReal / wB.toReal) with h1 | h1
          · rw [max_eq_left (neg_nonpos.mpr (Real.log_nonneg h1)), zero_mul]; exact hwB_real_pos.le
          · have hlog_pos : 0 < -Real.log ((w y).toReal / wB.toReal) :=
              neg_pos.mpr (Real.log_neg hdiv_pos h1)
            rw [max_eq_right hlog_pos.le]
            have hinv :
                -Real.log ((w y).toReal / wB.toReal) = Real.log (wB.toReal / (w y).toReal) := by
              rw [← Real.log_inv, inv_div]
            have hineq := Real.log_le_sub_one_of_pos (div_pos hwB_real_pos hy_pos)
            rw [← hinv] at hineq
            have hmul := mul_le_mul_of_nonneg_right hineq hy_pos.le
            rw [sub_mul, div_mul_cancel₀ _ hy_pos.ne', one_mul] at hmul
            linarith
        calc ENNReal.ofReal (max 0 (-Real.log ((w y).toReal / wB.toReal))) * w y
          _ = ENNReal.ofReal (max 0 (-Real.log ((w y).toReal / wB.toReal)) * (w y).toReal) := by
              rw [ENNReal.ofReal_mul (le_max_left _ _), ENNReal.ofReal_toReal hytop.ne]
          _ ≤ ENNReal.ofReal wB.toReal := ENNReal.ofReal_le_ofReal hbound
          _ = wB := ENNReal.ofReal_toReal hwB_avg_top.ne
      refine (lintegral_mono_ae hpt).trans_eq ?_
      rw [setLIntegral_const, mul_comm, withDensity_apply _ measurableSet_ball,
        measure_mul_setLAverage _ measure_ball_lt_top.ne]
    have hwae : AEMeasurable w (volume.restrict B) := hw.1.restrict
    change ∫⁻ y in B, w y * ENNReal.ofReal |Real.log ((w y).toReal / wB.toReal)| ∂volume < ∞
    rw [hsplit, lintegral_add_left' (by fun_prop)]
    exact ENNReal.add_lt_top.mpr ⟨hpos_part, hneg_part.trans_lt hwB_top⟩
  have hshift_int : IntegrableOn (fun y ↦ Real.log ((w y).toReal / wB.toReal)) B μw := by
    refine ⟨(hw.1.restrict.ennreal_toReal.div_const _).log.aestronglyMeasurable.mono_ac
      ((withDensity_absolutelyContinuous volume w).restrict B), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal_abs] using hfin_int
  have hconst_int : IntegrableOn (fun _ ↦ Real.log wB.toReal) B μw :=
    integrableOn_const hwB_top.ne
  exact (hshift_int.add hconst_int).congr_fun_ae hshift_eq.symm
where
  abs_eq_max_neg_max (a : ℝ) : |a| = max 0 a + max 0 (-a) := by
    rcases le_total a 0 with ha | ha
    · rw [abs_of_nonpos ha, max_eq_left ha, max_eq_right (neg_nonneg.mpr ha), zero_add]
    · rw [abs_of_nonneg ha, max_eq_right ha, max_eq_left (neg_nonpos.mpr ha), add_zero]

private lemma setLAverage_log_sub_setAverage_withDensity_le_posPart {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball c r,
        |Real.log (w y).toReal -
          ⨍ z in ball c r, Real.log (w z).toReal ∂(volume.withDensity w)|
        ∂(volume.withDensity w) ≤
      8 * ((∫⁻ y in ball c r,
          ENNReal.ofReal (max 0 (Real.log ((w y).toReal /
            (⨍⁻ z in ball c r, w z ∂volume).toReal))) *
            w y ∂volume) / (volume.withDensity w) (ball c r)).toReal := by
  let B := ball c r
  let μw := volume.withDensity w
  have hwB_pos : 0 < μw B := hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hwB_top : μw B < ∞ := hw.withDensity_ball_lt_top hr
  have hfin : IsFiniteMeasure (μw.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hwB_top⟩
  have hne0 : NeZero (μw.restrict B) :=
    ⟨fun h ↦ hwB_pos.ne' (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
  have h_ac : μw.restrict B ≪ volume.restrict B :=
    (withDensity_absolutelyContinuous volume w).restrict B
  let wB := ⨍⁻ z in B, w z ∂volume
  have hwB_avg_pos : 0 < wB := by
    dsimp only [wB]; rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_pos hwB_pos.ne' measure_ball_lt_top.ne
  have hwB_avg_top : wB < ∞ := by
    dsimp only [wB]; rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_lt_top hwB_top.ne (Metric.measure_ball_pos volume c hr).ne'
  have hwB_real_pos : 0 < wB.toReal := ENNReal.toReal_pos hwB_avg_pos.ne' hwB_avg_top.ne
  have hlog_int : IntegrableOn (fun y ↦ Real.log (w y).toReal) B μw :=
    hw.integrableOn_log_withDensity c hr
  let m : ℝ := ⨍ z in B, Real.log (w z).toReal ∂μw
  let posF : (ι → ℝ) → ℝ := fun y ↦ max 0 (Real.log ((w y).toReal / wB.toReal))
  let negF : (ι → ℝ) → ℝ := fun y ↦ max 0 (Real.log (wB.toReal / (w y).toReal))
  have hposF_int : IntegrableOn posF B μw := by
    have heq : posF =ᵐ[μw.restrict B] fun y ↦ max 0 (Real.log (w y).toReal - Real.log wB.toReal) :=
      h_ac.ae_le <| (hw.ae_ball_pos_lt_top c r).mono fun y ⟨hy0, hytop⟩ ↦ by
        dsimp [posF]; rw [Real.log_div (ENNReal.toReal_pos hy0.ne' hytop.ne).ne' hwB_real_pos.ne']
    have h0_int : IntegrableOn (fun y ↦ max 0 (Real.log (w y).toReal - Real.log wB.toReal)) B μw :=
      (integrable_const (0 : ℝ)).sup (hlog_int.sub (integrableOn_const hwB_top.ne))
    exact h0_int.congr_fun_ae heq.symm
  have hnegF_int : IntegrableOn negF B μw := by
    have heq : negF =ᵐ[μw.restrict B] fun y ↦ max 0 (Real.log wB.toReal - Real.log (w y).toReal) :=
      h_ac.ae_le <| (hw.ae_ball_pos_lt_top c r).mono fun y ⟨hy0, hytop⟩ ↦ by
        dsimp [negF]; rw [Real.log_div hwB_real_pos.ne' (ENNReal.toReal_pos hy0.ne' hytop.ne).ne']
    have h0_int : IntegrableOn (fun y ↦ max 0 (Real.log wB.toReal - Real.log (w y).toReal)) B μw :=
      (integrable_const (0 : ℝ)).sup ((integrableOn_const hwB_top.ne).sub hlog_int)
    exact h0_int.congr_fun_ae heq.symm
  have hm_int : IntegrableOn (fun _ ↦ m) B μw := integrableOn_const hwB_top.ne
  have hdiff_zero : ⨍ y in B, (Real.log (w y).toReal - m) ∂μw = 0 := by
    rw [setAverage_eq, smul_eq_mul, integral_sub hlog_int hm_int, setIntegral_const, smul_eq_mul]
    have hm_eq : ∫ y in B, Real.log (w y).toReal ∂μw = μw.real B * m := by
      dsimp [m]; rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀]
      rw [measureReal_def]; exact (ENNReal.toReal_pos hwB_pos.ne' hwB_top.ne).ne'
    rw [hm_eq, sub_self, mul_zero]
  have habs_eq_2pos :
      ⨍ y in B, |Real.log (w y).toReal - m| ∂μw =
        2 * ⨍ y in B, max 0 (Real.log (w y).toReal - m) ∂μw := by
    have hmax_int : IntegrableOn (fun y ↦ max 0 (Real.log (w y).toReal - m)) B μw :=
      (integrable_const (0 : ℝ)).sup (hlog_int.sub hm_int)
    have hsplit : (fun y ↦ |Real.log (w y).toReal - m|) =
        fun y ↦ 2 * max 0 (Real.log (w y).toReal - m) - (Real.log (w y).toReal - m) := by
      ext y; rcases le_total (Real.log (w y).toReal - m) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_left h]; ring
      · rw [abs_of_nonneg h, max_eq_right h]; ring
    have hsub_eq :
        ∫ y in B, (2 * max 0 (Real.log (w y).toReal - m) - (Real.log (w y).toReal - m)) ∂μw =
          ∫ y in B, 2 * max 0 (Real.log (w y).toReal - m) ∂μw -
            ∫ y in B, (Real.log (w y).toReal - m) ∂μw :=
      integral_sub (hmax_int.const_mul 2) (hlog_int.sub hm_int)
    rw [hsplit, setAverage_eq, smul_eq_mul, hsub_eq, integral_const_mul]
    have h0_int : ∫ y in B, (Real.log (w y).toReal - m) ∂μw = 0 := by
      have h := congrArg (μw.real B * ·) hdiff_zero
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀
        (by rw [measureReal_def]; exact (ENNReal.toReal_pos hwB_pos.ne' hwB_top.ne).ne'),
        mul_zero] at h
      exact h
    rw [h0_int, sub_zero, setAverage_eq, smul_eq_mul]; ring
  let P : ℝ := ⨍ y in B, posF y ∂μw
  let N : ℝ := ⨍ y in B, negF y ∂μw
  have hP_nonneg : 0 ≤ P := average_nonneg fun _ ↦ le_max_left _ _
  have hN_nonneg : 0 ≤ N := average_nonneg fun _ ↦ le_max_left _ _
  have hPN : m - Real.log wB.toReal = P - N := by
    have heq : (fun y ↦ Real.log (w y).toReal - Real.log wB.toReal) =ᵐ[μw.restrict B]
        fun y ↦ posF y - negF y := by
      refine h_ac.ae_le ?_
      filter_upwards [hw.ae_ball_pos_lt_top c r] with y ⟨hy0, hytop⟩
      have hy_pos : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
      dsimp [posF, negF]
      rw [Real.log_div hy_pos.ne' hwB_real_pos.ne', Real.log_div hwB_real_pos.ne' hy_pos.ne']
      rcases le_total (Real.log (w y).toReal - Real.log wB.toReal) 0 with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hwB_int : IntegrableOn (fun _ ↦ Real.log wB.toReal) B μw := integrableOn_const hwB_top.ne
    calc m - Real.log wB.toReal
      _ = ⨍ y in B, (Real.log (w y).toReal - Real.log wB.toReal) ∂μw := by
          dsimp only [m]
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
            integral_sub hlog_int hwB_int, setIntegral_const, smul_eq_mul, mul_sub,
            inv_mul_cancel_left₀ (by
              rw [measureReal_def]; exact (ENNReal.toReal_pos hwB_pos.ne' hwB_top.ne).ne')]
      _ = ⨍ y in B, (posF y - negF y) ∂μw := average_congr heq
      _ = P - N := by
          dsimp only [P, N]
          rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            integral_sub hposF_int hnegF_int, mul_sub]
  have hN_le_P : N ≤ P := by
    have hw_int_vol : IntegrableOn (fun y ↦ (w y).toReal) B volume := by
      refine ⟨hw.1.restrict.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine (lintegral_mono (g := w) fun y ↦ ?_).trans_lt ?_
      · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
      · rwa [← withDensity_apply _ measurableSet_ball]
    have hfin_vol : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hne0_vol : NeZero (volume.restrict B) :=
      ⟨fun h ↦ (Metric.measure_ball_pos volume c hr).ne'
        (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
    have havg_w : ⨍ y in B, (w y).toReal ∂volume = wB.toReal := by
      dsimp only [wB]
      rw [setAverage_eq, setLAverage_eq, smul_eq_mul, measureReal_def,
        ENNReal.toReal_div, div_eq_inv_mul,
        integral_toReal hw.1.restrict (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
    have hc_int : IntegrableOn (fun _ ↦ wB.toReal) B volume :=
      integrableOn_const (C := wB.toReal) measure_ball_lt_top.ne
    have hpos_int_vol : IntegrableOn (fun y ↦ max 0 (wB.toReal - (w y).toReal)) B volume :=
      (integrable_const (0 : ℝ)).sup (hc_int.sub hw_int_vol)
    have hneg_int_vol : IntegrableOn (fun y ↦ max 0 ((w y).toReal - wB.toReal)) B volume :=
      (integrable_const (0 : ℝ)).sup (hw_int_vol.sub hc_int)
    have hbal : ∫ y in B, max 0 (wB.toReal - (w y).toReal) ∂volume =
        ∫ y in B, max 0 ((w y).toReal - wB.toReal) ∂volume := by
      have h0 : ∫ y in B, (wB.toReal - (w y).toReal) ∂volume = 0 := by
        rw [integral_sub hc_int hw_int_vol, setIntegral_const, smul_eq_mul]
        have hvol_ne : volume.real B ≠ 0 := by
          rw [measureReal_def]
          exact (ENNReal.toReal_pos (Metric.measure_ball_pos volume c hr).ne'
            measure_ball_lt_top.ne).ne'
        have := congrArg (volume.real B * ·) havg_w
        rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_ne] at this
        linarith
      have hsplit : (fun y ↦ max 0 (wB.toReal - (w y).toReal) - max 0 ((w y).toReal - wB.toReal)) =
          fun y ↦ wB.toReal - (w y).toReal := by
        ext y; rcases le_total (w y).toReal wB.toReal with h | h
        · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), sub_zero]
        · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), zero_sub, neg_sub]
      rw [← hsplit, integral_sub hpos_int_vol hneg_int_vol] at h0
      linarith
    have hpt1 : ∀ᵐ y ∂volume.restrict B,
        negF y * (w y).toReal ≤ max 0 (wB.toReal - (w y).toReal) := by
      filter_upwards [hw.ae_ball_pos_lt_top c r] with y ⟨hy0, hytop⟩
      have hy_pos : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
      rcases le_or_gt wB.toReal (w y).toReal with h | h
      · have hle : Real.log (wB.toReal / (w y).toReal) ≤ 0 :=
          Real.log_nonpos (div_pos hwB_real_pos hy_pos).le ((div_le_one hy_pos).mpr h)
        dsimp [negF]; rw [max_eq_left hle, zero_mul]; exact le_max_left _ _
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hwB_real_pos hy_pos)
        have hpos : 0 ≤ Real.log (wB.toReal / (w y).toReal) :=
          Real.log_nonneg ((one_le_div hy_pos).mpr h.le)
        dsimp [negF]; rw [max_eq_right hpos]
        calc Real.log (wB.toReal / (w y).toReal) * (w y).toReal
          _ ≤ (wB.toReal / (w y).toReal - 1) * (w y).toReal :=
              mul_le_mul_of_nonneg_right hlog hy_pos.le
          _ = wB.toReal - (w y).toReal := by rw [sub_mul, div_mul_cancel₀ _ hy_pos.ne', one_mul]
          _ ≤ max 0 (wB.toReal - (w y).toReal) := le_max_right _ _
    have hpt2 : ∀ᵐ y ∂volume.restrict B,
        max 0 ((w y).toReal - wB.toReal) ≤ posF y * (w y).toReal := by
      filter_upwards [hw.ae_ball_pos_lt_top c r] with y ⟨hy0, hytop⟩
      have hy_pos : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
      rcases le_or_gt (w y).toReal wB.toReal with h | h
      · rw [max_eq_left (sub_nonpos.mpr h)]
        exact mul_nonneg (le_max_left _ _) hy_pos.le
      · rw [max_eq_right (sub_nonneg.mpr h.le)]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hwB_real_pos hy_pos)
        have hinv : Real.log (wB.toReal / (w y).toReal) = -Real.log ((w y).toReal / wB.toReal) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv] at hlog
        have hpos : 0 ≤ Real.log ((w y).toReal / wB.toReal) :=
          Real.log_nonneg ((one_le_div hwB_real_pos).mpr h.le)
        dsimp [posF]; rw [max_eq_right hpos]
        have hmul := mul_le_mul_of_nonneg_right hlog hy_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hy_pos.ne', one_mul] at hmul
        linarith
    have hN_le_P_enn :
        ∫⁻ y in B, ENNReal.ofReal (negF y) ∂μw ≤ ∫⁻ y in B, ENNReal.ofReal (posF y) ∂μw := by
      have h1 : ∫⁻ y in B, ENNReal.ofReal (negF y) ∂μw =
          ∫⁻ y in B, ENNReal.ofReal (negF y) * w y ∂volume := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict _
          measurableSet_ball (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
        exact lintegral_congr fun y ↦ mul_comm _ _
      have h2 : ∫⁻ y in B, ENNReal.ofReal (posF y) ∂μw =
          ∫⁻ y in B, ENNReal.ofReal (posF y) * w y ∂volume := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict _
          measurableSet_ball (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
        exact lintegral_congr fun y ↦ mul_comm _ _
      have hle1 : ∫⁻ y in B, ENNReal.ofReal (negF y) * w y ∂volume ≤
          ∫⁻ y in B, ENNReal.ofReal (max 0 (wB.toReal - (w y).toReal)) ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt1, hw.ae_ball_pos_lt_top c r] with y hy ⟨_, hytop⟩
        have hof := ENNReal.ofReal_le_ofReal hy
        rwa [ENNReal.ofReal_mul (le_max_left _ _), ENNReal.ofReal_toReal hytop.ne] at hof
      have hle2 : ∫⁻ y in B, ENNReal.ofReal (max 0 ((w y).toReal - wB.toReal)) ∂volume ≤
          ∫⁻ y in B, ENNReal.ofReal (posF y) * w y ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt2, hw.ae_ball_pos_lt_top c r] with y hy ⟨_, hytop⟩
        have hof := ENNReal.ofReal_le_ofReal hy
        rwa [ENNReal.ofReal_mul (le_max_left _ _), ENNReal.ofReal_toReal hytop.ne] at hof
      have heq_bal : ∫⁻ y in B, ENNReal.ofReal (max 0 (wB.toReal - (w y).toReal)) ∂volume =
          ∫⁻ y in B, ENNReal.ofReal (max 0 ((w y).toReal - wB.toReal)) ∂volume := by
        rw [← ofReal_integral_eq_lintegral_ofReal hpos_int_vol (.of_forall fun _ ↦ le_max_left _ _),
          ← ofReal_integral_eq_lintegral_ofReal hneg_int_vol (.of_forall fun _ ↦ le_max_left _ _),
          hbal]
      rw [h1, h2]; exact hle1.trans (heq_bal ▸ hle2)
    have hP_fin : ∫⁻ y in B, ENNReal.ofReal (posF y) ∂μw ≠ ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable hposF_int.1
        (.of_forall fun _ ↦ le_max_left _ _)).mpr hposF_int
    have hneg_eq : ENNReal.ofReal (∫ y in B, negF y ∂μw) =
        ∫⁻ y in B, ENNReal.ofReal (negF y) ∂μw :=
      ofReal_integral_eq_lintegral_ofReal hnegF_int (.of_forall fun _ ↦ le_max_left _ _)
    have hpos_eq : ENNReal.ofReal (∫ y in B, posF y ∂μw) =
        ∫⁻ y in B, ENNReal.ofReal (posF y) ∂μw :=
      ofReal_integral_eq_lintegral_ofReal hposF_int (.of_forall fun _ ↦ le_max_left _ _)
    have hint_le : ∫ y in B, negF y ∂μw ≤ ∫ y in B, posF y ∂μw := by
      have hto := ENNReal.toReal_mono hP_fin hN_le_P_enn
      rw [← hneg_eq, ← hpos_eq,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _)] at hto
      exact hto
    dsimp [N, P]; rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr measureReal_nonneg)
  have hlog_sub_le : ∀ᵐ y ∂μw.restrict B,
      max 0 (Real.log (w y).toReal - m) ≤ posF y + max 0 (Real.log wB.toReal - m) := by
    refine h_ac.ae_le ?_
    filter_upwards [hw.ae_ball_pos_lt_top c r] with y ⟨hy0, hytop⟩
    have hy_pos : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
    dsimp [posF]
    rw [Real.log_div hy_pos.ne' hwB_real_pos.ne']
    have hsum : Real.log (w y).toReal - m =
        (Real.log (w y).toReal - Real.log wB.toReal) + (Real.log wB.toReal - m) := by ring
    rw [hsum]
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  have havg_bound : ⨍ y in B, max 0 (Real.log (w y).toReal - m) ∂μw ≤ P := by
    have hmax0 : max 0 (Real.log wB.toReal - m) = 0 := max_eq_left (by linarith)
    have hle_int : ∫ y in B, max 0 (Real.log (w y).toReal - m) ∂μw ≤
        ∫ y in B, (posF y + max 0 (Real.log wB.toReal - m)) ∂μw :=
      integral_mono_ae ((integrable_const (0 : ℝ)).sup (hlog_int.sub hm_int))
        (hposF_int.add (integrableOn_const hwB_top.ne)) hlog_sub_le
    rw [integral_add hposF_int (integrableOn_const hwB_top.ne), hmax0, setIntegral_const,
      smul_eq_mul, mul_zero, add_zero] at hle_int
    dsimp [P]; rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr measureReal_nonneg)
  have hP_eq : P = ((∫⁻ y in B, ENNReal.ofReal (posF y) * w y ∂volume) / μw B).toReal := by
    dsimp [P]
    rw [setAverage_eq, smul_eq_mul, measureReal_def, ENNReal.toReal_div, div_eq_inv_mul]
    congr 1
    have hpos_eq : ∫⁻ y in B, ENNReal.ofReal (posF y) * w y ∂volume =
        ENNReal.ofReal (∫ y in B, posF y ∂μw) := by
      rw [ofReal_integral_eq_lintegral_ofReal hposF_int (.of_forall fun _ ↦ le_max_left _ _),
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict _
          measurableSet_ball (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
      exact lintegral_congr fun y ↦ mul_comm _ _
    rw [hpos_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _)]
  rw [habs_eq_2pos, ← hP_eq]
  linarith

/-- Weighted BMO oscillation of `log w` bounded by `8 * (logAinftyConst volume w - 1)` on every
open ball `ball c r` (`0 < r`). -/
theorem setLAverage_log_sub_setAverage_withDensity_le_logAinftyConst {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball c r,
        |Real.log (w y).toReal -
          ⨍ z in ball c r, Real.log (w z).toReal ∂(volume.withDensity w)|
        ∂(volume.withDensity w) ≤
      8 * ((logAinftyConst volume w).toReal - 1) := by
  let B := ball c r
  let μw := volume.withDensity w
  have hwB_pos : 0 < μw B := hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hwB_top : μw B < ∞ := hw.withDensity_ball_lt_top hr
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume c hr).ne'
  have hBtop : volume B < ∞ := measure_ball_lt_top
  have havg_pos : ⨍⁻ z in B, w z ∂volume ≠ 0 := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact (ENNReal.div_pos hwB_pos.ne' hBtop.ne).ne'
  have havg_top : ⨍⁻ z in B, w z ∂volume ≠ ∞ := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact (ENNReal.div_lt_top hwB_top.ne hB0).ne
  have hlog_lt : logAinftyConst volume w < ∞ := by
    have hle := logAinftyConst_sub_one_le hw.1 (hw.2.1.mono fun _ h ↦ h.1)
    have htop := tsub_le_iff_left.mp hle
    exact htop.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top (by norm_num) (tsub_le_self.trans_lt hw.2.2)⟩)
  have h1_le : 1 ≤ logAinftyConst volume w :=
    one_le_logAinftyConst hr (Metric.measure_ball_pos volume c hr) hwB_pos
  have hterm :
      (∫⁻ y in B,
          ENNReal.ofReal (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B ≤ logAinftyConst volume w := by
    have hle :
        (if volume B = 0 then 0
         else if μw B = ∞ ∨ (⨍⁻ z in B, w z ∂volume) = 0 ∨ (⨍⁻ z in B, w z ∂volume) = ∞ then ∞
         else (∫⁻ y in B,
             ENNReal.ofReal
               (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
               w y ∂volume) / μw B) ≤ logAinftyConst volume w := by
      rw [logAinftyConst_def]
      exact le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
    simpa only [hB0, hwB_top.ne, havg_pos, havg_top, or_self, ↓reduceIte] using hle
  have hsplit :
      (∫⁻ y in B,
          ENNReal.ofReal (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B =
        1 + (∫⁻ y in B,
          ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B := by
    have heq : ∀ y,
        ENNReal.ofReal (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
          w y =
        w y + ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
          w y := fun y ↦ by
      rw [ENNReal.ofReal_add zero_le_one (le_max_left _ _), ENNReal.ofReal_one, add_mul, one_mul]
    simp_rw [heq]
    rw [lintegral_add_left' hw.1.restrict, ← withDensity_apply _ measurableSet_ball,
      ENNReal.add_div, ENNReal.div_self hwB_pos.ne' hwB_top.ne]
  have hquot_fin :
      (∫⁻ y in B,
          ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B ≤ logAinftyConst volume w - 1 :=
    ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (by rwa [← hsplit])
  have hquot_real :
      ((∫⁻ y in B,
          ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B).toReal ≤ (logAinftyConst volume w).toReal - 1 := by
    have hto := ENNReal.toReal_mono (tsub_le_self.trans_lt hlog_lt).ne hquot_fin
    rwa [ENNReal.toReal_sub_of_le h1_le hlog_lt.ne, ENNReal.toReal_one] at hto
  exact (setLAverage_log_sub_setAverage_withDensity_le_posPart hw c hr).trans
    (mul_le_mul_of_nonneg_left hquot_real (by norm_num))

/-- Weighted BMO oscillation of `log w` bounded by
`8 * 2^n * ((fujiiWilsonTerm volume c r w).toReal - 1)` on every open ball `ball c r` (`0 < r`). -/
theorem setLAverage_log_sub_setAverage_withDensity_le {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball c r,
        |Real.log (w y).toReal -
          ⨍ z in ball c r, Real.log (w z).toReal ∂(volume.withDensity w)|
        ∂(volume.withDensity w) ≤
      8 * 2 ^ Fintype.card ι * ((fujiiWilsonTerm volume c r w).toReal - 1) := by
  let B := ball c r
  let μw := volume.withDensity w
  have hwB_pos : 0 < μw B := hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hwB_top : μw B < ∞ := hw.withDensity_ball_lt_top hr
  have hterm_lt : fujiiWilsonTerm volume c r w < ∞ :=
    (fujiiWilsonTerm_le_fujiiWilsonConst volume c hr w).trans_lt hw.2.2
  have h1_le : 1 ≤ fujiiWilsonTerm volume c r w :=
    one_le_fujiiWilsonTerm measure_ball_lt_top hwB_pos
  have hball := setLIntegral_log_pos_div_le_fujiiWilsonTerm_sub_one hw.1 c hr hwB_pos hwB_top
  have hquot_le :
      (∫⁻ y in B,
          ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B ≤
        2 ^ Fintype.card ι * (fujiiWilsonTerm volume c r w - 1) :=
    ENNReal.div_le_of_le_mul hball
  have hquot_real :
      ((∫⁻ y in B,
          ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
            w y ∂volume) / μw B).toReal ≤
        2 ^ Fintype.card ι * ((fujiiWilsonTerm volume c r w).toReal - 1) := by
    have hfin : 2 ^ Fintype.card ι * (fujiiWilsonTerm volume c r w - 1) ≠ ∞ :=
      (ENNReal.mul_lt_top (by norm_num) (tsub_le_self.trans_lt hterm_lt)).ne
    have hto := ENNReal.toReal_mono hfin hquot_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_sub_of_le h1_le hterm_lt.ne, ENNReal.toReal_one] at hto
  refine (setLAverage_log_sub_setAverage_withDensity_le_posPart hw c hr).trans ?_
  calc 8 * ((∫⁻ y in B,
        ENNReal.ofReal (max 0 (Real.log ((w y).toReal / (⨍⁻ z in B, w z ∂volume).toReal))) *
          w y ∂volume) / μw B).toReal
    _ ≤ 8 * (2 ^ Fintype.card ι * ((fujiiWilsonTerm volume c r w).toReal - 1)) :=
        mul_le_mul_of_nonneg_left hquot_real (by norm_num)
    _ = 8 * 2 ^ Fintype.card ι * ((fujiiWilsonTerm volume c r w).toReal - 1) := by ring


end LogAinftyAndWeightedBMO

end MeasureTheory
