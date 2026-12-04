module

public import PaperLib.Analysis.HarmonicAnalysis.HaarUnconditional.Burkholder

import PaperLib.Analysis.BanachLocalTheory.Kahane
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Haar Type (`1 < p ≤ 2`) and Cotype (`1 < p ≤ 2`, `2 ≤ p < ∞`) Estimates on `L^p([0, 1])`

This module establishes the finite and infinite Haar type and cotype inequalities for
`haarUnconditionalBasis 𝕜 p hp1 hp_top` via Khintchine–Kahane
(`TauCeti.rademacherMomentKhintchine`), Minkowski's reverse integral inequality, and
Burkholder's unconditionality constant:
- Haar upper `ℓ^p` type (`1 < p ≤ 2`) and its normalized variant,
- Haar lower `ℓ^2` cotype (`1 < p ≤ 2`) and `ℓ^p` cotype (`2 ≤ p < ∞`),
- unified `max p 2` cotype series bounds (`∑' k, ‖coord k f‖^(max p 2) * ‖u k‖^(max p 2) ≤ ...`).

## Main declarations

* `MeasureTheory.unitInterval.norm_sum_smul_haarUnconditionalBasis_le_of_le_two`
* `MeasureTheory.unitInterval.norm_sum_smul_normalize_haarUnconditionalBasis_le_of_le_two`
* `MeasureTheory.unitInterval.sum_norm_sq_haarUnconditionalBasis_le`
* `MeasureTheory.unitInterval.sum_norm_rpow_haarUnconditionalBasis_le`
* `MeasureTheory.unitInterval.tsum_norm_coord_sq_haarUnconditionalBasis_le`
* `MeasureTheory.unitInterval.tsum_norm_coord_rpow_haarUnconditionalBasis_le`
* `MeasureTheory.unitInterval.tsum_norm_coord_cotype_haarUnconditionalBasis_le`
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace MeasureTheory.unitInterval
open TauCeti.unitInterval
open PaperLib.BanachLocalTheory
section HaarTypeCotype

private lemma rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hr0.le hr1).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι) {r : ℝ}
    (hr1 : 1 ≤ r) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (zero_lt_one.trans_le hr1).ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _).trans
      (Real.add_rpow_le_rpow_add (hf a (Finset.mem_insert_self _ _))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hr1)

private lemma coeFn_sum_units_smul {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {p : ℝ≥0∞}
    (f : ι → Lp 𝕜 p (volume : Measure I)) (ε : ι → ℤˣ) :
    ⇑(∑ i, ε i • f i) =ᵐ[volume] fun x : I ↦ ∑ i, ε i • f i x := by
  have ht : ∀ i : ι, ⇑(ε i • f i) =ᵐ[volume] fun x : I ↦ ε i • f i x := fun i ↦ Lp.coeFn_smul _ _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ ε i • f i, ae_all_iff.2 ht] with x h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ h2 i

private lemma expect_lp_norm_rpow_eq_integral {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (f : ι → Lp 𝕜 p (volume : Measure I)) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ^ p.toReal =
      ∫ x : I, 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  simp_rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]
  rw [Fintype.expect_eq_sum_div_card, ← MeasureTheory.integral_finsetSum _ fun ε _ ↦
    (Lp.memLp (∑ i, ε i • f i)).integrable_norm_rpow hp0 hp_top, ← integral_div]
  refine integral_congr_ae ((ae_all_iff.2 (coeFn_sum_units_smul f)).mono fun x hx ↦ ?_)
  dsimp only; rw [Fintype.expect_eq_sum_div_card]; congr 1
  exact Finset.sum_congr rfl fun ε _ ↦ by rw [hx ε]

private lemma integrable_expect_rademacher {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (f : ι → Lp 𝕜 p (volume : Measure I)) :
    Integrable (fun x : I ↦ 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  simp_rw [Fintype.expect_eq_sum_div_card]
  refine (MeasureTheory.integrable_finsetSum _ fun ε _ ↦ ?_).div_const _
  exact ((Lp.memLp (∑ i, ε i • f i)).integrable_norm_rpow hp0 hp_top).congr
    ((coeFn_sum_units_smul f ε).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

private lemma rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment {ι 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] {p : ℝ} (hp1 : 1 ≤ p) (y : ι → 𝕜) :
    (∑ i, ‖y i‖ ^ 2) ^ (p / 2) ≤ (Real.sqrt 2) ^ p * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have h2 : (∑ i, ‖y i‖ ^ 2) ^ (1 / 2 : ℝ) = TauCeti.rademacherSecondMoment y := by
    rw [TauCeti.rademacherSecondMoment_def, TauCeti.expect_norm_sum_units_smul_sq 𝕜,
      Real.sqrt_eq_rpow]
  have hle :
      TauCeti.rademacherSecondMoment y ≤
        Real.sqrt 2 * TauCeti.rademacherMomentKhintchine p y := by
    calc TauCeti.rademacherSecondMoment y
        = Real.sqrt 2 * ((1 / Real.sqrt 2) * TauCeti.rademacherSecondMoment y) := by field_simp
      _ ≤ Real.sqrt 2 * TauCeti.rademacherMomentKhintchine p y := mul_le_mul_of_nonneg_left
          ((one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one y).trans
            (TauCeti.rademacherMoment_mono zero_lt_one hp1 y)) (Real.sqrt_nonneg _)
  have hpow := Real.rpow_le_rpow (TauCeti.rademacherSecondMoment_nonneg _) hle hp_pos.le
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg_khintchine _ _),
    TauCeti.rademacherMoment_rpow_khintchine hp_pos.ne', ← h2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * p = p / 2 by ring] at hpow
  exact hpow

private lemma minkowski_sum_rpow_le_integral {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {a : ι → I → ℝ} (ha_nonneg : ∀ i x, 0 ≤ a i x)
    (ha_int : ∀ i, Integrable (fun x ↦ a i x ^ r)) :
    (∑ i, (∫ x : I, a i x ^ r) ^ (1 / r)) ^ r ≤ ∫ x : I, (∑ i, a i x) ^ r := by
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simp only [div_one, Real.rpow_one]
    exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ by
      simpa [Real.rpow_one] using ha_int i).symm.le
  let c : ι → ℝ := fun i ↦ (∫ x : I, a i x ^ r) ^ (1 / r)
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (ha_nonneg i x) _) _
  let S : ℝ := ∑ i, c i
  rcases (Finset.sum_nonneg fun i _ ↦ hc0 i).eq_or_lt with hS_eq | hS_pos
  · rw [show (∑ i, (∫ x : I, a i x ^ r) ^ (1 / r)) = 0 from hS_eq.symm, Real.zero_rpow hr0.ne']
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ha_nonneg i x) _
  have hconj : (1 / r).HolderConjugate (1 / (1 - r)) :=
    Real.holderConjugate_iff.2 ⟨(one_lt_div hr0).2 hr_lt, by simp [one_div]⟩
  have ha_meas : ∀ i, AEMeasurable (fun x : I ↦ a i x) volume := fun i ↦
    ((ha_int i).aestronglyMeasurable.aemeasurable.pow_const (1 / r)).congr
      (ae_of_all _ fun x ↦ by
        dsimp only; rw [← Real.rpow_mul (ha_nonneg i x), mul_one_div_cancel hr0.ne', Real.rpow_one])
  have hint_sum : Integrable (fun x : I ↦ (∑ i, a i x) ^ r) := by
    have hsm : AEMeasurable (fun x : I ↦ ∑ i, a i x) volume :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ha_meas i
    refine Integrable.mono' (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ ha_int i)
      (hsm.pow_const r).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ha_nonneg i x) _)]
    exact rpow_sum_le_sum_rpow_of_le_one Finset.univ hr0 hr_lt.le fun i _ ↦ ha_nonneg i x
  have hpt : ∀ x : I, ∑ i, a i x ^ r * c i ^ (1 - r) ≤ (∑ i, a i x) ^ r * S ^ (1 - r) := fun x ↦ by
    have hho := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj
      (f := fun i ↦ a i x ^ r) (g := fun i ↦ c i ^ (1 - r))
      (fun i _ ↦ Real.rpow_nonneg (ha_nonneg i x) _) (fun i _ ↦ Real.rpow_nonneg (hc0 i) _)
    have h1 : (∑ i, (a i x ^ r) ^ (1 / r)) ^ (1 / (1 / r)) = (∑ i, a i x) ^ r := by
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Real.rpow_mul (ha_nonneg i x), mul_one_div_cancel hr0.ne', Real.rpow_one]
      · simp
    have h2 : (∑ i, (c i ^ (1 - r)) ^ (1 / (1 - r))) ^ (1 / (1 / (1 - r))) = S ^ (1 - r) := by
      rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (hc0 i), mul_one_div_cancel (sub_ne_zero.2 hr_lt.ne'), Real.rpow_one],
        one_div_one_div]
    rwa [h1, h2] at hho
  have hint_lhs : ∫ x : I, ∑ i, a i x ^ r * c i ^ (1 - r) = S := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ (ha_int i).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, show ∫ x : I, a i x ^ r = c i ^ r from by
      dsimp [c]; rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (ha_nonneg i x) _),
        one_div_mul_cancel hr0.ne', Real.rpow_one]]
    rcases (hc0 i).eq_or_lt with hci0 | hci_pos
    · rw [← hci0, Real.zero_rpow hr0.ne', zero_mul]
    · rw [← Real.rpow_add hci_pos, add_sub_cancel, Real.rpow_one]
  have hint_mono : S ≤ (∫ x : I, (∑ i, a i x) ^ r) * S ^ (1 - r) :=
    hint_lhs.symm.trans_le ((integral_mono (MeasureTheory.integrable_finsetSum _ fun i _ ↦
      (ha_int i).mul_const _) (hint_sum.mul_const _) hpt).trans_eq (integral_mul_const _ _))
  nth_rw 1 [show S = S ^ r * S ^ (1 - r) from by
    rw [← Real.rpow_add hS_pos, add_sub_cancel, Real.rpow_one]] at hint_mono
  exact le_of_mul_le_mul_right hint_mono (Real.rpow_pos_of_pos hS_pos _)

private lemma lp_expect_rpow_le_sum_rpow_of_le_two {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p (volume : Measure I)) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ^ p.toReal ≤ ∑ i, ‖f i‖ ^ p.toReal := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr2 : p.toReal ≤ 2 := by
    rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono (by norm_num) hp2
  have hpt : ∀ x : I, 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal ≤ ∑ i, ‖f i x‖ ^ p.toReal :=
    fun x ↦ by
      have hmom : 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal =
          TauCeti.rademacherMomentKhintchine p.toReal (fun i ↦ f i x) ^ p.toReal :=
        (TauCeti.rademacherMoment_rpow_khintchine hpr.ne' _).symm
      have hmono := Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg_khintchine _ _)
        (TauCeti.rademacherMoment_mono hpr hpr2 (fun i ↦ f i x)) hpr.le
      rw [TauCeti.rademacherMoment_two_eq_rademacherSecondMoment,
        TauCeti.rademacherSecondMoment_def, TauCeti.expect_norm_sum_units_smul_sq 𝕜,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * p.toReal = p.toReal / 2 by ring] at hmono
      have hsum_le := rpow_sum_le_sum_rpow_of_le_one Finset.univ (r := p.toReal / 2)
        (by positivity) (by linarith [hpr2]) (f := fun i ↦ ‖f i x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      have hterm : ∀ i : ι, (‖f i x‖ ^ 2) ^ (p.toReal / 2) = ‖f i x‖ ^ p.toReal := fun i ↦ by
        rw [← Real.rpow_natCast (‖f i x‖) 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at hsum_le
      exact hmom ▸ hmono.trans hsum_le
  rw [expect_lp_norm_rpow_eq_integral hp_top f]
  calc ∫ x : I, 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal
      ≤ ∫ x : I, ∑ i, ‖f i x‖ ^ p.toReal := integral_mono (integrable_expect_rademacher hp_top f)
          (MeasureTheory.integrable_finsetSum _ fun i _ ↦
            (Lp.memLp (f i)).integrable_norm_rpow hp0 hp_top) hpt
    _ = ∑ i, ‖f i‖ ^ p.toReal := by
        rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
          (Lp.memLp (f i)).integrable_norm_rpow hp0 hp_top]
        simp_rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]

private lemma lp_sum_sq_le_two_mul_expect_rpow_of_le_two {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p (volume : Measure I)) :
    (∑ i, ‖f i‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      Real.sqrt 2 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top Fact.out
  have hpr2 : p.toReal ≤ 2 := by
    rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono (by norm_num) hp2
  have hterm : ∀ i (x : I), (‖f i x‖ ^ 2) ^ (p.toReal / 2) = ‖f i x‖ ^ p.toReal := fun i x ↦ by
    rw [← Real.rpow_natCast (‖f i x‖) 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hmink :
      (∑ i, ‖f i‖ ^ 2) ^ (p.toReal / 2) ≤ ∫ x : I, (∑ i, ‖f i x‖ ^ 2) ^ (p.toReal / 2) := by
    have hm := minkowski_sum_rpow_le_integral (r := p.toReal / 2) (by positivity)
      (by linarith [hpr2])
      (a := fun i x ↦ ‖f i x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) fun i ↦ by
        simp_rw [hterm]; exact (Lp.memLp (f i)).integrable_norm_rpow hp0 hp_top
    rw [Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [hterm, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f i)]
      rw [← Real.rpow_mul (norm_nonneg _), one_div_div,
        mul_div_cancel₀ _ hpr.ne', Real.rpow_two]] at hm
    exact hm
  have hint_lhs : Integrable (fun x : I ↦ (∑ i, ‖f i x‖ ^ 2) ^ (p.toReal / 2)) := by
    have hsm : AEMeasurable (fun x : I ↦ ∑ i, ‖f i x‖ ^ 2) volume :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Lp.aestronglyMeasurable (f i)).norm.aemeasurable.pow_const 2
    refine Integrable.mono' (MeasureTheory.integrable_finsetSum (Finset.univ : Finset ι) fun i _ ↦
      (Lp.memLp (f i)).integrable_norm_rpow hp0 hp_top)
      (hsm.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
    have hle := rpow_sum_le_sum_rpow_of_le_one Finset.univ (r := p.toReal / 2) (by positivity)
      (by linarith [hpr2]) (f := fun i ↦ ‖f i x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    rwa [Finset.sum_congr rfl fun i _ ↦ hterm i x] at hle
  have hcombined : (∑ i, ‖f i‖ ^ 2) ^ (p.toReal / 2) ≤
      (Real.sqrt 2) ^ p.toReal * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ^ p.toReal := by
    calc (∑ i, ‖f i‖ ^ 2) ^ (p.toReal / 2) ≤ ∫ x : I, (∑ i, ‖f i x‖ ^ 2) ^ (p.toReal / 2) := hmink
      _ ≤ ∫ x : I, (Real.sqrt 2) ^ p.toReal * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal :=
          integral_mono hint_lhs ((integrable_expect_rademacher hp_top f).const_mul _)
            fun x ↦ rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment hpr1 (fun i ↦ f i x)
      _ = _ := by rw [integral_const_mul, expect_lp_norm_rpow_eq_integral hp_top f]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    hcombined (one_div_pos.2 hpr).le
  rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show p.toReal / 2 * (1 / p.toReal) = 1 / 2 by field_simp,
    Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one] at hrpow

private lemma lp_sum_rpow_le_two_mul_expect_rpow_of_two_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    (f : ι → Lp 𝕜 p (volume : Measure I)) :
    (∑ i, ‖f i‖ ^ p.toReal) ^ (1 / p.toReal) ≤
      Real.sqrt 2 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr2 : 2 ≤ p.toReal := by
    rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono hp_top hp2
  have hpt : ∀ x : I, ∑ i : ι, ‖f i x‖ ^ p.toReal ≤
      (Real.sqrt 2) ^ p.toReal * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal := fun x ↦ by
    have hsum := sum_rpow_le_rpow_sum_of_one_le Finset.univ (by linarith [hpr2] : 1 ≤ p.toReal / 2)
      (f := fun i ↦ ‖f i x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_congr rfl fun i _ ↦ show (‖f i x‖ ^ 2) ^ (p.toReal / 2) = ‖f i x‖ ^ p.toReal by
      rw [← Real.rpow_natCast (‖f i x‖) 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring] at hsum
    exact hsum.trans (rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment (by linarith [hpr2])
      (fun i ↦ f i x))
  have hint_mono : ∑ i, ‖f i‖ ^ p.toReal ≤
      (Real.sqrt 2) ^ p.toReal * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ^ p.toReal := by
    calc ∑ i, ‖f i‖ ^ p.toReal
        = ∫ x : I, ∑ i, ‖f i x‖ ^ p.toReal := by
          rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
            (Lp.memLp (f i)).integrable_norm_rpow hp0 hp_top]
          simp_rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]
      _ ≤ ∫ x : I, (Real.sqrt 2) ^ p.toReal * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i x‖ ^ p.toReal :=
          integral_mono (MeasureTheory.integrable_finsetSum _ fun i _ ↦
            (Lp.memLp (f i)).integrable_norm_rpow hp0 hp_top)
            ((integrable_expect_rademacher hp_top f).const_mul _) hpt
      _ = _ := by rw [integral_const_mul, expect_lp_norm_rpow_eq_integral hp_top f]
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_mono
    (one_div_pos.2 hpr).le
  rwa [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one] at hrpow

private lemma expect_rpow_haar_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (A : Finset ℕ) (c : ℕ → 𝕜) :
    (𝔼 ε : A → ℤˣ, ‖∑ k : A, ε k • (c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)‖ ^ p.toReal) ^
        (1 / p.toReal) ≤
      2 * burkholderHaarConst p * ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hK := burkholderHaarConst_pos hp1 hp_top
  have h1 : 𝔼 ε : A → ℤˣ,
      ‖∑ k : A, ε k • (c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)‖ ^ p.toReal ≤
      (2 * burkholderHaarConst p *
        ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖) ^ p.toReal := by
    refine (Finset.expect_le_expect fun ε _ ↦ ?_).trans_eq
      (Finset.expect_const Finset.univ_nonempty _)
    let ε' : ℕ → ℤˣ := fun k ↦ if hk : k ∈ A then ε ⟨k, hk⟩ else 1
    rw [show (∑ k : A, ε k • (c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)) =
        ∑ k ∈ A, ε' k • (c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k) by
      rw [← Finset.sum_attach A fun k ↦ ε' k • (c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [ε']]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_sum_units_smul_haarUnconditionalBasis_le 𝕜 hp1 hp_top A ε' c) hpr.le
  have h2 := Real.rpow_le_rpow (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h1
    (one_div_pos.2 hpr).le
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hpr.ne', Real.rpow_one] at h2

/-- **Haar upper `ℓ^p` type estimate (`1 < p ≤ 2`)**. -/
theorem norm_sum_smul_haarUnconditionalBasis_le_of_le_two (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) (A : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne k‖ ≤
      2 * burkholderHaarConst p *
        (∑ k ∈ A, ‖c k • haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne k‖ ^
          p.toReal) ^ (1 / p.toReal) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hK := burkholderHaarConst_pos hp1 hp_top
  let y : A → Lp 𝕜 p (volume : Measure I) := fun k ↦ c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k
  have hε_bound : ∀ ε : A → ℤˣ,
      ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal ≤
        (2 * burkholderHaarConst p) ^ p.toReal * ‖∑ k : A, ε k • y k‖ ^ p.toReal := fun ε ↦ by
    let ε' : ℕ → ℤˣ := fun k ↦ if hk : k ∈ A then ε ⟨k, hk⟩ else 1
    have hbd := norm_sum_units_smul_haarUnconditionalBasis_le 𝕜 hp1 hp_top A ε'
      (fun k ↦ (ε' k : 𝕜) * c k)
    rw [show (∑ k ∈ A, ε' k • (((ε' k : 𝕜) * c k) • haarUnconditionalBasis 𝕜 p hp1 hp_top k)) =
        ∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k from
      Finset.sum_congr rfl fun k _ ↦ by rcases Int.units_eq_one_or (ε' k) with h | h <;> simp [h],
      show (∑ k ∈ A, ((ε' k : 𝕜) * c k) • haarUnconditionalBasis 𝕜 p hp1 hp_top k) =
        ∑ k : A, ε k • y k from by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach A fun k ↦
        ((ε' k : 𝕜) * c k) • haarUnconditionalBasis 𝕜 p hp1 hp_top k]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rcases Int.units_eq_one_or (ε k) with h | h <;> simp [ε', y, h]] at hbd
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hbd hpr.le
  have hexp : ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal ≤
      (2 * burkholderHaarConst p) ^ p.toReal * 𝔼 ε : A → ℤˣ, ‖∑ k : A, ε k • y k‖ ^ p.toReal :=
    calc ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal
        = 𝔼 ε : A → ℤˣ, ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal := by
          simp
      _ ≤ 𝔼 ε : A → ℤˣ, (2 * burkholderHaarConst p) ^ p.toReal * ‖∑ k : A, ε k • y k‖ ^ p.toReal :=
          Finset.expect_le_expect fun ε _ ↦ hε_bound ε
      _ = _ := by rw [← Finset.mul_expect]
  have hsum_y : ∑ k : A, ‖y k‖ ^ p.toReal =
      ∑ k ∈ A, ‖c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal :=
    Finset.sum_attach A fun k ↦ ‖c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (hexp.trans (mul_le_mul_of_nonneg_left
      ((lp_expect_rpow_le_sum_rpow_of_le_two hp2 y).trans_eq hsum_y)
      (Real.rpow_nonneg (by positivity) _))) (one_div_pos.2 hpr).le
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hpr.ne', Real.rpow_one] at hrpow

/-- Normalized Haar upper `ℓ^p` estimate for `1 < p ≤ 2`. -/
theorem norm_sum_smul_normalize_haarUnconditionalBasis_le_of_le_two (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) (A : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ k ∈ A, c k • (haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne).normalize k‖ ≤
      2 * burkholderHaarConst p * (∑ k ∈ A, ‖c k‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  let u := haarUnconditionalBasis 𝕜 p hp1 hp_top
  let c' : ℕ → 𝕜 := fun k ↦ c k * ((‖u k‖ : ℝ) : 𝕜)⁻¹
  rw [show (∑ k ∈ A, c k • u.normalize k) = ∑ k ∈ A, c' k • u k from
    Finset.sum_congr rfl fun k _ ↦ by rw [GeneralSchauderBasis.normalize_apply, smul_smul]]
  refine (norm_sum_smul_haarUnconditionalBasis_le_of_le_two 𝕜 hp1 hp2 A c').trans_eq ?_
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [norm_smul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (u.norm_pos k),
      mul_assoc, inv_mul_cancel₀ (u.norm_pos k).ne', mul_one]

/-- **Lower `ℓ^2` Haar cotype estimate (`1 < p ≤ 2`)**. -/
theorem sum_norm_sq_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) (A : Finset ℕ) (c : ℕ → 𝕜) :
    (∑ k ∈ A, ‖c k • haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne k‖ ^ 2) ^
        (1 / 2 : ℝ) ≤
      2 * Real.sqrt 2 * burkholderHaarConst p *
        ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne k‖ := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hcot := lp_sum_sq_le_two_mul_expect_rpow_of_le_two hp2
    (fun k : A ↦ c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)
  rw [Finset.univ_eq_attach,
    Finset.sum_attach A fun k ↦ ‖c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ 2] at hcot
  exact hcot.trans ((mul_le_mul_of_nonneg_left (expect_rpow_haar_le 𝕜 hp1 hp_top A c)
    (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- **Lower `ℓ^p` Haar cotype estimate (`2 ≤ p < ∞`)**. -/
theorem sum_norm_rpow_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) (A : Finset ℕ) (c : ℕ → 𝕜) :
    (∑ k ∈ A, ‖c k • haarUnconditionalBasis 𝕜 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)
        hp_top k‖ ^ p.toReal) ^ (1 / p.toReal) ≤
      2 * Real.sqrt 2 * burkholderHaarConst p *
        ‖∑ k ∈ A, c k • haarUnconditionalBasis 𝕜 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)
          hp_top k‖ := by
  have hp1 : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2
  have hcot := lp_sum_rpow_le_two_mul_expect_rpow_of_two_le hp2 hp_top
    (fun k : A ↦ c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)
  rw [Finset.univ_eq_attach,
    Finset.sum_attach A fun k ↦ ‖c k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ p.toReal] at hcot
  exact hcot.trans ((mul_le_mul_of_nonneg_left (expect_rpow_haar_le 𝕜 hp1 hp_top A c)
    (Real.sqrt_nonneg _)).trans_eq (by ring))

private lemma tsum_norm_coord_rpow_of_range_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {q : ℝ} (hq : 0 < q) (f : Lp 𝕜 p (volume : Measure I))
    (hfin_range : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ‖(haarUnconditionalBasis 𝕜 p hp1 hp_top).coord k f •
        haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ q) ^ (1 / q) ≤
      2 * Real.sqrt 2 * burkholderHaarConst p *
        ‖∑ k ∈ Finset.range N, (haarUnconditionalBasis 𝕜 p hp1 hp_top).coord k f •
          haarUnconditionalBasis 𝕜 p hp1 hp_top k‖) :
    Summable (fun k ↦ ‖(haarUnconditionalBasis 𝕜 p hp1 hp_top).coord k f‖ ^ q *
      ‖haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ q) ∧
    (∑' k, ‖(haarUnconditionalBasis 𝕜 p hp1 hp_top).coord k f‖ ^ q *
      ‖haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ q) ≤
      (2 * Real.sqrt 2 * burkholderHaarConst p * ‖f‖) ^ q := by
  let u := haarUnconditionalBasis 𝕜 p hp1 hp_top
  have hK := burkholderHaarConst_pos hp1 hp_top
  have hfin : ∀ A : Finset ℕ, ∑ k ∈ A, ‖u.coord k f‖ ^ q * ‖u k‖ ^ q ≤
      (2 * Real.sqrt 2 * burkholderHaarConst p * ‖f‖) ^ q := fun A ↦ by
    let N : ℕ := A.sup id + 1
    have hAN : A ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hsub : ∑ k ∈ A, ‖u.coord k f • u k‖ ^ q ≤
        ∑ k ∈ Finset.range N, ‖u.coord k f • u k‖ ^ q :=
      Finset.sum_le_sum_of_subset_of_nonneg hAN fun _ _ _ ↦ by positivity
    have hproj_eq : (∑ k ∈ Finset.range N, u.coord k f • u k) = dyadicProjLp 𝕜 p N f := by
      have hpr_eq : (∑ k ∈ Finset.range N, u.coord k f • u k) =
          (haarSchauderBasis 𝕜 p hp_top).proj N f := by
        rw [SchauderBasis.proj_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show u.coord k = (haarSchauderBasis 𝕜 p hp_top).coord k from
            congrFun (haarUnconditionalBasis_coord 𝕜 hp1 hp_top) k,
            haarUnconditionalBasis_apply, haarSchauderBasis_apply]
      rw [hpr_eq, haarSchauderBasis_proj]
    have h1q : ∑ k ∈ Finset.range N, ‖u.coord k f • u k‖ ^ q ≤
        (2 * Real.sqrt 2 * burkholderHaarConst p * ‖dyadicProjLp 𝕜 p N f‖) ^ q := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _) (hfin_range N) hq.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hq.ne', Real.rpow_one, hproj_eq] at hpow
    have hnorm := (dyadicProjLp 𝕜 p N).le_of_opNorm_le (norm_dyadicProjLp_le 𝕜 p N) f
    rw [one_mul ‖f‖] at hnorm
    simp_rw [show ∀ k, ‖u.coord k f‖ ^ q * ‖u k‖ ^ q = ‖u.coord k f • u k‖ ^ q from fun k ↦ by
      rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]]
    exact hsub.trans (h1q.trans (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hnorm (by positivity)) hq.le))
  have hs := summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- **Lower `ℓ^2` Haar cotype series estimate (`1 < p ≤ 2`)**. -/
theorem tsum_norm_coord_sq_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) (f : Lp 𝕜 p (volume : Measure I)) :
    Summable (fun k ↦
      ‖(haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne).coord k f‖ ^ 2 *
        ‖haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne k‖ ^ 2) ∧
    (∑' k,
      ‖(haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne).coord k f‖ ^ 2 *
        ‖haarUnconditionalBasis 𝕜 p hp1 (hp2.trans_lt (by norm_num)).ne k‖ ^ 2) ≤
      (2 * Real.sqrt 2 * burkholderHaarConst p * ‖f‖) ^ 2 := by
  simpa only [Real.rpow_two] using tsum_norm_coord_rpow_of_range_le 𝕜 hp1
    (hp2.trans_lt (by norm_num)).ne (q := 2) zero_lt_two f fun N ↦ by
    simpa only [Real.rpow_two] using sum_norm_sq_haarUnconditionalBasis_le 𝕜 hp1 hp2
      (Finset.range N) (fun k ↦ (haarUnconditionalBasis 𝕜 p hp1 _).coord k f)

/-- **Lower `ℓ^p` Haar cotype series estimate (`2 ≤ p < ∞`)**. -/
theorem tsum_norm_coord_rpow_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    Summable (fun k ↦
      ‖(haarUnconditionalBasis 𝕜 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)
        hp_top).coord k f‖ ^ p.toReal *
        ‖haarUnconditionalBasis 𝕜 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)
          hp_top k‖ ^ p.toReal) ∧
    (∑' k,
      ‖(haarUnconditionalBasis 𝕜 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)
        hp_top).coord k f‖ ^ p.toReal *
        ‖haarUnconditionalBasis 𝕜 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)
          hp_top k‖ ^ p.toReal) ≤
      (2 * Real.sqrt 2 * burkholderHaarConst p * ‖f‖) ^ p.toReal :=
  tsum_norm_coord_rpow_of_range_le 𝕜 ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2) hp_top
    (ENNReal.toReal_pos
      (zero_lt_one.trans ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2)).ne' hp_top)
    f fun N ↦ sum_norm_rpow_haarUnconditionalBasis_le 𝕜 hp2 hp_top (Finset.range N)
      (fun k ↦ (haarUnconditionalBasis 𝕜 p _ hp_top).coord k f)

/-- **Unified `max p 2` Haar cotype series bound for all `1 < p < ∞`**. -/
theorem tsum_norm_coord_cotype_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    Summable (fun k ↦
      ‖(haarUnconditionalBasis 𝕜 p hp1 hp_top).coord k f‖ ^ max p.toReal 2 *
        ‖haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ max p.toReal 2) ∧
    (∑' k,
      ‖(haarUnconditionalBasis 𝕜 p hp1 hp_top).coord k f‖ ^ max p.toReal 2 *
        ‖haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ^ max p.toReal 2) ≤
      (2 * Real.sqrt 2 * burkholderHaarConst p * ‖f‖) ^ max p.toReal 2 := by
  rcases le_or_gt p 2 with hp2 | hp2
  · have hpr2 : p.toReal ≤ 2 := by
      rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono (by norm_num) hp2
    simpa only [max_eq_right hpr2, Real.rpow_two] using
      tsum_norm_coord_sq_haarUnconditionalBasis_le 𝕜 hp1 hp2 f
  · have hpr2 : 2 ≤ p.toReal := by
      rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono hp_top hp2.le
    simpa only [max_eq_left hpr2] using
      tsum_norm_coord_rpow_haarUnconditionalBasis_le 𝕜 hp2.le hp_top f

end HaarTypeCotype
end MeasureTheory.unitInterval
