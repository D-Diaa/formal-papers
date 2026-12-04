module

public import PaperLib.Analysis.HarmonicAnalysis.HaarUnconditional.Basis
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence

import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Burkholder Bellman-Function Unconditionality of the Haar Basis (`1 < p < ∞`)

This module proves Burkholder's sharp Haar unconditionality inequality
(`burkholderHaarConst p = max (p - 1) (p - 1)⁻¹`) via Burkholder's Bellman function
and `L^p` duality for `1 < p < ∞`, upgrading `haarSchauderBasis 𝕜 p hp_top`
to an `UnconditionalSchauderBasis` (`haarUnconditionalBasis`) with bounded coordinate-domination
multipliers.

## Main declarations

* `MeasureTheory.unitInterval.burkholderHaarConst`,
  `MeasureTheory.unitInterval.burkholderHaarConst_of_two_le`,
  `MeasureTheory.unitInterval.burkholderHaarConst_of_lt_two`,
  `MeasureTheory.unitInterval.haarBasis_real_sign_multiplier_norm_le`,
  `MeasureTheory.unitInterval.norm_proj_haarBasis_le`,
  `MeasureTheory.unitInterval.norm_proj_haarSchauderBasis_le`
* `MeasureTheory.unitInterval.haarUnconditionalBasis`,
  `MeasureTheory.unitInterval.nnnormProjBound_haarUnconditionalBasis_real_le`,
  `MeasureTheory.unitInterval.nnnormProjBound_haarUnconditionalBasis_le`,
  `MeasureTheory.unitInterval.isNormalized_normalize_haarUnconditionalBasis`,
  `MeasureTheory.unitInterval.norm_coord_normalize_haarUnconditionalBasis`,
  `MeasureTheory.unitInterval.norm_sum_units_smul_haarUnconditionalBasis_le`,
  `MeasureTheory.unitInterval.norm_sum_smul_haarUnconditionalBasis_le_of_norm_le`
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace MeasureTheory.unitInterval
open TauCeti.unitInterval
section Burkholder
open TauCeti.MeasureTheory

private abbrev reLpOp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) :=
  (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).compLpL p volume

private abbrev imLpOp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) :=
  (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).compLpL p volume

private abbrev ofRealLpOp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure I) →L[ℝ] Lp 𝕜 p (volume : Measure I) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)).compLpL p volume

private lemma norm_ofRealLpOp_le (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure I)) : ‖ofRealLpOp 𝕜 p f‖ ≤ ‖f‖ :=
  ((ofRealLpOp 𝕜 p).le_of_opNorm_le ((ContinuousLinearMap.norm_compLpL_le _).trans
    (by rw [ContinuousLinearMap.norm_toSpanSingleton, norm_one])) f).trans_eq (one_mul _)

private lemma clm_haarSchauderBasis_coord (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (φ : 𝕜 →L[ℝ] ℝ) (n : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    φ ((haarSchauderBasis 𝕜 p hp).coord n f) =
      (haarBasis ℝ p hp).coord n (φ.compLpL p volume f) := by
  rw [haarSchauderBasis_coord_apply 𝕜 hp n f, haarBasis_coord_apply hp n (φ.compLpL p volume f),
    ← RCLike.ofReal_natCast, ← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul,
    ← φ.integral_comp_comm (integrable_mul_haarFun f n)]
  congr 1; refine integral_congr_ae ((φ.coeFn_compLpL f).mono fun x hx ↦ ?_)
  change φ (f x * (haarFun n x : 𝕜)) = (φ.compLpL p volume f) x * haarFun n x
  rw [hx, mul_comm (f x), ← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul, mul_comm]

/-- Burkholder's sharp Haar unconditionality constant `max (p - 1) (p - 1)⁻¹` for `1 < p < ∞`. -/
@[expose] def burkholderHaarConst (p : ℝ≥0∞) : ℝ := max (p.toReal - 1) (p.toReal - 1)⁻¹

theorem burkholderHaarConst_def (p : ℝ≥0∞) :
    burkholderHaarConst p = max (p.toReal - 1) (p.toReal - 1)⁻¹ := (rfl)

theorem one_le_burkholderHaarConst {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    1 ≤ burkholderHaarConst p := by
  have hpr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  rw [burkholderHaarConst_def]; rcases le_total 2 p.toReal with hp2 | hp2
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans ((one_le_inv₀ (by linarith)).2 (by linarith)) (le_max_right _ _)

theorem burkholderHaarConst_pos {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    0 < burkholderHaarConst p := zero_lt_one.trans_le (one_le_burkholderHaarConst hp1 hp_top)

theorem burkholderHaarConst_of_two_le {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) :
    burkholderHaarConst p = p.toReal - 1 := by
  have hpr : 2 ≤ p.toReal := by
    rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono hp_top hp2
  rw [burkholderHaarConst_def,
    max_eq_left ((inv_le_one_of_one_le₀ (by linarith)).trans (by linarith))]

theorem burkholderHaarConst_of_lt_two {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    burkholderHaarConst p = (p.toReal - 1)⁻¹ := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr2 : p.toReal ≤ 2 := by
    rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono (by norm_num) hp2
  rw [burkholderHaarConst_def, max_eq_right
    ((by linarith : p.toReal - 1 ≤ 1).trans ((one_le_inv₀ (by linarith)).2 (by linarith)))]

@[simp, grind =] theorem burkholderHaarConst_two : burkholderHaarConst 2 = 1 := by
  rw [burkholderHaarConst_of_two_le le_rfl (by norm_num), ENNReal.toReal_ofNat]; norm_num

private lemma haarFun_const_on_dyadicCell {k n : ℕ} (hk : k < n) {x y : I}
    (hx : x ∈ dyadicCell n) (hy : y ∈ dyadicCell n) : haarFun k x = haarFun k y := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0; · simp [haarFun_zero]
  have hatom : dyadicAtom n x = dyadicAtom n y := by
    rw [(dyadicAtom_eq_iff ⟨le_rfl, by omega⟩).2 hx, (dyadicAtom_eq_iff ⟨le_rfl, by omega⟩).2 hy]
  have hcell (m : ℕ) (hm2n : m < 2 * n) : x ∈ dyadicCell m ↔ y ∈ dyadicCell m := by
    constructor <;> intro hm <;> refine mem_dyadicCell_iff.2 ⟨Nat.log 2 m, ?_⟩
    · rw [dyadicNum_eq_of_dyadicAtom_eq hatom.symm (by rw [mem_dyadicCell.1 hm]; exact hm2n),
        mem_dyadicCell.1 hm]
    · rw [dyadicNum_eq_of_dyadicAtom_eq hatom (by rw [mem_dyadicCell.1 hm]; exact hm2n),
        mem_dyadicCell.1 hm]
  rw [haarFun_of_ne_zero hk0.ne', Pi.sub_apply, Pi.sub_apply, Set.indicator_apply,
    Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply,
    hcell (2 * k) (by omega), hcell (2 * k + 1) (by omega)]

private lemma integrable_burkholderPhi_haarSum {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (a ε : ℕ → ℝ) :
    Integrable (fun x : I ↦
      TauCeti.burkholderPhi p |∑ k ∈ Finset.range n, a k * haarFun k x|
        |∑ k ∈ Finset.range n, (ε k * a k) * haarFun k x|) := by
  have hp1 : 0 < p - 1 := by linarith
  have hcont : Continuous (fun q : ℝ × ℝ ↦ TauCeti.burkholderPhi p |q.1| |q.2|) := by
    simp_rw [TauCeti.burkholderPhi_def]; fun_prop (disch := linarith)
  have hm (b : ℕ → ℝ) : Measurable (fun x : I ↦ ∑ k ∈ Finset.range n, b k * haarFun k x) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_haarFun k)
  let M : ℝ := ∑ k ∈ Finset.range n, (|a k| + |ε k * a k|)
  refine Integrable.of_bound (hcont.measurable.comp ((hm a).prodMk (hm _))).aestronglyMeasurable
    ((2 * M) ^ (p - 1) * (p * M)) (ae_of_all _ fun x ↦ ?_)
  have hle_M (b : ℕ → ℝ) (hb : ∀ k, |b k| ≤ |a k| + |ε k * a k|) :
      |∑ k ∈ Finset.range n, b k * haarFun k x| ≤ M :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul, ← Real.norm_eq_abs (haarFun k x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (norm_haarFun_le k x)).trans (hb k))
  have hf_le := hle_M a fun _ ↦ le_add_of_nonneg_right (abs_nonneg _)
  have hg_le := hle_M (fun k ↦ ε k * a k) fun _ ↦ le_add_of_nonneg_left (abs_nonneg _)
  rw [TauCeti.burkholderPhi_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)]
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha0 : 0 ≤ |∑ k ∈ Finset.range n, a k * haarFun k x| := abs_nonneg _
  have hb0 : 0 ≤ |∑ k ∈ Finset.range n, (ε k * a k) * haarFun k x| := abs_nonneg _
  exact mul_le_mul (Real.rpow_le_rpow (add_nonneg ha0 hb0) (by linarith) hp1.le)
    (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)

private theorem integral_burkholder_haarSum_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (a ε : ℕ → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    ∫ x : I, |∑ k ∈ Finset.range N, (ε k * a k) * haarFun k x| ^ p ≤
      (p - 1) ^ p * ∫ x : I, |∑ k ∈ Finset.range N, a k * haarFun k x| ^ p := by
  have hp_pos : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [Real.zero_rpow hp_pos.ne']
  let S (b : ℕ → ℝ) (n : ℕ) (x : I) : ℝ := ∑ k ∈ Finset.range n, b k * haarFun k x
  let Φ (n : ℕ) : ℝ := ∫ x : I, TauCeti.burkholderPhi p |S a n x| |S (fun k ↦ ε k * a k) n x|
  have hΦ1_nonneg : 0 ≤ Φ 1 := integral_nonneg fun x ↦ by
    have hε0 : |ε 0| = 1 := by rcases hε 0 with h | h <;> simp [h]
    change 0 ≤ TauCeti.burkholderPhi p |S a 1 x| |S (fun k ↦ ε k * a k) 1 x|
    simp only [S, Finset.range_one, Finset.sum_singleton, haarFun_zero, Pi.one_apply, mul_one,
      abs_mul, hε0, one_mul, TauCeti.burkholderPhi_def]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by nlinarith [abs_nonneg (a 0)])
  have hstep : ∀ n : ℕ, 1 ≤ n → Φ n ≤ Φ (n + 1) := fun n hn ↦ by
    have hn_pos : 0 < n := hn
    have hint_n := integrable_burkholderPhi_haarSum hp n a ε
    have hint_n1 := integrable_burkholderPhi_haarSum hp (n + 1) a ε
    have hcompl : ∫ x in (dyadicCell n)ᶜ, TauCeti.burkholderPhi p |S a (n + 1) x|
          |S (fun k ↦ ε k * a k) (n + 1) x| =
        ∫ x in (dyadicCell n)ᶜ, TauCeti.burkholderPhi p |S a n x| |S (fun k ↦ ε k * a k) n x| :=
      setIntegral_congr_fun (measurableSet_dyadicCell n).compl fun x hx ↦ by
        simp [S, Finset.sum_range_succ, haarFun_eq_zero hn_pos hx]
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (by
      rw [volume_dyadicCell hn_pos]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    have hconst_fg : ∀ x ∈ dyadicCell n, S a n x = S a n x₀ ∧
        S (fun k ↦ ε k * a k) n x = S (fun k ↦ ε k * a k) n x₀ := fun x hx ↦
      ⟨Finset.sum_congr rfl fun k hk ↦ by
        rw [haarFun_const_on_dyadicCell (Finset.mem_range.1 hk) hx hx₀],
       Finset.sum_congr rfl fun k hk ↦ by
        rw [haarFun_const_on_dyadicCell (Finset.mem_range.1 hk) hx hx₀]⟩
    have hvol_half (e : ℕ) (he : e < 2) :
        volume.real (dyadicCell (2 * n + e)) = volume.real (dyadicCell n) / 2 := by
      rw [measureReal_def, volume_dyadicCell_two_mul_add hn_pos he, ENNReal.toReal_div,
        ENNReal.toReal_ofNat, measureReal_def]
    have hcell_lhs : ∫ x in dyadicCell n, TauCeti.burkholderPhi p |S a n x|
          |S (fun k ↦ ε k * a k) n x| =
        volume.real (dyadicCell n) *
          TauCeti.burkholderPhi p |S a n x₀| |S (fun k ↦ ε k * a k) n x₀| := by
      rw [setIntegral_congr_fun (measurableSet_dyadicCell n) fun x hx ↦ by
        rw [show S a n x = S a n x₀ from (hconst_fg x hx).1,
          show S (fun k ↦ ε k * a k) n x = S (fun k ↦ ε k * a k) n x₀ from (hconst_fg x hx).2],
        setIntegral_const, smul_eq_mul]
    have hcell_rhs : ∫ x in dyadicCell n, TauCeti.burkholderPhi p |S a (n + 1) x|
          |S (fun k ↦ ε k * a k) (n + 1) x| = (volume.real (dyadicCell n) / 2) *
          (TauCeti.burkholderPhi p |S a n x₀ + a n| |S (fun k ↦ ε k * a k) n x₀ + ε n * a n| +
           TauCeti.burkholderPhi p |S a n x₀ - a n| |S (fun k ↦ ε k * a k) n x₀ - ε n * a n|) := by
      nth_rw 1 [dyadicCell_eq_union hn_pos]
      rw [setIntegral_union disjoint_dyadicCell_two_mul
        (measurableSet_dyadicCell _) hint_n1.integrableOn hint_n1.integrableOn]
      have h0 := hvol_half 0 two_pos; simp only [add_zero] at h0
      have h1 : ∫ x in dyadicCell (2 * n), TauCeti.burkholderPhi p |S a (n + 1) x|
            |S (fun k ↦ ε k * a k) (n + 1) x| = (volume.real (dyadicCell n) / 2) *
            TauCeti.burkholderPhi p |S a n x₀ + a n| |S (fun k ↦ ε k * a k) n x₀ + ε n * a n| := by
        rw [setIntegral_congr_fun (measurableSet_dyadicCell (2 * n)) fun x hx ↦ ?_,
          setIntegral_const, smul_eq_mul, h0]
        have hxn := mem_dyadicCell_of_mem_two_mul_add (e := 0) hn_pos two_pos hx
        change TauCeti.burkholderPhi p |S a (n + 1) x| |S (fun k ↦ ε k * a k) (n + 1) x| = _
        simp only [S, Finset.sum_range_succ, haarFun_eq_one hn_pos hx, mul_one,
          (hconst_fg x hxn).1, (hconst_fg x hxn).2]
      have h2 : ∫ x in dyadicCell (2 * n + 1), TauCeti.burkholderPhi p |S a (n + 1) x|
            |S (fun k ↦ ε k * a k) (n + 1) x| = (volume.real (dyadicCell n) / 2) *
            TauCeti.burkholderPhi p |S a n x₀ - a n| |S (fun k ↦ ε k * a k) n x₀ - ε n * a n| := by
        rw [setIntegral_congr_fun (measurableSet_dyadicCell (2 * n + 1)) fun x hx ↦ ?_,
          setIntegral_const, smul_eq_mul, hvol_half 1 one_lt_two]
        have hxn := mem_dyadicCell_of_mem_two_mul_add hn_pos one_lt_two hx
        change TauCeti.burkholderPhi p |S a (n + 1) x| |S (fun k ↦ ε k * a k) (n + 1) x| = _
        simp only [S, Finset.sum_range_succ, haarFun_eq_neg_one hn_pos hx, mul_neg_one,
          ← sub_eq_add_neg, (hconst_fg x hxn).1, (hconst_fg x hxn).2]
      rw [h1, h2, mul_add]
    have hεn : |ε n| = 1 := by rcases hε n with h | h <;> simp [h]
    have hcell_le : ∫ x in dyadicCell n, TauCeti.burkholderPhi p |S a n x|
          |S (fun k ↦ ε k * a k) n x| ≤
        ∫ x in dyadicCell n, TauCeti.burkholderPhi p |S a (n + 1) x|
          |S (fun k ↦ ε k * a k) (n + 1) x| := by
      rw [hcell_lhs, hcell_rhs]
      calc volume.real (dyadicCell n) *
            TauCeti.burkholderPhi p |S a n x₀| |S (fun k ↦ ε k * a k) n x₀|
          = (volume.real (dyadicCell n) / 2) *
              (2 * TauCeti.burkholderPhi p |S a n x₀| |S (fun k ↦ ε k * a k) n x₀|) := by ring
        _ ≤ (volume.real (dyadicCell n) / 2) * _ := mul_le_mul_of_nonneg_left
            (TauCeti.two_mul_burkholderPhi_abs_le hp _ _ (a n) hεn) (by positivity)
    have hint_n' : Integrable
        (fun x : I ↦ TauCeti.burkholderPhi p |S a n x| |S (fun k ↦ ε k * a k) n x|) := hint_n
    have hint_n1' : Integrable
        (fun x : I ↦ TauCeti.burkholderPhi p |S a (n + 1) x| |S (fun k ↦ ε k * a k) (n + 1) x|) :=
      hint_n1
    exact (integral_add_compl (measurableSet_dyadicCell n) hint_n').symm.trans_le
      ((add_le_add hcell_le hcompl.symm.le).trans_eq
        (integral_add_compl (measurableSet_dyadicCell n) hint_n1'))
  have hΦN : 0 ≤ Φ N := hΦ1_nonneg.trans (by
    induction N, hN using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (hstep m hm))
  have hint_fn (b : ℕ → ℝ) : Integrable (fun x : I ↦ |S b N x| ^ p) := by
    have hb : MemLp (fun x : I ↦ S b N x) (ENNReal.ofReal p) :=
      MemLp.of_bound (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_haarFun k)).aestronglyMeasurable
        (∑ k ∈ Finset.range N, |b k|) (ae_of_all _ fun x ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            change |b k * haarFun k x| ≤ |b k|; rw [abs_mul, ← Real.norm_eq_abs (haarFun k x)]
            exact mul_le_of_le_one_right (abs_nonneg _) (norm_haarFun_le k x)))
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hb.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
  have hmaj : ((p - 1) ^ (p - 1) / p ^ (p - 2)) * Φ N ≤
      (p - 1) ^ p * (∫ x : I, |S a N x| ^ p) - ∫ x : I, |S (fun k ↦ ε k * a k) N x| ^ p := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hint_fn a).const_mul _) (hint_fn fun k ↦ ε k * a k)]
    exact integral_mono ((integrable_burkholderPhi_haarSum hp N a ε).const_mul _)
      (((hint_fn a).const_mul _).sub (hint_fn _))
      fun x ↦ TauCeti.mul_burkholderPhi_le hp (abs_nonneg _) (abs_nonneg _)
  have hprod : 0 ≤ ((p - 1) ^ (p - 1) / p ^ (p - 2)) * Φ N :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hp_pos.le _)) hΦN
  dsimp only [S] at hmaj; linarith

private lemma haarFunLp_sum_ae {p : ℝ≥0∞} (N : ℕ) (a : ℕ → ℝ) :
    ⇑(∑ k ∈ Finset.range N, a k • haarFunLp ℝ p k) =ᵐ[volume]
      fun x : I ↦ ∑ k ∈ Finset.range N, a k * haarFun k x := by
  have hterm : ∀ k : ℕ, ⇑(a k • haarFunLp ℝ p k) =ᵐ[volume] fun x : I ↦ a k * haarFun k x :=
    fun k ↦ (Lp.coeFn_smul _ _).trans ((coeFn_haarFunLp ℝ p k).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [Pi.smul_apply, hx, smul_eq_mul]; rfl)
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) fun k ↦ a k • haarFunLp ℝ p k,
    ae_all_iff.2 hterm] with x h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ h2 k

private lemma norm_sign_haarSum_le_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp_top : p ≠ ∞) (N : ℕ) (a ε : ℕ → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    ‖∑ k ∈ Finset.range N, (ε k * a k) • haarFunLp ℝ p k‖ ≤
      (p.toReal - 1) * ‖∑ k ∈ Finset.range N, a k • haarFunLp ℝ p k‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp2r : 2 ≤ p.toReal := by rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono hp_top hp2
  have hae (b : ℕ → ℝ) :
      (fun x : I ↦ ‖(∑ k ∈ Finset.range N, b k • haarFunLp ℝ p k) x‖ ^ p.toReal) =ᵐ[volume]
      fun x : I ↦ |∑ k ∈ Finset.range N, b k * haarFun k x| ^ p.toReal :=
    (haarFunLp_sum_ae N b).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs]
  have hpow : ‖∑ k ∈ Finset.range N, (ε k * a k) • haarFunLp ℝ p k‖ ^ p.toReal ≤
      ((p.toReal - 1) * ‖∑ k ∈ Finset.range N, a k • haarFunLp ℝ p k‖) ^ p.toReal := by
    rw [Real.mul_rpow (by linarith) (norm_nonneg _),
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top,
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top, integral_congr_ae (hae _),
      integral_congr_ae (hae a)]
    exact integral_burkholder_haarSum_le_of_two_le hp2r N a ε hε
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (by linarith) (norm_nonneg _)) hpr).1 hpow

private lemma norm_sign_proj_real_le_range {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (N : ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (f : Lp ℝ p (volume : Measure I)) :
    ‖∑ k ∈ Finset.range N, ε k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k‖ ≤
      burkholderHaarConst p * ‖f‖ := by
  have hproj_eq (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) (u : Lp ℝ r (volume : Measure I)) :
      (∑ k ∈ Finset.range N, (haarBasis ℝ r hr).coord k u • haarFunLp ℝ r k) =
        dyadicProj ℝ r N u := by
    rw [← haarBasis_proj hr, SchauderBasis.proj_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [haarFunLp_real hr k]
  rcases le_or_gt 2 p with hp2 | hp2
  · rw [burkholderHaarConst_of_two_le hp2 hp_top,
      show (∑ k ∈ Finset.range N,
          ε k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k) =
        ∑ k ∈ Finset.range N, (ε k * (haarBasis ℝ p hp_top).coord k f) • haarFunLp ℝ p k from
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, haarFunLp_real hp_top k]]
    calc ‖∑ k ∈ Finset.range N, (ε k * (haarBasis ℝ p hp_top).coord k f) • haarFunLp ℝ p k‖
        ≤ (p.toReal - 1) *
            ‖∑ k ∈ Finset.range N, (haarBasis ℝ p hp_top).coord k f • haarFunLp ℝ p k‖ :=
          norm_sign_haarSum_le_of_two_le hp2 hp_top N _ ε hε
      _ = (p.toReal - 1) * ‖dyadicProj ℝ p N f‖ := by rw [hproj_eq p hp_top f]
      _ ≤ (p.toReal - 1) * ‖f‖ := mul_le_mul_of_nonneg_left (by
            simpa only [one_mul] using
              (dyadicProj ℝ p N).le_of_opNorm_le (norm_dyadicProj_le ℝ p N) f)
          (by have : (2 : ℝ) ≤ p.toReal := by
                rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono hp_top hp2
              linarith)
  · rw [burkholderHaarConst_of_lt_two hp1 hp2.le]
    let q : ℝ≥0∞ := p.conjExponent
    have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1.le
    have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one (p := q) (q := p)).mpr hp1.ne'
    have hq_fact : Fact (1 ≤ q) := ⟨hconj.symm.one_le⟩
    have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hconj.symm.ne_zero hq_top
    have hpr1 : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
    have hpr2 : p.toReal < 2 := by
      rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_strict_mono (by norm_num) hp2
    have hh_raw :=
      (ENNReal.HolderTriple.toReal (p := p) (q := q) (r := 1) hpr hqr).inv_add_inv_eq_inv
    rw [ENNReal.toReal_one, inv_one] at hh_raw
    have hq2 : 2 ≤ q := by
      have h1p : (2 : ℝ)⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ (by linarith) hpr2
      have hq_gt2 : 2 ≤ q.toReal := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.2 hqr) (by linarith : q.toReal⁻¹ ≤ (2 : ℝ)⁻¹)
      rw [← ENNReal.ofReal_toReal hq_top, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hq_gt2
    have hq_const : q.toReal - 1 = (p.toReal - 1)⁻¹ := by
      have hpq_ne : q.toReal + p.toReal = p.toReal * q.toReal := by
        calc q.toReal + p.toReal = (p.toReal⁻¹ + q.toReal⁻¹) * (p.toReal * q.toReal) := by
              field_simp
          _ = p.toReal * q.toReal := by rw [hh_raw, one_mul]
      exact eq_inv_of_mul_eq_one_left (by nlinarith)
    let T (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) :
        Lp ℝ r (volume : Measure I) →L[ℝ] Lp ℝ r (volume : Measure I) :=
      ∑ k ∈ Finset.range N, (ε k • (haarBasis ℝ r hr).coord k).smulRight (haarBasis ℝ r hr k)
    have hT_apply (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) (u : Lp ℝ r (volume : Measure I)) :
        T r hr u =
          ∑ k ∈ Finset.range N, (ε k * (haarBasis ℝ r hr).coord k u) • haarFunLp ℝ r k := by
      simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        haarFunLp_real hr]
    have hTq_bound : ∀ g : Lp ℝ q (volume : Measure I), ‖T q hq_top g‖ ≤ (q.toReal - 1) * ‖g‖ :=
      fun g ↦ by
        rw [hT_apply]
        calc ‖∑ k ∈ Finset.range N, (ε k * (haarBasis ℝ q hq_top).coord k g) • haarFunLp ℝ q k‖
            ≤ (q.toReal - 1) *
                ‖∑ k ∈ Finset.range N, (haarBasis ℝ q hq_top).coord k g • haarFunLp ℝ q k‖ :=
              norm_sign_haarSum_le_of_two_le hq2 hq_top N _ ε hε
          _ = (q.toReal - 1) * ‖dyadicProj ℝ q N g‖ := by rw [hproj_eq q hq_top g]
          _ ≤ (q.toReal - 1) * ‖g‖ := mul_le_mul_of_nonneg_left (by
                simpa only [one_mul] using
                  (dyadicProj ℝ q N).le_of_opNorm_le (norm_dyadicProj_le ℝ q N) g)
              (by rw [hq_const]; exact inv_nonneg.2 (by linarith))
    have hpair_T (r s : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
        (u : Lp ℝ r (volume : Measure I)) (v : Lp ℝ s (volume : Measure I)) :
        ∫ x : I, (T r hr u) x * v x = ∑ k ∈ Finset.range N, ε k * ((2 ^ Nat.log 2 k : ℕ) : ℝ) *
          (∫ x : I, u x * haarFun k x) * (∫ x : I, v x * haarFun k x) := by
      have hint_v : ∀ k, Integrable (fun x : I ↦ haarFun k x * v x) := fun k ↦ by
        simpa [mul_comm] using integrable_mul_haarFun v k
      have hT_ae : ⇑(T r hr u) =ᵐ[volume]
          fun x : I ↦ ∑ k ∈ Finset.range N, (ε k * (haarBasis ℝ r hr).coord k u) * haarFun k x := by
        rw [hT_apply]; exact haarFunLp_sum_ae N _
      calc ∫ x : I, (T r hr u) x * v x
          = ∫ x : I, ∑ k ∈ Finset.range N,
              (ε k * (haarBasis ℝ r hr).coord k u) * (haarFun k x * v x) :=
            integral_congr_ae (hT_ae.mono fun x hx ↦ by
              dsimp only at hx ⊢; rw [hx, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _)
        _ = ∑ k ∈ Finset.range N, (ε k * (haarBasis ℝ r hr).coord k u) *
              ∫ x : I, haarFun k x * v x := by
            rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hint_v k).const_mul _]
            exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
        _ = _ := Finset.sum_congr rfl fun k _ ↦ by
            rw [haarBasis_coord_apply hr k u, show ∫ x : I, haarFun k x * v x =
              ∫ x : I, v x * haarFun k x from integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)]
            ring
    have hTp_eq :
        (∑ k ∈ Finset.range N, ε k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k) =
          T p hp_top f := by
      rw [hT_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, haarFunLp_real hp_top k]
    rw [hTp_eq, ((MeasureTheory.Lp.toDual ℝ (volume : Measure I) p q).norm_map _).symm, ← hq_const]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by rw [hq_const]; positivity) (norm_nonneg _)) fun g ↦ ?_
    rw [MeasureTheory.Lp.toDual_apply]
    have hsymm : ∫ x : I, (T p hp_top f) x * g x = ∫ x : I, f x * (T q hq_top g) x := by
      rw [hpair_T p q hp_top f g,
        show (∫ x : I, f x * (T q hq_top g) x) = ∫ x : I, (T q hq_top g) x * f x from
          integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _),
        hpair_T q p hq_top g f]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hreal_holder : ‖∫ x : I, f x * (T q hq_top g) x‖ ≤ ‖f‖ * ‖T q hq_top g‖ := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top (T q hq_top g)))
        (TauCeti.enorm_integral_mul_le (μ := (volume : Measure I)) (p := p) (q := q)
          (u := f) (v := T q hq_top g))
      rwa [toReal_eNorm, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at htoReal
    rw [hsymm]
    exact hreal_holder.trans ((mul_le_mul_of_nonneg_left (hTq_bound g) (norm_nonneg _)).trans_eq
      (by ring))

/-- **Burkholder's sharp unconditionality inequality for real Haar sign multipliers**
(`1 < p < ∞`). -/
theorem haarBasis_real_sign_multiplier_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (A : Finset ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (f : Lp ℝ p (volume : Measure I)) :
    ‖∑ k ∈ A, ε k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k‖ ≤
      burkholderHaarConst p * ‖f‖ := by
  classical
  let N : ℕ := A.sup id + 1
  have hAN : A ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  let ε₁ : ℕ → ℝ := fun k ↦ if k ∈ A then ε k else 1
  let ε₂ : ℕ → ℝ := fun k ↦ if k ∈ A then ε k else -1
  have hε₁ : ∀ k, ε₁ k = 1 ∨ ε₁ k = -1 := fun k ↦ by
    dsimp [ε₁]; split_ifs <;> [exact hε k; exact Or.inl rfl]
  have hε₂ : ∀ k, ε₂ k = 1 ∨ ε₂ k = -1 := fun k ↦ by
    dsimp [ε₂]; split_ifs <;> [exact hε k; exact Or.inr rfl]
  have hsplit : ∑ k ∈ A, ε k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k =
      ((1 / 2 : ℝ)) •
        ((∑ k ∈ Finset.range N,
            ε₁ k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k) +
         (∑ k ∈ Finset.range N,
            ε₂ k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    have hadd : ∀ k ∈ Finset.range N,
        ((1 / 2 : ℝ)) • (ε₁ k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k +
            ε₂ k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k) =
          if k ∈ A then ε k • (haarBasis ℝ p hp_top).coord k f • haarBasis ℝ p hp_top k else 0 :=
      fun k _ ↦ by
        dsimp [ε₁, ε₂]; split_ifs
        · rw [← two_smul ℝ, smul_smul]; norm_num
        · simp
    rw [Finset.sum_congr rfl hadd, Finset.sum_ite_mem, Finset.inter_eq_right.2 hAN]
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖_ + _‖ ≤ (1 / 2 : ℝ) * (‖_‖ + ‖_‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (burkholderHaarConst p * ‖f‖ + burkholderHaarConst p * ‖f‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (norm_sign_proj_real_le_range hp1 hp_top N ε₁ hε₁ f)
          (norm_sign_proj_real_le_range hp1 hp_top N ε₂ hε₂ f)) (by positivity)
    _ = burkholderHaarConst p * ‖f‖ := by ring

/-- Every finite subset projection of `haarBasis ℝ p hp_top` has norm ≤ `burkholderHaarConst p`. -/
theorem norm_proj_haarBasis_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (A : Finset ℕ) :
    ‖GeneralSchauderBasis.proj (haarBasis ℝ p hp_top) A‖ ≤ burkholderHaarConst p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (burkholderHaarConst_pos hp1 hp_top).le fun f ↦ ?_
  rw [GeneralSchauderBasis.proj_apply]
  simpa using
    haarBasis_real_sign_multiplier_norm_le hp1 hp_top A (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) f

private lemma haarSchauderBasis_sign_multiplier_norm_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (A : Finset ℕ) (ε : ℕ → ℝ)
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) (f : Lp 𝕜 p (volume : Measure I)) :
    ‖∑ k ∈ A, (ε k : 𝕜) • (haarSchauderBasis 𝕜 p hp_top).coord k f •
        haarSchauderBasis 𝕜 p hp_top k‖ ≤ 2 * burkholderHaarConst p * ‖f‖ := by
  have hof (k : ℕ) : ofRealLpOp 𝕜 p (haarBasis ℝ p hp_top k) = haarFunLp 𝕜 p k := by
    refine Lp.ext ?_
    have ho : ⇑(ofRealLpOp 𝕜 p (haarBasis ℝ p hp_top k)) =ᵐ[volume]
        fun x ↦ ((haarBasis ℝ p hp_top k x : ℝ) : 𝕜) :=
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)).coeFn_compLpL _).mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [hx, ContinuousLinearMap.toSpanSingleton_apply, RCLike.real_smul_eq_coe_mul, mul_one]
    filter_upwards [ho, coeFn_haarBasis (𝕜 := ℝ) hp_top k, coeFn_haarFunLp 𝕜 p k] with x hxo h1 h2
    change (ofRealLpOp 𝕜 p (haarBasis ℝ p hp_top k)) x = (haarFunLp 𝕜 p k) x
    rw [hxo, h1, h2]; simp
  have hterm : ∀ k ∈ A,
      (ε k : 𝕜) • (haarSchauderBasis 𝕜 p hp_top).coord k f • haarSchauderBasis 𝕜 p hp_top k =
        ofRealLpOp 𝕜 p
            (ε k • (haarBasis ℝ p hp_top).coord k (reLpOp 𝕜 p f) • haarBasis ℝ p hp_top k) +
          (RCLike.I : 𝕜) • ofRealLpOp 𝕜 p
            (ε k • (haarBasis ℝ p hp_top).coord k (imLpOp 𝕜 p f) • haarBasis ℝ p hp_top k) :=
    fun k _ ↦ by
      have hc : (haarSchauderBasis 𝕜 p hp_top).coord k f =
          ((haarBasis ℝ p hp_top).coord k (reLpOp 𝕜 p f) : 𝕜) +
            (RCLike.I : 𝕜) * ((haarBasis ℝ p hp_top).coord k (imLpOp 𝕜 p f) : 𝕜) := by
        rw [← clm_haarSchauderBasis_coord 𝕜 hp_top RCLike.reCLM k f,
          ← clm_haarSchauderBasis_coord 𝕜 hp_top RCLike.imCLM k f]
        simpa only [RCLike.reCLM_apply, RCLike.imCLM_apply, RCLike.ofReal_real_eq_id, id_eq,
          mul_comm (RCLike.I : 𝕜)] using
            (RCLike.re_add_im ((haarSchauderBasis 𝕜 p hp_top).coord k f)).symm
      rw [haarSchauderBasis_apply, hc, add_smul, smul_add, map_smul, map_smul, map_smul, map_smul,
        hof]
      simp only [smul_smul, ← RCLike.ofReal_mul]
      rw [← RCLike.real_smul_eq_coe_smul (ε k * (haarBasis ℝ p hp_top).coord k (reLpOp 𝕜 p f)),
        ← mul_assoc, mul_comm (ε k : 𝕜) (RCLike.I : 𝕜), mul_assoc, ← RCLike.ofReal_mul,
        ← smul_smul (RCLike.I : 𝕜),
        ← RCLike.real_smul_eq_coe_smul (ε k * (haarBasis ℝ p hp_top).coord k (imLpOp 𝕜 p f))]
  have hsum_eq : (∑ k ∈ A, (ε k : 𝕜) • (haarSchauderBasis 𝕜 p hp_top).coord k f •
        haarSchauderBasis 𝕜 p hp_top k) =
      ofRealLpOp 𝕜 p (∑ k ∈ A, ε k • (haarBasis ℝ p hp_top).coord k (reLpOp 𝕜 p f) •
          haarBasis ℝ p hp_top k) +
        (RCLike.I : 𝕜) • ofRealLpOp 𝕜 p
          (∑ k ∈ A, ε k • (haarBasis ℝ p hp_top).coord k (imLpOp 𝕜 p f) •
            haarBasis ℝ p hp_top k) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← map_sum, ← show
      (∑ x ∈ A, (RCLike.I : 𝕜) • ofRealLpOp 𝕜 p
        (ε x • (haarBasis ℝ p hp_top).coord x (imLpOp 𝕜 p f) • haarBasis ℝ p hp_top x)) =
      (RCLike.I : 𝕜) • ofRealLpOp 𝕜 p
        (∑ k ∈ A, ε k • (haarBasis ℝ p hp_top).coord k (imLpOp 𝕜 p f) •
          haarBasis ℝ p hp_top k) by
        rw [map_sum, Finset.smul_sum]]
  rw [hsum_eq]
  have h1 := (norm_ofRealLpOp_le 𝕜 p _).trans
    (haarBasis_real_sign_multiplier_norm_le hp1 hp_top A ε hε (reLpOp 𝕜 p f))
  have h2 := (norm_ofRealLpOp_le 𝕜 p _).trans
    (haarBasis_real_sign_multiplier_norm_le hp1 hp_top A ε hε (imLpOp 𝕜 p f))
  have hre : ‖reLpOp 𝕜 p f‖ ≤ ‖f‖ := ((reLpOp 𝕜 p).le_of_opNorm_le
    ((ContinuousLinearMap.norm_compLpL_le (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)).trans
      RCLike.reCLM_norm.le) f).trans_eq (one_mul _)
  have him : ‖imLpOp 𝕜 p f‖ ≤ ‖f‖ := ((imLpOp 𝕜 p).le_of_opNorm_le
    ((ContinuousLinearMap.norm_compLpL_le (RCLike.imCLM : 𝕜 →L[ℝ] ℝ)).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa [RCLike.imCLM_apply] using RCLike.abs_im_le_norm z)) f).trans_eq (one_mul _)
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  have hK0 : 0 ≤ burkholderHaarConst p := (burkholderHaarConst_pos hp1 hp_top).le
  calc ‖ofRealLpOp 𝕜 p _ + (RCLike.I : 𝕜) • ofRealLpOp 𝕜 p _‖
      ≤ ‖ofRealLpOp 𝕜 p _‖ + ‖(RCLike.I : 𝕜)‖ * ‖ofRealLpOp 𝕜 p _‖ := by
        rw [← norm_smul]; exact norm_add_le _ _
    _ ≤ burkholderHaarConst p * ‖reLpOp 𝕜 p f‖ + 1 * (burkholderHaarConst p * ‖imLpOp 𝕜 p f‖) :=
        add_le_add h1 (mul_le_mul hI h2 (norm_nonneg _) zero_le_one)
    _ ≤ burkholderHaarConst p * ‖f‖ + burkholderHaarConst p * ‖f‖ := by rw [one_mul]; gcongr
    _ = 2 * burkholderHaarConst p * ‖f‖ := by ring

/-- Every finite subset projection of `haarSchauderBasis 𝕜 p hp_top` has norm
≤ `2 * burkholderHaarConst p`. -/
theorem norm_proj_haarSchauderBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (A : Finset ℕ) :
    ‖GeneralSchauderBasis.proj (haarSchauderBasis 𝕜 p hp_top) A‖ ≤ 2 * burkholderHaarConst p := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two (burkholderHaarConst_pos hp1 hp_top).le) fun f ↦ ?_
  rw [GeneralSchauderBasis.proj_apply]
  simpa only [RCLike.ofReal_one, one_smul] using
    haarSchauderBasis_sign_multiplier_norm_le 𝕜 hp1 hp_top A (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) f

/-- **The unconditional Haar basis of `Lp 𝕜 p (volume : Measure unitInterval)`** (`1 < p < ∞`). -/
def haarUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    UnconditionalSchauderBasis ℕ 𝕜 (Lp 𝕜 p (volume : Measure I)) :=
  (haarSchauderBasis 𝕜 p hp_top).toUnconditionalSchauderBasis
    ⟨2 * burkholderHaarConst p, norm_proj_haarSchauderBasis_le 𝕜 hp1 hp_top⟩

@[simp, grind =] theorem haarUnconditionalBasis_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (n : ℕ) :
    haarUnconditionalBasis 𝕜 p hp1 hp_top n = haarFunLp 𝕜 p n := by simp [haarUnconditionalBasis]

@[simp, grind =] theorem haarUnconditionalBasis_coord (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (haarUnconditionalBasis 𝕜 p hp1 hp_top).coord = (haarSchauderBasis 𝕜 p hp_top).coord := (rfl)

theorem haarUnconditionalBasis_coord_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (n : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    (haarUnconditionalBasis 𝕜 p hp1 hp_top).coord n f =
      ((2 ^ Nat.log 2 n : ℕ) : 𝕜) * ∫ x : I, f x * (haarFun n x : 𝕜) := by
  simpa [haarUnconditionalBasis] using haarSchauderBasis_coord_apply 𝕜 hp_top n f

@[simp, grind =] theorem haarUnconditionalBasis_toSchauderBasis (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (haarUnconditionalBasis 𝕜 p hp1 hp_top).toSchauderBasis = haarSchauderBasis 𝕜 p hp_top := by
  simp [haarUnconditionalBasis]

theorem nnnormProjBound_haarUnconditionalBasis_real_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ((haarUnconditionalBasis ℝ p hp1 hp_top).nnNormProjBound : ℝ) ≤ burkholderHaarConst p := by
  have hK0 : 0 ≤ burkholderHaarConst p := (burkholderHaarConst_pos hp1 hp_top).le
  rw [← Real.coe_toNNReal _ hK0, NNReal.coe_le_coe]
  refine ciSup_le fun A ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK0, coe_nnNorm]
  have hproj : (haarUnconditionalBasis ℝ p hp1 hp_top).proj A =
      GeneralSchauderBasis.proj (haarBasis ℝ p hp_top) A := by
    ext f
    simp [GeneralSchauderBasis.proj_apply, haarUnconditionalBasis, haarSchauderBasis_real hp_top]
  rw [hproj]; exact norm_proj_haarBasis_le hp1 hp_top A

theorem nnnormProjBound_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ((haarUnconditionalBasis 𝕜 p hp1 hp_top).nnNormProjBound : ℝ) ≤ 2 * burkholderHaarConst p := by
  have hK0 : 0 ≤ 2 * burkholderHaarConst p :=
    mul_nonneg zero_le_two (burkholderHaarConst_pos hp1 hp_top).le
  have hle :=
    SchauderBasis.nnnormProjBound_toUnconditionalSchauderBasis_le
      (haarSchauderBasis 𝕜 p hp_top) (norm_proj_haarSchauderBasis_le 𝕜 hp1 hp_top)
  exact (NNReal.coe_le_coe.2 hle).trans_eq (Real.coe_toNNReal _ hK0)

theorem isNormalized_normalize_haarUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (haarUnconditionalBasis 𝕜 p hp1 hp_top).normalize.IsNormalized :=
  (haarUnconditionalBasis 𝕜 p hp1 hp_top).isNormalized_normalize

@[simp, grind =] theorem norm_coord_normalize_haarUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (n : ℕ) :
    ‖(haarUnconditionalBasis 𝕜 p hp1 hp_top).normalize.coord n‖ = 1 := by
  let u := haarUnconditionalBasis 𝕜 p hp1 hp_top
  have hcoord : u.normalize.coord n = ((‖u n‖ : ℝ) : 𝕜) • u.coord n := by
    ext x
    simp only [GeneralSchauderBasis.normalize_coord_apply, smul_apply, smul_eq_mul]
  rw [hcoord, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    haarUnconditionalBasis_apply, show u.coord n = (haarSchauderBasis 𝕜 p hp_top).coord n by rfl,
    norm_haarSchauderBasis_coord 𝕜 hp_top n, norm_haarFunLp 𝕜 hp_top n, ← Real.rpow_add two_pos]
  simp

/-- Finite sign-multiplier bound for `haarUnconditionalBasis 𝕜 p hp1 hp_top`. -/
theorem norm_sum_units_smul_haarUnconditionalBasis_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (A : Finset ℕ) (ε : ℕ → ℤˣ) (a : ℕ → 𝕜) :
    ‖∑ k ∈ A, ε k • (a k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)‖ ≤
      2 * burkholderHaarConst p * ‖∑ k ∈ A, a k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ := by
  let f : Lp 𝕜 p (volume : Measure I) := ∑ k ∈ A, a k • haarUnconditionalBasis 𝕜 p hp1 hp_top k
  have hcoord : ∀ k ∈ A, (haarSchauderBasis 𝕜 p hp_top).coord k f = a k := fun k hk ↦ by
    have heq : f = ∑ j ∈ A, a j • haarSchauderBasis 𝕜 p hp_top j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [haarUnconditionalBasis_apply, haarSchauderBasis_apply]
    rw [heq, GeneralSchauderBasis.coord_sum _ a hk]
  let εR : ℕ → ℝ := fun k ↦ (ε k : ℝ)
  have hεR : ∀ k, εR k = 1 ∨ εR k = -1 := fun k ↦ by
    rcases Int.units_eq_one_or (ε k) with h | h <;> simp [εR, h]
  have hsum : (∑ k ∈ A, ε k • (a k • haarUnconditionalBasis 𝕜 p hp1 hp_top k)) =
      ∑ k ∈ A, (εR k : 𝕜) • (haarSchauderBasis 𝕜 p hp_top).coord k f •
        haarSchauderBasis 𝕜 p hp_top k := Finset.sum_congr rfl fun k hk ↦ by
    rw [hcoord k hk, haarUnconditionalBasis_apply, haarSchauderBasis_apply]
    rcases Int.units_eq_one_or (ε k) with h | h <;> simp [εR, h]
  rw [hsum]; exact haarSchauderBasis_sign_multiplier_norm_le 𝕜 hp1 hp_top A εR hεR f

/-- **Haar coefficient-domination comparison**. -/
theorem norm_sum_smul_haarUnconditionalBasis_le_of_norm_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (A : Finset ℕ) {a b : ℕ → 𝕜}
    (hab : ∀ k ∈ A, ‖b k‖ ≤ ‖a k‖) :
    ‖∑ k ∈ A, b k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ ≤
      4 * (haarUnconditionalBasis 𝕜 p hp1 hp_top).nnNormProjBound *
        ‖∑ k ∈ A, a k • haarUnconditionalBasis 𝕜 p hp1 hp_top k‖ := by
  classical
  let u := haarUnconditionalBasis 𝕜 p hp1 hp_top
  let x : Lp 𝕜 p (volume : Measure I) := ∑ k ∈ A, a k • u k
  let c : ℕ → 𝕜 := fun k ↦ if a k = 0 then 0 else b k / a k
  have hc : ∀ k ∈ A, ‖c k‖ ≤ 1 := fun k hk ↦ by
    dsimp [c]; split_ifs with ha
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_div, div_le_one (norm_pos_iff.2 ha)]; exact hab k hk
  have hsum : (∑ k ∈ A, b k • u k) = ∑ k ∈ A, c k • u.coord k x • u k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [GeneralSchauderBasis.coord_sum u a hk, smul_smul]; dsimp [c]; split_ifs with ha
    · have hb0 : b k = 0 := by simpa [ha] using hab k hk
      rw [hb0, zero_mul]
    · rw [div_mul_cancel₀ _ ha]
  rw [hsum]; simpa only [mul_one] using
    u.norm_sum_smul_coord_smul_le u.norm_proj_le_nnNormProjBound A (zero_le_one : (0 : ℝ) ≤ 1) hc x

end Burkholder
end MeasureTheory.unitInterval
