module

public import PaperLib.Probability.RandomAssignment.Wastlund.EdgeMomentLimit
public import PaperLib.Probability.RandomAssignment.Wastlund.CavityTailBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Convergence, Monotonicity, and Concentration of the Relaxed Matching Functional

This module connects the cavity-endpoint and edge-pair moment limits of `EdgeMomentLimit` to the
$\lambda$-relaxed partial-matching cost `minPartialCost lam univ univ (rescaledW d n X) / n`:

1. One-entry truncated Weibull first-moment asymptotics
   (`weibullMeasure_integral_rescaled_mul_lt`) and single-entry integral peeling
   (`integral_weibullMatrixMeasure_peel_entry`).
2. Almost-sure absence of edge-threshold ties (`ae_ne_edge_threshold_rescaledW`) and exact
   deterministic decomposition of `minPartialCost` (`minPartialCost_eq_sum_lt_add_unmatched`).
3. Limit of the expected relaxed matching cost per vertex
   (`tendsto_expectation_minPartialCost_div`).
4. Concavity in `lam`, monotonicity of `truncatedCavityEntropy` on `(0, ∞)`, existence and
   nonnegativity of `wastlundLimitVal d`, and convergence of `truncatedCavityEntropy` and the
   relaxed limit to `wastlundLimitVal d`.
5. Exponential McDiarmid concentration of `minPartialCost lam univ univ W_n / n`
   (`prob_abs_minPartialCost_div_sub_ge_le`, `tendsto_prob_abs_minPartialCost_div_sub_ge_zero`)
   and w.h.p. control of cost and unmatched fraction (`exists_lam_prob_relaxed_good_tendsto_zero`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### 1. Basic deterministic bounds on `minPartialCost` -/

lemma minPartialCost_nonneg {ι : Type*} [DecidableEq ι] {lam : ℝ} (hlam : 0 ≤ lam)
    {A B : Finset ι} {W : ι → ι → ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    0 ≤ minPartialCost lam A B W := by
  obtain ⟨M, hM, hopt⟩ := exists_partialCost_eq_minPartialCost lam A B W
  rw [← hopt, partialCost_apply]
  have h1 : 0 ≤ ∑ e ∈ M, W e.1 e.2 := Finset.sum_nonneg fun e _ ↦ hW e.1 e.2
  have hcardA : M.card ≤ A.card := isPartialMatching_card_le_left hM
  have hcardB : M.card ≤ B.card := by
    have hs := isPartialMatching_card_le_left (isPartialMatching_swap hM)
    rwa [Finset.card_image_of_injective M Prod.swap_injective] at hs
  have h2 : (0 : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) - 2 * (M.card : ℝ) := by
    have hA : (M.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hcardA
    have hB : (M.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hcardB
    linarith
  nlinarith

lemma minPartialCost_le_empty {ι : Type*} [DecidableEq ι] (lam : ℝ) (A B : Finset ι)
    (W : ι → ι → ℝ) :
    minPartialCost lam A B W ≤ lam * ((A.card : ℝ) + (B.card : ℝ)) := by
  have h := minPartialCost_le_partialCost lam W (mem_partialMatchings_iff.mp
    (empty_mem_partialMatchings A B))
  rw [partialCost_apply] at h
  simpa using h

lemma minPartialCost_mono_lam {ι : Type*} [DecidableEq ι] {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (A B : Finset ι) (W : ι → ι → ℝ) :
    minPartialCost lam₁ A B W ≤ minPartialCost lam₂ A B W := by
  obtain ⟨M, hM, hopt⟩ := exists_partialCost_eq_minPartialCost lam₂ A B W
  rw [← hopt]
  refine (minPartialCost_le_partialCost lam₁ W hM).trans ?_
  rw [partialCost_apply, partialCost_apply]
  have hcardA : (M.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (isPartialMatching_card_le_left hM)
  have hcardB : (M.card : ℝ) ≤ (B.card : ℝ) := by
    have hs := isPartialMatching_card_le_left (isPartialMatching_swap hM)
    rw [Finset.card_image_of_injective M Prod.swap_injective] at hs
    exact Nat.cast_le.mpr hs
  nlinarith

/-! ### 2. One-entry truncated Weibull expectation and single-entry integral peeling -/

/-- Exact asymptotic for the truncated first moment of a rescaled `Weibull(d, 1)` variable:
`|n * E[n^(1/d) W * 1_{n^(1/d) W < t}] - (d/(d+1)) (max t 0)^(d+1)| ≤ (max t 0)^(2d+1) / n`. -/
lemma weibullMeasure_integral_rescaled_mul_lt {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    |(n : ℝ) * ∫ w, (if (n : ℝ) ^ (1 / d) * w < t then (n : ℝ) ^ (1 / d) * w else 0)
        ∂TauCeti.Probability.weibullMeasure d 1 -
      (d / (d + 1)) * (max t 0) ^ (d + 1)| ≤
    (max t 0) ^ (2 * d + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd1_pos : 0 < d + 1 := by linarith
  have h2d1_pos : 0 < 2 * d + 1 := by linarith
  set c : ℝ := (n : ℝ) ^ (1 / d)
  have hc_pos : 0 < c := rpow_pos_of_pos hn_pos _
  have hcd : c ^ d = (n : ℝ) := by
    dsimp only [c]
    rw [← rpow_mul hn_pos.le, one_div_mul_cancel hd.ne', rpow_one]
  by_cases ht : t ≤ 0
  · have hmax : max t 0 = 0 := max_eq_right ht
    have hzero : ∫ w, (if c * w < t then c * w else 0)
        ∂TauCeti.Probability.weibullMeasure d 1 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure d 1] with w hw
      have hnot : ¬ (c * w < t) := not_lt.mpr (ht.trans (mul_pos hc_pos hw).le)
      simp only [hnot, ↓reduceIte, Pi.zero_apply]
    rw [hzero, hmax, mul_zero, zero_rpow hd1_pos.ne', zero_rpow h2d1_pos.ne',
      mul_zero, sub_self, abs_zero, zero_div]
  · push Not at ht
    have hmax : max t 0 = t := max_eq_left ht.le
    rw [hmax]
    set a : ℝ := t / c
    have ha_pos : 0 < a := div_pos ht hc_pos
    have hca : c * a = t := mul_div_cancel₀ t hc_pos.ne'
    have hInt_eq : ∫ w, (if c * w < t then c * w else 0)
        ∂TauCeti.Probability.weibullMeasure d 1 =
        ∫ w in Ioc 0 a, c * d * w ^ d * exp (-w ^ d) := by
      rw [TauCeti.Probability.integral_weibullMeasure_eq d 1]
      have hfun : (fun w ↦ TauCeti.Probability.weibullPDFReal d 1 w •
            (if c * w < t then c * w else 0)) =
          (Ioo 0 a).indicator (fun w ↦ c * d * w ^ d * exp (-w ^ d)) := by
        funext w
        rw [smul_eq_mul]
        by_cases hw : w ∈ Ioo 0 a
        · rw [indicator_of_mem hw]
          have hlt : c * w < t := by rw [← hca]; exact mul_lt_mul_of_pos_left hw.2 hc_pos
          rw [TauCeti.Probability.weibullPDFReal_of_pos hd zero_lt_one hw.1]
          simp only [hlt, ↓reduceIte, div_one]
          rw [rpow_sub_one hw.1.ne']
          field_simp [hw.1.ne']
        · rw [indicator_of_notMem hw]
          by_cases hw0 : w ≤ 0
          · rw [TauCeti.Probability.weibullPDFReal_of_nonpos hw0, zero_mul]
          · push Not at hw0
            have hwa : a ≤ w := not_lt.mp fun hlt ↦ hw ⟨hw0, hlt⟩
            have hge : t ≤ c * w := by rw [← hca]; exact mul_le_mul_of_nonneg_left hwa hc_pos.le
            simp only [not_lt.mpr hge, ↓reduceIte, mul_zero]
      rw [hfun, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo]
    have hcont_hi : ContinuousOn (fun w : ℝ ↦ c * d * w ^ d) (Icc 0 a) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hd.le)).continuousOn
    have hcont_2d : ContinuousOn (fun w : ℝ ↦ c * d * w ^ (2 * d)) (Icc 0 a) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).continuousOn
    have hcont_main : ContinuousOn (fun w : ℝ ↦ c * d * w ^ d * exp (-w ^ d)) (Icc 0 a) :=
      hcont_hi.mul (continuous_exp.comp
        (continuous_id.rpow_const (fun _ ↦ Or.inr hd.le)).neg).continuousOn
    have hint_hi : IntegrableOn (fun w : ℝ ↦ c * d * w ^ d) (Ioc 0 a) volume :=
      IntegrableOn.mono_set (hcont_hi.integrableOn_Icc (μ := volume)) Ioc_subset_Icc_self
    have hint_2d : IntegrableOn (fun w : ℝ ↦ c * d * w ^ (2 * d)) (Ioc 0 a) volume :=
      IntegrableOn.mono_set (hcont_2d.integrableOn_Icc (μ := volume)) Ioc_subset_Icc_self
    have hint_main : IntegrableOn (fun w : ℝ ↦ c * d * w ^ d * exp (-w ^ d)) (Ioc 0 a) volume :=
      IntegrableOn.mono_set (hcont_main.integrableOn_Icc (μ := volume)) Ioc_subset_Icc_self
    have hval_hi : ∫ w in Ioc 0 a, c * d * w ^ d = c * d * (a ^ (d + 1) / (d + 1)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ha_pos.le,
        integral_rpow (Or.inl (by linarith)), zero_rpow hd1_pos.ne', sub_zero]
    have hval_2d : ∫ w in Ioc 0 a, c * d * w ^ (2 * d) =
        c * d * (a ^ (2 * d + 1) / (2 * d + 1)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ha_pos.le,
        integral_rpow (Or.inl (by linarith)), zero_rpow h2d1_pos.ne', sub_zero]
    have hupper : ∫ w in Ioc 0 a, c * d * w ^ d * exp (-w ^ d) ≤
        c * d * (a ^ (d + 1) / (d + 1)) := by
      rw [← hval_hi]
      refine setIntegral_mono_on hint_main hint_hi measurableSet_Ioc fun w hw ↦ ?_
      have hexp : exp (-w ^ d) ≤ 1 :=
        exp_le_one_iff.mpr (by have := rpow_nonneg hw.1.le d; linarith)
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hc_pos.le hd.le) (rpow_nonneg hw.1.le d))
        hexp
    have hlower : c * d * (a ^ (d + 1) / (d + 1)) - c * d * (a ^ (2 * d + 1) / (2 * d + 1)) ≤
        ∫ w in Ioc 0 a, c * d * w ^ d * exp (-w ^ d) := by
      rw [← hval_hi, ← hval_2d, ← integral_sub hint_hi hint_2d]
      refine setIntegral_mono_on (hint_hi.sub hint_2d) hint_main measurableSet_Ioc fun w hw ↦ ?_
      have h1 : 1 - w ^ d ≤ exp (-w ^ d) := by linarith [add_one_le_exp (-w ^ d)]
      have hmul : c * d * w ^ d * (1 - w ^ d) ≤ c * d * w ^ d * exp (-w ^ d) :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg hc_pos.le hd.le) (rpow_nonneg hw.1.le d))
      have h2 : w ^ d * w ^ d = w ^ (2 * d) := by
        rw [← rpow_add hw.1]; congr 1; ring
      have heq : c * d * w ^ d - c * d * w ^ (2 * d) = c * d * w ^ d * (1 - w ^ d) := by
        rw [← h2]; ring
      linarith
    have hca1 : (n : ℝ) * (c * d * (a ^ (d + 1) / (d + 1))) = (d / (d + 1)) * t ^ (d + 1) := by
      have hc1 : c ^ (d + 1) = (n : ℝ) * c := by rw [rpow_add_one hc_pos.ne', hcd]
      have ha1 : a ^ (d + 1) = t ^ (d + 1) / ((n : ℝ) * c) := by
        rw [show a = t / c from rfl, div_rpow ht.le hc_pos.le, hc1]
      rw [ha1]
      field_simp [hn_pos.ne', hc_pos.ne', hd1_pos.ne']
    have hca2 : (n : ℝ) * (c * d * (a ^ (2 * d + 1) / (2 * d + 1))) ≤
        t ^ (2 * d + 1) / (n : ℝ) := by
      have hc2 : c ^ (2 * d + 1) = (n : ℝ) * (n : ℝ) * c := by
        calc c ^ (2 * d + 1) = c ^ (d + (d + 1)) := by congr 1; ring
          _ = c ^ d * c ^ (d + 1) := rpow_add hc_pos _ _
          _ = c ^ d * (c ^ d * c) := by rw [rpow_add_one hc_pos.ne']
          _ = (n : ℝ) * (n : ℝ) * c := by rw [hcd]; ring
      have ha2 : a ^ (2 * d + 1) = t ^ (2 * d + 1) / ((n : ℝ) * (n : ℝ) * c) := by
        rw [show a = t / c from rfl, div_rpow ht.le hc_pos.le, hc2]
      have hratio : d / (2 * d + 1) ≤ 1 := (div_le_one h2d1_pos).mpr (by linarith)
      have heq : (n : ℝ) * (c * d * (a ^ (2 * d + 1) / (2 * d + 1))) =
          (d / (2 * d + 1)) * (t ^ (2 * d + 1) / (n : ℝ)) := by
        rw [ha2]
        field_simp [hn_pos.ne', hc_pos.ne', h2d1_pos.ne']
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hratio
    rw [hInt_eq]
    have hmul_hi := mul_le_mul_of_nonneg_left hupper hn_pos.le
    have hmul_lo := mul_le_mul_of_nonneg_left hlower hn_pos.le
    rw [hca1] at hmul_hi
    rw [mul_sub, hca1] at hmul_lo
    rw [abs_le]
    constructor <;> linarith

/-- Single-entry integral peeling for `weibullMatrixMeasure d n`. -/
lemma integral_weibullMatrixMeasure_peel_entry {d : ℝ} (hd : 0 < d) (n : ℕ) (i j : Fin n)
    {F : (Fin n → Fin n → ℝ) → ℝ}
    (hF : Integrable F (weibullMatrixMeasure d n)) :
    ∫ X, F X ∂weibullMatrixMeasure d n =
      ∫ X, (∫ w, F (updateEntry X i j w) ∂TauCeti.Probability.weibullMeasure d 1)
        ∂weibullMatrixMeasure d n := by
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd n
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  have hmp := measurePreserving_updateEntry hd n i j
  have hF' : Integrable (fun p : (Fin n → Fin n → ℝ) × ℝ ↦ F (updateEntry p.1 i j p.2))
      ((weibullMatrixMeasure d n).prod (TauCeti.Probability.weibullMeasure d 1)) :=
    hmp.integrable_comp_of_integrable hF
  have hmap := hmp.map_eq
  conv_lhs => rw [← hmap]
  rw [integral_map hmp.measurable.aemeasurable (by rw [hmap]; exact hF.aestronglyMeasurable)]
  exact MeasureTheory.integral_prod _ hF'

/-! ### 3. Almost-sure no-tie condition and exact `minPartialCost` decomposition -/

lemma rescaledW_updateEntry_self (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) (i j : Fin n) (w : ℝ) :
    rescaledW d n (updateEntry X i j w) i j = (n : ℝ) ^ (1 / d) * w := by
  simp only [rescaledW_apply, updateEntry_apply, Function.update_self]

lemma omitEdge_rescaledW_updateEntry (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) (i j : Fin n)
    (w c : ℝ) :
    omitEdge (rescaledW d n (updateEntry X i j w)) i j c =
      omitEdge (rescaledW d n X) i j c := by
  funext a b
  simp only [omitEdge_apply, rescaledW_apply, updateEntry_apply]
  by_cases h : a = i ∧ b = j
  · simp only [h, and_self, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    by_cases ha : a = i
    · subst ha
      have hb : b ≠ j := fun hb ↦ h ⟨rfl, hb⟩
      simp only [Function.update_self, Function.update_of_ne hb]
    · simp only [Function.update_of_ne ha]

lemma cavityR_rescaledW_updateEntry (d lam : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ)
    (i j : Fin n) (w : ℝ) :
    cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n (updateEntry X i j w)) j =
      cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n X) j := by
  rw [cavityR_apply, cavityR_apply]
  have hcongr : ∀ B : Finset (Fin n),
      minPartialCost lam (Finset.univ.erase i) B (rescaledW d n (updateEntry X i j w)) =
        minPartialCost lam (Finset.univ.erase i) B (rescaledW d n X) := fun B ↦
    minPartialCost_congr lam (Finset.univ.erase i) B fun a ha b _ ↦ by
      have hne : a ≠ i := (Finset.mem_erase.mp ha).1
      simp only [rescaledW_apply, updateEntry_apply, Function.update_of_ne hne]
  rw [hcongr Finset.univ, hcongr (Finset.univ.erase j)]

/-- Almost surely under `weibullMatrixMeasure d n`, no rescaled edge weight hits its cavity
inclusion threshold `X_e + Y_e`. -/
lemma ae_ne_edge_threshold_rescaledW {d : ℝ} (hd : 0 < d) (lam : ℝ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ X ∂weibullMatrixMeasure d n, ∀ i j : Fin n,
      rescaledW d n X i j ≠
        cavityL lam Finset.univ Finset.univ
          (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i +
        cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n X) j := by
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd n
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  have hc_pos : 0 < (n : ℝ) ^ (1 / d) := rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  set Xe : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    cavityL lam Finset.univ Finset.univ (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i
  set Ye : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n X) j
  set S : Set (Fin n → Fin n → ℝ) := {X | rescaledW d n X i j = Xe X + Ye X}
  have hXe_cont : Continuous Xe := by
    have homit : Continuous (fun X : Fin n → Fin n → ℝ ↦
        omitEdge (rescaledW d n X) i j (2 * lam + 1)) := by
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      simp only [omitEdge_apply]
      by_cases h : a = i ∧ b = j
      · simp only [h]; exact continuous_const
      · simp only [h, ↓reduceIte]
        exact (continuous_apply (A := fun _ : Fin n ↦ ℝ) b).comp
          ((continuous_apply a).comp (continuous_rescaledW d n))
    exact ((continuous_minPartialCost lam Finset.univ Finset.univ).sub
      (continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ)).comp homit
  have hYe_cont : Continuous Ye :=
    ((continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ).sub
      (continuous_minPartialCost lam (Finset.univ.erase i) (Finset.univ.erase j))).comp
      (continuous_rescaledW d n)
  have hW_cont : Continuous (fun X : Fin n → Fin n → ℝ ↦ rescaledW d n X i j) :=
    (continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp
      ((continuous_apply i).comp (continuous_rescaledW d n))
  have hS_meas : MeasurableSet S := measurableSet_eq_fun hW_cont.measurable
    (hXe_cont.add hYe_cont).measurable
  have hS_zero : weibullMatrixMeasure d n S = 0 := by
    have hmp := measurePreserving_updateEntry hd n i j
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply (hmp.measurable hS_meas)]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (hmp.measurable hS_meas))
      |>.mpr (ae_of_all _ fun X ↦ ?_)
    have hsec : Prod.mk X ⁻¹' ((fun p : (Fin n → Fin n → ℝ) × ℝ ↦ updateEntry p.1 i j p.2) ⁻¹' S) =
        {(Xe X + Ye X) / (n : ℝ) ^ (1 / d)} := by
      ext w
      simp only [mem_preimage, S, mem_ofPred_eq, mem_singleton_iff]
      have h1 : Xe (updateEntry X i j w) = Xe X := by
        dsimp only [Xe]; rw [omitEdge_rescaledW_updateEntry]
      have h2 : Ye (updateEntry X i j w) = Ye X := cavityR_rescaledW_updateEntry d lam n X i j w
      have h3 : rescaledW d n (updateEntry X i j w) i j = (n : ℝ) ^ (1 / d) * w :=
        rescaledW_updateEntry_self d n X i j w
      rw [h1, h2, h3]
      constructor
      · intro h; exact (eq_div_iff hc_pos.ne').mpr (by linarith)
      · intro h; rw [h, mul_div_cancel₀ _ hc_pos.ne']
    dsimp only
    rw [hsec, Pi.zero_apply]
    exact weibullMeasure_singleton_zero d 1 _
  rw [ae_iff]
  convert hS_zero using 2
  ext X
  simp only [mem_ofPred_eq, not_not, S, Xe, Ye]

/-- Deterministic unmatched-vertex identity under the no-tie condition: for any optimal partial
matching `M` on `Fin n × Fin n`, `n - M.card` equals the number of left vertices with
`lam ≤ cavityL lam univ univ W i`. -/
lemma unmatched_card_eq_cavityL_ge {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {W : Fin n → Fin n → ℝ}
    (hW : ∀ i j, 0 ≤ W i j)
    (hnotie : ∀ i j : Fin n,
      W i j ≠ cavityL lam Finset.univ Finset.univ (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (Finset.univ.erase i) Finset.univ W j)
    {M : Finset (Fin n × Fin n)} (hM : IsPartialMatching Finset.univ Finset.univ M)
    (hopt : partialCost lam Finset.univ Finset.univ W M =
      minPartialCost lam Finset.univ Finset.univ W) :
    ((Finset.univ : Finset (Fin n)).card : ℝ) + ((Finset.univ : Finset (Fin n)).card : ℝ) -
        2 * (M.card : ℝ) =
      2 * ∑ i : Fin n, if lam ≤ cavityL lam Finset.univ Finset.univ W i then (1 : ℝ) else 0 := by
  have hmem_iff : ∀ i j : Fin n, (i, j) ∈ M ↔
      W i j < cavityL lam Finset.univ Finset.univ (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (Finset.univ.erase i) Finset.univ W j := by
    intro i j
    have he := edge_inclusion_criterion (Finset.mem_univ i) (Finset.mem_univ j) hM hopt
    exact ⟨fun h ↦ by
      by_contra hle; push Not at hle
      exact he.2 (lt_of_le_of_ne hle (hnotie i j).symm) h, he.1⟩
  have hmatched_iff : ∀ i : Fin n,
      (∃ j : Fin n, (i, j) ∈ M) ↔ cavityL lam Finset.univ Finset.univ W i < lam := by
    intro i
    have hv := vertex_matched_criterion (Finset.mem_univ i) hM hopt
    constructor
    · rintro ⟨j, hj⟩
      have h1 := hv.2 j (Finset.mem_univ j) hj
      have h2 := (hmem_iff i j).mp hj
      have h3 := (cavityL_mem_Icc (B := Finset.univ) hlam
        (omitEdge_nonneg hW i j (c := 2 * lam + 1) (by linarith)) (Finset.mem_univ i)).2
      linarith
    · intro hlt
      obtain ⟨j, _, hj⟩ := hv.1 hlt
      exact ⟨j, hj⟩
  have hcard_eq : M.card =
      (Finset.univ.filter
        (fun i : Fin n ↦ cavityL lam Finset.univ Finset.univ W i < lam)).card := by
    have hinj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) :=
      fun e₁ h1 e₂ h2 h ↦ hM.2.1 e₁ h1 e₂ h2 h
    rw [← Finset.card_image_of_injOn hinj]
    congr 1; ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ← hmatched_iff i]
    exact ⟨fun ⟨⟨a, b⟩, hab, ha⟩ ↦ ⟨b, ha ▸ hab⟩, fun ⟨j, hj⟩ ↦ ⟨(i, j), hj, rfl⟩⟩
  have hsplit : (Finset.univ.filter
        (fun i : Fin n ↦ cavityL lam Finset.univ Finset.univ W i < lam)).card +
      (Finset.univ.filter
        (fun i : Fin n ↦ lam ≤ cavityL lam Finset.univ Finset.univ W i)).card =
      (Finset.univ : Finset (Fin n)).card := by
    have hnot : (Finset.univ.filter
          (fun i : Fin n ↦ lam ≤ cavityL lam Finset.univ Finset.univ W i)) =
        (Finset.univ.filter
          (fun i : Fin n ↦ ¬ cavityL lam Finset.univ Finset.univ W i < lam)) := by
      ext i; simp [not_lt]
    rw [hnot]
    exact Finset.card_filter_add_card_filter_not _
  have hsum_ind : ∑ i : Fin n,
      (if lam ≤ cavityL lam Finset.univ Finset.univ W i then (1 : ℝ) else 0) =
      ((Finset.univ.filter
        (fun i : Fin n ↦ lam ≤ cavityL lam Finset.univ Finset.univ W i)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_ind, hcard_eq]
  have hcast : ((Finset.univ.filter
        (fun i : Fin n ↦ cavityL lam Finset.univ Finset.univ W i < lam)).card : ℝ) +
      ((Finset.univ.filter
        (fun i : Fin n ↦ lam ≤ cavityL lam Finset.univ Finset.univ W i)).card : ℝ) =
      ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-- Exact deterministic decomposition of `minPartialCost` under the no-tie condition. -/
theorem minPartialCost_eq_sum_lt_add_unmatched {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {W : Fin n → Fin n → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hnotie : ∀ i j : Fin n,
      W i j ≠ cavityL lam Finset.univ Finset.univ (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (Finset.univ.erase i) Finset.univ W j) :
    minPartialCost lam Finset.univ Finset.univ W =
      (∑ i : Fin n, ∑ j : Fin n,
        if W i j < cavityL lam Finset.univ Finset.univ (omitEdge W i j (2 * lam + 1)) i +
          cavityR lam (Finset.univ.erase i) Finset.univ W j
        then W i j else 0) +
      2 * lam * ∑ i : Fin n,
        if lam ≤ cavityL lam Finset.univ Finset.univ W i then (1 : ℝ) else 0 := by
  obtain ⟨M, hM, hopt⟩ := exists_partialCost_eq_minPartialCost lam Finset.univ Finset.univ W
  have hmem_iff : ∀ i j : Fin n, (i, j) ∈ M ↔
      W i j < cavityL lam Finset.univ Finset.univ (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (Finset.univ.erase i) Finset.univ W j := by
    intro i j
    have he := edge_inclusion_criterion (Finset.mem_univ i) (Finset.mem_univ j) hM hopt
    exact ⟨fun h ↦ by
      by_contra hle; push Not at hle
      exact he.2 (lt_of_le_of_ne hle (hnotie i j).symm) h, he.1⟩
  have hedge : ∑ e ∈ M, W e.1 e.2 = ∑ i : Fin n, ∑ j : Fin n,
      if W i j < cavityL lam Finset.univ Finset.univ (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (Finset.univ.erase i) Finset.univ W j
      then W i j else 0 := by
    calc ∑ e ∈ M, W e.1 e.2
        = ∑ e ∈ (Finset.univ ×ˢ Finset.univ).filter (· ∈ M), W e.1 e.2 := by
            congr 1; ext ⟨i, j⟩; simp
      _ = ∑ e ∈ Finset.univ ×ˢ Finset.univ, if e ∈ M then W e.1 e.2 else 0 :=
            Finset.sum_filter _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, if (i, j) ∈ M then W i j else 0 :=
            Finset.sum_product _ _ _
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp only [hmem_iff i j]
  have hunm := unmatched_card_eq_cavityL_ge hlam hW hnotie hM hopt
  rw [← hopt, partialCost_apply, hedge, hunm]
  ring

/-! ### 4. Convergence of the expected relaxed partial-matching cost -/

lemma integrable_minPartialCost_rescaledW {d lam : ℝ} (hd : 0 < d) (hlam : 0 ≤ lam) (n : ℕ) :
    Integrable (fun X ↦ minPartialCost lam Finset.univ Finset.univ (rescaledW d n X))
      (weibullMatrixMeasure d n) := by
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd n
  refine (integrable_const (2 * lam * (n : ℝ))).mono'
    ((continuous_minPartialCost lam Finset.univ Finset.univ).comp
      (continuous_rescaledW d n)).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_rescaledW hd n] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (minPartialCost_nonneg hlam hX)]
  have hle := minPartialCost_le_empty lam Finset.univ Finset.univ (rescaledW d n X)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  linarith

/-- **Expected relaxed partial-matching cost limit**: for every `d ≥ 1`, `lam > 0`, and solution
`f` of `IsTruncatedCavitySolution d lam f`,
`E[minPartialCost lam univ univ W_n / n] → truncatedCavityEntropy d lam f + 2 * lam * f lam`. -/
theorem tendsto_expectation_minPartialCost_div {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    Tendsto (fun n : ℕ ↦
        ∫ X, minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ)
          ∂weibullMatrixMeasure d n)
      atTop (𝓝 (truncatedCavityEntropy d lam f + 2 * lam * f lam)) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hd1_pos : 0 < d + 1 := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := tendsto_edge_pair_rpow_add_one hd hlam hf (by positivity : 0 < ε / 4)
  obtain ⟨N₂, hN₂⟩ := tendsto_cavityL_endpoint hd hlam hf
    (by positivity : 0 < ε / (4 * lam))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((2 * lam) ^ (2 * d + 1) / (ε / 4))
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₃ 1).trans ((le_max_right _ _).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hnN₃ : (N₃ : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr ((le_max_left N₃ 1).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set P := weibullMatrixMeasure d n
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd_pos zero_lt_one
  set Xe : Fin n → Fin n → (Fin n → Fin n → ℝ) → ℝ := fun i j X ↦
    cavityL lam Finset.univ Finset.univ (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i
  set Ye : Fin n → Fin n → (Fin n → Fin n → ℝ) → ℝ := fun i j X ↦
    cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n X) j
  set edgeTerm : Fin n → Fin n → (Fin n → Fin n → ℝ) → ℝ := fun i j X ↦
    if rescaledW d n X i j < Xe i j X + Ye i j X then rescaledW d n X i j else 0
  set vertTerm : Fin n → (Fin n → Fin n → ℝ) → ℝ := fun i X ↦
    if lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i then (1 : ℝ) else 0
  have hXe_meas : ∀ i j, Measurable (Xe i j) := fun i j ↦ by
    have homit : Continuous (fun X : Fin n → Fin n → ℝ ↦
        omitEdge (rescaledW d n X) i j (2 * lam + 1)) := by
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      simp only [omitEdge_apply]
      by_cases h : a = i ∧ b = j
      · simp only [h]; exact continuous_const
      · simp only [h, ↓reduceIte]
        exact (continuous_apply (A := fun _ : Fin n ↦ ℝ) b).comp
          ((continuous_apply a).comp (continuous_rescaledW d n))
    exact (((continuous_minPartialCost lam Finset.univ Finset.univ).sub
      (continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ)).comp homit).measurable
  have hYe_meas : ∀ i j, Measurable (Ye i j) := fun i j ↦
    (((continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ).sub
      (continuous_minPartialCost lam (Finset.univ.erase i) (Finset.univ.erase j))).comp
      (continuous_rescaledW d n)).measurable
  have hedge_int : ∀ i j, Integrable (edgeTerm i j) P := fun i j ↦ by
    have hW_meas : Measurable (fun X : Fin n → Fin n → ℝ ↦ rescaledW d n X i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_rescaledW d n))
    have hmeas : Measurable (edgeTerm i j) :=
      Measurable.ite (measurableSet_lt hW_meas ((hXe_meas i j).add (hYe_meas i j)))
        hW_meas measurable_const
    refine (integrable_const (2 * lam)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX
    dsimp only [edgeTerm]
    split_ifs with hlt
    · rw [Real.norm_eq_abs, abs_of_nonneg (hX i j)]
      have h1 := (cavityL_mem_Icc (B := Finset.univ) hlam.le
        (omitEdge_nonneg hX i j (c := 2 * lam + 1) (by linarith)) (Finset.mem_univ i)).2
      have h2 := (cavityR_mem_Icc (A := Finset.univ.erase i) hlam.le hX (Finset.mem_univ j)).2
      linarith
    · simp [hlam.le]
  have hvert_int : ∀ i, Integrable (vertTerm i) P := fun i ↦ by
    have hc_meas : Measurable (fun X ↦ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i) :=
      (((continuous_minPartialCost lam Finset.univ Finset.univ).sub
        (continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ)).comp
        (continuous_rescaledW d n)).measurable
    have hmeas : Measurable (vertTerm i) :=
      Measurable.ite (measurableSet_le measurable_const hc_meas) measurable_const measurable_const
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    dsimp only [vertTerm]
    split_ifs <;> simp
  -- Decompose `E[minPartialCost / n]`.
  have hdecomp : ∫ X, minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) ∂P =
      ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ∫ X, edgeTerm i j X ∂P) +
      2 * lam * ((1 / (n : ℝ)) * ∑ i : Fin n,
        P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i}) := by
    rw [integral_div]
    have hae : ∀ᵐ X ∂P, minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) =
        (∑ i : Fin n, ∑ j : Fin n, edgeTerm i j X) +
        2 * lam * ∑ i : Fin n, vertTerm i X := by
      filter_upwards [ae_nonneg_rescaledW hd_pos n,
        ae_ne_edge_threshold_rescaledW hd_pos lam hn1] with X hX hnt
      exact minPartialCost_eq_sum_lt_add_unmatched hlam.le hX hnt
    rw [integral_congr_ae hae,
      integral_add (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          hedge_int i j)
        ((integrable_finsetSum _ fun i _ ↦ hvert_int i).const_mul _),
      integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hedge_int i j),
      integral_const_mul, integral_finsetSum _ (fun i _ ↦ hvert_int i)]
    have hsum1 : ∑ i : Fin n, ∫ X, ∑ j : Fin n, edgeTerm i j X ∂P =
        ∑ i : Fin n, ∑ j : Fin n, ∫ X, edgeTerm i j X ∂P :=
      Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hedge_int i j
    have hsum2 : ∑ i : Fin n, ∫ X, vertTerm i X ∂P = ∑ i : Fin n,
        P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc_meas : Measurable
          (fun X ↦ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i) :=
        (((continuous_minPartialCost lam Finset.univ Finset.univ).sub
          (continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ)).comp
          (continuous_rescaledW d n)).measurable
      have hind : vertTerm i =
          {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i}.indicator
            (fun _ ↦ (1 : ℝ)) := by
        funext X; dsimp only [vertTerm]
        by_cases h : lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i
        · rw [indicator_of_mem h]; simp only [h, ↓reduceIte]
        · rw [indicator_of_notMem h]; simp only [h, ↓reduceIte]
      rw [hind, integral_indicator_const _ (measurableSet_le measurable_const hc_meas),
        smul_eq_mul, mul_one]
    rw [hsum1, hsum2]
    ring
  -- Bound each edge term `|n * E[edgeTerm i j] - truncatedCavityEntropy d lam f| < ε / 2`.
  have hedge_approx : ∀ i j : Fin n,
      |(n : ℝ) * ∫ X, edgeTerm i j X ∂P - truncatedCavityEntropy d lam f| < ε / 2 := by
    intro i j
    have hpeel := integral_weibullMatrixMeasure_peel_entry hd_pos n i j (hedge_int i j)
    have hpeel_eq : (n : ℝ) * ∫ X, edgeTerm i j X ∂P =
        ∫ X, (n : ℝ) * (∫ w,
          (if (n : ℝ) ^ (1 / d) * w < Xe i j X + Ye i j X then (n : ℝ) ^ (1 / d) * w else 0)
            ∂TauCeti.Probability.weibullMeasure d 1) ∂P := by
      rw [hpeel, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun X ↦ congrArg ((n : ℝ) * ·) ?_)
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [edgeTerm]
      have h1 : Xe i j (updateEntry X i j w) = Xe i j X := by
        dsimp only [Xe]; rw [omitEdge_rescaledW_updateEntry]
      have h2 : Ye i j (updateEntry X i j w) = Ye i j X :=
        cavityR_rescaledW_updateEntry d lam n X i j w
      have h3 : rescaledW d n (updateEntry X i j w) i j = (n : ℝ) ^ (1 / d) * w :=
        rescaledW_updateEntry_self d n X i j w
      rw [h1, h2, h3]
    have hXY_int : Integrable (fun X ↦ (d / (d + 1)) * (max (Xe i j X + Ye i j X) 0) ^ (d + 1))
        P := by
      refine ((integrable_const ((d / (d + 1)) * (2 * lam) ^ (d + 1))).mono' ?_ ?_)
      · exact (measurable_const.mul
          ((((hXe_meas i j).add (hYe_meas i j)).max measurable_const).pow_const (d + 1)))
          |>.aestronglyMeasurable
      · filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX
        have h1 := (cavityL_mem_Icc (B := Finset.univ) hlam.le
          (omitEdge_nonneg hX i j (c := 2 * lam + 1) (by linarith)) (Finset.mem_univ i)).2
        have h2 := (cavityR_mem_Icc (A := Finset.univ.erase i) hlam.le hX (Finset.mem_univ j)).2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hd_pos.le hd1_pos.le)
          (rpow_nonneg (le_max_right _ _) _))]
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow (le_max_right _ _) (max_le (by linarith) (by linarith)) hd1_pos.le)
          (div_nonneg hd_pos.le hd1_pos.le)
    have hinner_int : Integrable (fun X ↦ (n : ℝ) * (∫ w,
        (if (n : ℝ) ^ (1 / d) * w < Xe i j X + Ye i j X then (n : ℝ) ^ (1 / d) * w else 0)
          ∂TauCeti.Probability.weibullMeasure d 1)) P := by
      have hmp := measurePreserving_updateEntry hd_pos n i j
      have hF' := hmp.integrable_comp_of_integrable (hedge_int i j)
      have hint0 := hF'.integral_prod_left.const_mul (n : ℝ)
      refine hint0.congr (ae_of_all _ fun X ↦ congrArg ((n : ℝ) * ·) ?_)
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply, edgeTerm]
      have h1 : Xe i j (updateEntry X i j w) = Xe i j X := by
        dsimp only [Xe]; rw [omitEdge_rescaledW_updateEntry]
      have h2 : Ye i j (updateEntry X i j w) = Ye i j X :=
        cavityR_rescaledW_updateEntry d lam n X i j w
      have h3 : rescaledW d n (updateEntry X i j w) i j = (n : ℝ) ^ (1 / d) * w :=
        rescaledW_updateEntry_self d n X i j w
      rw [h1, h2, h3]
    have hdiff1 : |(n : ℝ) * ∫ X, edgeTerm i j X ∂P -
        (d / (d + 1)) * ∫ X, (max (Xe i j X + Ye i j X) 0) ^ (d + 1) ∂P| < ε / 4 := by
      rw [hpeel_eq, ← integral_const_mul, ← integral_sub hinner_int hXY_int]
      have hpt : ∀ᵐ X ∂P, |(n : ℝ) * (∫ w,
          (if (n : ℝ) ^ (1 / d) * w < Xe i j X + Ye i j X then (n : ℝ) ^ (1 / d) * w else 0)
            ∂TauCeti.Probability.weibullMeasure d 1) -
          (d / (d + 1)) * (max (Xe i j X + Ye i j X) 0) ^ (d + 1)| ≤
          (2 * lam) ^ (2 * d + 1) / (n : ℝ) := by
        filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX
        have h1 := (cavityL_mem_Icc (B := Finset.univ) hlam.le
          (omitEdge_nonneg hX i j (c := 2 * lam + 1) (by linarith)) (Finset.mem_univ i)).2
        have h2 := (cavityR_mem_Icc (A := Finset.univ.erase i) hlam.le hX (Finset.mem_univ j)).2
        refine (weibullMeasure_integral_rescaled_mul_lt hd_pos hn1 _).trans ?_
        exact div_le_div_of_nonneg_right
          (rpow_le_rpow (le_max_right _ _) (max_le (by linarith) (by linarith)) (by linarith))
          hn_pos.le
      have hle : |∫ X, ((n : ℝ) * (∫ w,
          (if (n : ℝ) ^ (1 / d) * w < Xe i j X + Ye i j X then (n : ℝ) ^ (1 / d) * w else 0)
            ∂TauCeti.Probability.weibullMeasure d 1) -
          (d / (d + 1)) * (max (Xe i j X + Ye i j X) 0) ^ (d + 1)) ∂P| ≤
          (2 * lam) ^ (2 * d + 1) / (n : ℝ) := by
        calc |∫ X, _ ∂P| ≤ ∫ X, |((n : ℝ) * (∫ w, _ ∂TauCeti.Probability.weibullMeasure d 1) -
              (d / (d + 1)) * (max (Xe i j X + Ye i j X) 0) ^ (d + 1))| ∂P :=
            abs_integral_le_integral_abs
          _ ≤ ∫ _X, ((2 * lam) ^ (2 * d + 1) / (n : ℝ)) ∂P :=
            integral_mono_ae (hinner_int.sub hXY_int).abs (integrable_const _) hpt
          _ = (2 * lam) ^ (2 * d + 1) / (n : ℝ) := by simp
      refine hle.trans_lt ?_
      rw [div_lt_iff₀ hn_pos]
      have hgt := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp (hN₃.trans_le hnN₃)
      linarith
    have hdiff2 := hN₁ n hnN₁ hn1 i j
    have htri := abs_sub_le ((n : ℝ) * ∫ X, edgeTerm i j X ∂P)
      ((d / (d + 1)) * ∫ X, (max (Xe i j X + Ye i j X) 0) ^ (d + 1) ∂P)
      (truncatedCavityEntropy d lam f)
    linarith
  -- Average over all `n^2` edges and `n` vertices.
  have hedge_avg : |(1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, ∫ X, edgeTerm i j X ∂P) -
      truncatedCavityEntropy d lam f| < ε / 2 := by
    have hrew : (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, ∫ X, edgeTerm i j X ∂P) -
        truncatedCavityEntropy d lam f =
        (1 / ((n : ℝ) * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
          ((n : ℝ) * ∫ X, edgeTerm i j X ∂P - truncatedCavityEntropy d lam f) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hn_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) * (n : ℝ)))]
    have hsum_lt : |∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ) * ∫ X, edgeTerm i j X ∂P - truncatedCavityEntropy d lam f)| <
        (n : ℝ) * (n : ℝ) * (ε / 2) := by
      calc |∑ i : Fin n, ∑ j : Fin n, _|
          ≤ ∑ i : Fin n, |∑ j : Fin n,
              ((n : ℝ) * ∫ X, edgeTerm i j X ∂P - truncatedCavityEntropy d lam f)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              |(n : ℝ) * ∫ X, edgeTerm i j X ∂P - truncatedCavityEntropy d lam f| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin n, ∑ _j : Fin n, (ε / 2) := by
            have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
              rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn1⟩⟩
            exact Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hedge_approx i j
        _ = (n : ℝ) * (n : ℝ) * (ε / 2) := by
            simp [mul_assoc]
    have hmul := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 1 / ((n : ℝ) * (n : ℝ)))
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hvert_avg : |2 * lam * ((1 / (n : ℝ)) * ∑ i : Fin n,
      P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i}) -
      2 * lam * f lam| < ε / 2 := by
    have hrew : 2 * lam * ((1 / (n : ℝ)) * ∑ i : Fin n,
        P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i}) -
        2 * lam * f lam =
        (2 * lam / (n : ℝ)) * ∑ i : Fin n,
          (P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} - f lam) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam / (n : ℝ))]
    have hsum_lt : |∑ i : Fin n,
        (P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} - f lam)| <
        (n : ℝ) * (ε / (4 * lam)) := by
      calc |∑ i : Fin n, _|
          ≤ ∑ i : Fin n,
              |P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} -
                f lam| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin n, (ε / (4 * lam)) := by
            have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
              rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn1⟩⟩
            exact Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hN₂ n hnN₂ hn1 i
        _ = (n : ℝ) * (ε / (4 * lam)) := by simp
    have hmul := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 2 * lam / (n : ℝ))
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne', hlam.ne']
    ring
  dsimp only [P] at hdecomp
  rw [Real.dist_eq, hdecomp]
  have htri : |((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ∫ X, edgeTerm i j X ∂P) +
      2 * lam * ((1 / (n : ℝ)) * ∑ i : Fin n,
        P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i}) -
      (truncatedCavityEntropy d lam f + 2 * lam * f lam)| ≤
      |(1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, ∫ X, edgeTerm i j X ∂P) -
        truncatedCavityEntropy d lam f| +
      |2 * lam * ((1 / (n : ℝ)) * ∑ i : Fin n,
        P.real {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i}) -
        2 * lam * f lam| := by
    have hsub : ∀ a b c e : ℝ, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ ↦ by ring
    rw [hsub]
    exact abs_add_le _ _
  linarith

/-! ### 5. Concavity in `lam`, monotonicity of `truncatedCavityEntropy`, and `wastlundLimitVal` -/

/-- Supergradient / concavity inequality for the limiting relaxed matching cost:
`E(lam₂) + 2 lam₂ f₂(lam₂) ≤ E(lam₁) + 2 lam₁ f₁(lam₁) + 2 (lam₂ - lam₁) f₁(lam₁)`. -/
theorem relaxedLimit_le_add_supergrad {d lam₁ lam₂ : ℝ} (hd : 1 ≤ d)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTruncatedCavitySolution d lam₁ f₁)
    (hf₂ : IsTruncatedCavitySolution d lam₂ f₂) :
    truncatedCavityEntropy d lam₂ f₂ + 2 * lam₂ * f₂ lam₂ ≤
      truncatedCavityEntropy d lam₁ f₁ + 2 * lam₁ * f₁ lam₁ +
        2 * (lam₂ - lam₁) * f₁ lam₁ := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hlim₂ := tendsto_expectation_minPartialCost_div hd hlam₂ hf₂
  have hlim₁ := tendsto_expectation_minPartialCost_div hd hlam₁ hf₁
  have hlim_ep : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (weibullMatrixMeasure d n).real
          {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i})
      atTop (𝓝 (f₁ lam₁)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := tendsto_cavityL_endpoint hd hlam₁ hf₁ hε
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.dist_eq]
    have hrew : (1 / (n : ℝ)) * ∑ i : Fin n,
        (weibullMatrixMeasure d n).real
          {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i} - f₁ lam₁ =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          ((weibullMatrixMeasure d n).real
            {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i} - f₁ lam₁) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn1⟩⟩
    have hsum_lt : |∑ i : Fin n,
        ((weibullMatrixMeasure d n).real
          {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i} - f₁ lam₁)| <
        (n : ℝ) * ε := by
      calc |∑ i : Fin n, _|
          ≤ ∑ i : Fin n, |(weibullMatrixMeasure d n).real
              {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i} - f₁ lam₁| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin n, ε :=
            Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hN n ((le_max_left N 1).trans hn) hn1 i
        _ = (n : ℝ) * ε := by simp
    have hmul := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 1 / (n : ℝ))
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hrhs_lim := hlim₁.add (hlim_ep.const_mul (2 * (lam₂ - lam₁)))
  refine le_of_tendsto_of_tendsto hlim₂ hrhs_lim ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set P := weibullMatrixMeasure d n
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  set vertTerm : Fin n → (Fin n → Fin n → ℝ) → ℝ := fun i X ↦
    if lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i then (1 : ℝ) else 0
  have hvert_int : ∀ i, Integrable (vertTerm i) P := fun i ↦ by
    have hc_meas : Measurable
        (fun X ↦ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i) :=
      (((continuous_minPartialCost lam₁ Finset.univ Finset.univ).sub
        (continuous_minPartialCost lam₁ (Finset.univ.erase i) Finset.univ)).comp
        (continuous_rescaledW d n)).measurable
    refine (integrable_const (1 : ℝ)).mono'
      (Measurable.ite (measurableSet_le measurable_const hc_meas)
        measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun X ↦ by dsimp only [vertTerm]; split_ifs <;> simp)
  have hpt : ∀ᵐ X ∂P,
      minPartialCost lam₂ Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) ≤
        minPartialCost lam₁ Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) +
          (2 * (lam₂ - lam₁) / (n : ℝ)) * ∑ i : Fin n, vertTerm i X := by
    filter_upwards [ae_nonneg_rescaledW hd_pos n,
      ae_ne_edge_threshold_rescaledW hd_pos lam₁ hn1] with X hX hnt
    obtain ⟨M₁, hM₁, hopt₁⟩ :=
      exists_partialCost_eq_minPartialCost lam₁ Finset.univ Finset.univ (rescaledW d n X)
    have hsup := minPartialCost_le_add_supergrad (lam₂ := lam₂) hM₁ hopt₁
    have hunm := unmatched_card_eq_cavityL_ge hlam₁.le hX hnt hM₁ hopt₁
    rw [hunm] at hsup
    have hdiv := div_le_div_of_nonneg_right hsup hn_pos.le
    refine hdiv.trans_eq ?_
    ring
  have hint := integral_mono_ae
    ((integrable_minPartialCost_rescaledW hd_pos hlam₂.le n).div_const (n : ℝ))
    (((integrable_minPartialCost_rescaledW hd_pos hlam₁.le n).div_const (n : ℝ)).add
      ((integrable_finsetSum _ fun i _ ↦ hvert_int i).const_mul (2 * (lam₂ - lam₁) / (n : ℝ))))
    hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add ((integrable_minPartialCost_rescaledW hd_pos hlam₁.le n).div_const (n : ℝ))
      ((integrable_finsetSum _ fun i _ ↦ hvert_int i).const_mul _),
    integral_const_mul, integral_finsetSum _ (fun i _ ↦ hvert_int i)] at hint
  have hsum2 : ∑ i : Fin n, ∫ X, vertTerm i X ∂P = ∑ i : Fin n,
      P.real {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i} := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc_meas : Measurable
        (fun X ↦ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i) :=
      (((continuous_minPartialCost lam₁ Finset.univ Finset.univ).sub
        (continuous_minPartialCost lam₁ (Finset.univ.erase i) Finset.univ)).comp
        (continuous_rescaledW d n)).measurable
    have hind : vertTerm i =
        {X | lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i}.indicator
          (fun _ ↦ (1 : ℝ)) := by
      funext X; dsimp only [vertTerm]
      by_cases h : lam₁ ≤ cavityL lam₁ Finset.univ Finset.univ (rescaledW d n X) i
      · rw [indicator_of_mem h]; simp only [h, ↓reduceIte]
      · rw [indicator_of_notMem h]; simp only [h, ↓reduceIte]
    rw [hind, integral_indicator_const _ (measurableSet_le measurable_const hc_meas),
      smul_eq_mul, mul_one]
  rw [hsum2] at hint
  refine hint.trans_eq ?_
  ring

/-- Monotonicity of the relaxed limit in `lam`. -/
lemma relaxedLimit_mono {d lam₁ lam₂ : ℝ} (hd : 1 ≤ d)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hle : lam₁ ≤ lam₂)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTruncatedCavitySolution d lam₁ f₁)
    (hf₂ : IsTruncatedCavitySolution d lam₂ f₂) :
    truncatedCavityEntropy d lam₁ f₁ + 2 * lam₁ * f₁ lam₁ ≤
      truncatedCavityEntropy d lam₂ f₂ + 2 * lam₂ * f₂ lam₂ := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  refine le_of_tendsto_of_tendsto
    (tendsto_expectation_minPartialCost_div hd hlam₁ hf₁)
    (tendsto_expectation_minPartialCost_div hd hlam₂ hf₂) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  refine integral_mono_ae
    ((integrable_minPartialCost_rescaledW hd_pos hlam₁.le n).div_const (n : ℝ))
    ((integrable_minPartialCost_rescaledW hd_pos hlam₂.le n).div_const (n : ℝ))
    (ae_of_all _ fun X ↦
      div_le_div_of_nonneg_right (minPartialCost_mono_lam hle _ _ _) hn_pos.le)

/-- Antitonicity of the endpoint survival probability `f_lam(lam)` and monotonicity of
`truncatedCavityEntropy d lam f_lam` on `(0, ∞)`. -/
theorem endpoint_anti_and_entropy_mono {d lam₁ lam₂ : ℝ} (hd : 1 ≤ d)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hle : lam₁ ≤ lam₂)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTruncatedCavitySolution d lam₁ f₁)
    (hf₂ : IsTruncatedCavitySolution d lam₂ f₂) :
    f₂ lam₂ ≤ f₁ lam₁ ∧
      truncatedCavityEntropy d lam₁ f₁ ≤ truncatedCavityEntropy d lam₂ f₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · have heq := eqOn_of_isTruncatedCavitySolution_of_one_le hd hlam₁ hf₁ hf₂
    exact ⟨(heq ⟨by linarith, le_rfl⟩).ge, (truncatedCavityEntropy_congr_eqOn d lam₁ heq).le⟩
  · have h1 := relaxedLimit_le_add_supergrad hd hlam₁ hlam₂ hf₁ hf₂
    have h2 := relaxedLimit_le_add_supergrad hd hlam₂ hlam₁ hf₂ hf₁
    have hdiff : 0 < 2 * (lam₂ - lam₁) := by linarith
    have hf_le : f₂ lam₂ ≤ f₁ lam₁ := by nlinarith
    have hE_le : truncatedCavityEntropy d lam₁ f₁ ≤ truncatedCavityEntropy d lam₂ f₂ := by nlinarith
    exact ⟨hf_le, hE_le⟩

/-- Canonical Wästlund replica-symmetry limit value `L(d)` for `d ≥ 1`. -/
noncomputable def wastlundLimitVal (d : ℝ) : ℝ :=
  sSup ((fun lam ↦ truncatedCavityEntropy d lam (cavityLowerLim d lam)) '' Set.Ioi 0)

@[simp] lemma wastlundLimitVal_def (d : ℝ) :
    wastlundLimitVal d =
      sSup ((fun lam ↦ truncatedCavityEntropy d lam (cavityLowerLim d lam)) '' Set.Ioi 0) := by
  unfold wastlundLimitVal; rfl

lemma bddAbove_truncatedCavityEntropy_image {d : ℝ} (hd : 1 ≤ d) :
    BddAbove ((fun lam ↦ truncatedCavityEntropy d lam (cavityLowerLim d lam)) '' Set.Ioi 0) := by
  refine ⟨16 * d, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  exact truncatedCavityEntropy_le_uniform hd hlam
    (isTruncatedCavitySolution_cavityLowerLim hd hlam)

lemma truncatedCavityEntropy_le_wastlundLimitVal {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    truncatedCavityEntropy d lam f ≤ wastlundLimitVal d := by
  have heq := eqOn_of_isTruncatedCavitySolution_of_one_le hd hlam hf
    (isTruncatedCavitySolution_cavityLowerLim hd hlam)
  rw [truncatedCavityEntropy_congr_eqOn d lam heq, wastlundLimitVal_def]
  exact le_csSup (bddAbove_truncatedCavityEntropy_image hd) ⟨lam, hlam, rfl⟩

lemma wastlundLimitVal_nonneg {d : ℝ} (hd : 1 ≤ d) : 0 ≤ wastlundLimitVal d :=
  (truncatedCavityEntropy_nonneg (zero_le_one.trans hd)
      (isTruncatedCavitySolution_cavityLowerLim hd zero_lt_one).2.1).trans
    (truncatedCavityEntropy_le_wastlundLimitVal hd zero_lt_one
      (isTruncatedCavitySolution_cavityLowerLim hd zero_lt_one))

/-- For every family `sol` of truncated cavity solutions on `(0, ∞)`,
`lam ↦ truncatedCavityEntropy d lam (sol lam)` is monotone on `(0, ∞)` and converges to
`wastlundLimitVal d` as `lam → ∞`. -/
theorem truncatedCavityEntropy_monoOn_and_tendsto {d : ℝ} (hd : 1 ≤ d)
    {sol : ℝ → ℝ → ℝ}
    (hsol : ∀ {lam : ℝ}, 0 < lam → IsTruncatedCavitySolution d lam (sol lam)) :
    MonotoneOn (fun lam ↦ truncatedCavityEntropy d lam (sol lam)) (Set.Ioi 0) ∧
    Tendsto (fun lam ↦ truncatedCavityEntropy d lam (sol lam)) atTop (𝓝 (wastlundLimitVal d)) := by
  have hmono : MonotoneOn (fun lam ↦ truncatedCavityEntropy d lam (sol lam)) (Set.Ioi 0) :=
    fun lam₁ h1 lam₂ h2 hle ↦ (endpoint_anti_and_entropy_mono hd h1 h2 hle (hsol h1) (hsol h2)).2
  refine ⟨hmono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : ((fun lam ↦ truncatedCavityEntropy d lam (cavityLowerLim d lam)) ''
      Set.Ioi 0).Nonempty := ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  obtain ⟨y, ⟨lam₀, hlam₀, rfl⟩, hy⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (wastlundLimitVal d) hε)
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  have hle_sup := truncatedCavityEntropy_le_wastlundLimitVal hd hlam_pos (hsol hlam_pos)
  have hge_y : truncatedCavityEntropy d lam₀ (cavityLowerLim d lam₀) ≤
      truncatedCavityEntropy d lam (sol lam) := by
    have heq := eqOn_of_isTruncatedCavitySolution_of_one_le hd hlam₀
      (isTruncatedCavitySolution_cavityLowerLim hd hlam₀) (hsol hlam₀)
    rw [truncatedCavityEntropy_congr_eqOn d lam₀ heq]
    exact hmono hlam₀ hlam_pos hlam
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The relaxed limit `truncatedCavityEntropy d lam (sol lam) + 2 * lam * sol lam lam` also
converges to `wastlundLimitVal d` as `lam → ∞`, and is bounded above by `wastlundLimitVal d`. -/
theorem tendsto_relaxedLimit_wastlundLimitVal {d : ℝ} (hd : 1 ≤ d)
    {sol : ℝ → ℝ → ℝ}
    (hsol : ∀ {lam : ℝ}, 0 < lam → IsTruncatedCavitySolution d lam (sol lam)) :
    Tendsto (fun lam ↦ truncatedCavityEntropy d lam (sol lam) + 2 * lam * sol lam lam)
      atTop (𝓝 (wastlundLimitVal d)) := by
  have h1 := (truncatedCavityEntropy_monoOn_and_tendsto hd hsol).2
  have h2 := isTruncatedCavitySolution_tendsto_two_mul_endpoint_zero hd hsol
  simpa only [add_zero] using h1.add h2

lemma relaxedLimit_le_wastlundLimitVal {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    truncatedCavityEntropy d lam f + 2 * lam * f lam ≤ wastlundLimitVal d := by
  have hlim := tendsto_relaxedLimit_wastlundLimitVal hd
    (sol := fun l ↦ cavityLowerLim d l) (fun hl ↦ isTruncatedCavitySolution_cavityLowerLim hd hl)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop lam] with lam₂ hlam₂
  exact relaxedLimit_mono hd hlam (hlam.trans_le hlam₂) hlam₂ hf
    (isTruncatedCavitySolution_cavityLowerLim hd (hlam.trans_le hlam₂))

/-! ### 6. Exponential McDiarmid concentration and w.h.p. unmatched-fraction control -/

/-- Nonnegatively clamped rescaled edge weights for global row bounded differences. -/
noncomputable def clampedRescaledW (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  max (rescaledW d n X i j) 0

@[simp] lemma clampedRescaledW_apply (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) (i j : Fin n) :
    clampedRescaledW d n X i j = max (rescaledW d n X i j) 0 := by
  unfold clampedRescaledW; rfl

private lemma hasBoundedDifferences_clamped_minPartialCost_div {d lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (hn : 0 < n) :
    HasBoundedDifferences
      (fun X : Fin n → Fin n → ℝ ↦
        minPartialCost lam Finset.univ Finset.univ (clampedRescaledW d n X) / (n : ℝ))
      (fun _ : Fin n ↦ 2 * lam / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hasBoundedDifferences_iff]
  intro i₀ X X' hagree
  rw [← sub_div, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  refine abs_minPartialCost_sub_le_of_row_eq hlam Finset.univ Finset.univ
    (fun i j ↦ le_max_right _ _) (fun i j ↦ le_max_right _ _) (i₀ := i₀) fun i hi j ↦ ?_
  simp only [clampedRescaledW_apply, rescaledW_apply, hagree i hi]

/-- **McDiarmid concentration around a shifted center** for
`minPartialCost lam univ univ (rescaledW d n X) / n`. -/
theorem prob_abs_minPartialCost_div_sub_ge_le {d lam m ε : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    {n : ℕ} (hn : 0 < n)
    (hm : |(∫ X, minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ)
        ∂weibullMatrixMeasure d n) - m| ≤ ε / 2) :
    (weibullMatrixMeasure d n).real
        {X | ε ≤ |minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) - m|} ≤
      2 * exp (-ε ^ 2 * (n : ℝ) / (8 * lam ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd n
  set g : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    minPartialCost lam Finset.univ Finset.univ (clampedRescaledW d n X) / (n : ℝ)
  have hcl_cont : Continuous (clampedRescaledW d n) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.max ?_ continuous_const
    exact (continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp
      ((continuous_apply i).comp (continuous_rescaledW d n))
  have hg_meas : Measurable g :=
    (((continuous_minPartialCost lam Finset.univ Finset.univ).comp hcl_cont).div_const _).measurable
  have hae : ∀ᵐ X ∂weibullMatrixMeasure d n,
      g X = minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) := by
    filter_upwards [ae_nonneg_rescaledW hd n] with X hX
    dsimp only [g]
    congr 1
    exact minPartialCost_congr lam Finset.univ Finset.univ fun i _ j _ ↦
      max_eq_left (hX i j)
  have hm' : |(∫ X, g X ∂weibullMatrixMeasure d n) - m| ≤ ε / 2 := by
    rwa [integral_congr_ae hae]
  have hbd := hasBoundedDifferences_clamped_minPartialCost_div (d := d) hlam.le hn
  have htail := hbd.measureReal_abs_sub_ge_le_of_abs_integral_sub_le
    (fun _ : Fin n ↦ weibullRowMeasure d n) hg_meas hm'
  have hset_eq : (weibullMatrixMeasure d n).real
        {X | ε ≤ |minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) - m|} =
      (weibullMatrixMeasure d n).real {X | ε ≤ |g X - m|} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [hae] with X hX
    rw [hX]
  rw [hset_eq]
  refine htail.trans_eq ?_
  congr 2
  have hsum : ∑ _i : Fin n, (2 * lam / (n : ℝ)) ^ 2 = 4 * lam ^ 2 / (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  rw [hsum]
  field_simp [hn_pos.ne', hlam.ne']
  ring

/-- **Convergence in probability of the relaxed matching cost** `minPartialCost lam W_n / n`
to `truncatedCavityEntropy d lam f + 2 * lam * f lam`. -/
theorem tendsto_prob_abs_minPartialCost_div_sub_ge_zero {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (weibullMatrixMeasure d n).real
        {X | ε ≤ |minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) -
          (truncatedCavityEntropy d lam f + 2 * lam * f lam)|})
      atTop (𝓝 0) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hlim := tendsto_expectation_minPartialCost_div hd hlam hf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  have hdom : Tendsto (fun n : ℕ ↦ 2 * exp (-ε ^ 2 * (n : ℝ) / (8 * lam ^ 2))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -ε ^ 2 * (n : ℝ) / (8 * lam ^ 2)) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ ↦ (ε ^ 2 / (8 * lam ^ 2)) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun n ↦ by
        dsimp only [Function.comp_apply]; ring
    have h2 := (tendsto_exp_atBot.comp hmul).const_mul 2
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hm : |(∫ X, minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ)
        ∂weibullMatrixMeasure d n) - (truncatedCavityEntropy d lam f + 2 * lam * f lam)| ≤
      ε / 2 := by
    simpa only [Real.dist_eq] using (hN n ((le_max_left N 1).trans hn)).le
  exact prob_abs_minPartialCost_div_sub_ge_le hd_pos hlam hn1 hm

/-- **Simultaneous w.h.p. relaxed cost and unmatched-fraction bound**: for any `d ≥ 1`, `δ > 0`,
and `η > 0`, there exists `lam > 1` such that with probability tending to `1`, the `lam`-relaxed
partial matching cost per vertex is `< wastlundLimitVal d + δ` and every optimal `lam`-partial
matching leaves `< η * n` unmatched pairs. -/
theorem exists_lam_prob_relaxed_good_tendsto_zero {d δ η : ℝ} (hd : 1 ≤ d)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ lam : ℝ, 1 < lam ∧
      Tendsto (fun n : ℕ ↦ (weibullMatrixMeasure d n).real
        {X | wastlundLimitVal d + δ ≤
              minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) ∨
            ∃ M, IsPartialMatching Finset.univ Finset.univ M ∧
              partialCost lam Finset.univ Finset.univ (rescaledW d n X) M =
                minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) ∧
              η ≤ ((n : ℝ) - (M.card : ℝ)) / (n : ℝ)})
        atTop (𝓝 0) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  let sol : ℝ → ℝ → ℝ := fun l ↦ cavityLowerLim d l
  have hsol : ∀ {l : ℝ}, 0 < l → IsTruncatedCavitySolution d l (sol l) :=
    fun hl ↦ isTruncatedCavitySolution_cavityLowerLim hd hl
  have hep := isTruncatedCavitySolution_tendsto_endpoint_zero hd hsol
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hep (η / 2) (by positivity)
  set lam : ℝ := max L₀ 1 + 1
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith [le_max_right L₀ 1]
  have hlam_pos : 0 < lam := by linarith
  have hlam_sub_pos : 0 < lam - 1 := by linarith
  have hf_sub_lt : sol (lam - 1) (lam - 1) < η / 2 := by
    have hge : L₀ ≤ lam - 1 := by dsimp only [lam]; linarith [le_max_left L₀ 1]
    have hdist := hL₀ (lam - 1) hge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg ((hsol hlam_sub_pos).2.1 (lam - 1) ⟨by linarith, le_rfl⟩).1] at hdist
    exact hdist
  refine ⟨lam, hlam1, ?_⟩
  set γ : ℝ := min δ (η / 2)
  have hγ : 0 < γ := lt_min hδ (by positivity)
  set R₁ : ℝ := truncatedCavityEntropy d (lam - 1) (sol (lam - 1)) +
    2 * (lam - 1) * sol (lam - 1) (lam - 1)
  set R₂ : ℝ := truncatedCavityEntropy d lam (sol lam) + 2 * lam * sol lam lam
  have hR₂_le : R₂ ≤ wastlundLimitVal d :=
    relaxedLimit_le_wastlundLimitVal hd hlam_pos (hsol hlam_pos)
  have hR_diff : R₂ - R₁ ≤ 2 * sol (lam - 1) (lam - 1) := by
    have hsup := relaxedLimit_le_add_supergrad hd hlam_sub_pos hlam_pos
      (hsol hlam_sub_pos) (hsol hlam_pos)
    dsimp only [R₁, R₂]; linarith
  have ht1 := tendsto_prob_abs_minPartialCost_div_sub_ge_zero hd hlam_pos (hsol hlam_pos) hγ
  have ht2 := tendsto_prob_abs_minPartialCost_div_sub_ge_zero hd hlam_sub_pos
    (hsol hlam_sub_pos) (by positivity : 0 < η / 2)
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (weibullMatrixMeasure d n).real
        {X | γ ≤ |minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) - R₂|} +
      (weibullMatrixMeasure d n).real
        {X | η / 2 ≤ |minPartialCost (lam - 1) Finset.univ Finset.univ (rescaledW d n X) /
          (n : ℝ) - R₁|}) atTop (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  set B₁ : Set (Fin n → Fin n → ℝ) :=
    {X | γ ≤ |minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) - R₂|}
  set B₂ : Set (Fin n → Fin n → ℝ) :=
    {X | η / 2 ≤ |minPartialCost (lam - 1) Finset.univ Finset.univ (rescaledW d n X) /
      (n : ℝ) - R₁|}
  refine (measureReal_mono ?_).trans (measureReal_union_le B₁ B₂)
  intro X hX
  by_contra hnot
  simp only [mem_union, not_or, B₁, B₂, mem_ofPred_eq, not_le] at hnot
  obtain ⟨h1, h2⟩ := hnot
  rw [abs_lt] at h1 h2
  have hγ_le_δ : γ ≤ δ := min_le_left _ _
  have hγ_le_η : γ ≤ η / 2 := min_le_right _ _
  rcases hX with hcost | ⟨M, hM, hopt, hunm⟩
  · linarith
  · have hdiff := unmatched_le_of_minPartialCost_diff (lam₁ := lam - 1) (lam₂ := lam) hM hopt
    simp only [Fintype.card_fin] at hdiff
    have hdiv := div_le_div_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hfrac : ((n : ℝ) - (M.card : ℝ)) / (n : ℝ) ≤
        (minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) -
          minPartialCost (lam - 1) Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ)) / 2 := by
      have hL : 2 * (lam - (lam - 1)) * ((n : ℝ) - (M.card : ℝ)) / (2 * (n : ℝ)) =
          ((n : ℝ) - (M.card : ℝ)) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      have hR : (minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) -
            minPartialCost (lam - 1) Finset.univ Finset.univ (rescaledW d n X)) / (2 * (n : ℝ)) =
          (minPartialCost lam Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ) -
            minPartialCost (lam - 1) Finset.univ Finset.univ (rescaledW d n X) / (n : ℝ)) / 2 := by
        field_simp [hn_pos.ne']
      linarith
    linarith

end

end ProbabilityTheory
