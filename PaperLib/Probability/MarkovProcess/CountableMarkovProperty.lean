/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CountableQMatrix
public import PaperLib.Probability.MarkovProcess.JumpChainPath

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Time-Homogeneous Markov Property for Countable-State CTMCs

This module establishes the memoryless property of the holding-time measure and the full
time-homogeneous Markov property at deterministic times `s : ℝ≥0` for the canonical jump-chain
path measure `ProbabilityTheory.QMatrix.ctmcLaw` on `ProbabilityTheory.CTMCPath S` with respect
to the natural filtration `ProbabilityTheory.CTMCPath.ctmcFiltration`.

## Main declarations

* `ProbabilityTheory.QMatrix.holdMeasure_mem_Ioi_shift`: memoryless property of holding times.
* `ProbabilityTheory.QMatrix.ctmcLaw_inter_preimage_shift` and
  `ProbabilityTheory.QMatrix.ctmcLaw_restrict_map_shift`: time-homogeneous Markov property at
  deterministic times `s : ℝ≥0`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.QMatrix

section MarkovAndStrongMarkov

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_jumpSeqJumpTime (m : ℕ) :
    Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ jumpSeqJumpTime h m) := by
  induction m with
  | zero => simp [measurable_const]
  | succ m ih =>
      have heq : (fun h : ℕ → ℝ≥0∞ × Option S ↦ jumpSeqJumpTime h (m + 1)) =
          fun h ↦ jumpSeqJumpTime h m + (h (m + 1)).1 := by
        funext h; exact jumpSeqJumpTime_succ h m
      rw [heq]
      exact ih.add (measurable_fst.comp (measurable_pi_apply (m + 1)))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Memoryless property of the holding time measure `Q.holdMeasure (some x)`: for every `r : ℝ≥0`
and measurable `C : Set ℝ≥0∞`,
`Q.holdMeasure (some x) {u | r < u ∧ u - r ∈ C} =
Q.holdMeasure (some x) (Ioi r) * Q.holdMeasure (some x) C`. -/
lemma holdMeasure_mem_Ioi_shift (x : S) (r : ℝ≥0) {C : Set ℝ≥0∞} (hC : MeasurableSet C) :
    Q.holdMeasure (some x) {u | (r : ℝ≥0∞) < u ∧ u - (r : ℝ≥0∞) ∈ C} =
      Q.holdMeasure (some x) (Set.Ioi (r : ℝ≥0∞)) * Q.holdMeasure (some x) C := by
  have hm_sub : Measurable (fun u : ℝ≥0∞ ↦ u - (r : ℝ≥0∞)) :=
    measurable_id.sub measurable_const
  have hmeas_lhs : MeasurableSet {u : ℝ≥0∞ | (r : ℝ≥0∞) < u ∧ u - (r : ℝ≥0∞) ∈ C} :=
    measurableSet_Ioi.inter (hC.preimage hm_sub)
  rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
  · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm,
      Measure.dirac_apply' _ hmeas_lhs, Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ hC]
    simp only [Set.indicator_apply, Set.mem_Ioi, ENNReal.coe_lt_top, ↓reduceIte, Pi.one_apply,
      one_mul]
    by_cases htop : (⊤ : ℝ≥0∞) ∈ C
    · have hmem : (⊤ : ℝ≥0∞) ∈ {u : ℝ≥0∞ | (r : ℝ≥0∞) < u ∧ u - (r : ℝ≥0∞) ∈ C} := by
        exact ⟨ENNReal.coe_lt_top, by simpa [ENNReal.top_sub_coe] using htop⟩
      simp [hmem, htop]
    · have hnot : (⊤ : ℝ≥0∞) ∉ {u : ℝ≥0∞ | (r : ℝ≥0∞) < u ∧ u - (r : ℝ≥0∞) ∈ C} := by
        rintro ⟨_, hsub⟩
        exact htop (by simpa [ENNReal.top_sub_coe] using hsub)
      simp [hnot, htop]
  · rw [Q.holdMeasure_of_totalRate_pos hpos,
      Measure.map_apply ENNReal.measurable_ofReal hmeas_lhs,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi,
      Measure.map_apply ENNReal.measurable_ofReal hC]
    have hpdf : expMeasure (Q.totalRate x) =
        volume.withDensity
          (fun v ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) v)) := rfl
    have hm_dens : Measurable (fun v ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) v)) :=
      Measurable.ennreal_ofReal (measurable_exponentialPDFReal (Q.totalRate x))
    rw [hpdf, withDensity_apply _ (ENNReal.measurable_ofReal hmeas_lhs),
      withDensity_apply _ (ENNReal.measurable_ofReal measurableSet_Ioi),
      withDensity_apply _ (ENNReal.measurable_ofReal hC)]
    have hpre1 : ENNReal.ofReal ⁻¹' {u : ℝ≥0∞ | (r : ℝ≥0∞) < u ∧ u - (r : ℝ≥0∞) ∈ C} =
        Set.Ioi (r : ℝ) ∩ {v : ℝ | ENNReal.ofReal (v - (r : ℝ)) ∈ C} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨hgt, hsub⟩
        have hgt' : (r : ℝ) < v := by
          rw [← ENNReal.ofReal_coe_nnreal] at hgt
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp hgt
        have hsub_eq : ENNReal.ofReal v - (r : ℝ≥0∞) = ENNReal.ofReal (v - (r : ℝ)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_sub _ r.coe_nonneg]
        exact ⟨hgt', hsub_eq ▸ hsub⟩
      · rintro ⟨hgt, hsub⟩
        have hgt' : (r : ℝ≥0∞) < ENNReal.ofReal v := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mpr hgt
        have hsub_eq : ENNReal.ofReal v - (r : ℝ≥0∞) = ENNReal.ofReal (v - (r : ℝ)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_sub _ r.coe_nonneg]
        exact ⟨hgt', hsub_eq.symm ▸ hsub⟩
    have hpre2 : ENNReal.ofReal ⁻¹' Set.Ioi (r : ℝ≥0∞) = Set.Ioi (r : ℝ) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_Ioi]
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg]
    have hmp : MeasurePreserving (fun w : ℝ ↦ (r : ℝ) + w) volume volume :=
      measurePreserving_add_left volume (r : ℝ)
    have hshift_pre : (fun w : ℝ ↦ (r : ℝ) + w) ⁻¹'
        (Set.Ioi (r : ℝ) ∩ {v : ℝ | ENNReal.ofReal (v - (r : ℝ)) ∈ C}) =
        Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' C := by
      ext w
      simp [add_sub_cancel_left]
    rw [hpre1, hpre2, ← hmp.setLIntegral_comp_preimage_emb
      (Homeomorph.addLeft (r : ℝ)).measurableEmbedding, hshift_pre]
    have hioi_eq : (∫⁻ v in Set.Ioi (r : ℝ),
          ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) v)) =
        ENNReal.ofReal (Real.exp (-Q.totalRate x * r)) := by
      have h1 : (∫⁻ v in Set.Ioi (r : ℝ),
            ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) v)) =
          expMeasure (Q.totalRate x) (Set.Ioi (r : ℝ)) := by
        rw [hpdf, withDensity_apply _ measurableSet_Ioi]
      rw [h1, ← hpre2, ← Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi,
        ← Q.holdMeasure_of_totalRate_pos hpos, Q.holdMeasure_Ioi_coe x r]
    rw [hioi_eq]
    have hdens_prod :
        (∫⁻ w in Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' C,
          ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) ((r : ℝ) + w))) =
        ENNReal.ofReal (Real.exp (-Q.totalRate x * r)) *
          ∫⁻ w in Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' C,
            ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) w) := by
      have hcongr :
          (∫⁻ w in Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' C,
            ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) ((r : ℝ) + w))) =
          ∫⁻ w in Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' C,
            ENNReal.ofReal (Real.exp (-Q.totalRate x * r)) *
              ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) w) := by
        refine setLIntegral_congr_fun
          (measurableSet_Ioi.inter (ENNReal.measurable_ofReal hC)) fun w hw ↦ ?_
        have hw0 : 0 ≤ w := hw.1.le
        have hrw0 : 0 ≤ (r : ℝ) + w := add_nonneg r.coe_nonneg hw0
        change exponentialPDF (Q.totalRate x) ((r : ℝ) + w) =
          ENNReal.ofReal (Real.exp (-Q.totalRate x * r)) * exponentialPDF (Q.totalRate x) w
        rw [exponentialPDF_of_nonneg hrw0, exponentialPDF_of_nonneg hw0,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        have hexp_eq : Real.exp (-(Q.totalRate x * ((r : ℝ) + w))) =
            Real.exp (-Q.totalRate x * (r : ℝ)) * Real.exp (-(Q.totalRate x * w)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        ring
      rw [hcongr, lintegral_const_mul _ hm_dens]
    have hrhs_ioi :
        (∫⁻ w in ENNReal.ofReal ⁻¹' C,
          ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) w)) =
        ∫⁻ w in Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' C,
          ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) w) := by
      have hsplit := lintegral_add_compl
        (fun w ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) w))
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
        (μ := volume.restrict (ENNReal.ofReal ⁻¹' C))
      have hzero :
          (∫⁻ w in (Set.Ioi (0 : ℝ))ᶜ,
            ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) w)
              ∂(volume.restrict (ENNReal.ofReal ⁻¹' C))) = 0 := by
        rw [Set.compl_Ioi,
          setLIntegral_congr (ae_restrict_of_ae Iio_ae_eq_Iic.symm),
          Measure.restrict_restrict measurableSet_Iio]
        refine setLIntegral_eq_zero
          (measurableSet_Iio.inter (ENNReal.measurable_ofReal hC)) fun w hw ↦ ?_
        change exponentialPDF (Q.totalRate x) w = 0
        exact exponentialPDF_of_neg hw.1
      rw [← hsplit, hzero, add_zero, Measure.restrict_restrict measurableSet_Ioi]
    rw [hdens_prod, hrhs_ioi]

private noncomputable def resSeqAtStep (n : ℕ) (s : ℝ≥0) (h : ℕ → ℝ≥0∞ × Option S) :
    ℕ → ℝ≥0∞ × Option S
  | 0 => (0, (h n).2)
  | 1 => (jumpSeqJumpTime h (n + 1) - (s : ℝ≥0∞), (h (n + 1)).2)
  | k + 2 => h (n + k + 2)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_resSeqAtStep (n : ℕ) (s : ℝ≥0) :
    Measurable (resSeqAtStep (S := S) n s) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  rcases k with _ | _ | k
  · exact measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply n))
  · exact ((measurable_jumpSeqJumpTime (n + 1)).sub measurable_const).prodMk
      (measurable_snd.comp (measurable_pi_apply (n + 1)))
  · exact measurable_pi_apply (n + k + 2)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpSeqJumpTime_resSeqAtStep (n : ℕ) (s : ℝ≥0) (h : ℕ → ℝ≥0∞ × Option S)
    (hs_lt : (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)) (k : ℕ) :
    jumpSeqJumpTime (resSeqAtStep n s h) (k + 1) =
      jumpSeqJumpTime h (n + k + 1) - (s : ℝ≥0∞) := by
  have hs_ne : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  induction k with
  | zero =>
      simp [resSeqAtStep]
  | succ k ih =>
      rw [jumpSeqJumpTime_succ, ih]
      have hmono : jumpSeqJumpTime h (n + 1) ≤ jumpSeqJumpTime h (n + k + 1) :=
        jumpSeqJumpTime_mono h (by omega)
      have hs_le : (s : ℝ≥0∞) ≤ jumpSeqJumpTime h (n + k + 1) := hs_lt.le.trans hmono
      have hres_eq : (resSeqAtStep n s h (k + 2)).1 = (h (n + k + 2)).1 := rfl
      rw [hres_eq, ENNReal.sub_add_eq_add_sub hs_le hs_ne]
      have hidx : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
      rw [hidx, jumpSeqJumpTime_succ (n := n + k + 1)]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpSeqToPath_resSeqAtStep (n : ℕ) (s : ℝ≥0) (h : ℕ → ℝ≥0∞ × Option S)
    (hle : jumpSeqJumpTime h n ≤ (s : ℝ≥0∞))
    (hlt : (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1))
    (hnone : ∀ j ≤ n, (h j).2 ≠ none) :
    jumpSeqToPath (resSeqAtStep n s h) = (jumpSeqToPath h).shift s := by
  have hs_ne : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hiff : ∀ (t : ℝ≥0) (y : S),
      jumpSeqToPath (resSeqAtStep n s h) t = some y ↔
        (jumpSeqToPath h).shift s t = some y := by
    intro t y
    rw [CTMCPath.shift_apply, jumpSeqToPath_eq_some_iff, jumpSeqToPath_eq_some_iff]
    constructor
    · rintro ⟨k, hk1, hk2, hknone, hkval⟩
      refine ⟨n + k, ?_, ?_, ?_, ?_⟩
      · rw [ENNReal.coe_add]
        rcases k with _ | m
        · simp only [Nat.add_zero]
          exact hle.trans le_add_self
        · rw [jumpSeqJumpTime_resSeqAtStep n s h hlt m] at hk1
          have hmono : jumpSeqJumpTime h (n + 1) ≤ jumpSeqJumpTime h (n + m + 1) :=
            jumpSeqJumpTime_mono h (by omega)
          have hs_le : (s : ℝ≥0∞) ≤ jumpSeqJumpTime h (n + m + 1) := hlt.le.trans hmono
          have hidx : n + (m + 1) = n + m + 1 := by omega
          rw [hidx]
          calc jumpSeqJumpTime h (n + m + 1)
              = (jumpSeqJumpTime h (n + m + 1) - (s : ℝ≥0∞)) + (s : ℝ≥0∞) :=
                (tsub_add_cancel_of_le hs_le).symm
            _ ≤ (t : ℝ≥0∞) + (s : ℝ≥0∞) := add_le_add_left hk1 _
      · rw [ENNReal.coe_add]
        rw [jumpSeqJumpTime_resSeqAtStep n s h hlt k] at hk2
        have hmono : jumpSeqJumpTime h (n + 1) ≤ jumpSeqJumpTime h (n + k + 1) :=
          jumpSeqJumpTime_mono h (by omega)
        have hs_le : (s : ℝ≥0∞) ≤ jumpSeqJumpTime h (n + k + 1) := hlt.le.trans hmono
        calc (t : ℝ≥0∞) + (s : ℝ≥0∞)
            < (jumpSeqJumpTime h (n + k + 1) - (s : ℝ≥0∞)) + (s : ℝ≥0∞) :=
              ENNReal.add_lt_add_right hs_ne hk2
          _ = jumpSeqJumpTime h (n + k + 1) := tsub_add_cancel_of_le hs_le
      · intro j hj
        by_cases hjn : j ≤ n
        · exact hnone j hjn
        · have hres_j : (resSeqAtStep n s h (j - n)).2 = (h j).2 := by
            rcases hd : j - n with _ | _ | m
            · omega
            · have : j = n + 1 := by omega
              subst this; rfl
            · have : j = n + m + 2 := by omega
              subst this; rfl
          rw [← hres_j]
          exact hknone (j - n) (by omega)
      · have hval : (resSeqAtStep n s h k).2 = (h (n + k)).2 := by
          rcases k with _ | _ | m <;> rfl
        exact hval ▸ hkval
    · rintro ⟨m, hm1, hm2, hmnone, hmval⟩
      have hnm : n ≤ m := by
        by_contra hlt_nm
        push Not at hlt_nm
        have h1 : jumpSeqJumpTime h (m + 1) ≤ jumpSeqJumpTime h n :=
          jumpSeqJumpTime_mono h (by omega)
        have h3 : ((t + s : ℝ≥0) : ℝ≥0∞) < (s : ℝ≥0∞) :=
          lt_of_lt_of_le hm2 (h1.trans hle)
        rw [ENNReal.coe_add] at h3
        exact absurd h3 (not_lt.mpr le_add_self)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      refine ⟨k, ?_, ?_, ?_, ?_⟩
      · rcases k with _ | r
        · simp
        · rw [jumpSeqJumpTime_resSeqAtStep n s h hlt r]
          rw [ENNReal.coe_add] at hm1
          have hidx : n + (r + 1) = n + r + 1 := by omega
          rw [hidx] at hm1
          exact tsub_le_iff_right.mpr hm1
      · rw [jumpSeqJumpTime_resSeqAtStep n s h hlt k]
        rw [ENNReal.coe_add] at hm2
        have hmono : jumpSeqJumpTime h (n + 1) ≤ jumpSeqJumpTime h (n + k + 1) :=
          jumpSeqJumpTime_mono h (by omega)
        have hs_le : (s : ℝ≥0∞) ≤ jumpSeqJumpTime h (n + k + 1) := hlt.le.trans hmono
        exact (ENNReal.add_lt_add_iff_right hs_ne).mp
          ((tsub_add_cancel_of_le hs_le).symm ▸ hm2)
      · intro j hj
        have hres_j : (resSeqAtStep n s h j).2 = (h (n + j)).2 := by
          rcases j with _ | _ | r <;> rfl
        rw [hres_j]
        exact hmnone (n + j) (by omega)
      · have hval : (resSeqAtStep n s h k).2 = (h (n + k)).2 := by
          rcases k with _ | _ | r <;> rfl
        exact hval.trans hmval
  refine CTMCPath.ext fun t ↦ ?_
  cases hL : jumpSeqToPath (resSeqAtStep n s h) t with
  | some y =>
      exact ((hiff t y).mp hL).symm
  | none =>
      cases hR : (jumpSeqToPath h).shift s t with
      | none => rfl
      | some y =>
          have := (hiff t y).mpr hR
          rw [hL] at this
          cases this

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma sum_fin_succ_eq_jumpSeqJumpTime (h : ℕ → ℝ≥0∞ × Option S) (n : ℕ) :
    (∑ j : Fin n, (h j.succ.1).1) = jumpSeqJumpTime h n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, jumpSeqJumpTime_succ]
      have hcast : (∑ i : Fin n, (h (i.castSucc.succ : ℕ)).1) =
          ∑ i : Fin n, (h i.succ.1).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rfl
      rw [hcast, ih]
      rfl

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma shift_iterate_apply (h : ℕ → ℝ≥0∞ × Option S) (n k : ℕ) :
    ((shift (ℝ≥0∞ × Option S))^[n] h) k = h (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      have hstep :
          shift (ℝ≥0∞ × Option S) ((shift (ℝ≥0∞ × Option S))^[n] h) k =
            ((shift (ℝ≥0∞ × Option S))^[n] h) (k + 1) := rfl
      rw [Function.iterate_succ_apply', hstep, ih (k + 1)]
      congr 1; omega

/-- Layer-cake identity for a measure `μ : Measure ℝ≥0∞` and measurable `f : ℝ≥0∞ → ℝ≥0∞`:
if `f u ≤ 1` everywhere, then
`∫⁻ u, f u ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {u | ENNReal.ofReal t < f u}`. -/
private lemma lintegral_eq_lintegral_meas_lt_of_le_one {μ : Measure ℝ≥0∞} {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) (hf1 : ∀ u, f u ≤ 1) :
    (∫⁻ u, f u ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {u : ℝ≥0∞ | ENNReal.ofReal t < f u} := by
  have hreal : ∀ u, f u = ENNReal.ofReal (f u).toReal := fun u ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 u))).symm
  have hnn : 0 ≤ᵐ[μ] fun u ↦ (f u).toReal :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hm : AEMeasurable (fun u ↦ (f u).toReal) μ := hf.ennreal_toReal.aemeasurable
  calc (∫⁻ u, f u ∂μ)
      = ∫⁻ u, ENNReal.ofReal (f u).toReal ∂μ := lintegral_congr hreal
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {u : ℝ≥0∞ | t < (f u).toReal} :=
        MeasureTheory.lintegral_eq_lintegral_meas_lt μ hnn hm
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {u : ℝ≥0∞ | ENNReal.ofReal t < f u} := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        congr 1
        ext u
        simp only [Set.mem_ofPred_eq]
        conv_rhs => rw [hreal u]
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]

/-- Shifting `Q.jumpHoldKernel.markovChainKernel (u, w)` by 1 step depends only on the state
`w : Option S`, not on the holding-time coordinate `u : ℝ≥0∞`. -/
private lemma jumpHoldKernel_markovChainKernel_map_shift_eq (u₁ u₂ : ℝ≥0∞) (w : Option S) :
    (Q.jumpHoldKernel.markovChainKernel (u₁, w)).map (shift (ℝ≥0∞ × Option S)) =
      (Q.jumpHoldKernel.markovChainKernel (u₂, w)).map (shift (ℝ≥0∞ × Option S)) := by
  have hlaw : ∀ u : ℝ≥0∞,
      (Q.jumpHoldKernel.markovChainKernel (u, w)).map (shift (ℝ≥0∞ × Option S)) =
        markovChainLaw (Q.jumpHoldKernel (u, w)) Q.jumpHoldKernel := by
    intro u
    rw [Kernel.markovChainKernel_apply]
    have hsh : shift (ℝ≥0∞ × Option S) = (shift (ℝ≥0∞ × Option S))^[1] := rfl
    rw [hsh, Measure.markovChainLaw_map_shift_iterate, pow_one,
      Measure.dirac_bind (Kernel.measurable _)]
  rw [hlaw u₁, hlaw u₂, Q.jumpHoldKernel_apply, Q.jumpHoldKernel_apply]

/-- For any prefix event `C₀` on `(h 0, …, h n)` ending at `(u_n, some z)` with cumulative jump
time `J_n ≤ s`, conditioning `Q.jumpSeqLaw w` on `C₀ ∩ {s < J_{n+1}}` and pushing forward by
`resSeqAtStep n s` gives `Q.jumpSeqLaw w (C₀ ∩ {s < J_{n+1}}) • Q.jumpSeqLaw (some z)`. -/
private lemma jumpSeqLaw_restrict_resSeqAtStep (w : Option S) (n : ℕ) (s : ℝ≥0) (z : S)
    {C₀ : Set (Fin (n + 1) → ℝ≥0∞ × Option S)} (hC₀ : MeasurableSet C₀)
    (hC₀_le : ∀ p ∈ C₀, (∑ k : Fin n, (p k.succ).1) ≤ (s : ℝ≥0∞))
    (hC₀_state : ∀ p ∈ C₀, (p (Fin.last n)).2 = some z) :
    ((Q.jumpSeqLaw w).restrict
      ((fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.1) ⁻¹' C₀ ∩
        {h | (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)})).map (resSeqAtStep n s) =
      Q.jumpSeqLaw w
        ((fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.1) ⁻¹' C₀ ∩
          {h | (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)}) •
        Q.jumpSeqLaw (some z) := by
  let pref : (ℕ → ℝ≥0∞ × Option S) → (Fin (n + 1) → ℝ≥0∞ × Option S) :=
    fun h i ↦ h i.1
  have hpref_m : Measurable pref := by fun_prop
  let C : Set (ℕ → ℝ≥0∞ × Option S) :=
    pref ⁻¹' C₀ ∩ {h | (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)}
  have hC_meas : MeasurableSet C :=
    (hC₀.preimage hpref_m).inter
      (measurableSet_lt measurable_const (measurable_jumpSeqJumpTime (n + 1)))
  let g : (Fin (n + 1) → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) →
      ℕ → ℝ≥0∞ × Option S := fun q k ↦
    match k with
    | 0 => (0, some z)
    | 1 =>
        ((q.2 1).1 - ((s - (∑ j : Fin n, (q.1 j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞),
          (q.2 1).2)
    | m + 2 => q.2 (m + 2)
  have hg_m : Measurable g := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    rcases k with _ | _ | m
    · exact measurable_const
    · have hm_sub : Measurable
          (fun q : (Fin (n + 1) → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
            ((s - (∑ j : Fin n, (q.1 j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
        refine measurable_coe_nnreal_ennreal.comp (measurable_const.sub ?_)
        refine ENNReal.measurable_toNNReal.comp ?_
        exact Finset.measurable_sum _ fun j _ ↦
          measurable_fst.comp ((measurable_pi_apply j.succ).comp measurable_fst)
      exact ((measurable_fst.comp ((measurable_pi_apply 1).comp measurable_snd)).sub hm_sub).prodMk
        (measurable_snd.comp ((measurable_pi_apply 1).comp measurable_snd))
    · exact (measurable_pi_apply (m + 2)).comp measurable_snd
  have hg_eq : ∀ h ∈ C, g (pref h, (shift (ℝ≥0∞ × Option S))^[n] h) = resSeqAtStep n s h := by
    intro h hh
    have hp_le := hC₀_le (pref h) hh.1
    have hp_st := hC₀_state (pref h) hh.1
    have hjn_eq : (∑ j : Fin n, (pref h j.succ).1) = jumpSeqJumpTime h n :=
      sum_fin_succ_eq_jumpSeqJumpTime h n
    rw [hjn_eq] at hp_le
    have hjn_ne : jumpSeqJumpTime h n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hp_le
    have hjn_coe : ((jumpSeqJumpTime h n).toNNReal : ℝ≥0∞) = jumpSeqJumpTime h n :=
      ENNReal.coe_toNNReal hjn_ne
    funext k
    rcases k with _ | _ | m
    · change (0, some z) = (0, (h n).2)
      congr 1
      exact hp_st.symm
    · simp only [g, resSeqAtStep, hjn_eq, jumpSeqJumpTime_succ, shift_iterate_apply]
      congr 1
      have hsub_eq : ((s - (jumpSeqJumpTime h n).toNNReal : ℝ≥0) : ℝ≥0∞) =
          (s : ℝ≥0∞) - jumpSeqJumpTime h n := by
        rw [ENNReal.coe_sub, hjn_coe]
      rw [hsub_eq]
      calc (h (n + 1)).1 - ((s : ℝ≥0∞) - jumpSeqJumpTime h n)
          = (jumpSeqJumpTime h n + (h (n + 1)).1) -
              (jumpSeqJumpTime h n + ((s : ℝ≥0∞) - jumpSeqJumpTime h n)) :=
                (ENNReal.add_sub_add_eq_sub_left hjn_ne).symm
        _ = jumpSeqJumpTime h n + (h (n + 1)).1 - (s : ℝ≥0∞) := by
              rw [add_tsub_cancel_of_le hp_le]
    · change ((shift (ℝ≥0∞ × Option S))^[n] h) (m + 2) = h (n + m + 2)
      rw [shift_iterate_apply]
      rfl
  ext B hB
  rw [Measure.map_apply (measurable_resSeqAtStep n s) hB,
    Measure.restrict_apply (hB.preimage (measurable_resSeqAtStep n s)),
    smul_apply, smul_eq_mul]
  let D : Set ((Fin (n + 1) → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S)) :=
    {q | q.1 ∈ C₀ ∧
      ((s - (∑ j : Fin n, (q.1 j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞) <
        (q.2 1).1 ∧ g q ∈ B}
  have hD_meas : MeasurableSet D := by
    have hm_rem : Measurable
        (fun q : (Fin (n + 1) → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
          ((s - (∑ j : Fin n, (q.1 j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
      refine measurable_coe_nnreal_ennreal.comp (measurable_const.sub ?_)
      refine ENNReal.measurable_toNNReal.comp ?_
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_fst.comp ((measurable_pi_apply j.succ).comp measurable_fst)
    exact (hC₀.preimage measurable_fst).inter
      ((measurableSet_lt hm_rem
        (measurable_fst.comp ((measurable_pi_apply 1).comp measurable_snd))).inter
        (hB.preimage hg_m))
  have hsub_lt_iff : ∀ (a b c : ℝ≥0∞), a ≠ ⊤ → a ≤ b → (b - a < c ↔ b < a + c) := by
    intro a b c ha hab
    constructor
    · intro hlt
      calc b = a + (b - a) := (add_tsub_cancel_of_le hab).symm
        _ < a + c := ENNReal.add_lt_add_left ha hlt
    · intro hlt
      have hlt' : a + (b - a) < a + c := by rwa [add_tsub_cancel_of_le hab]
      exact (ENNReal.add_lt_add_iff_left ha).mp hlt'
  have hpre_eq : resSeqAtStep n s ⁻¹' B ∩ C =
      (fun h ↦ (pref h, (shift (ℝ≥0∞ × Option S))^[n] h)) ⁻¹' D := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_preimage, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hresB, hhC⟩
      have hp_le := hC₀_le (pref h) hhC.1
      have hjn_eq : (∑ j : Fin n, (pref h j.succ).1) = jumpSeqJumpTime h n :=
        sum_fin_succ_eq_jumpSeqJumpTime h n
      rw [hjn_eq] at hp_le
      have hjn_ne : jumpSeqJumpTime h n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hp_le
      have hjn_coe : ((jumpSeqJumpTime h n).toNNReal : ℝ≥0∞) = jumpSeqJumpTime h n :=
        ENNReal.coe_toNNReal hjn_ne
      have hgt : ((s - (jumpSeqJumpTime h n).toNNReal : ℝ≥0) : ℝ≥0∞) < (h (n + 1)).1 := by
        rw [ENNReal.coe_sub, hjn_coe, hsub_lt_iff _ _ _ hjn_ne hp_le]
        simpa [jumpSeqJumpTime_succ] using hhC.2
      refine ⟨hhC.1, ?_, ?_⟩
      · rw [hjn_eq, shift_iterate_apply]
        exact hgt
      · rwa [hg_eq h hhC]
    · rintro ⟨hpC0, hgt, hgB⟩
      have hp_le := hC₀_le (pref h) hpC0
      have hjn_eq : (∑ j : Fin n, (pref h j.succ).1) = jumpSeqJumpTime h n :=
        sum_fin_succ_eq_jumpSeqJumpTime h n
      rw [hjn_eq] at hp_le
      have hjn_ne : jumpSeqJumpTime h n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hp_le
      have hjn_coe : ((jumpSeqJumpTime h n).toNNReal : ℝ≥0∞) = jumpSeqJumpTime h n :=
        ENNReal.coe_toNNReal hjn_ne
      rw [hjn_eq, shift_iterate_apply, ENNReal.coe_sub, hjn_coe,
        hsub_lt_iff _ _ _ hjn_ne hp_le] at hgt
      have hs_lt : (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) := by
        simpa [jumpSeqJumpTime_succ] using hgt
      have hhC : h ∈ C := ⟨hpC0, hs_lt⟩
      exact ⟨by rwa [← hg_eq h hhC], hhC⟩
  have hslice_eval : ∀ p ∈ C₀,
      (Q.jumpHoldKernel.markovChainKernel.comap
        (fun q : Fin (n + 1) → ℝ≥0∞ × Option S ↦ q (Fin.last n))
        (measurable_pi_apply (Fin.last n))) p (Prod.mk p ⁻¹' D) =
      Q.holdMeasure (some z)
        (Set.Ioi (((s - (∑ j : Fin n, (p j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞))) *
        Q.jumpSeqLaw (some z) B := by
    intro p hp
    rw [Kernel.comap_apply, Kernel.markovChainKernel_apply]
    set r : ℝ≥0 := s - (∑ j : Fin n, (p j.succ).1).toNNReal
    set u_n : ℝ≥0∞ := (p (Fin.last n)).1
    have hp_st : p (Fin.last n) = (u_n, some z) := Prod.ext rfl (hC₀_state p hp)
    rw [hp_st]
    let shift1 : (ℕ → ℝ≥0∞ × Option S) → ℕ → ℝ≥0∞ × Option S := fun h' i ↦ h' (i + 1)
    have hshift1_m : Measurable shift1 := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1)
    let subAt1 : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) → ℕ → ℝ≥0∞ × Option S :=
      fun q' k ↦ match k with
        | 0 => (0, some z)
        | 1 => (q'.1.1 - (r : ℝ≥0∞), q'.1.2)
        | m + 2 => q'.2 (m + 1)
    have hsubAt1_m : Measurable subAt1 := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      rcases k with _ | _ | m
      · exact measurable_const
      · exact ((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
          (measurable_snd.comp measurable_fst)
      · exact (measurable_pi_apply (m + 1)).comp measurable_snd
    let E₁ : Set ((ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S)) :=
      {q' | (r : ℝ≥0∞) < q'.1.1 ∧ subAt1 q' ∈ B}
    have hE₁_meas : MeasurableSet E₁ :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
        (hB.preimage hsubAt1_m)
    have hslice_pre : Prod.mk p ⁻¹' D = (fun h' ↦ (h' 1, shift1 h')) ⁻¹' E₁ := by
      ext h'
      simp only [Set.mem_preimage, D, E₁, Set.mem_ofPred_eq, hp, true_and]
      have hsub_eq : subAt1 (h' 1, shift1 h') = g (p, h') := by
        funext k
        rcases k with _ | _ | m <;> rfl
      rw [hsub_eq]
    have hcomp_step1 : ∀ u₀ : ℝ≥0∞,
        (markovChainLaw (Measure.dirac (u₀, some z)) Q.jumpHoldKernel).map
          (fun h' ↦ (h' 1, shift1 h')) =
        ((Q.holdMeasure (some z)).prod (Q.jumpStateMeasure (some z))) ⊗ₘ
          Q.jumpHoldKernel.markovChainKernel := by
      intro u₀
      have hstep1 :
          (markovChainLaw (Measure.dirac (u₀, some z)) Q.jumpHoldKernel).map (fun h' ↦ h' 1) =
            (Q.holdMeasure (some z)).prod (Q.jumpStateMeasure (some z)) := by
        rw [Measure.markovChainLaw_map_eval
          (Measure.dirac (u₀, some z)) Q.jumpHoldKernel 1,
          pow_one, Measure.dirac_bind (Kernel.measurable _)]
        simp [QMatrix.jumpHoldKernel_apply]
      rw [← hstep1]
      refine Measure.ext_prod fun {A₁ B₁} hA₁ hB₁ ↦ ?_
      let A₂ : Set (Fin 2 → ℝ≥0∞ × Option S) :=
        Set.pi Set.univ fun i : Fin 2 ↦ if i = 1 then A₁ else Set.univ
      have hA₂ : MeasurableSet A₂ :=
        MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp [hA₁]
      have hA_pre : (fun h' : ℕ → ℝ≥0∞ × Option S ↦ h' 1) ⁻¹' A₁ =
          (fun h' : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin 2 ↦ h' i.1) ⁻¹' A₂ := by
        ext h'; simp [A₂]
      have hfib : (fun h' : ℕ → ℝ≥0∞ × Option S ↦ (h' 1, shift1 h')) ⁻¹' (A₁ ×ˢ B₁) =
          ((shift (ℝ≥0∞ × Option S))^[1]) ⁻¹' B₁ ∩
            (fun h' : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin 2 ↦ h' i.1) ⁻¹' A₂ := by
        rw [← hA_pre]
        ext h'
        change h' 1 ∈ A₁ ∧ shift1 h' ∈ B₁ ↔
          (shift (ℝ≥0∞ × Option S) h') ∈ B₁ ∧ h' 1 ∈ A₁
        have hs : shift (ℝ≥0∞ × Option S) h' = shift1 h' := rfl
        rw [hs, and_comm]
      rw [Measure.map_apply ((measurable_pi_apply 1).prodMk hshift1_m) (hA₁.prod hB₁),
        Measure.compProd_apply_prod hA₁ hB₁,
        setLIntegral_map hA₁ (Kernel.measurable_coe _ hB₁) (measurable_pi_apply 1), hfib,
        ← Measure.restrict_apply (hB₁.preimage (measurable_shift_iterate 1)),
        ← Measure.map_apply (measurable_shift_iterate 1) hB₁,
        Measure.markovChainLaw_restrict_map_shift_iterate
          (Measure.dirac (u₀, some z)) Q.jumpHoldKernel 1 hA₂,
        Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hB₁ (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hB₁) (measurable_pi_apply 1), hA_pre]
    let prepend0 : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) → ℕ → ℝ≥0∞ × Option S :=
      fun q' k ↦ match k with
        | 0 => (0, some z)
        | 1 => q'.1
        | m + 2 => q'.2 (m + 1)
    have hpre0_m : Measurable prepend0 := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      rcases k with _ | _ | m
      · exact measurable_const
      · exact measurable_fst
      · exact (measurable_pi_apply (m + 1)).comp measurable_snd
    have hlaw_z :
        Q.jumpSeqLaw (some z) B =
          (((Q.holdMeasure (some z)).prod (Q.jumpStateMeasure (some z))) ⊗ₘ
            Q.jumpHoldKernel.markovChainKernel) (prepend0 ⁻¹' B) := by
      rw [← hcomp_step1 0, ← jumpSeqLaw_def,
        Measure.map_apply ((measurable_pi_apply 1).prodMk hshift1_m) (hB.preimage hpre0_m)]
      refine measure_congr ?_
      filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some z)] with h' h0'
      have heq0 : prepend0 (h' 1, shift1 h') = h' := by
        funext k
        rcases k with _ | _ | m
        · simp [prepend0, h0']
        · rfl
        · rfl
      simp only [Set.mem_preimage, heq0]
    rw [hslice_pre, ← Measure.map_apply ((measurable_pi_apply 1).prodMk hshift1_m) hE₁_meas,
      hcomp_step1 u_n, Measure.compProd_apply hE₁_meas, hlaw_z,
      Measure.compProd_apply (hB.preimage hpre0_m),
      lintegral_prod_symm _
        (Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left hE₁_meas).aemeasurable,
      lintegral_prod_symm _
        (Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left
          (hB.preimage hpre0_m)).aemeasurable]
    have hmeas_inner : Measurable (fun w : Option S ↦
        ∫⁻ u, Q.jumpHoldKernel.markovChainKernel (u, w)
          (Prod.mk (u, w) ⁻¹' (prepend0 ⁻¹' B)) ∂Q.holdMeasure (some z)) :=
      ((Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left
        (hB.preimage hpre0_m)).comp measurable_swap).lintegral_prod_right'
    rw [← lintegral_const_mul _ hmeas_inner]
    refine lintegral_congr fun w ↦ ?_
    let f_w : ℝ≥0∞ → ℝ≥0∞ := fun u ↦
      Q.jumpHoldKernel.markovChainKernel (u, w) (Prod.mk (u, w) ⁻¹' (prepend0 ⁻¹' B))
    have hf_w : Measurable f_w :=
      (Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left
        (hB.preimage hpre0_m)).comp (measurable_id.prodMk measurable_const)
    let g_w : ℝ≥0∞ → ℝ≥0∞ := fun u ↦
      Q.jumpHoldKernel.markovChainKernel (u, w) (Prod.mk (u, w) ⁻¹' E₁)
    have hg_w : Measurable g_w :=
      (Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left hE₁_meas).comp
        (measurable_id.prodMk measurable_const)
    have hf_le1 : ∀ u, f_w u ≤ 1 := fun u ↦ prob_le_one
    have hg_le1 : ∀ u, g_w u ≤ 1 := fun u ↦ prob_le_one
    change (∫⁻ u, g_w u ∂Q.holdMeasure (some z)) =
      Q.holdMeasure (some z) (Set.Ioi (r : ℝ≥0∞)) * ∫⁻ u, f_w u ∂Q.holdMeasure (some z)
    rw [lintegral_eq_lintegral_meas_lt_of_le_one hg_w hg_le1,
      lintegral_eq_lintegral_meas_lt_of_le_one hf_w hf_le1]
    have hm_layer : Measurable (fun t : ℝ ↦
        Q.holdMeasure (some z) {u : ℝ≥0∞ | ENNReal.ofReal t < f_w u}) := by
      have hanti2 : Antitone (fun t : ℝ ↦
          Q.holdMeasure (some z) {u : ℝ≥0∞ | ENNReal.ofReal t < f_w u}) := fun a b hab ↦
        measure_mono fun u hu ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hu
      exact hanti2.measurable
    rw [← lintegral_const_mul _ hm_layer]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    have hCa : MeasurableSet {u : ℝ≥0∞ | ENNReal.ofReal a < f_w u} :=
      measurableSet_lt measurable_const hf_w
    have hset_eq :
        {u : ℝ≥0∞ | ENNReal.ofReal a < g_w u} =
        {u : ℝ≥0∞ | (r : ℝ≥0∞) < u ∧ u - (r : ℝ≥0∞) ∈ {u' : ℝ≥0∞ | ENNReal.ofReal a < f_w u'}} := by
      ext u
      simp only [Set.mem_ofPred_eq, g_w, E₁, f_w]
      by_cases hru : (r : ℝ≥0∞) < u
      · simp only [hru, true_and]
        -- `Prod.mk (u - r, w) ⁻¹' prepend0 ⁻¹' B` depends on `h''` only through `shift h''`.
        let put0 : ℝ≥0∞ → (ℕ → ℝ≥0∞ × Option S) → ℕ → ℝ≥0∞ × Option S :=
          fun u' tail k ↦ match k with
            | 0 => (0, some z)
            | 1 => (u', w)
            | m + 2 => tail m
        have hput0_m : ∀ u', Measurable (put0 u') := fun u' ↦ by
          refine measurable_pi_iff.mpr fun k ↦ ?_
          rcases k with _ | _ | m
          · exact measurable_const
          · exact measurable_const
          · exact measurable_pi_apply m
        have hpre_sub : Prod.mk (u, w) ⁻¹' {q' | (r : ℝ≥0∞) < q'.1.1 ∧ subAt1 q' ∈ B} =
            shift (ℝ≥0∞ × Option S) ⁻¹' (put0 (u - (r : ℝ≥0∞)) ⁻¹' B) := by
          ext h''
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hru, true_and]
          have hsub_p : subAt1 ((u, w), h'') = put0 (u - (r : ℝ≥0∞)) (shift _ h'') := by
            funext k
            rcases k with _ | _ | m <;> rfl
          rw [hsub_p]
        have hpre_prep : Prod.mk (u - (r : ℝ≥0∞), w) ⁻¹' (prepend0 ⁻¹' B) =
            shift (ℝ≥0∞ × Option S) ⁻¹' (put0 (u - (r : ℝ≥0∞)) ⁻¹' B) := by
          ext h''
          simp only [Set.mem_preimage]
          have hprep_p : prepend0 ((u - (r : ℝ≥0∞), w), h'') =
              put0 (u - (r : ℝ≥0∞)) (shift _ h'') := by
            funext k
            rcases k with _ | _ | m <;> rfl
          rw [hprep_p]
        have hBm : MeasurableSet (put0 (u - (r : ℝ≥0∞)) ⁻¹' B) :=
          hB.preimage (hput0_m _)
        have hsh_m : Measurable (shift (ℝ≥0∞ × Option S)) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1)
        have hmeas_eq :
            Q.jumpHoldKernel.markovChainKernel (u, w)
              (Prod.mk (u, w) ⁻¹' {q' | (r : ℝ≥0∞) < q'.1.1 ∧ subAt1 q' ∈ B}) =
            Q.jumpHoldKernel.markovChainKernel (u - (r : ℝ≥0∞), w)
              (Prod.mk (u - (r : ℝ≥0∞), w) ⁻¹' (prepend0 ⁻¹' B)) := by
          rw [hpre_sub, hpre_prep,
            ← Measure.map_apply hsh_m hBm,
            ← Measure.map_apply hsh_m hBm]
          exact congrArg (fun μ ↦ μ (put0 (u - (r : ℝ≥0∞)) ⁻¹' B))
            (Q.jumpHoldKernel_markovChainKernel_map_shift_eq u (u - (r : ℝ≥0∞)) w)
        rw [hmeas_eq]
      · simp only [hru, false_and, iff_false, not_lt]
        have hemp : Prod.mk (u, w) ⁻¹' {q' | (r : ℝ≥0∞) < q'.1.1 ∧ subAt1 q' ∈ B} = ∅ := by
          ext h''
          simp [hru]
        rw [hemp, measure_empty]
        exact zero_le
    rw [hset_eq, Q.holdMeasure_mem_Ioi_shift z r hCa]
  have hC_meas_val :
      Q.jumpSeqLaw w C =
        ∫⁻ p in C₀,
          Q.holdMeasure (some z)
            (Set.Ioi (((s - (∑ j : Fin n, (p j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞)))
            ∂((markovChainLaw (Measure.dirac (0, w)) Q.jumpHoldKernel).map pref) := by
    let D₀ : Set ((Fin (n + 1) → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S)) :=
      {q | q.1 ∈ C₀ ∧
        ((s - (∑ j : Fin n, (q.1 j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞) <
          (q.2 1).1}
    have hD₀_meas : MeasurableSet D₀ := by
      have hm_rem : Measurable
          (fun q : (Fin (n + 1) → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
            ((s - (∑ j : Fin n, (q.1 j.succ).1).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
        refine measurable_coe_nnreal_ennreal.comp (measurable_const.sub ?_)
        refine ENNReal.measurable_toNNReal.comp ?_
        exact Finset.measurable_sum _ fun j _ ↦
          measurable_fst.comp ((measurable_pi_apply j.succ).comp measurable_fst)
      exact (hC₀.preimage measurable_fst).inter
        (measurableSet_lt hm_rem
          (measurable_fst.comp ((measurable_pi_apply 1).comp measurable_snd)))
    have hC_pre0 : C = (fun h ↦ (pref h, (shift (ℝ≥0∞ × Option S))^[n] h)) ⁻¹' D₀ := by
      ext h
      simp only [C, D₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hpC0, hs_lt⟩
        have hp_le := hC₀_le (pref h) hpC0
        have hjn_eq : (∑ j : Fin n, (pref h j.succ).1) = jumpSeqJumpTime h n :=
          sum_fin_succ_eq_jumpSeqJumpTime h n
        rw [hjn_eq] at hp_le
        have hjn_ne : jumpSeqJumpTime h n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hp_le
        have hjn_coe : ((jumpSeqJumpTime h n).toNNReal : ℝ≥0∞) = jumpSeqJumpTime h n :=
          ENNReal.coe_toNNReal hjn_ne
        rw [hjn_eq, shift_iterate_apply, ENNReal.coe_sub, hjn_coe,
          hsub_lt_iff _ _ _ hjn_ne hp_le]
        exact ⟨hpC0, by simpa [jumpSeqJumpTime_succ] using hs_lt⟩
      · rintro ⟨hpC0, hgt⟩
        have hp_le := hC₀_le (pref h) hpC0
        have hjn_eq : (∑ j : Fin n, (pref h j.succ).1) = jumpSeqJumpTime h n :=
          sum_fin_succ_eq_jumpSeqJumpTime h n
        rw [hjn_eq] at hp_le
        have hjn_ne : jumpSeqJumpTime h n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hp_le
        have hjn_coe : ((jumpSeqJumpTime h n).toNNReal : ℝ≥0∞) = jumpSeqJumpTime h n :=
          ENNReal.coe_toNNReal hjn_ne
        rw [hjn_eq, shift_iterate_apply, ENNReal.coe_sub, hjn_coe,
          hsub_lt_iff _ _ _ hjn_ne hp_le] at hgt
        exact ⟨hpC0, by simpa [jumpSeqJumpTime_succ] using hgt⟩
    rw [hC_pre0, ← Measure.map_apply (hpref_m.prodMk (measurable_shift_iterate n)) hD₀_meas,
      jumpSeqLaw_def,
      Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
        (Measure.dirac (0, w)) Q.jumpHoldKernel n,
      Measure.compProd_apply hD₀_meas, ← lintegral_indicator hC₀]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ C₀
    · simp only [Set.indicator_of_mem hp]
      rw [Kernel.comap_apply, Kernel.markovChainKernel_apply]
      set r : ℝ≥0 := s - (∑ j : Fin n, (p j.succ).1).toNNReal
      set u_n : ℝ≥0∞ := (p (Fin.last n)).1
      have hp_st : p (Fin.last n) = (u_n, some z) := Prod.ext rfl (hC₀_state p hp)
      rw [hp_st]
      have hslice0 : Prod.mk p ⁻¹' D₀ = (fun h' : ℕ → ℝ≥0∞ × Option S ↦ h' 1) ⁻¹'
          (Set.Ioi (r : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) := by
        ext h'; simp [D₀, hp, r]
      have hm1 : MeasurableSet (Set.Ioi (r : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) :=
        measurableSet_Ioi.prod MeasurableSet.univ
      have hstep1_u :
          (markovChainLaw (Measure.dirac (u_n, some z)) Q.jumpHoldKernel).map (fun h' ↦ h' 1) =
            (Q.holdMeasure (some z)).prod (Q.jumpStateMeasure (some z)) := by
        rw [Measure.markovChainLaw_map_eval
          (Measure.dirac (u_n, some z)) Q.jumpHoldKernel 1,
          pow_one, Measure.dirac_bind (Kernel.measurable _)]
        simp [QMatrix.jumpHoldKernel_apply]
      rw [hslice0, ← Measure.map_apply (measurable_pi_apply 1) hm1, hstep1_u,
        Measure.prod_prod, measure_univ, mul_one]
    · simp only [Set.indicator_of_notMem hp]
      have hemp : Prod.mk p ⁻¹' D₀ = ∅ := by ext h'; simp [D₀, hp]
      rw [hemp, measure_empty]
  change (Q.jumpSeqLaw w) (resSeqAtStep n s ⁻¹' B ∩ C) = Q.jumpSeqLaw w C * Q.jumpSeqLaw (some z) B
  rw [hpre_eq, ← Measure.map_apply (hpref_m.prodMk (measurable_shift_iterate n)) hD_meas,
    hC_meas_val, jumpSeqLaw_def,
    Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
      (Measure.dirac (0, w)) Q.jumpHoldKernel n,
    Measure.compProd_apply hD_meas, ← lintegral_indicator hC₀, ← lintegral_mul_const _ ?_]
  swap
  · refine Measurable.indicator ?_ hC₀
    have hanti : Antitone (fun a : ℝ≥0∞ ↦ Q.holdMeasure (some z) (Set.Ioi a)) := fun a b hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)
    exact hanti.measurable.comp
      (measurable_coe_nnreal_ennreal.comp (measurable_const.sub
        (ENNReal.measurable_toNNReal.comp (Finset.measurable_sum _ fun j _ ↦
          measurable_fst.comp (measurable_pi_apply j.succ)))))
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ C₀
  · simp only [Set.indicator_of_mem hp]
    exact hslice_eval p hp
  · simp only [Set.indicator_of_notMem hp, zero_mul]
    have hemp : Prod.mk p ⁻¹' D = ∅ := by ext h'; simp [D, hp]
    rw [hemp, measure_empty]

omit [Countable S] in
/-- For every `s : ℝ≥0`, `t ≤ s`, `y : Option S`, and `n : ℕ`, the event
`{h | jumpSeqToPath h t = y}` on the set `{J_n(h) ≤ s < J_{n+1}(h) ∧ ∀ k ≤ n, (h k).2 ≠ none}`
depends only on the prefix `(h 0, …, h n)`. -/
private lemma exists_prefix_eval_inter_step (s : ℝ≥0) (t : ℝ≥0) (hts : t ≤ s) (y : Option S)
    (n : ℕ) :
    ∃ C₀ : Set (Fin (n + 1) → ℝ≥0∞ × Option S),
      MeasurableSet C₀ ∧
      {h : ℕ → ℝ≥0∞ × Option S |
        jumpSeqJumpTime h n ≤ (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) ∧
          (∀ k ≤ n, (h k).2 ≠ none) ∧ jumpSeqToPath h t = y} =
      ((fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.1) ⁻¹' C₀) ∩
        {h | (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)} := by
  let pJump : (Fin (n + 1) → ℝ≥0∞ × Option S) → ℕ → ℝ≥0∞ :=
    fun p k ↦ ∑ j : Fin n, if j.1 < k then (p j.succ).1 else 0
  have hpJump_eq : ∀ (h : ℕ → ℝ≥0∞ × Option S) (k : ℕ), k ≤ n →
      pJump (fun i : Fin (n + 1) ↦ h i.1) k = jumpSeqJumpTime h k := by
    intro h k hkn
    induction k with
    | zero => simp [pJump]
    | succ k ih =>
        have hk_le : k ≤ n := by omega
        rw [jumpSeqJumpTime_succ, ← ih hk_le]
        dsimp only [pJump]
        let f1 : Fin n → ℝ≥0∞ := fun j ↦ if j.1 < k + 1 then (h j.succ.1).1 else 0
        let f2 : Fin n → ℝ≥0∞ := fun j ↦ if j.1 < k then (h j.succ.1).1 else 0
        let kFin : Fin n := ⟨k, by omega⟩
        have hsplit : (∑ j : Fin n, f1 j) = (∑ j : Fin n, f2 j) + (h (k + 1)).1 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ kFin),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ kFin)]
          have hk1 : f1 kFin = (h (k + 1)).1 := by simp [f1, kFin]
          have hk2 : f2 kFin = 0 := by simp [f2, kFin]
          rw [hk1, hk2, add_zero]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j.1 ≠ k := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
          change (if j.1 < k + 1 then (h j.succ.1).1 else 0) =
            if j.1 < k then (h j.succ.1).1 else 0
          have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
          exact if_congr hiff rfl rfl
        exact hsplit
  have hpJump_m : ∀ k, Measurable (fun p : Fin (n + 1) → ℝ≥0∞ × Option S ↦ pJump p k) := by
    intro k
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    by_cases hjk : j.1 < k
    · simp only [hjk, ↓reduceIte]
      exact measurable_fst.comp (measurable_pi_apply j.succ)
    · simp only [hjk, ↓reduceIte]
      exact measurable_const
  have hsing : ∀ w : Option S, MeasurableSet ({w} : Set (Option S)) := fun w ↦ by
    cases w with
    | none => exact Option.measurableSet_none
    | some x =>
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton x)
  let baseC : Set (Fin (n + 1) → ℝ≥0∞ × Option S) :=
    {p | pJump p n ≤ (s : ℝ≥0∞) ∧ ∀ k : Fin (n + 1), (p k).2 ≠ none}
  have hbaseC_m : MeasurableSet baseC := by
    have hm1 : MeasurableSet {p : Fin (n + 1) → ℝ≥0∞ × Option S | pJump p n ≤ (s : ℝ≥0∞)} :=
      measurableSet_le (hpJump_m n) measurable_const
    have hm2 : MeasurableSet {p : Fin (n + 1) → ℝ≥0∞ × Option S |
        ∀ k : Fin (n + 1), (p k).2 ≠ none} := by
      have heq : {p : Fin (n + 1) → ℝ≥0∞ × Option S | ∀ k : Fin (n + 1), (p k).2 ≠ none} =
          ⋂ k : Fin (n + 1), {p | (p k).2 ≠ none} := by ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun k ↦
        (Option.measurableSet_none.preimage (measurable_snd.comp (measurable_pi_apply k))).compl
    exact hm1.inter hm2
  cases y with
  | none =>
      refine ⟨∅, MeasurableSet.empty, ?_⟩
      ext h
      simp only [Set.preimage_empty, Set.empty_inter, Set.mem_empty_iff_false, iff_false,
        Set.mem_ofPred_eq, not_and]
      intro hle hlt hnone hpath
      have ht_lt : (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hts) hlt
      have hex_aux : ∀ m : ℕ, (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 1) →
          ∃ k ≤ m, jumpSeqJumpTime h k ≤ (t : ℝ≥0∞) ∧
            (t : ℝ≥0∞) < jumpSeqJumpTime h (k + 1) := by
        intro m
        induction m with
        | zero => intro h0; exact ⟨0, le_rfl, by simp, h0⟩
        | succ m ih =>
            intro hm
            by_cases htm : (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 1)
            · obtain ⟨k, hk, h1, h2⟩ := ih htm
              exact ⟨k, by omega, h1, h2⟩
            · exact ⟨m + 1, le_rfl, le_of_not_gt htm, hm⟩
      obtain ⟨k, hkn, hk1, hk2⟩ := hex_aux n ht_lt
      have heval := jumpSeqToPath_eq_of_lt hk1 hk2 (fun j hj ↦ hnone j (hj.trans hkn))
      rw [hpath] at heval
      exact hnone k hkn heval.symm
  | some x =>
      let hitC : Set (Fin (n + 1) → ℝ≥0∞ × Option S) :=
        (⋃ k : Fin n, {p | pJump p k.1 ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < pJump p (k.1 + 1) ∧
            (p k.castSucc).2 = some x}) ∪
          {p | pJump p n ≤ (t : ℝ≥0∞) ∧ (p (Fin.last n)).2 = some x}
      have hhitC_m : MeasurableSet hitC := by
        refine (MeasurableSet.iUnion fun k : Fin n ↦ ?_).union ?_
        · exact (measurableSet_le (hpJump_m k.1) measurable_const).inter
            ((measurableSet_lt measurable_const (hpJump_m (k.1 + 1))).inter
              ((hsing (some x)).preimage (measurable_snd.comp (measurable_pi_apply k.castSucc))))
        · exact (measurableSet_le (hpJump_m n) measurable_const).inter
            ((hsing (some x)).preimage (measurable_snd.comp (measurable_pi_apply (Fin.last n))))
      refine ⟨baseC ∩ hitC, hbaseC_m.inter hhitC_m, ?_⟩
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, baseC, hitC,
        Set.mem_union, Set.mem_iUnion, jumpSeqToPath_eq_some_iff]
      have hjn := hpJump_eq h n le_rfl
      constructor
      · rintro ⟨hle, hlt, hnone, ⟨k, hk1, hk2, _, hkval⟩⟩
        refine ⟨⟨⟨hjn.symm ▸ hle, fun j ↦ hnone j.1 (Nat.le_of_lt_succ j.2)⟩, ?_⟩, hlt⟩
        have hkn : k ≤ n := by
          by_contra hgt
          push Not at hgt
          have h1 : jumpSeqJumpTime h (n + 1) ≤ jumpSeqJumpTime h k :=
            jumpSeqJumpTime_mono h hgt
          have h2 : (s : ℝ≥0∞) < (t : ℝ≥0∞) := lt_of_lt_of_le hlt (h1.trans hk1)
          exact absurd h2 (not_lt.mpr (ENNReal.coe_le_coe.mpr hts))
        rcases eq_or_lt_of_le hkn with rfl | hlt_k
        · exact Or.inr ⟨hjn.symm ▸ hk1, hkval⟩
        · refine Or.inl ⟨⟨k, hlt_k⟩, ?_, ?_, hkval⟩
          · rw [hpJump_eq h k hlt_k.le]; exact hk1
          · rw [hpJump_eq h (k + 1) hlt_k]; exact hk2
      · rintro ⟨⟨⟨hle', hnone'⟩, hhit⟩, hlt⟩
        have hle : jumpSeqJumpTime h n ≤ (s : ℝ≥0∞) := hjn ▸ hle'
        have hnone : ∀ j ≤ n, (h j).2 ≠ none := fun j hj ↦ hnone' ⟨j, Nat.lt_succ_of_le hj⟩
        refine ⟨hle, hlt, hnone, ?_⟩
        rcases hhit with ⟨k, hk1, hk2, hkval⟩ | ⟨hn1, hnval⟩
        · refine ⟨k.1, ?_, ?_, fun j hj ↦ hnone j (by omega), hkval⟩
          · rw [← hpJump_eq h k.1 k.2.le]; exact hk1
          · rw [← hpJump_eq h (k.1 + 1) k.2]; exact hk2
        · exact ⟨n, hjn ▸ hn1, lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hts) hlt, hnone, hnval⟩

private lemma measurable_option_to_ennreal {β : Type*} [MeasurableSpace β] (f : Option S → β) :
    Measurable f := by
  intro U _
  have heq : f ⁻¹' U = ⋃ y ∈ f ⁻¹' U, {y} := by ext y; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable _) fun y _ ↦ ?_
  cases y with
  | none => exact Option.measurableSet_none
  | some x =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton x)

/-- Time-homogeneous Markov property at deterministic time `s : ℝ≥0`:
for every `w : Option S`, every `A ∈ CTMCPath.ctmcFiltration s`, and every measurable
`B : Set (CTMCPath S)`,
`Q.ctmcLaw w (A ∩ CTMCPath.shift s ⁻¹' B) = ∫⁻ ω in A, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w)`. -/
theorem ctmcLaw_inter_preimage_shift (w : Option S) (s : ℝ≥0)
    {A B : Set (CTMCPath S)} (hA : MeasurableSet[CTMCPath.ctmcFiltration s] A)
    (hB : MeasurableSet B) :
    Q.ctmcLaw w (A ∩ CTMCPath.shift s ⁻¹' B) =
      ∫⁻ ω in A, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w) := by
  let PiSet : Set (Set (CTMCPath S)) :=
    {E | ∃ (I : Finset ℝ≥0) (f : ℝ≥0 → Option S),
      (∀ t ∈ I, t ≤ s) ∧ E = ⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}}
  have hPi_pi : IsPiSystem PiSet := by
    rintro E₁ ⟨I₁, f₁, hI₁, rfl⟩ E₂ ⟨I₂, f₂, hI₂, rfl⟩ hne
    obtain ⟨ω₀, hω₀⟩ := hne
    have hagree : ∀ t ∈ I₁ ∩ I₂, f₁ t = f₂ t := by
      intro t ht
      have h1 : ω₀ t = f₁ t := by
        simpa using (Set.mem_iInter₂.mp hω₀.1) t (Finset.mem_inter.mp ht).1
      have h2 : ω₀ t = f₂ t := by
        simpa using (Set.mem_iInter₂.mp hω₀.2) t (Finset.mem_inter.mp ht).2
      exact h1.symm.trans h2
    classical
    refine ⟨I₁ ∪ I₂, fun t ↦ if t ∈ I₁ then f₁ t else f₂ t, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · exact hI₁ t h1
      · exact hI₂ t h2
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ t (ht1 | ht2)
        · simp [ht1, h1 t ht1]
        · by_cases ht1 : t ∈ I₁
          · simp [ht1, h1 t ht1]
          · simp [ht1, h2 t ht2]
      · intro hall
        refine ⟨fun t ht1 ↦ ?_, fun t ht2 ↦ ?_⟩
        · simpa [ht1] using hall t (Or.inl ht1)
        · by_cases ht1 : t ∈ I₁
          · have heq := hagree t (Finset.mem_inter.mpr ⟨ht1, ht2⟩)
            rw [← heq]
            simpa [ht1] using hall t (Or.inl ht1)
          · simpa [ht1] using hall t (Or.inr ht2)
  have hmS_gen : CTMCPath.ctmcFiltration (S := S) s = MeasurableSpace.generateFrom PiSet := by
    refine le_antisymm ?_ ?_
    · rw [CTMCPath.ctmcFiltration_apply]
      refine iSup₂_le fun t hts ↦ ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      intro U _
      change MeasurableSet[MeasurableSpace.generateFrom PiSet] ((fun ω : CTMCPath S ↦ ω t) ⁻¹' U)
      have heq : (fun ω : CTMCPath S ↦ ω t) ⁻¹' U = ⋃ y ∈ U, {ω : CTMCPath S | ω t = y} := by
        ext ω; simp
      rw [heq]
      refine @MeasurableSet.biUnion (CTMCPath S) (Option S) (MeasurableSpace.generateFrom PiSet)
        (fun y ↦ {ω : CTMCPath S | ω t = y}) (fun y ↦ y ∈ U) (Set.to_countable U)
        fun y _ ↦ MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨{t}, fun _ ↦ y, fun r hr ↦ by simp [Finset.mem_singleton.mp hr, hts], ?_⟩
      ext ω; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro E ⟨I, f, hI, rfl⟩
      refine @MeasurableSet.biInter (CTMCPath S) ℝ≥0 (CTMCPath.ctmcFiltration s)
        (fun t ↦ {ω : CTMCPath S | ω t = f t}) (fun t ↦ t ∈ I) (Set.to_countable _) fun t ht ↦ ?_
      have hsing : MeasurableSet ({f t} : Set (Option S)) := by
        cases f t with
        | none => exact Option.measurableSet_none
        | some x =>
            simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
              (measurableSet_singleton x)
      exact hsing.preimage (CTMCPath.measurable_eval_ctmcFiltration (hI t ht))
  have hgen : ∀ E ∈ PiSet,
      Q.ctmcLaw w (E ∩ CTMCPath.shift s ⁻¹' B) =
        ∫⁻ ω in E, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w) := by
    rintro E ⟨I, f, hI, rfl⟩
    have hE_mem : (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∈ PiSet := ⟨I, f, hI, rfl⟩
    have hE_meas : MeasurableSet (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) :=
      CTMCPath.ctmcFiltration.le s _
        (hmS_gen ▸ MeasurableSpace.measurableSet_generateFrom hE_mem)
    have hsplit_E :
        (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) =
          ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none}) ∪
            ⋃ z : S, ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hE
        cases hs : ω s with
        | none => exact Or.inl ⟨hE, rfl⟩
        | some z => exact Or.inr ⟨z, hE, rfl⟩
      · rintro (⟨hE, _⟩ | ⟨_, hE, _⟩) <;> exact hE
    have hnone_part :
        Q.ctmcLaw w (((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none}) ∩
            CTMCPath.shift s ⁻¹' B) =
          ∫⁻ ω in (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none},
            Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w) := by
      classical
      have hm_none :
          MeasurableSet ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none}) :=
        hE_meas.inter (Option.measurableSet_none.preimage (CTMCPath.measurable_eval s))
      have hshift_none : ∀ ω : CTMCPath S, ω s = none → ω.shift s = CTMCPath.constNone S := by
        intro ω hω
        refine CTMCPath.ext fun t ↦ ?_
        rw [CTMCPath.shift_apply, CTMCPath.constNone_apply]
        exact ω.cemetery_absorbing le_add_self hω
      have hconst_ind : ∀ ω ∈ (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none},
          Q.ctmcLaw (ω s) B = if CTMCPath.constNone S ∈ B then 1 else 0 := by
        intro ω hω
        rw [hω.2, Q.ctmcLaw_none, Measure.dirac_apply' _ hB, Set.indicator_apply]
        simp
      rw [setLIntegral_congr_fun hm_none hconst_ind, setLIntegral_const]
      by_cases hc : CTMCPath.constNone S ∈ B
      · simp only [hc, ↓reduceIte, one_mul]
        congr 1
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hω
        rw [hshift_none ω hω.2]
        exact hc
      · simp only [hc, ↓reduceIte, zero_mul]
        have hemp : ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none}) ∩
            CTMCPath.shift s ⁻¹' B = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hω hB'
          rw [hshift_none ω hω.2] at hB'
          exact hc hB'
        rw [hemp, measure_empty]
    have hsome_part : ∀ z : S,
        Q.ctmcLaw w (((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) ∩
            CTMCPath.shift s ⁻¹' B) =
          ∫⁻ ω in (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z},
            Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w) := by
      intro z
      have hsing_z : MeasurableSet ({some z} : Set (Option S)) := by
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton z)
      have hm_z :
          MeasurableSet ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) :=
        hE_meas.inter (hsing_z.preimage (CTMCPath.measurable_eval s))
      have hconst_z : ∀ ω ∈ (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z},
          Q.ctmcLaw (ω s) B = Q.ctmcLaw (some z) B := fun ω hω ↦ by rw [hω.2]
      rw [setLIntegral_congr_fun hm_z hconst_z, setLIntegral_const, mul_comm]
      rw [ctmcLaw_def, Measure.map_apply (measurable_jumpSeqToPath (S := S))
        (hm_z.inter (hB.preimage (CTMCPath.measurable_shift s))),
        Measure.map_apply (measurable_jumpSeqToPath (S := S)) hm_z]
      let stepBase (n : ℕ) : Set (ℕ → ℝ≥0∞ × Option S) :=
        {h | jumpSeqJumpTime h n ≤ (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) ∧
          (∀ k ≤ n, (h k).2 ≠ none) ∧ (h n).2 = some z ∧
          ∀ t ∈ I, jumpSeqToPath h t = f t}
      have hstep_pref : ∀ n : ℕ, ∃ C₀ : Set (Fin (n + 1) → ℝ≥0∞ × Option S),
          MeasurableSet C₀ ∧
          (∀ p ∈ C₀, (∑ k : Fin n, (p k.succ).1) ≤ (s : ℝ≥0∞)) ∧
          (∀ p ∈ C₀, (p (Fin.last n)).2 = some z) ∧
          stepBase n =
            ((fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.1) ⁻¹' C₀) ∩
              {h | (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)} := by
        intro n
        have hstep_t : ∀ t : {t // t ∈ I}, ∃ C_t : Set (Fin (n + 1) → ℝ≥0∞ × Option S),
            MeasurableSet C_t ∧
            {h : ℕ → ℝ≥0∞ × Option S |
              jumpSeqJumpTime h n ≤ (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) ∧
                (∀ k ≤ n, (h k).2 ≠ none) ∧ jumpSeqToPath h t.1 = f t.1} =
            ((fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.1) ⁻¹' C_t) ∩
              {h | (s : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)} := fun t ↦
          exists_prefix_eval_inter_step s t.1 (hI t.1 t.2) (f t.1) n
        choose C_t hC_tm hC_teq using hstep_t
        let C_base : Set (Fin (n + 1) → ℝ≥0∞ × Option S) :=
          {p | (∑ k : Fin n, (p k.succ).1) ≤ (s : ℝ≥0∞) ∧
            (∀ k : Fin (n + 1), (p k).2 ≠ none) ∧ (p (Fin.last n)).2 = some z}
        have hC_base_m : MeasurableSet C_base := by
          have hm1 : MeasurableSet {p : Fin (n + 1) → ℝ≥0∞ × Option S |
              (∑ k : Fin n, (p k.succ).1) ≤ (s : ℝ≥0∞)} :=
            measurableSet_le (Finset.measurable_sum _ fun k _ ↦
              measurable_fst.comp (measurable_pi_apply k.succ)) measurable_const
          have hm2 : MeasurableSet {p : Fin (n + 1) → ℝ≥0∞ × Option S |
              ∀ k : Fin (n + 1), (p k).2 ≠ none} := by
            have heq : {p : Fin (n + 1) → ℝ≥0∞ × Option S | ∀ k : Fin (n + 1), (p k).2 ≠ none} =
                ⋂ k : Fin (n + 1), {p | (p k).2 ≠ none} := by ext p; simp
            rw [heq]
            exact MeasurableSet.iInter fun k ↦
              (Option.measurableSet_none.preimage
                (measurable_snd.comp (measurable_pi_apply k))).compl
          have hm3 : MeasurableSet {p : Fin (n + 1) → ℝ≥0∞ × Option S |
              (p (Fin.last n)).2 = some z} :=
            hsing_z.preimage (measurable_snd.comp (measurable_pi_apply (Fin.last n)))
          exact hm1.inter (hm2.inter hm3)
        let C₀ := C_base ∩ ⋂ t : {t // t ∈ I}, C_t t
        refine ⟨C₀, hC_base_m.inter (MeasurableSet.iInter fun t ↦ hC_tm t),
          fun p hp ↦ hp.1.1, fun p hp ↦ hp.1.2.2, ?_⟩
        ext h
        simp only [stepBase, C₀, C_base, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_iInter, sum_fin_succ_eq_jumpSeqJumpTime]
        constructor
        · rintro ⟨hle, hlt, hnone, hval, hIeval⟩
          refine ⟨⟨⟨hle, fun k ↦ hnone k.1 (Nat.le_of_lt_succ k.2), hval⟩, fun t ↦ ?_⟩, hlt⟩
          have hmem : h ∈ {h' : ℕ → ℝ≥0∞ × Option S |
              jumpSeqJumpTime h' n ≤ (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < jumpSeqJumpTime h' (n + 1) ∧
                (∀ k ≤ n, (h' k).2 ≠ none) ∧ jumpSeqToPath h' t.1 = f t.1} :=
            ⟨hle, hlt, hnone, hIeval t.1 t.2⟩
          rw [hC_teq t] at hmem
          exact hmem.1
        · rintro ⟨⟨⟨hle, hnone', hval⟩, hIt⟩, hlt⟩
          have hnone : ∀ k ≤ n, (h k).2 ≠ none := fun k hk ↦ hnone' ⟨k, Nat.lt_succ_of_le hk⟩
          refine ⟨hle, hlt, hnone, hval, fun t ht ↦ ?_⟩
          have hmem : h ∈ ((fun h' : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h' i.1) ⁻¹'
              C_t ⟨t, ht⟩) ∩ {h' | (s : ℝ≥0∞) < jumpSeqJumpTime h' (n + 1)} :=
            ⟨hIt ⟨t, ht⟩, hlt⟩
          rw [← hC_teq ⟨t, ht⟩] at hmem
          exact hmem.2.2.2
      have hdisj : Pairwise (Function.onFun Disjoint stepBase) := by
        intro m n hmn
        refine Set.disjoint_left.mpr fun h hm hn ↦ ?_
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · exact absurd hm.2.1 (not_lt.mpr ((jumpSeqJumpTime_mono h hlt).trans hn.1))
        · exact absurd hn.2.1 (not_lt.mpr ((jumpSeqJumpTime_mono h hgt).trans hm.1))
      have hstep_meas : ∀ n, MeasurableSet (stepBase n) := by
        intro n
        obtain ⟨C₀, hC₀m, _, _, heq⟩ := hstep_pref n
        rw [heq]
        exact (hC₀m.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)).inter
          (measurableSet_lt measurable_const (measurable_jumpSeqJumpTime (n + 1)))
      have hpre_z :
          jumpSeqToPath ⁻¹' ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) =
            ⋃ n : ℕ, stepBase n := by
        ext h
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          jumpSeqToPath_eq_some_iff, Set.mem_iUnion, stepBase]
        constructor
        · rintro ⟨hIeval, ⟨n, h1, h2, h3, h4⟩⟩
          exact ⟨n, h1, h2, h3, h4, hIeval⟩
        · rintro ⟨n, h1, h2, h3, h4, hIeval⟩
          exact ⟨hIeval, ⟨n, h1, h2, h3, h4⟩⟩
      have hpre_zB :
          jumpSeqToPath ⁻¹' (((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) ∩
              CTMCPath.shift s ⁻¹' B) =
            ⋃ n : ℕ, (stepBase n ∩ (resSeqAtStep n s ⁻¹' (jumpSeqToPath ⁻¹' B))) := by
        ext h
        have hmem_z : h ∈ jumpSeqToPath ⁻¹'
            ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) ↔
            ∃ n : ℕ, h ∈ stepBase n := by
          rw [hpre_z, Set.mem_iUnion]
        constructor
        · intro hh
          obtain ⟨n, hn⟩ := hmem_z.mp hh.1
          refine Set.mem_iUnion.mpr ⟨n, hn, ?_⟩
          have hsh : (jumpSeqToPath h).shift s ∈ B := hh.2
          rw [Set.mem_preimage, Set.mem_preimage,
            jumpSeqToPath_resSeqAtStep n s h hn.1 hn.2.1 hn.2.2.1]
          exact hsh
        · intro hh
          rcases Set.mem_iUnion.mp hh with ⟨n, hn, hresB⟩
          refine ⟨hmem_z.mpr ⟨n, hn⟩, ?_⟩
          rw [Set.mem_preimage, Set.mem_preimage,
            jumpSeqToPath_resSeqAtStep n s h hn.1 hn.2.1 hn.2.2.1] at hresB
          exact hresB
      have hdisj_B : Pairwise (Function.onFun Disjoint fun n ↦
          stepBase n ∩ (resSeqAtStep n s ⁻¹' (jumpSeqToPath ⁻¹' B))) := fun m n hmn ↦
        (hdisj hmn).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_B : ∀ n, MeasurableSet
          (stepBase n ∩ (resSeqAtStep n s ⁻¹' (jumpSeqToPath ⁻¹' B))) := fun n ↦
        (hstep_meas n).inter
          ((hB.preimage (measurable_jumpSeqToPath (S := S))).preimage (measurable_resSeqAtStep n s))
      rw [hpre_zB, hpre_z, measure_iUnion hdisj_B hmeas_B, measure_iUnion hdisj hstep_meas,
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      obtain ⟨C₀, hC₀m, hC₀le, hC₀st, heq⟩ := hstep_pref n
      have hres := Q.jumpSeqLaw_restrict_resSeqAtStep w n s z hC₀m hC₀le hC₀st
      have hB' : MeasurableSet (jumpSeqToPath ⁻¹' B) :=
        hB.preimage (measurable_jumpSeqToPath (S := S))
      have happly := congrArg (fun μ ↦ μ (jumpSeqToPath ⁻¹' B)) hres
      rw [Measure.map_apply (measurable_resSeqAtStep n s) hB',
        Measure.restrict_apply (hB'.preimage (measurable_resSeqAtStep n s)),
        smul_apply, smul_eq_mul, ← heq, Set.inter_comm] at happly
      rw [happly, ctmcLaw_def, Measure.map_apply (measurable_jumpSeqToPath (S := S)) hB]
    have hdisj_some : Pairwise (Function.onFun Disjoint fun z : S ↦
        (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) := by
      intro z₁ z₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
      exact Option.some.inj (h1.2.symm.trans h2.2)
    have hmeas_some : ∀ z : S,
        MeasurableSet ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z}) := by
      intro z
      have hsing_z : MeasurableSet ({some z} : Set (Option S)) := by
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton z)
      exact hE_meas.inter (hsing_z.preimage (CTMCPath.measurable_eval s))
    have hdisj_none_some : Disjoint
        ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = none})
        (⋃ z : S, ((⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) ∩ {ω | ω s = some z})) := by
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
      rcases Set.mem_iUnion.mp h2 with ⟨z, hz⟩
      have : (none : Option S) = some z := h1.2.symm.trans hz.2
      cases this
    conv_lhs => rw [hsplit_E, Set.union_inter_distrib_right, Set.iUnion_inter]
    rw [measure_union (hdisj_none_some.mono Set.inter_subset_left (by
        intro ω hω
        rcases Set.mem_iUnion.mp hω with ⟨z, hz⟩
        exact Set.mem_iUnion.mpr ⟨z, hz.1⟩))
      (MeasurableSet.iUnion fun z ↦
        (hmeas_some z).inter (hB.preimage (CTMCPath.measurable_shift s))),
      measure_iUnion (fun z₁ z₂ hne ↦ (hdisj_some hne).mono Set.inter_subset_left
        Set.inter_subset_left)
      (fun z ↦ (hmeas_some z).inter (hB.preimage (CTMCPath.measurable_shift s))),
      hnone_part]
    simp_rw [hsome_part]
    conv_rhs => rw [hsplit_E]
    rw [lintegral_union (MeasurableSet.iUnion hmeas_some) hdisj_none_some,
      lintegral_iUnion hmeas_some hdisj_some]
  refine @MeasurableSpace.induction_on_inter (CTMCPath S) (CTMCPath.ctmcFiltration s)
    (fun E _ ↦ Q.ctmcLaw w (E ∩ CTMCPath.shift s ⁻¹' B) =
      ∫⁻ ω in E, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w))
    PiSet hmS_gen hPi_pi
    (by simp) (fun E hE ↦ hgen E hE) ?_ ?_ A hA
  · intro E hEm ih
    have hE_full : MeasurableSet[CTMCPath.instMeasurableSpaceCTMCPath] E :=
      CTMCPath.ctmcFiltration.le s E hEm
    have hfin_lhs : Q.ctmcLaw w (E ∩ CTMCPath.shift s ⁻¹' B) ≠ ⊤ := measure_ne_top _ _
    have htot : Q.ctmcLaw w (Set.univ ∩ CTMCPath.shift s ⁻¹' B) =
        ∫⁻ ω in Set.univ, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w) := by
      refine hgen Set.univ ⟨∅, fun _ ↦ none, fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
      ext ω; simp
    have hadd_lhs :
        Q.ctmcLaw w (E ∩ CTMCPath.shift s ⁻¹' B) + Q.ctmcLaw w (Eᶜ ∩ CTMCPath.shift s ⁻¹' B) =
          Q.ctmcLaw w (Set.univ ∩ CTMCPath.shift s ⁻¹' B) := by
      have hEcB : MeasurableSet[CTMCPath.instMeasurableSpaceCTMCPath]
          (Eᶜ ∩ CTMCPath.shift s ⁻¹' B) :=
        hE_full.compl.inter (hB.preimage (CTMCPath.measurable_shift s))
      rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
            disjoint_compl_right) hEcB,
        ← Set.union_inter_distrib_right, Set.union_compl_self]
    have hadd_rhs :
        (∫⁻ ω in E, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w)) +
            (∫⁻ ω in Eᶜ, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w)) =
          ∫⁻ ω in Set.univ, Q.ctmcLaw (ω s) B ∂(Q.ctmcLaw w) := by
      rw [← lintegral_union hE_full.compl disjoint_compl_right, Set.union_compl_self]
    rw [← ih, ← htot, ← hadd_lhs] at hadd_rhs
    exact (ENNReal.add_right_inj hfin_lhs).mp hadd_rhs.symm
  · intro f hdisj hfm ih
    have hfm_full : ∀ n, MeasurableSet[CTMCPath.instMeasurableSpaceCTMCPath] (f n) :=
      fun n ↦ CTMCPath.ctmcFiltration.le s _ (hfm n)
    have hfmB : ∀ n, MeasurableSet[CTMCPath.instMeasurableSpaceCTMCPath]
        (f n ∩ CTMCPath.shift s ⁻¹' B) :=
      fun n ↦ (hfm_full n).inter (hB.preimage (CTMCPath.measurable_shift s))
    rw [Set.iUnion_inter, measure_iUnion
        (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left) hfmB,
      lintegral_iUnion hfm_full hdisj]
    exact tsum_congr ih

/-- Pushforward form of the Markov property at deterministic time `s : ℝ≥0`:
for every `A ∈ CTMCPath.ctmcFiltration s`,
`((Q.ctmcLaw w).restrict A).map (CTMCPath.shift s) =
((Q.ctmcLaw w).restrict A).bind (fun ω ↦ Q.ctmcLaw (ω s))`. -/
theorem ctmcLaw_restrict_map_shift (w : Option S) (s : ℝ≥0)
    {A : Set (CTMCPath S)} (hA : MeasurableSet[CTMCPath.ctmcFiltration s] A) :
    ((Q.ctmcLaw w).restrict A).map (CTMCPath.shift s) =
      ((Q.ctmcLaw w).restrict A).bind (fun ω ↦ Q.ctmcLaw (ω s)) := by
  have hmeas_law : Measurable (fun ω : CTMCPath S ↦ Q.ctmcLaw (ω s)) := by
    refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
    exact (measurable_option_to_ennreal (fun y ↦ Q.ctmcLaw y B)).comp (CTMCPath.measurable_eval s)
  ext B hB
  rw [Measure.map_apply (CTMCPath.measurable_shift s) hB,
    Measure.restrict_apply (hB.preimage (CTMCPath.measurable_shift s)),
    Measure.bind_apply hB hmeas_law.aemeasurable, Set.inter_comm]
  exact Q.ctmcLaw_inter_preimage_shift w s hA hB


end MarkovAndStrongMarkov

end ProbabilityTheory.QMatrix
