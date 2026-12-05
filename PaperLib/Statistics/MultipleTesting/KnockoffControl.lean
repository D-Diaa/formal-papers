module

public import PaperLib.Statistics.MultipleTesting.KnockoffThreshold
public import PaperLib.Statistics.MultipleTesting.ConditionalSignFlip
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases

/-!
# Knockoff+ FDR Control Under Conditional Null Sign Flips

Main FDR control theorem of Barber and Candes (2015) for the Knockoff+ threshold and `p`-value
mirror procedure under `Statistics.HasCondNullSignFlips`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with non-vacuity and sharpness witnesses:

1. **Barber--Candes Knockoff+ FDR control**: `Statistics.fdrSet_knockoffPlusSet_le_sharp`,
   `Statistics.fdrSet_knockoffPlusSet_le`, and `Statistics.fdr_knockoffPlusSet_le`.
2. **Mirror `p`-value FDR control**: `Statistics.fdrSet_mirrorSet_le_of_symm`,
   `Statistics.fdr_mirrorSet_le_of_symm`, `Statistics.fdrSet_mirrorSet_le`, and
   `Statistics.fdr_mirrorSet_le`.
3. **Witnesses and sharpness counterexample**: i.i.d. Rademacher witness
   `Statistics.knockoffWitness_indepRademacher`, exact equality witness
   `Statistics.knockoffWitness_sharpSignal`, and comonotonic fair-sign counterexample
   `Statistics.knockoffCounterexample_comonotonic`.

## Main declarations

- `Statistics.fdrSet_knockoffPlusSet_le_sharp`, `Statistics.fdrSet_knockoffPlusSet_le`,
  `Statistics.fdr_knockoffPlusSet_le`.
- `Statistics.fdrSet_mirrorSet_le_of_symm`, `Statistics.fdr_mirrorSet_le_of_symm`,
  `Statistics.fdrSet_mirrorSet_le`, `Statistics.fdr_mirrorSet_le`.
- `Statistics.knockoffIndepRademacherMeasure`, `Statistics.knockoffWitness_indepRademacher`,
  `Statistics.knockoffSharpSignalMeasure`, `Statistics.knockoffWitness_sharpSignal`,
  `Statistics.knockoffComonotonicMeasure`, `Statistics.knockoffCounterexample_comonotonic`.
-/

public section

open MeasureTheory Set PaperLib.Statistics
open scoped Finset ENNReal NNReal

namespace Statistics

section SignFlipsAndFDR

variable {ι 𝒳 : Type*}

private lemma sum_powerset_insert_zero [DecidableEq ι] (H₀ A : Finset ι) {w : ι → ℝ}
    (hw0 : ∀ i ∈ H₀ \ A, w i = 0) (f : (ι → ℝ) → ℝ) :
    ∀ R : Finset ι, R ⊆ H₀ \ A → Disjoint A R →
      ∑ T ∈ (A ∪ R).powerset, f (flipSigns T w) =
        (2 : ℝ) ^ #R * ∑ S ∈ A.powerset, f (flipSigns S w) := by
  intro R; induction R using Finset.induction with
  | empty => intro _ _; simp
  | @insert b R hb ih =>
    intro hR_sub hAR
    have hb_not : b ∉ A ∪ R := fun h ↦ (Finset.mem_union.mp h).elim
      (fun hbA ↦ Finset.disjoint_left.mp hAR hbA (Finset.mem_insert_self _ _)) hb
    have hdisj : Disjoint (A ∪ R).powerset ((A ∪ R).powerset.image (insert b)) :=
      Finset.disjoint_right.mpr fun T hImg hT ↦ let ⟨U, _, e⟩ := Finset.mem_image.mp hImg
        hb_not ((Finset.mem_powerset.mp hT) (e ▸ Finset.mem_insert_self b U))
    rw [show A ∪ insert b R = insert b (A ∪ R) by ext x; simp, Finset.powerset_insert,
      Finset.sum_union hdisj, Finset.sum_image fun U₁ h₁ U₂ h₂ e ↦ by
        rw [← Finset.erase_insert fun h ↦ hb_not (Finset.mem_powerset.mp h₁ h), e,
          Finset.erase_insert fun h ↦ hb_not (Finset.mem_powerset.mp h₂ h)]]
    have hwb : w b = 0 := hw0 b (hR_sub (Finset.mem_insert_self _ _))
    have h_eq : ∑ T ∈ (A ∪ R).powerset, f (flipSigns (insert b T) w) =
        ∑ T ∈ (A ∪ R).powerset, f (flipSigns T w) := Finset.sum_congr rfl fun T _ ↦
      congrArg f (by ext i; by_cases hi : i = b <;> simp [flipSigns_apply, hi, hwb])
    rw [h_eq, ih (fun x hx ↦ hR_sub (Finset.mem_insert_of_mem hx))
      (hAR.mono_right (Finset.subset_insert _ _)), Finset.card_insert_of_notMem hb, pow_succ']
    ring

section KnockoffFDRProof

variable [Fintype ι]

private noncomputable def candAdmissible (C : Finset ℝ) (q : ℝ) (w : ι → ℝ) : Finset ℝ :=
  @Finset.filter ℝ
    (fun t ↦ (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q)
    (Classical.decPred _) C

private noncomputable def candThreshold (C : Finset ℝ) (q : ℝ) (w : ι → ℝ) : EReal :=
  @dite EReal ((candAdmissible C q w).Nonempty) (Classical.propDecidable _)
    (fun h ↦ (((candAdmissible C q w).min' h : ℝ) : EReal)) (fun _ ↦ ⊤)

private noncomputable def candSet (C : Finset ℝ) (q : ℝ) (w : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ candThreshold C q w ≤ (w i : EReal))
    (Classical.decPred _) Finset.univ

private lemma mem_candAdmissible_iff (C : Finset ℝ) (q : ℝ) (w : ι → ℝ) (t : ℝ) :
    t ∈ candAdmissible C q w ↔
      t ∈ C ∧ (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q := by
  rw [candAdmissible]; exact @Finset.mem_filter ℝ _ (Classical.decPred _) C t

private lemma mem_candSet_iff (C : Finset ℝ) (q : ℝ) (w : ι → ℝ) (i : ι) :
    i ∈ candSet C q w ↔ candThreshold C q w ≤ (w i : EReal) := by
  rw [candSet]
  exact (@Finset.mem_filter ι _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

private lemma candThreshold_eq_coe_min' {C : Finset ℝ} {q : ℝ} {w : ι → ℝ}
    (h : (candAdmissible C q w).Nonempty) :
    candThreshold C q w = (((candAdmissible C q w).min' h : ℝ) : EReal) := by
  rw [candThreshold]; split_ifs; rfl

private lemma candThreshold_eq_top_of_empty {C : Finset ℝ} {q : ℝ} {w : ι → ℝ}
    (h : candAdmissible C q w = ∅) : candThreshold C q w = ⊤ := by
  rw [candThreshold]; split_ifs with hne
  · exact absurd hne (Finset.not_nonempty_iff_eq_empty.mpr h)
  · rfl

private lemma candSet_knockoffCandidateSet (q : ℝ) (w : ι → ℝ) (S : Finset ι) :
    candSet (knockoffCandidateSet w) q (flipSigns S w) = knockoffPlusSet q (flipSigns S w) := by
  have hadm : candAdmissible (knockoffCandidateSet w) q (flipSigns S w) =
      knockoffAdmissibleSet q (flipSigns S w) := by
    ext t; simp [mem_candAdmissible_iff, mem_knockoffAdmissibleSet_iff,
      mem_knockoffCandidateSet_iff, abs_flipSigns]
  ext i; rw [mem_candSet_iff, mem_knockoffPlusSet_iff]
  by_cases h : (knockoffAdmissibleSet q (flipSigns S w)).Nonempty
  · rw [candThreshold_eq_coe_min' (hadm ▸ h), knockoffPlusThreshold_eq_coe_min' h]; simp only [hadm]
  · rw [Finset.not_nonempty_iff_eq_empty] at h; rw [candThreshold_eq_top_of_empty (hadm ▸ h),
      (knockoffPlusThreshold_eq_top_iff q (flipSigns S w)).mpr h]

private def IsPosNullProfile (H₀ A : Finset ι) (w : ι → ℝ) : Prop :=
  A ⊆ H₀ ∧ (∀ i ∈ A, 0 < w i) ∧ (∀ i ∈ H₀, i ∉ A → w i = 0)

private lemma choose_mul_div_eq (k r : ℕ) (hr : r < k) :
    (Nat.choose k (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) / (1 + (k - (r + 1) : ℕ) : ℝ)) =
      (Nat.choose k r : ℝ) := by
  have hden : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
  have hch : (Nat.choose k (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (Nat.choose k r : ℝ) * ((k - r : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq k r
  rw [show (1 + (k - (r + 1) : ℕ) : ℝ) = ((k - r : ℕ) : ℝ) by
      exact_mod_cast (by omega : 1 + (k - (r + 1)) = k - r),
    ← mul_div_assoc, hch, mul_div_cancel_right₀ _ hden.ne']

private lemma choose_weighted_pascal (k r : ℕ) :
    (Nat.choose k r : ℝ) * ((r : ℝ) / (1 + (k - r : ℕ) : ℝ)) +
      (Nat.choose k (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) / (1 + (k - (r + 1) : ℕ) : ℝ)) ≤
      (Nat.choose (k + 1) (r + 1) : ℝ) *
        (((r + 1 : ℕ) : ℝ) / (1 + (k + 1 - (r + 1) : ℕ) : ℝ)) := by
  rcases lt_trichotomy r k with hrk | rfl | hrk
  · rw [choose_mul_div_eq k r hrk, show k + 1 - (r + 1) = k - r by omega]
    have hden : (0 : ℝ) < (1 + (k - r : ℕ) : ℝ) := by positivity
    have hch : (Nat.choose (k + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (Nat.choose k r : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.choose (k + 1) (r + 1) * (r + 1) = Nat.choose k r * (k + 1) by
        rw [Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq, ← mul_add]; congr 1; omega)
    rw [← mul_div_assoc (Nat.choose (k + 1) (r + 1) : ℝ), hch]; refine le_of_eq ?_
    field_simp [hden.ne']; exact_mod_cast congrArg (Nat.choose k r * ·)
      (by omega : r + (1 + (k - r)) = k + 1)
  · simp [Nat.choose_self]
  · rw [Nat.choose_eq_zero_of_lt hrk, Nat.choose_eq_zero_of_lt (by omega : k < r + 1),
      Nat.choose_eq_zero_of_lt (by omega : k + 1 < r + 1)]; simp

private lemma filter_flipSigns_inter_H0 [DecidableEq ι] {H₀ A P : Finset ι} {w : ι → ℝ}
    (hProf : IsPosNullProfile H₀ A w) (hPA : P ⊆ A) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : ∀ i ∈ A, t ≤ w i) :
    (Finset.univ.filter fun i ↦ t ≤ flipSigns (A \ P) w i) ∩ H₀ = P ∧
      (Finset.univ.filter fun i ↦ flipSigns (A \ P) w i ≤ -t) ∩ H₀ = A \ P := by
  constructor <;> ext i <;> simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff]
  · refine ⟨fun ⟨hle, hiH₀⟩ ↦ by_contra fun hiP ↦ ?_,
      fun hiP ↦ ⟨by simp [flipSigns_apply, hiP, ht_le i (hPA hiP)], hProf.1 (hPA hiP)⟩⟩
    by_cases hiA : i ∈ A
    · simp [flipSigns_apply, hiA, hiP] at hle; linarith [hProf.2.1 i hiA]
    · simp [flipSigns_apply, hiA, hProf.2.2 i hiH₀ hiA] at hle; linarith
  · refine ⟨fun ⟨hle, hiH₀⟩ ↦ ?_, fun ⟨hiA, hiP⟩ ↦
      ⟨by simp only [flipSigns_apply, Finset.mem_sdiff.mpr ⟨hiA, hiP⟩, ↓reduceIte]
          linarith [ht_le i hiA], hProf.1 hiA⟩⟩
    by_cases hiA : i ∈ A
    · exact ⟨hiA, fun hiP ↦ by simp [flipSigns_apply, hiP] at hle; linarith [hProf.2.1 i hiA]⟩
    · simp [flipSigns_apply, hiA, hProf.2.2 i hiH₀ hiA] at hle; linarith

private lemma knockoffCounts_flipSigns_nonnull [DecidableEq ι] {H₀ A P : Finset ι} {w : ι → ℝ}
    (hProf : IsPosNullProfile H₀ A w) (hPA : P ⊆ A) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : ∀ i ∈ A, t ≤ w i) :
    knockoffPosCount (flipSigns (A \ P) w) t = #P + #((H₀ᶜ).filter fun i ↦ t ≤ w i) ∧
      knockoffNegCount (flipSigns (A \ P) w) t =
        (#A - #P) + #((H₀ᶜ).filter fun i ↦ w i ≤ -t) := by
  have hsub (Q : ι → Prop) [DecidablePred Q] : (Finset.univ.filter Q) \ H₀ = (H₀ᶜ).filter Q := by
    ext i; simp [and_comm]
  have hf := filter_flipSigns_inter_H0 hProf hPA ht_pos ht_le
  have hnc {i : ι} (hi : i ∈ H₀ᶜ) : flipSigns (A \ P) w i = w i := by
    have hn : i ∉ A \ P := fun h ↦ Finset.mem_compl.mp hi (hProf.1 (Finset.mem_sdiff.mp h).1)
    simp [flipSigns_apply, hn]
  constructor
  · rw [knockoffPosCount_eq_card_filter, ← Finset.card_inter_add_card_sdiff _ H₀, hf.1, hsub]
    congr 2; exact Finset.filter_congr fun i hi ↦ by rw [hnc hi]
  · rw [knockoffNegCount_eq_card_filter, ← Finset.card_inter_add_card_sdiff _ H₀, hf.2,
      Finset.card_sdiff_of_subset hPA, hsub]
    congr 2; exact Finset.filter_congr fun i hi ↦ by rw [hnc hi]

private lemma candSet_inter_H0_empty_of_nonpos [DecidableEq ι] {H₀ Q : Finset ι} {w : ι → ℝ}
    {C : Finset ℝ} (hC : ∀ t ∈ C, 0 < t) (hq : ∀ i ∈ H₀, flipSigns Q w i ≤ 0) (q : ℝ) :
    fdpSet H₀ (candSet C q (flipSigns Q w)) = 0 := by
  have h_empty : candSet C q (flipSigns Q w) ∩ H₀ = ∅ := by
    ext i; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hiS hiH₀; rw [mem_candSet_iff] at hiS
    have hle0 : (flipSigns Q w i : EReal) ≤ (0 : ℝ) := EReal.coe_le_coe_iff.mpr (hq i hiH₀)
    by_cases hadm : (candAdmissible C q (flipSigns Q w)).Nonempty
    · rw [candThreshold_eq_coe_min' hadm] at hiS
      have hpos : (0 : EReal) < ((candAdmissible C q (flipSigns Q w)).min' hadm : ℝ) :=
        EReal.coe_pos.mpr (hC _ ((mem_candAdmissible_iff C q _ _).mp (Finset.min'_mem _ hadm)).1)
      exact absurd (hpos.trans_le (hiS.trans hle0)) (lt_irrefl _)
    · rw [candThreshold_eq_top_of_empty (Finset.not_nonempty_iff_eq_empty.mp hadm)] at hiS
      exact absurd (hiS.trans hle0) (not_le_of_gt (EReal.coe_lt_top 0))
  rw [fdpSet_def, h_empty, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma candSet_succ_stop_le [DecidableEq ι] (H₀ A P : Finset ι) {w : ι → ℝ} {C : Finset ℝ}
    {q t₀ : ℝ} {k s : ℕ} (hAk : #A = k + 1) (hProf : IsPosNullProfile H₀ A w)
    (hPA : P ∈ A.powersetCard s) (hC : ∀ t ∈ C, 0 < t) (ht_min : ∀ i ∈ A, t₀ ≤ w i)
    {tstar : ℝ} (ht_C : tstar ∈ C) (ht_le : tstar ≤ t₀)
    (ht_stop : (1 + ((k + 1 - s + #((H₀ᶜ).filter fun i ↦ w i ≤ -tstar) : ℕ) : ℝ)) /
      max ((s + #((H₀ᶜ).filter fun i ↦ tstar ≤ w i) : ℕ) : ℝ) 1 ≤ q) :
    fdpSet H₀ (candSet C q (flipSigns (A \ P) w)) ≤
      q * ((s : ℝ) / (1 + (k + 1 - s : ℕ) : ℝ)) := by
  obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hPA
  have hcnt {t : ℝ} (htC : t ∈ C) (ht : t ≤ t₀) :=
    knockoffCounts_flipSigns_nonnull hProf hP_sub (hC t htC) fun i hi ↦ ht.trans (ht_min i hi)
  have hadm_t : tstar ∈ candAdmissible C q (flipSigns (A \ P) w) := by
    rw [mem_candAdmissible_iff, (hcnt ht_C ht_le).1, (hcnt ht_C ht_le).2, hP_card, hAk]
    exact ⟨ht_C, ht_stop⟩
  let tmin := (candAdmissible C q (flipSigns (A \ P) w)).min' ⟨tstar, hadm_t⟩
  have htmin_mem := (mem_candAdmissible_iff C q _ tmin).mp (Finset.min'_mem _ ⟨tstar, hadm_t⟩)
  have htmin_le : tmin ≤ t₀ := (Finset.min'_le _ tstar hadm_t).trans ht_le
  have hset : candSet C q (flipSigns (A \ P) w) =
      Finset.univ.filter fun i ↦ tmin ≤ flipSigns (A \ P) w i := by
    ext i; rw [mem_candSet_iff, Finset.mem_filter, candThreshold_eq_coe_min' ⟨tstar, hadm_t⟩,
      EReal.coe_le_coe_iff]; simp [tmin]
  have h_inter : candSet C q (flipSigns (A \ P) w) ∩ H₀ = P := by
    rw [hset]; exact (filter_flipSigns_inter_H0 hProf hP_sub (hC tmin htmin_mem.1)
      fun i hi ↦ htmin_le.trans (ht_min i hi)).1
  have h_card : #(candSet C q (flipSigns (A \ P) w)) =
      s + #((H₀ᶜ).filter fun i ↦ tmin ≤ w i) := by
    rw [hset, ← knockoffPosCount_eq_card_filter, (hcnt htmin_mem.1 htmin_le).1, hP_card]
  rw [fdpSet_def, h_inter, hP_card, h_card]
  have hden_pos : (0 : ℝ) < (1 + (k + 1 - s : ℕ) : ℝ) := by positivity
  have h_num : (1 + (k + 1 - s : ℕ) : ℝ) ≤
      (1 + (k + 1 - s + #((H₀ᶜ).filter fun i ↦ w i ≤ -tmin) : ℕ) : ℝ) := by
    push_cast; linarith [show (0 : ℝ) ≤ #((H₀ᶜ).filter fun i ↦ w i ≤ -tmin) by positivity]
  calc (s : ℝ) / max ((s + #((H₀ᶜ).filter fun i ↦ tmin ≤ w i) : ℕ) : ℝ) 1
      = ((1 + (k + 1 - s : ℕ) : ℝ) / max ((s + #((H₀ᶜ).filter fun i ↦ tmin ≤ w i) : ℕ) : ℝ) 1) *
          ((s : ℝ) / (1 + (k + 1 - s : ℕ) : ℝ)) := by field_simp [hden_pos.ne']
    _ ≤ q * ((s : ℝ) / (1 + (k + 1 - s : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right h_num
            (by positivity)).trans ?_) (by positivity)
          have hadm := htmin_mem.2
          rwa [(hcnt htmin_mem.1 htmin_le).1, (hcnt htmin_mem.1 htmin_le).2, hP_card, hAk] at hadm

private lemma candSet_succ_step_eq [DecidableEq ι] {A P : Finset ι} {w : ι → ℝ} {C : Finset ℝ}
    {q : ℝ} {i₀ : ι} (hw₀_pos : 0 < w i₀)
    (h_no_le : ∀ {t : ℝ}, t ∈ C → t ≤ w i₀ → t ∉ candAdmissible C q (flipSigns (A \ P) w)) :
    candSet C q (flipSigns (A \ P) w) = candSet (C.filter fun t ↦ w i₀ < t) q
      (flipSigns (A.erase i₀ \ P.erase i₀) (Function.update w i₀ 0)) := by
  let C_gt := C.filter fun t ↦ w i₀ < t; let w' := Function.update w i₀ 0; let A' := A.erase i₀
  have h_agree {t : ℝ} (ht : t ∈ C_gt) (i : ι) :
      (t ≤ flipSigns (A \ P) w i ↔ t ≤ flipSigns (A' \ P.erase i₀) w' i) ∧
      (flipSigns (A \ P) w i ≤ -t ↔ flipSigns (A' \ P.erase i₀) w' i ≤ -t) := by
    have ht_gt : w i₀ < t := (Finset.mem_filter.mp ht).2; by_cases hi0 : i = i₀
    · subst hi0
      have hnot : i ∉ A' \ P.erase i :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      rw [show flipSigns (A' \ P.erase i) w' i = 0 by simp [flipSigns_apply, hnot, w']]
      by_cases hsign : i ∈ A \ P <;> simp [flipSigns_apply, hsign, (hw₀_pos.trans ht_gt).not_ge,
        (neg_lt_zero.mpr (hw₀_pos.trans ht_gt)).not_ge] <;> constructor <;> linarith
    · rw [show flipSigns (A \ P) w i = flipSigns (A' \ P.erase i₀) w' i by
        rw [flipSigns_apply, flipSigns_apply]; dsimp only [w']; rw [Function.update_of_ne hi0]
        simp [A', Finset.mem_sdiff, Finset.mem_erase, hi0]]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hpos_eq {t : ℝ} (ht : t ∈ C_gt) : knockoffPosCount (flipSigns (A \ P) w) t =
      knockoffPosCount (flipSigns (A' \ P.erase i₀) w') t := by
    rw [knockoffPosCount_eq_card_filter, knockoffPosCount_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ (h_agree ht i).1)
  have hneg_eq {t : ℝ} (ht : t ∈ C_gt) : knockoffNegCount (flipSigns (A \ P) w) t =
      knockoffNegCount (flipSigns (A' \ P.erase i₀) w') t := by
    rw [knockoffNegCount_eq_card_filter, knockoffNegCount_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ (h_agree ht i).2)
  have hadm_eq : candAdmissible C q (flipSigns (A \ P) w) =
      candAdmissible C_gt q (flipSigns (A' \ P.erase i₀) w') := by
    ext t; rw [mem_candAdmissible_iff, mem_candAdmissible_iff]; constructor
    · rintro ⟨htC, hr⟩
      have hmem := Finset.mem_filter.mpr ⟨htC, by_contra fun hle ↦
        h_no_le htC (le_of_not_gt hle) ((mem_candAdmissible_iff C q _ t).mpr ⟨htC, hr⟩)⟩
      rw [hpos_eq hmem, hneg_eq hmem] at hr; exact ⟨hmem, hr⟩
    · rintro ⟨ht_mem, hr⟩; rw [← hpos_eq ht_mem, ← hneg_eq ht_mem] at hr
      exact ⟨(Finset.mem_filter.mp ht_mem).1, hr⟩
  ext i; rw [mem_candSet_iff, mem_candSet_iff]
  by_cases hne : (candAdmissible C_gt q (flipSigns (A' \ P.erase i₀) w')).Nonempty
  · have htstar := ((mem_candAdmissible_iff C_gt q _ _).mp (Finset.min'_mem _ hne)).1
    rw [candThreshold_eq_coe_min' (hadm_eq ▸ hne), candThreshold_eq_coe_min' hne]
    simp only [hadm_eq, EReal.coe_le_coe_iff]; exact (h_agree htstar i).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [candThreshold_eq_top_of_empty (hadm_eq ▸ hne), candThreshold_eq_top_of_empty hne]; simp

private lemma sum_powersetCard_fdp_candSet_le [DecidableEq ι] (H₀ : Finset ι) {q : ℝ}
    (hq : 0 ≤ q) : ∀ k : ℕ, ∀ (A : Finset ι) (w : ι → ℝ) (C : Finset ℝ),
      #A = k → IsPosNullProfile H₀ A w → (∀ t ∈ C, 0 < t) → ∀ s : ℕ,
        ∑ P ∈ A.powersetCard s, fdpSet H₀ (candSet C q (flipSigns (A \ P) w)) ≤
          q * (Nat.choose k s : ℝ) * ((s : ℝ) / (1 + (k - s : ℕ) : ℝ)) := by
  intro k; induction k with
  | zero =>
    intro A w C hAk hProf hC s; rcases s with _ | r
    · obtain rfl : A = ∅ := Finset.card_eq_zero.mp hAk
      rw [Finset.powersetCard_zero, Finset.sum_singleton, candSet_inter_H0_empty_of_nonpos hC
        (fun i hi ↦ by simp [hProf.2.2 i hi (Finset.notMem_empty i)]) q]; simp
    · rw [Finset.powersetCard_eq_empty.mpr (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ k ih =>
    intro A w C hAk hProf hC s; rcases s with _ | r
    · rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty,
        candSet_inter_H0_empty_of_nonpos hC (fun i hi ↦ by
          by_cases hiA : i ∈ A <;> simp [flipSigns_apply, hiA]
          · linarith [hProf.2.1 i hiA]
          · linarith [hProf.2.2 i hi hiA]) q]; simp
    · obtain ⟨i₀, hi₀A, hi₀_min⟩ := Finset.exists_min_image A w (Finset.card_pos.mp (by omega))
      let t₀ := w i₀; let C_le := C.filter (· ≤ t₀); let C_gt := C.filter (t₀ < ·)
      let stopPred (t : ℝ) :=
        (1 + ((k + 1 - (r + 1) + #((H₀ᶜ).filter fun i ↦ w i ≤ -t) : ℕ) : ℝ)) /
          max (((r + 1 : ℕ) + #((H₀ᶜ).filter fun i ↦ t ≤ w i) : ℕ) : ℝ) 1 ≤ q
      by_cases hstop : (C_le.filter stopPred).Nonempty
      · have htm := Finset.min'_mem _ hstop
        have htc := Finset.mem_filter.mp (Finset.mem_filter.mp htm).1
        refine (Finset.sum_le_sum fun P hP ↦ candSet_succ_stop_le H₀ A P hAk hProf hP hC hi₀_min
          htc.1 htc.2 (Finset.mem_filter.mp htm).2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_powersetCard, hAk, nsmul_eq_mul]; ring
      · have h_no_le (P : Finset ι) (hPA : P ∈ A.powersetCard (r + 1)) {t : ℝ} (htC : t ∈ C)
            (ht_le : t ≤ t₀) : t ∉ candAdmissible C q (flipSigns (A \ P) w) := fun hadm ↦ by
          have hcnt := knockoffCounts_flipSigns_nonnull hProf (Finset.mem_powersetCard.mp hPA).1
            (hC t htC) fun i hi ↦ ht_le.trans (hi₀_min i hi)
          rw [mem_candAdmissible_iff, hcnt.1, hcnt.2, (Finset.mem_powersetCard.mp hPA).2, hAk]
            at hadm
          exact hstop ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htC, ht_le⟩, hadm.2⟩⟩
        let w' := Function.update w i₀ 0; let A' := A.erase i₀
        have hi₀_not : i₀ ∉ A' := Finset.notMem_erase i₀ A
        have hA'_card : #A' = k := by rw [Finset.card_erase_of_mem hi₀A, hAk]; simp
        have hProf' : IsPosNullProfile H₀ A' w' :=
          ⟨(Finset.erase_subset _ _).trans hProf.1, fun i hi ↦ by
            simpa [w', (Finset.mem_erase.mp hi).1] using hProf.2.1 i (Finset.erase_subset _ _ hi),
            fun i hiH₀ hiA' ↦ if hi0 : i = i₀ then by simp [w', hi0] else by
              simp [w', hi0, hProf.2.2 i hiH₀ fun h ↦ hiA' (Finset.mem_erase.mpr ⟨hi0, h⟩)]⟩
        have hC_gt : ∀ t ∈ C_gt, 0 < t := fun t ht ↦ hC t (Finset.mem_filter.mp ht).1
        have h_sub_sum (m : ℕ) (f : Finset ι → Finset ι)
            (hf : ∀ Q ∈ A'.powersetCard m, f Q ∈ A.powersetCard (r + 1) ∧ (f Q).erase i₀ = Q) :
            ∑ Q ∈ A'.powersetCard m, fdpSet H₀ (candSet C q (flipSigns (A \ f Q) w)) =
              ∑ Q ∈ A'.powersetCard m, fdpSet H₀ (candSet C_gt q (flipSigns (A' \ Q) w')) :=
          Finset.sum_congr rfl fun Q hQ ↦ by
            rw [candSet_succ_step_eq (hProf.2.1 i₀ hi₀A) (h_no_le (f Q) (hf Q hQ).1), (hf Q hQ).2]
        have hpart2 := (h_sub_sum (r + 1) (fun Q ↦ Q) fun Q hQ ↦
          let h := Finset.mem_powersetCard.mp hQ
          ⟨Finset.mem_powersetCard.mpr ⟨h.1.trans (Finset.erase_subset _ _), h.2⟩,
            Finset.erase_eq_of_notMem fun h' ↦ hi₀_not (h.1 h')⟩).trans_le
          (ih A' w' C_gt hA'_card hProf' hC_gt (r + 1))
        have hpart1 := (h_sub_sum r (insert i₀) fun Q hQ ↦ let h := Finset.mem_powersetCard.mp hQ
          have hi₀Q : i₀ ∉ Q := fun h' ↦ hi₀_not (h.1 h')
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
              ⟨hi₀A, h.1.trans (Finset.erase_subset _ _)⟩,
              by rw [Finset.card_insert_of_notMem hi₀Q, h.2]⟩,
            Finset.erase_insert hi₀Q⟩).trans_le (ih A' w' C_gt hA'_card hProf' hC_gt r)
        calc ∑ P ∈ A.powersetCard (r + 1), fdpSet H₀ (candSet C q (flipSigns (A \ P) w))
            = ∑ P ∈ (insert i₀ A').powersetCard (r + 1),
                fdpSet H₀ (candSet C q (flipSigns (A \ P) w)) := by rw [Finset.insert_erase hi₀A]
          _ = ∑ Q ∈ A'.powersetCard (r + 1), fdpSet H₀ (candSet C q (flipSigns (A \ Q) w)) +
                ∑ Q ∈ A'.powersetCard r,
                  fdpSet H₀ (candSet C q (flipSigns (A \ insert i₀ Q) w)) := by
              rw [Finset.powersetCard_succ_insert hi₀_not, Finset.sum_union
                (Finset.disjoint_right.mpr fun _ h h' ↦ let ⟨_, _, e⟩ := Finset.mem_image.mp h
                  hi₀_not ((Finset.mem_powersetCard.mp h').1 (e ▸ Finset.mem_insert_self _ _))),
                Finset.sum_image fun Q₁ h₁ Q₂ h₂ e ↦ by
                  rw [← Finset.erase_insert fun h ↦ hi₀_not ((Finset.mem_powersetCard.mp h₁).1 h),
                    e, Finset.erase_insert fun h ↦ hi₀_not ((Finset.mem_powersetCard.mp h₂).1 h)]]
          _ ≤ q * ((Nat.choose k r : ℝ) * ((r : ℝ) / (1 + (k - r : ℕ) : ℝ)) +
                (Nat.choose k (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) / (1 + (k - (r + 1) : ℕ) : ℝ))) :=
              by linarith [add_le_add hpart2 hpart1]
          _ ≤ q * (Nat.choose (k + 1) (r + 1) : ℝ) *
                (((r + 1 : ℕ) : ℝ) / (1 + (k + 1 - (r + 1) : ℕ) : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_left (choose_weighted_pascal k r) hq; linarith

private lemma avg_powerset_H0_fdp_knockoffPlusSet_le [DecidableEq ι] (H₀ : Finset ι) {q : ℝ}
    (hq : 0 ≤ q) (w : ι → ℝ) :
    (2⁻¹ : ℝ) ^ (#H₀) * ∑ T ∈ H₀.powerset, fdpSet H₀ (knockoffPlusSet q (flipSigns T w)) ≤
      q * (1 - (2⁻¹ : ℝ) ^ #(nonzeroNulls H₀ w)) := by
  classical
  let A := nonzeroNulls H₀ w; let B := H₀ \ A
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = H₀ := Finset.union_sdiff_of_subset (nonzeroNulls_subset H₀ w)
  have hw0 : ∀ i ∈ H₀ \ A, w i = 0 := fun i hi ↦ by_contra fun hne ↦ (Finset.mem_sdiff.mp hi).2
    ((mem_nonzeroNulls_iff H₀ w i).mpr ⟨(Finset.mem_sdiff.mp hi).1, abs_pos.mpr hne⟩)
  have h_sum_collapse := sum_powerset_insert_zero H₀ A hw0
    (fun v ↦ fdpSet H₀ (knockoffPlusSet q v)) B Subset.rfl hAB_disj
  rw [hAB_union] at h_sum_collapse
  let negS := A.filter (w · < 0); let w_abs := flipSigns negS w
  have hneg_sub : negS ⊆ A := Finset.filter_subset _ _
  have hProf : IsPosNullProfile H₀ A w_abs := by
    refine ⟨nonzeroNulls_subset H₀ w, fun i hi ↦ ?_, fun i hiH₀ hiA ↦ ?_⟩
    · have habs := ((mem_nonzeroNulls_iff H₀ w i).mp hi).2
      by_cases hneg : w i < 0
      · simp only [w_abs, flipSigns_apply, negS, Finset.mem_filter, hi, hneg, and_true,
          ↓reduceIte, neg_pos]
      · simp only [w_abs, flipSigns_apply, negS, Finset.mem_filter, hi, hneg, and_false, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp hneg) (abs_pos.mp habs).symm
    · have hi_not : i ∉ negS := fun h ↦ hiA (hneg_sub h)
      simp [w_abs, flipSigns_apply, hi_not, hw0 i (Finset.mem_sdiff.mpr ⟨hiH₀, hiA⟩)]
  have h_sum_A : ∑ S ∈ A.powerset, fdpSet H₀ (knockoffPlusSet q (flipSigns S w)) =
      ∑ P ∈ A.powerset, fdpSet H₀ (candSet (knockoffCandidateSet w_abs) q
        (flipSigns (A \ P) w_abs)) := by
    refine Finset.sum_bij (fun S _ ↦ A \ symmDiff S negS)
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset) (fun S₁ h₁ S₂ h₂ hEq ↦ ?_)
      (fun P hP ↦ ⟨symmDiff (A \ P) negS, Finset.mem_powerset.mpr
        (Finset.symmDiff_subset_union.trans (Finset.union_subset Finset.sdiff_subset hneg_sub)),
        by simp [symmDiff_symmDiff_cancel_right,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hP)]⟩) (fun S hS ↦ ?_)
    · have hs1 := Finset.symmDiff_subset_union.trans
        (Finset.union_subset (Finset.mem_powerset.mp h₁) hneg_sub)
      have hs2 := Finset.symmDiff_subset_union.trans
        (Finset.union_subset (Finset.mem_powerset.mp h₂) hneg_sub)
      have heq' := congrArg (fun X ↦ symmDiff (A \ X) negS) hEq
      rwa [Finset.sdiff_sdiff_eq_self hs1, Finset.sdiff_sdiff_eq_self hs2,
        symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right] at heq'
    · have hs := Finset.symmDiff_subset_union.trans
        (Finset.union_subset (Finset.mem_powerset.mp hS) hneg_sub)
      rw [Finset.sdiff_sdiff_eq_self hs, candSet_knockoffCandidateSet]
      refine congrArg (fun v ↦ fdpSet H₀ (knockoffPlusSet q v)) (funext fun i ↦ ?_)
      by_cases hiS : i ∈ S <;> by_cases hineg : i ∈ negS <;>
        simp [flipSigns_apply, w_abs, hiS, hineg, Finset.mem_symmDiff]
  let k := #A
  have h_sum_bound : ∑ P ∈ A.powerset, fdpSet H₀ (candSet (knockoffCandidateSet w_abs) q
        (flipSigns (A \ P) w_abs)) ≤ q * ((2 : ℝ) ^ k - 1) := by
    have hunion : A.powerset = (Finset.range (k + 1)).biUnion (A.powersetCard ·) := by
      ext P; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun hP ↦ ⟨#P, Nat.lt_succ_of_le (Finset.card_le_card hP), hP, rfl⟩,
        fun ⟨_, _, hP, _⟩ ↦ hP⟩
    rw [hunion, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun P h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
    refine (Finset.sum_le_sum fun s _ ↦ sum_powersetCard_fdp_candSet_le H₀ hq k A w_abs
      (knockoffCandidateSet w_abs) rfl hProf (fun _ ht ↦ pos_of_mem_knockoffCandidateSet ht)
      s).trans_eq ?_
    rw [show (∑ s ∈ Finset.range (k + 1), q * (Nat.choose k s : ℝ) *
        ((s : ℝ) / (1 + (k - s : ℕ) : ℝ))) = q * ∑ s ∈ Finset.range (k + 1),
        (Nat.choose k s : ℝ) * ((s : ℝ) / (1 + (k - s : ℕ) : ℝ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring]
    congr 1; rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun r hr ↦ choose_mul_div_eq k r (Finset.mem_range.mp hr)]
    have htot :
        (∑ r ∈ Finset.range k, (Nat.choose k r : ℝ)) + (Nat.choose k k : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast (by rw [← Finset.sum_range_succ]; exact Nat.sum_range_choose k)
    rw [Nat.choose_self, Nat.cast_one] at htot; linarith
  have hcard_H₀ : #H₀ = k + #B := by rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]
  rw [h_sum_collapse, h_sum_A, hcard_H₀, pow_add]
  have hB : (2⁻¹ : ℝ) ^ #B * (2 : ℝ) ^ #B = 1 := by rw [← mul_pow]; norm_num
  have hk1 : (2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ #B * ((2 : ℝ) ^ #B * _) = (2⁻¹ : ℝ) ^ k * _ := by
        rw [← mul_assoc, mul_assoc ((2⁻¹ : ℝ) ^ k), hB, mul_one]
    _ ≤ (2⁻¹ : ℝ) ^ k * (q * ((2 : ℝ) ^ k - 1)) :=
        mul_le_mul_of_nonneg_left h_sum_bound (by positivity)
    _ = q * (1 - (2⁻¹ : ℝ) ^ k) := by
        rw [show (2⁻¹ : ℝ) ^ k * (q * ((2 : ℝ) ^ k - 1)) =
          q * ((2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k - (2⁻¹ : ℝ) ^ k) by ring, hk1]

/-- Sharp Knockoff+ FDR upper bound (Barber and Candes 2015, Theorem 1). -/
theorem fdrSet_knockoffPlusSet_le_sharp [DecidableEq ι] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (H₀ : Finset ι) {W : 𝒳 → ι → ℝ} (hW : Measurable W)
    (hFlips : HasCondNullSignFlips H₀ W μ) {q : ℝ} (hq : 0 ≤ q) :
    fdrSet H₀ μ (fun x ↦ knockoffPlusSet q (W x)) ≤
      q * (1 - ∫ x, (2⁻¹ : ℝ) ^ #(nonzeroNulls H₀ (W x)) ∂μ) := by
  let Φ : (ι → ℝ) → ℝ := fun w ↦ fdpSet H₀ (knockoffPlusSet q w)
  have hΦ : Measurable Φ :=
    measurable_fdpSet_comp H₀ (measurable_knockoffPlusSet q measurable_pi_apply)
  have h_map (T : Finset ι) (hT : T ∈ H₀.powerset) :
      ∫ x, Φ (W x) ∂μ = ∫ x, Φ (flipSigns T (W x)) ∂μ := by
    have hWT : Measurable fun x ↦ flipSigns T (W x) := (measurable_flipSigns T).comp hW
    rw [← integral_map hW.aemeasurable hΦ.aestronglyMeasurable,
      ← hFlips.map_flipSigns hW (Finset.mem_powerset.mp hT),
      integral_map hWT.aemeasurable hΦ.aestronglyMeasurable]
  have h_int (T : Finset ι) : Integrable (fun x ↦ Φ (flipSigns T (W x))) μ :=
    integrable_fdpSet_comp H₀ μ (measurable_knockoffPlusSet q fun i ↦
      (measurable_pi_apply i).comp ((measurable_flipSigns T).comp hW))
  have h_avg : fdrSet H₀ μ (fun x ↦ knockoffPlusSet q (W x)) =
      ∫ x, (2⁻¹ : ℝ) ^ #H₀ * ∑ T ∈ H₀.powerset, Φ (flipSigns T (W x)) ∂μ := by
    rw [fdrSet_def, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun T _ ↦ h_int T,
      Finset.sum_congr rfl fun T hT ↦ (h_map T hT).symm, Finset.sum_const,
      Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
    norm_num; rfl
  have h_nz : Measurable fun x ↦ #(nonzeroNulls H₀ (W x)) := by
    classical
    rw [show (fun x ↦ #(nonzeroNulls H₀ (W x))) = fun x ↦ ∑ i ∈ H₀,
      if 0 < |W x i| then (1 : ℕ) else 0 from
      funext fun x ↦ by rw [nonzeroNulls_def, ← Finset.card_filter]]
    exact Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hW)))
      measurable_const measurable_const
  have h_pow : Integrable (fun x ↦ (2⁻¹ : ℝ) ^ #(nonzeroNulls H₀ (W x))) μ :=
    Integrable.of_bound ((Measurable.of_discrete (f := fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n)).comp
      h_nz).aestronglyMeasurable 1 (ae_of_all μ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num))
  have h_rhs : Integrable (fun x ↦ q * (1 - (2⁻¹ : ℝ) ^ #(nonzeroNulls H₀ (W x)))) μ :=
    ((integrable_const (1 : ℝ)).sub h_pow).const_mul q
  rw [h_avg]
  refine (integral_mono ((MeasureTheory.integrable_finsetSum _ fun T _ ↦ h_int T).const_mul _)
    h_rhs fun x ↦ avg_powerset_H0_fdp_knockoffPlusSet_le H₀ hq (W x)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_sub (integrable_const 1) h_pow,
    integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Knockoff+ FDR control (Barber and Candes 2015, Theorem 1). -/
theorem fdrSet_knockoffPlusSet_le [DecidableEq ι] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (H₀ : Finset ι) {W : 𝒳 → ι → ℝ} (hW : Measurable W)
    (hFlips : HasCondNullSignFlips H₀ W μ) {q : ℝ} (hq : 0 ≤ q) :
    fdrSet H₀ μ (fun x ↦ knockoffPlusSet q (W x)) ≤ q := by
  refine (fdrSet_knockoffPlusSet_le_sharp H₀ hW hFlips hq).trans ?_
  have : 0 ≤ ∫ x, (2⁻¹ : ℝ) ^ #(nonzeroNulls H₀ (W x)) ∂μ := integral_nonneg fun _ ↦ by positivity
  nlinarith

/-- Knockoff+ FDR control formulated directly on `Statistics.fdr`. -/
theorem fdr_knockoffPlusSet_le [DecidableEq ι] [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳))
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {W : 𝒳 → ι → ℝ} (hW : Measurable W)
    (hFlips : HasCondNullSignFlips (trueNulls H μ) W μ) {q : ℝ} (hq : 0 ≤ q) :
    fdr H μ (fun x ↦ knockoffPlusSet q (W x)) ≤ q := by
  rw [fdr_eq_fdrSet]; exact fdrSet_knockoffPlusSet_le (trueNulls H μ) hW hFlips hq

/-- Mirror `p`-value FDR control for strictly increasing symmetric `F` (`p = 1 - F ∘ w`). -/
theorem fdrSet_mirrorSet_le_of_symm [DecidableEq ι] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (H₀ : Finset ι) {F : ℝ → ℝ} (hF_mono : StrictMono F)
    (hF_symm : ∀ x : ℝ, F (-x) = 1 - F x) {W : 𝒳 → ι → ℝ} (hW : Measurable W)
    (hFlips : HasCondNullSignFlips H₀ W μ)
    (hW_ae : ∀ᵐ x ∂μ, (∀ i : ι, F (W x i) ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ i : ι, W x i ≠ 0)
    {q : ℝ} (hq : 0 ≤ q) : fdrSet H₀ μ (fun x ↦ mirrorSet q (fun i ↦ 1 - F (W x i))) ≤ q := by
  rw [fdrSet_def, integral_congr_ae (hW_ae.mono fun x hx ↦ congrArg (fdpSet H₀)
    (mirrorSet_eq_knockoffPlusSet_of_symm hF_mono hF_symm hx.1 hx.2 q)), ← fdrSet_def]
  exact fdrSet_knockoffPlusSet_le H₀ hW hFlips hq

/-- Mirror `p`-value FDR control formulated on `Statistics.fdr` for symmetric `F`. -/
theorem fdr_mirrorSet_le_of_symm [DecidableEq ι] [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳))
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {F : ℝ → ℝ} (hF_mono : StrictMono F)
    (hF_symm : ∀ x : ℝ, F (-x) = 1 - F x) {W : 𝒳 → ι → ℝ} (hW : Measurable W)
    (hFlips : HasCondNullSignFlips (trueNulls H μ) W μ)
    (hW_ae : ∀ᵐ x ∂μ, (∀ i : ι, F (W x i) ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ i : ι, W x i ≠ 0)
    {q : ℝ} (hq : 0 ≤ q) : fdr H μ (fun x ↦ mirrorSet q (fun i ↦ 1 - F (W x i))) ≤ q := by
  rw [fdr_eq_fdrSet]
  exact fdrSet_mirrorSet_le_of_symm (trueNulls H μ) hF_mono hF_symm hW hFlips hW_ae hq

/-- Mirror `p`-value FDR control under `HasCondNullSignFlips` for `W_i = 1 / 2 - P_i`. -/
theorem fdrSet_mirrorSet_le [DecidableEq ι] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (H₀ : Finset ι) {P : 𝒳 → ι → ℝ} (hP : Measurable P)
    (hFlips : HasCondNullSignFlips H₀ (fun x i ↦ 1 / 2 - P x i) μ)
    (hP_ae : ∀ᵐ x ∂μ, ∀ i : ι, P x i ∈ Set.Ioo (0 : ℝ) 1 ∧ P x i ≠ 1 / 2)
    {q : ℝ} (hq : 0 ≤ q) : fdrSet H₀ μ (fun x ↦ mirrorSet q (P x)) ≤ q := by
  have hW : Measurable fun x i ↦ 1 / 2 - P x i :=
    Measurable.of_eval fun i ↦ measurable_const.sub ((measurable_pi_apply i).comp hP)
  rw [fdrSet_def, integral_congr_ae (hP_ae.mono fun x hx ↦ congrArg (fdpSet H₀)
    (mirrorSet_eq_knockoffPlusSet (fun i ↦ (hx i).1) (fun i ↦ (hx i).2) q)), ← fdrSet_def]
  exact fdrSet_knockoffPlusSet_le H₀ hW hFlips hq

/-- Mirror `p`-value FDR control formulated directly on `Statistics.fdr`. -/
theorem fdr_mirrorSet_le [DecidableEq ι] [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳))
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {P : 𝒳 → ι → ℝ} (hP : Measurable P)
    (hFlips : HasCondNullSignFlips (trueNulls H μ) (fun x i ↦ 1 / 2 - P x i) μ)
    (hP_ae : ∀ᵐ x ∂μ, ∀ i : ι, P x i ∈ Set.Ioo (0 : ℝ) 1 ∧ P x i ≠ 1 / 2)
    {q : ℝ} (hq : 0 ≤ q) : fdr H μ (fun x ↦ mirrorSet q (P x)) ≤ q := by
  rw [fdr_eq_fdrSet]; exact fdrSet_mirrorSet_le (trueNulls H μ) hP hFlips hP_ae hq

end KnockoffFDRProof


end SignFlipsAndFDR

/-! ### Base-case witnesses and sharpness counterexamples -/

section WitnessesAndCounterexamples

/-- Product i.i.d. Rademacher probability measure on `Fin 2 → ℝ`. -/
noncomputable def knockoffIndepRademacherMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional equality for `knockoffIndepRademacherMeasure`. -/
theorem knockoffIndepRademacherMeasure_def : knockoffIndepRademacherMeasure =
    Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure := by rfl

/-- Probability measure instance for `knockoffIndepRademacherMeasure`. -/
instance instIsProbabilityMeasureKnockoffIndepRademacher :
    IsProbabilityMeasure knockoffIndepRademacherMeasure := by
  rw [knockoffIndepRademacherMeasure_def]; infer_instance

@[simp] theorem knockoffIndepRademacherMeasure_apply_pi (s : Fin 2 → Set ℝ) :
    knockoffIndepRademacherMeasure (Set.univ.pi s) =
      ∏ i : Fin 2, TauCeti.Probability.rademacherMeasure (s i) := by
  rw [knockoffIndepRademacherMeasure_def, Measure.pi_pi]

private lemma map_twoDirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f)
    (v₁ v₂ : α) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac v₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac v₂).map f =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (f v₁) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (f v₂) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac, Measure.map_dirac]

private lemma integral_knockoffIndepRademacher {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hb : ∀ w, ‖f w‖ ≤ 1) :
    ∫ w, f w ∂knockoffIndepRademacherMeasure = (1 / 4 : ℝ) * (f (fun _ ↦ -1) +
      f (fun i ↦ if i = 0 then -1 else 1) + f (fun i ↦ if i = 0 then 1 else -1) +
      f (fun _ ↦ 1)) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hint : Integrable (fun z ↦ f (e.symm z))
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) :=
    Integrable.of_bound (hf.comp e.symm.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ hb _)
  rw [knockoffIndepRademacherMeasure_def, ← (MeasureTheory.measurePreserving_piFinTwo
    (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)).symm.integral_comp',
    MeasureTheory.integral_prod _ hint]
  simp_rw [TauCeti.Probability.integral_rademacherMeasure]
  rw [show e.symm (-1, -1) = fun _ ↦ (-1 : ℝ) by ext i; fin_cases i <;> simp [e],
    show e.symm (-1, 1) = fun i ↦ if i = 0 then (-1 : ℝ) else 1 by
      ext i; fin_cases i <;> simp [e],
    show e.symm (1, -1) = fun i ↦ if i = 0 then (1 : ℝ) else -1 by
      ext i; fin_cases i <;> simp [e],
    show e.symm (1, 1) = fun _ ↦ (1 : ℝ) by ext i; fin_cases i <;> simp [e]]
  simp only [smul_eq_mul]; ring

private lemma card_filter_fin2 (p : Fin 2 → Prop) [DecidablePred p] :
    #(Finset.univ.filter p) = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_two]

private lemma knockoffPlusSet_const_one_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ}
    (hq : (1 : ℝ) / Fintype.card ι ≤ q) :
    (knockoffPlusSet q (fun _ : ι ↦ (1 : ℝ))).Nonempty := by
  classical
  refine knockoffPlusSet_nonempty_of_exists_pos (t := 1) (by norm_num)
    (by rw [knockoffPosCount_eq_card_filter]; simp [Fintype.card_pos]) ?_
  rw [knockoffPosCount_eq_card_filter, knockoffNegCount_eq_card_filter,
    show (Finset.univ.filter fun _ : ι ↦ (1 : ℝ) ≤ 1) = Finset.univ by ext; simp,
    show (Finset.univ.filter fun _ : ι ↦ (1 : ℝ) ≤ -1) = ∅ by ext; simp; norm_num,
    Finset.card_univ, Finset.card_empty, Nat.cast_zero, add_zero,
    max_eq_left (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι))]; exact hq

private lemma knockoffPlusSet_unit_empty {ι : Type*} [Fintype ι] {q : ℝ} {w : ι → ℝ}
    (hw_abs : ∀ i, |w i| = 1) (hpos1 : knockoffPosCount w 1 ≤ 1)
    (hneg1 : ∃ i : ι, w i ≤ -1) (hq : q < 2) : knockoffPlusSet q w = ∅ := by
  classical
  refine knockoffPlusSet_eq_empty_of_admissible_eq_empty ?_; ext t
  simp only [Finset.notMem_empty, iff_false, mem_knockoffAdmissibleSet_iff,
    mem_knockoffCandidateSet_iff]; rintro ⟨⟨_, i, hi⟩, h⟩
  rw [hw_abs i] at hi; rw [← hi] at h
  have hn : (1 : ℝ) ≤ knockoffNegCount w 1 := by
    exact_mod_cast (knockoffNegCount_eq_card_filter w 1 ▸
      Finset.one_le_card.mpr ⟨hneg1.choose, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hneg1.choose_spec⟩⟩)
  rw [max_eq_right (by exact_mod_cast hpos1), div_one] at h; linarith

private lemma fdrSet_twoDirac {ι : Type*} [Fintype ι] [DecidableEq ι] (H₀ : Finset ι) (q : ℝ)
    (v₁ v₂ : ι → ℝ) :
    fdrSet H₀ ((2⁻¹ : ℝ≥0∞) • Measure.dirac v₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac v₂)
      (knockoffPlusSet q) =
      (1 / 2 : ℝ) * (fdpSet H₀ (knockoffPlusSet q v₁) + fdpSet H₀ (knockoffPlusSet q v₂)) := by
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [fdrSet_def, integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hne)
      ((integrable_dirac eNorm_lt_top).smul_measure hne), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]; ring

/-- Non-vacuity witness: on `Nontrivial (Fin 2)` under i.i.d. Rademacher statistics,
`HasCondNullSignFlips H₀ id` holds for every `H₀` and `fdrSet Finset.univ ... (1 / 2) = 1 / 4`. -/
theorem knockoffWitness_indepRademacher :
    Nontrivial (Fin 2) ∧
      (∀ H₀ : Finset (Fin 2), HasCondNullSignFlips H₀ id knockoffIndepRademacherMeasure) ∧
      fdrSet Finset.univ knockoffIndepRademacherMeasure (knockoffPlusSet (1 / 2)) = 1 / 4 := by
  refine ⟨inferInstance, fun H₀ ↦ ?_, ?_⟩
  · rw [hasCondNullSignFlips_iff_map_flipSigns H₀ measurable_id]; intro T _
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i ∈ T then -x else x
    have hf_eq : (fun x : Fin 2 → ℝ ↦ flipSigns T (id x)) = fun w i ↦ f i (w i) := by
      classical
      ext w i; simp [f, flipSigns_apply]
    have hmp : (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure).map
        (fun w i ↦ f i (w i)) =
        Measure.pi fun i ↦ TauCeti.Probability.rademacherMeasure.map (f i) :=
      Measure.pi_map_pi fun i ↦ by
        by_cases hi : i ∈ T
        · rw [show f i = Neg.neg from funext fun x ↦ by simp [f, hi]]
          exact measurable_neg.aemeasurable
        · rw [show f i = id from funext fun x ↦ by simp [f, hi]]
          exact measurable_id.aemeasurable
    rw [knockoffIndepRademacherMeasure_def, hf_eq, hmp, Measure.map_id]
    exact congrArg Measure.pi (funext fun i ↦ by by_cases hi : i ∈ T <;> simp [f, hi])
  · rw [fdrSet_def, integral_knockoffIndepRademacher (measurable_fdpSet_comp Finset.univ
        (measurable_knockoffPlusSet (1 / 2) measurable_pi_apply))
      (fun w ↦ by rw [Real.norm_of_nonneg (fdpSet_nonneg _ _)]; exact fdpSet_le_one _ _)]
    have hPP := knockoffPlusSet_const_one_nonempty (ι := Fin 2) (q := 1 / 2) (by norm_num)
    have hPN : knockoffPlusSet (1 / 2) (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) = ∅ :=
      knockoffPlusSet_unit_empty (fun i ↦ by fin_cases i <;> simp) (by
        classical
        rw [knockoffPosCount_eq_card_filter, card_filter_fin2]; norm_num)
        ⟨1, by simp⟩ (by norm_num)
    have hNP : knockoffPlusSet (1 / 2) (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1) = ∅ :=
      knockoffPlusSet_unit_empty (fun i ↦ by fin_cases i <;> simp) (by
        classical
        rw [knockoffPosCount_eq_card_filter, card_filter_fin2]; norm_num)
        ⟨0, by simp⟩ (by norm_num)
    have hNN : knockoffPlusSet (1 / 2) (fun _ : Fin 2 ↦ (-1 : ℝ)) = ∅ :=
      knockoffPlusSet_unit_empty (fun _ ↦ by simp) (by
        classical
        rw [knockoffPosCount_eq_card_filter, card_filter_fin2]; norm_num)
        ⟨0, by simp⟩ (by norm_num)
    rw [hNN, hNP, hPN, fdpSet_empty, fdpSet_univ, ite_eq_left_iff.mpr fun h ↦ absurd hPP h]
    norm_num

/-- Sharp mixed-null/non-null probability measure on `Fin 2 → ℝ` with `W₀ = ±1` and `W₁ = 2`. -/
noncomputable def knockoffSharpSignalMeasure : Measure (Fin 2 → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 2)

/-- Definitional equality for `knockoffSharpSignalMeasure`. -/
theorem knockoffSharpSignalMeasure_def : knockoffSharpSignalMeasure =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 2) := by rfl

/-- Probability measure instance for `knockoffSharpSignalMeasure`. -/
instance instIsProbabilityMeasureKnockoffSharpSignal :
    IsProbabilityMeasure knockoffSharpSignalMeasure :=
  ⟨by simp [knockoffSharpSignalMeasure_def, ENNReal.inv_two_add_inv_two]⟩

@[simp] theorem knockoffSharpSignalMeasure_apply (s : Set (Fin 2 → ℝ)) :
    knockoffSharpSignalMeasure s =
      (2⁻¹ : ℝ≥0∞) * s.indicator 1 (fun i ↦ if i = 0 then (1 : ℝ) else 2) +
        (2⁻¹ : ℝ≥0∞) * s.indicator 1 (fun i ↦ if i = 0 then (-1 : ℝ) else 2) := by
  rw [knockoffSharpSignalMeasure_def]; simp [Measure.dirac_apply]

/-- Base-case sharpness witness: with `H₀ = {0}` and `W = (±1, 2)` at level `q = 1 / 2`,
`HasCondNullSignFlips {0} id` holds and `fdrSet` attains equality
`1 / 4 = (1 / 2) * (1 - 2⁻¹ ^ #{0})`. -/
theorem knockoffWitness_sharpSignal :
    HasCondNullSignFlips ({0} : Finset (Fin 2)) id knockoffSharpSignalMeasure ∧
      fdrSet ({0} : Finset (Fin 2)) knockoffSharpSignalMeasure (knockoffPlusSet (1 / 2)) =
        (1 / 2 : ℝ) * (1 - (2⁻¹ : ℝ) ^ #({0} : Finset (Fin 2))) := by
  let v₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 2
  let v₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 2
  constructor
  · rw [hasCondNullSignFlips_iff_map_flipSigns ({0} : Finset (Fin 2)) measurable_id]
    intro T hT; rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
    · simp
    · change Measure.map (flipSigns ({0} : Finset (Fin 2))) knockoffSharpSignalMeasure =
        Measure.map id knockoffSharpSignalMeasure
      rw [knockoffSharpSignalMeasure_def, map_twoDirac (measurable_flipSigns _),
        show flipSigns ({0} : Finset (Fin 2)) v₁ = v₂ by
          ext i; fin_cases i <;> simp [flipSigns_apply, v₁, v₂],
        show flipSigns ({0} : Finset (Fin 2)) v₂ = v₁ by
          ext i; fin_cases i <;> simp [flipSigns_apply, v₁, v₂], add_comm, Measure.map_id]
  · rw [knockoffSharpSignalMeasure_def, fdrSet_twoDirac]
    have hv1 : knockoffPlusSet (1 / 2) v₁ = {0, 1} := by
      have hadm1 : (1 : ℝ) ∈ knockoffAdmissibleSet (1 / 2) v₁ := by
        rw [mem_knockoffAdmissibleSet_iff, mem_knockoffCandidateSet_iff]
        refine ⟨⟨zero_lt_one, 0, by simp [v₁]⟩, ?_⟩
        classical
        rw [knockoffPosCount_eq_card_filter, knockoffNegCount_eq_card_filter, card_filter_fin2,
          card_filter_fin2]; norm_num [v₁]
      have hthr1 : knockoffPlusThreshold (1 / 2) v₁ = (1 : ℝ) := by
        rw [knockoffPlusThreshold_eq_coe_min' ⟨1, hadm1⟩, EReal.coe_eq_coe_iff]
        refine le_antisymm (Finset.min'_le _ 1 hadm1) ?_
        obtain ⟨_, i, hi⟩ := (mem_knockoffCandidateSet_iff v₁ _).mp
          (knockoffAdmissibleSet_subset_candidate _ _ (Finset.min'_mem _ ⟨1, hadm1⟩))
        rw [← hi]; fin_cases i <;> simp [v₁]
      ext i; rw [mem_knockoffPlusSet_iff, hthr1, EReal.coe_le_coe_iff]; fin_cases i <;> simp [v₁]
    have hv2 : knockoffPlusSet (1 / 2) v₂ = ∅ := by
      refine knockoffPlusSet_eq_empty_of_admissible_eq_empty ?_; ext t
      simp only [mem_knockoffAdmissibleSet_iff, mem_knockoffCandidateSet_iff,
        Finset.notMem_empty, iff_false, not_and]; rintro ⟨_, i, rfl⟩
      classical
      rw [knockoffPosCount_eq_card_filter, knockoffNegCount_eq_card_filter, card_filter_fin2,
        card_filter_fin2]; fin_cases i <;> norm_num [v₂]
    rw [hv1, hv2, fdpSet_empty, fdpSet_def]; simp; norm_num

/-- Comonotonic fair-sign probability measure on `Fin 3 → ℝ`: `W₀ = W₁ = W₂ = ±1`. -/
noncomputable def knockoffComonotonicMeasure : Measure (Fin 3 → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : Fin 3 ↦ (1 : ℝ)) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : Fin 3 ↦ (-1 : ℝ))

/-- Definitional equality for `knockoffComonotonicMeasure`. -/
theorem knockoffComonotonicMeasure_def : knockoffComonotonicMeasure =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : Fin 3 ↦ (1 : ℝ)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : Fin 3 ↦ (-1 : ℝ)) := by rfl

/-- Probability measure instance for `knockoffComonotonicMeasure`. -/
instance instIsProbabilityMeasureKnockoffComonotonic :
    IsProbabilityMeasure knockoffComonotonicMeasure :=
  ⟨by simp [knockoffComonotonicMeasure_def, ENNReal.inv_two_add_inv_two]⟩

@[simp] theorem knockoffComonotonicMeasure_apply (s : Set (Fin 3 → ℝ)) :
    knockoffComonotonicMeasure s =
      (2⁻¹ : ℝ≥0∞) * s.indicator 1 (fun _ : Fin 3 ↦ (1 : ℝ)) +
        (2⁻¹ : ℝ≥0∞) * s.indicator 1 (fun _ : Fin 3 ↦ (-1 : ℝ)) := by
  rw [knockoffComonotonicMeasure_def]; simp [Measure.dirac_apply]

/-- Sharpness counterexample: `knockoffComonotonicMeasure` has Rademacher marginals and central
sign symmetry `-W =^d W`, yet violates `HasCondNullSignFlips` and yields
`fdrSet Finset.univ ... (2 / 5) = 1 / 2 > 2 / 5`. -/
theorem knockoffCounterexample_comonotonic :
    (∀ i : Fin 3, knockoffComonotonicMeasure.map (fun w ↦ w i) =
        TauCeti.Probability.rademacherMeasure) ∧
      knockoffComonotonicMeasure.map (fun w ↦ -w) = knockoffComonotonicMeasure ∧
      ¬ HasCondNullSignFlips Finset.univ id knockoffComonotonicMeasure ∧
      fdrSet Finset.univ knockoffComonotonicMeasure (knockoffPlusSet (2 / 5)) = 1 / 2 ∧
      (2 / 5 : ℝ) < fdrSet Finset.univ knockoffComonotonicMeasure (knockoffPlusSet (2 / 5)) := by
  let vP : Fin 3 → ℝ := fun _ ↦ 1; let vN : Fin 3 → ℝ := fun _ ↦ -1
  have hmarg (i : Fin 3) : knockoffComonotonicMeasure.map (fun w ↦ w i) =
      TauCeti.Probability.rademacherMeasure := by
    rw [knockoffComonotonicMeasure_def, map_twoDirac (measurable_pi_apply i),
      TauCeti.Probability.rademacherMeasure_eq, add_comm, ENNReal.smul_def (1 / 2 : ℝ≥0),
      ENNReal.smul_def (1 / 2 : ℝ≥0)]; norm_num
  have hsymm : knockoffComonotonicMeasure.map (fun w ↦ -w) = knockoffComonotonicMeasure := by
    change knockoffComonotonicMeasure.map Neg.neg = knockoffComonotonicMeasure
    rw [knockoffComonotonicMeasure_def, map_twoDirac measurable_neg,
      show (-vP) = vN by ext _; simp [vP, vN], show (-vN) = vP by ext _; simp [vP, vN], add_comm]
  have hnot : ¬ HasCondNullSignFlips Finset.univ id knockoffComonotonicMeasure := by
    intro hFlips; let w₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else 1
    have hmap := congrArg (fun ν : Measure (Fin 3 → ℝ) ↦ ν {w₀})
      (hFlips.map_flipSigns measurable_id (Finset.subset_univ ({0} : Finset (Fin 3))))
    have hLHS : (knockoffComonotonicMeasure.map (fun x ↦ flipSigns {0} (id x))) {w₀} = 1 / 2 := by
      change (knockoffComonotonicMeasure.map (flipSigns ({0} : Finset (Fin 3)))) {w₀} = 1 / 2
      rw [knockoffComonotonicMeasure_def, map_twoDirac (measurable_flipSigns _),
        show flipSigns ({0} : Finset (Fin 3)) vP = w₀ by
          ext i; fin_cases i <;> simp [flipSigns_apply, vP, w₀],
        show flipSigns ({0} : Finset (Fin 3)) vN = fun i ↦ if i = 0 then 1 else -1 by
          ext i; fin_cases i <;> simp [flipSigns_apply, vN]]
      have hne : (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else -1) ≠ w₀ := fun h ↦ by
        have := congr_fun h 0; simp [w₀] at this; norm_num at this
      simp [Measure.dirac_apply' _ (measurableSet_singleton w₀), Set.indicator, hne]
    have hRHS : knockoffComonotonicMeasure {w₀} = 0 := by
      have hneP : vP ≠ w₀ := fun h ↦ by
        have := congr_fun h 0; simp [vP, w₀] at this; norm_num at this
      have hneN : vN ≠ w₀ := fun h ↦ by
        have := congr_fun h 1; simp [vN, w₀] at this; norm_num at this
      rw [knockoffComonotonicMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton w₀),
        Measure.dirac_apply' _ (measurableSet_singleton w₀),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hneP),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hneN), smul_zero, add_zero]
    rw [Measure.map_id, hLHS, hRHS] at hmap; norm_num at hmap
  have hfdr :
      fdrSet Finset.univ knockoffComonotonicMeasure (knockoffPlusSet (2 / 5)) = 1 / 2 := by
    rw [knockoffComonotonicMeasure_def, fdrSet_twoDirac]
    have hP := knockoffPlusSet_const_one_nonempty (ι := Fin 3) (q := 2 / 5) (by norm_num)
    have hN : knockoffPlusSet (2 / 5) vN = ∅ := by
      refine knockoffPlusSet_unit_empty (fun _ ↦ by simp [vN]) ?_ ⟨0, by simp [vN]⟩ (by norm_num)
      classical
      rw [knockoffPosCount_eq_card_filter,
        show (Finset.univ.filter fun j : Fin 3 ↦ (1 : ℝ) ≤ vN j) = ∅ by
          ext j; simp [vN]; norm_num]
      simp
    rw [fdpSet_univ, ite_eq_left_iff.mpr fun h ↦ absurd hP h, hN, fdpSet_empty]; norm_num
  exact ⟨hmarg, hsymm, hnot, hfdr, by linarith⟩

end WitnessesAndCounterexamples

end Statistics
