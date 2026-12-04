module

public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.Pi
public import TauCeti.InformationTheory.Coding.Binary.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Check Likelihoods, Gallager Parity Formulas, and Sum-Product Check-Node Updates

This module develops the mathematical foundations of binary log-likelihood ratios (LLRs),
memoryless channel bit posteriors and additive noise likelihoods, Gallager's even-parity product
formula, and the exact equivalence between codebook-centric single-parity-check (SPC) decoding,
Gallager's sum-product algorithm (SPA), and Tanner-graph belief-propagation check-node updates:

1. **Per-bit posteriors, hard decisions, and binary noise likelihoods**: defines `bitZeroProb`,
   `bitOneProb`, `bitPosterior`, `hardDecisionBit`, `hardDecision`, `wordPosterior`,
   `bitNoiseProb`, and `noiseProb`, establishing probability normalization, log-ratio inversion,
   `bitZeroProb_sub_bitOneProb`, and the shift identity linking additive noise likelihoods around
   the hard decision to uncoded word posteriors (`noiseProb_eq_wordPosterior_hardDecision_add`).
2. **Word parity, single-parity-check codes, and Gallager's parity identity**: defines
   `wordParity` and `demodParity`, connects parity conservation to `TauCeti.BinaryCode.IsEven` and
   `TauCeti.singleParityCheckCode (ZMod 2) ι`, computes the dimension
   `finrank_singleParityCheckCode` and parity-slice cardinality `card_filter_wordParity_eq`, and
   proves Gallager's exact signed and unsigned parity-sum formulas (`evenNoiseProb`,
   `parityNoiseProb`, `sum_signed_noiseProb`, `sum_noiseProb_wordParity_eq_zero`,
   `sum_noiseProb_wordParity_eq_demodParity`).
3. **Gallager SPA, min-sum bounds, codebook-centric SPC equivalence, and Tanner BP bridge**:
   defines `spcTanhProd`, `spcExtrinsic`, `spcAPP`, `spcBitLikelihood`, `spcCodebookAPP`,
   `leaveOneOutSignProd`, `leaveOneOutMinAbs`, and `minSumExtrinsic` (using canonical `Real.sign`),
   proves `spcCodebookAPP_eq_spcAPP`, proves min-sum magnitude dominance
   (`abs_spcExtrinsic_le_abs_minSumExtrinsic`) and sign agreement
   (`sign_spcExtrinsic_eq_leaveOneOutSignProd`, `sign_minSumExtrinsic_eq_leaveOneOutSignProd`), and
   identifies `PaperLib.InformationTheory.bpCheckToVar` and
   `PaperLib.InformationTheory.bpMinSumCheckToVar` on Tanner-graph check
   neighborhoods with `spcExtrinsic` and `minSumExtrinsic`.

## Main declarations

* `InformationTheory.bitZeroProb`, `InformationTheory.bitOneProb`,
  `InformationTheory.bitPosterior`, `InformationTheory.hardDecisionBit`,
  `InformationTheory.hardDecision`, `InformationTheory.wordPosterior`.
* `InformationTheory.bitNoiseProb`, `InformationTheory.noiseProb`,
  `InformationTheory.bitNoiseProb_eq_bitPosterior`,
  `InformationTheory.noiseProb_eq_wordPosterior_hardDecision_add`,
  `InformationTheory.noiseProb_eq_zero_mul_exp`, `InformationTheory.sum_noiseProb_univ`.
* `InformationTheory.wordParity`, `InformationTheory.demodParity`,
  `InformationTheory.wordParity_eq_of_mem_isEven`,
  `InformationTheory.isEven_singleParityCheckCode`,
  `InformationTheory.finrank_singleParityCheckCode`,
  `InformationTheory.card_filter_wordParity_eq`.
* `InformationTheory.evenNoiseProb`, `InformationTheory.parityNoiseProb`,
  `InformationTheory.sum_signed_noiseProb`,
  `InformationTheory.sum_noiseProb_wordParity_eq_zero`,
  `InformationTheory.sum_noiseProb_wordParity_eq_demodParity`.
* `InformationTheory.spcTanhProd`, `InformationTheory.spcExtrinsic`,
  `InformationTheory.spcAPP`, `InformationTheory.spcBitLikelihood`,
  `InformationTheory.spcCodewordsWithBit`, `InformationTheory.spcCodebookAPP`,
  `InformationTheory.spcCodebookAPP_eq_spcAPP`.
* `InformationTheory.leaveOneOutSignProd`, `InformationTheory.leaveOneOutMinAbs`,
  `InformationTheory.minSumExtrinsic`, `InformationTheory.abs_spcExtrinsic_le_abs_minSumExtrinsic`,
  `InformationTheory.sign_spcExtrinsic_eq_leaveOneOutSignProd`,
  `InformationTheory.sign_minSumExtrinsic_eq_leaveOneOutSignProd`,
  `InformationTheory.bpCheckToVar_eq_spcExtrinsic`,
  `InformationTheory.bpMinSumCheckToVar_eq_minSumExtrinsic`.
-/

public section

namespace InformationTheory

open Finset TauCeti

variable {ι : Type*}

private lemma zmod_two_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_cases a with rfl | rfl <;> decide

private lemma zmod_two_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, zmod_two_add_self, zero_add]

private lemma zmod_two_eq_one_iff_ne_zero : ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 := by decide

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair zero_ne_one]

private def paritySign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

private lemma paritySign_zero : paritySign 0 = 1 := rfl

private lemma paritySign_one : paritySign 1 = -1 := rfl

private lemma paritySign_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · norm_num [paritySign]
  · norm_num [paritySign]
  · norm_num [paritySign]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]
    norm_num [paritySign]

private lemma paritySign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    paritySign (∑ i ∈ s, f i) = ∏ i ∈ s, paritySign (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [paritySign_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, paritySign_add, ih]

private lemma tanh_lt_tanh_iff {x y : ℝ} : Real.tanh x < Real.tanh y ↔ x < y := by
  have hx : Real.tanh x ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  have hy : Real.tanh y ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩
  rw [← Real.artanh_lt_artanh_iff hx hy, Real.artanh_tanh, Real.artanh_tanh]

private lemma tanh_le_tanh_iff {x y : ℝ} : Real.tanh x ≤ Real.tanh y ↔ x ≤ y := by
  have hx : Real.tanh x ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  have hy : Real.tanh y ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩
  rw [← Real.artanh_le_artanh_iff hx hy, Real.artanh_tanh, Real.artanh_tanh]

private lemma tanh_pos_iff {x : ℝ} : 0 < Real.tanh x ↔ 0 < x := by
  nth_rw 1 [← Real.tanh_zero]
  exact tanh_lt_tanh_iff

private lemma tanh_neg_iff {x : ℝ} : Real.tanh x < 0 ↔ x < 0 := by
  nth_rw 1 [← Real.tanh_zero]
  exact tanh_lt_tanh_iff

private lemma tanh_nonneg_iff {x : ℝ} : 0 ≤ Real.tanh x ↔ 0 ≤ x := by
  nth_rw 1 [← Real.tanh_zero]
  exact tanh_le_tanh_iff

private lemma sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy 0 x with hx | rfl | hx <;>
    rcases lt_trichotomy 0 y with hy | rfl | hy
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy), one_mul]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy),
      one_mul]
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy),
      mul_one]
  · simp
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    ring

private lemma sign_prod {α : Type*} (s : Finset α) (f : α → ℝ) :
    Real.sign (∏ a ∈ s, f a) = ∏ a ∈ s, Real.sign (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, sign_mul, ih]

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma sign_idem (x : ℝ) : Real.sign (Real.sign x) = Real.sign x := by
  rcases lt_trichotomy 0 x with hpos | rfl | hneg
  · simp [Real.sign_of_pos hpos]
  · simp
  · rw [Real.sign_of_neg hneg, Real.sign_of_neg neg_one_lt_zero]

/-! ### 1. Per-bit channel posteriors, hard decisions, and noise likelihoods -/

section BitPosteriors

/-- The posterior probability `e ^ l / (1 + e ^ l)` that a transmitted bit is `0` given
log-likelihood ratio `l : ℝ`. -/
noncomputable def bitZeroProb (l : ℝ) : ℝ :=
  Real.exp l / (1 + Real.exp l)

/-- The posterior probability `1 / (1 + e ^ l)` that a transmitted bit is `1` given
log-likelihood ratio `l : ℝ`. -/
noncomputable def bitOneProb (l : ℝ) : ℝ :=
  1 / (1 + Real.exp l)

/-- The channel bit posterior `p(b | l)` of `b : ZMod 2` given log-likelihood ratio `l : ℝ`. -/
noncomputable def bitPosterior (l : ℝ) (b : ZMod 2) : ℝ :=
  if b = 0 then bitZeroProb l else bitOneProb l

/-- The hard-decision demodulated bit `1_{l < 0}` associated with log-likelihood ratio `l : ℝ`. -/
noncomputable def hardDecisionBit (l : ℝ) : ZMod 2 :=
  if l < 0 then 1 else 0

/-- The coordinatewise hard-decision demodulated binary word `fun i ↦ hardDecisionBit (lam i)`. -/
noncomputable def hardDecision (lam : ι → ℝ) : ι → ZMod 2 :=
  fun i ↦ hardDecisionBit (lam i)

/-- The uncoded blockwise channel posterior product `∏ j, bitPosterior (lam j) (x j)`. -/
noncomputable def wordPosterior [Fintype ι] (lam : ι → ℝ) (x : ι → ZMod 2) : ℝ :=
  ∏ j, bitPosterior (lam j) (x j)

/-- Definitional unfolding of `bitZeroProb`. -/
theorem bitZeroProb_def (l : ℝ) : bitZeroProb l = Real.exp l / (1 + Real.exp l) := by
  rfl

/-- Definitional unfolding of `bitOneProb`. -/
theorem bitOneProb_def (l : ℝ) : bitOneProb l = 1 / (1 + Real.exp l) := by
  rfl

/-- Definitional unfolding of `bitPosterior`. -/
theorem bitPosterior_def (l : ℝ) (b : ZMod 2) :
    bitPosterior l b = if b = 0 then bitZeroProb l else bitOneProb l := by
  rfl

/-- Definitional unfolding of `hardDecisionBit`. -/
theorem hardDecisionBit_def (l : ℝ) : hardDecisionBit l = if l < 0 then 1 else 0 := by
  rfl

/-- Definitional unfolding of `hardDecision`. -/
theorem hardDecision_def (lam : ι → ℝ) :
    hardDecision lam = fun i ↦ hardDecisionBit (lam i) := by
  rfl

/-- Definitional unfolding of `wordPosterior`. -/
theorem wordPosterior_def [Fintype ι] (lam : ι → ℝ) (x : ι → ZMod 2) :
    wordPosterior lam x = ∏ j, bitPosterior (lam j) (x j) := by
  rfl

@[simp, grind =]
theorem bitPosterior_zero (l : ℝ) : bitPosterior l 0 = bitZeroProb l := by
  rfl

@[simp, grind =]
theorem bitPosterior_one (l : ℝ) : bitPosterior l 1 = bitOneProb l := by
  simp [bitPosterior_def]

@[simp, grind =]
theorem hardDecision_apply (lam : ι → ℝ) (i : ι) :
    hardDecision lam i = hardDecisionBit (lam i) := by
  rfl

/-- Characterization of when `hardDecisionBit l` equals `1`. -/
@[simp, grind =]
theorem hardDecisionBit_eq_one_iff (l : ℝ) : hardDecisionBit l = 1 ↔ l < 0 := by
  rw [hardDecisionBit_def]
  split_ifs with h <;> simp [h]

/-- Characterization of when `hardDecisionBit l` equals `0`. -/
@[simp, grind =]
theorem hardDecisionBit_eq_zero_iff (l : ℝ) : hardDecisionBit l = 0 ↔ 0 ≤ l := by
  rw [hardDecisionBit_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- For every finite LLR `l`, `0 < bitZeroProb l`. -/
theorem bitZeroProb_pos (l : ℝ) : 0 < bitZeroProb l := by
  rw [bitZeroProb_def]
  positivity

/-- For every finite LLR `l`, `0 < bitOneProb l`. -/
theorem bitOneProb_pos (l : ℝ) : 0 < bitOneProb l := by
  rw [bitOneProb_def]
  positivity

/-- For every finite LLR `l`, `bitZeroProb l < 1`. -/
theorem bitZeroProb_lt_one (l : ℝ) : bitZeroProb l < 1 := by
  rw [bitZeroProb_def, div_lt_one (by positivity)]
  linarith

/-- For every finite LLR `l`, `bitOneProb l < 1`. -/
theorem bitOneProb_lt_one (l : ℝ) : bitOneProb l < 1 := by
  rw [bitOneProb_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos l]

/-- For every finite LLR `l` and `b : ZMod 2`, `0 < bitPosterior l b`. -/
theorem bitPosterior_pos (l : ℝ) (b : ZMod 2) : 0 < bitPosterior l b := by
  rw [bitPosterior_def]
  split_ifs
  · exact bitZeroProb_pos l
  · exact bitOneProb_pos l

/-- Every binary word has strictly positive uncoded channel posterior probability. -/
theorem wordPosterior_pos [Fintype ι] (lam : ι → ℝ) (x : ι → ZMod 2) :
    0 < wordPosterior lam x :=
  Finset.prod_pos fun j _ ↦ bitPosterior_pos (lam j) (x j)

/-- The per-bit posterior probabilities of `0` and `1` sum to `1`. -/
theorem bitZeroProb_add_bitOneProb (l : ℝ) : bitZeroProb l + bitOneProb l = 1 := by
  rw [bitZeroProb_def, bitOneProb_def, ← add_div, add_comm]
  exact div_self (by positivity)

/-- The ratio of `bitZeroProb l` to `bitOneProb l` equals `Real.exp l`. -/
theorem bitZeroProb_div_bitOneProb (l : ℝ) : bitZeroProb l / bitOneProb l = Real.exp l := by
  rw [bitZeroProb_def, bitOneProb_def, div_div_div_cancel_right₀ (by positivity), div_one]

/-- The log-likelihood ratio of `bitZeroProb l` and `bitOneProb l` recovers `l`. -/
theorem log_bitZeroProb_div_bitOneProb (l : ℝ) :
    Real.log (bitZeroProb l / bitOneProb l) = l := by
  rw [bitZeroProb_div_bitOneProb, Real.log_exp]

/-- The difference between `bitZeroProb l` and `bitOneProb l` equals `Real.tanh (l / 2)`. -/
theorem bitZeroProb_sub_bitOneProb (l : ℝ) :
    bitZeroProb l - bitOneProb l = Real.tanh (l / 2) := by
  rw [bitZeroProb_def, bitOneProb_def, Real.tanh_eq]
  have hprod : Real.exp (l / 2) * Real.exp (-(l / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : Real.exp l = Real.exp (l / 2) * Real.exp (l / 2) := by
    rw [← Real.exp_add, add_halves]
  have hpos1 : 0 < 1 + Real.exp l := by positivity
  have hpos2 : 0 < Real.exp (l / 2) + Real.exp (-(l / 2)) := by positivity
  rw [div_sub_div_same, div_eq_div_iff hpos1.ne' hpos2.ne', hsq]
  linear_combination 2 * Real.exp (l / 2) * hprod

/-- Conditional probability `p(z | l)` of binary hard-decision noise `z : ZMod 2` given LLR
`l : ℝ`: `1 / (1 + e ^ (-|l|))` for `z = 0` and `e ^ (-|l|) / (1 + e ^ (-|l|))` for `z = 1`. -/
noncomputable def bitNoiseProb (l : ℝ) (z : ZMod 2) : ℝ :=
  if z = 0 then 1 / (1 + Real.exp (-|l|)) else Real.exp (-|l|) / (1 + Real.exp (-|l|))

/-- Blockwise conditional additive noise probability `∏ i, bitNoiseProb (lam i) (z i)`. -/
noncomputable def noiseProb [Fintype ι] (lam : ι → ℝ) (z : ι → ZMod 2) : ℝ :=
  ∏ i, bitNoiseProb (lam i) (z i)

/-- Definitional unfolding of `bitNoiseProb`. -/
theorem bitNoiseProb_def (l : ℝ) (z : ZMod 2) :
    bitNoiseProb l z =
      if z = 0 then 1 / (1 + Real.exp (-|l|)) else Real.exp (-|l|) / (1 + Real.exp (-|l|)) := by
  rfl

/-- Definitional unfolding of `noiseProb`. -/
theorem noiseProb_def [Fintype ι] (lam : ι → ℝ) (z : ι → ZMod 2) :
    noiseProb lam z = ∏ i, bitNoiseProb (lam i) (z i) := by
  rfl

@[simp, grind =]
theorem bitNoiseProb_zero (l : ℝ) : bitNoiseProb l 0 = 1 / (1 + Real.exp (-|l|)) := by
  rfl

@[simp, grind =]
theorem bitNoiseProb_one (l : ℝ) :
    bitNoiseProb l 1 = Real.exp (-|l|) / (1 + Real.exp (-|l|)) := by
  simp [bitNoiseProb_def]

/-- Every per-bit additive noise probability is strictly positive. -/
theorem bitNoiseProb_pos (l : ℝ) (z : ZMod 2) : 0 < bitNoiseProb l z := by
  rw [bitNoiseProb_def]
  split_ifs <;> positivity

/-- The per-bit noise probabilities for `z = 0` and `z = 1` sum to `1`. -/
theorem bitNoiseProb_zero_add_one (l : ℝ) : bitNoiseProb l 0 + bitNoiseProb l 1 = 1 := by
  rw [bitNoiseProb_zero, bitNoiseProb_one, ← add_div]
  exact div_self (by positivity)

/-- Difference `bitNoiseProb l 0 - bitNoiseProb l 1 = 1 - 2 * exp (-|l|) / (1 + exp (-|l|))`. -/
theorem bitNoiseProb_zero_sub_one (l : ℝ) :
    bitNoiseProb l 0 - bitNoiseProb l 1 =
      1 - 2 * Real.exp (-|l|) / (1 + Real.exp (-|l|)) := by
  rw [bitNoiseProb_zero, bitNoiseProb_one]
  have hpos : (1 + Real.exp (-|l|)) ≠ 0 := by positivity
  rw [div_sub_div_same, one_sub_div hpos]
  ring

/-- Difference `bitNoiseProb l 0 - bitNoiseProb l 1 = Real.tanh (|l| / 2)`. -/
theorem bitNoiseProb_zero_sub_one_eq_tanh (l : ℝ) :
    bitNoiseProb l 0 - bitNoiseProb l 1 = Real.tanh (|l| / 2) := by
  rw [← bitZeroProb_sub_bitOneProb |l|, bitZeroProb_def, bitOneProb_def, bitNoiseProb_zero,
    bitNoiseProb_one]
  have hprod : Real.exp |l| * Real.exp (-|l|) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos1 : 0 < 1 + Real.exp (-|l|) := by positivity
  have hpos2 : 0 < 1 + Real.exp |l| := by positivity
  rw [div_sub_div_same, div_sub_div_same, div_eq_div_iff hpos1.ne' hpos2.ne']
  linear_combination -2 * hprod

/-- For nonzero LLR `l`, `0 < bitNoiseProb l 0 - bitNoiseProb l 1`. -/
theorem bitNoiseProb_zero_sub_one_pos_of_ne_zero {l : ℝ} (hl : l ≠ 0) :
    0 < bitNoiseProb l 0 - bitNoiseProb l 1 := by
  rw [bitNoiseProb_zero_sub_one_eq_tanh]
  exact tanh_pos_iff.mpr (half_pos (abs_pos.mpr hl))

/-- The magnitude of `bitNoiseProb l 0 - bitNoiseProb l 1` is strictly less than `1`. -/
theorem abs_bitNoiseProb_zero_sub_one_lt_one (l : ℝ) :
    |bitNoiseProb l 0 - bitNoiseProb l 1| < 1 := by
  rw [bitNoiseProb_zero_sub_one_eq_tanh]
  exact Real.abs_tanh_lt_one (|l| / 2)

/-- Per-bit additive noise likelihood equals the bit posterior evaluated at
`hardDecisionBit l + z`. -/
theorem bitNoiseProb_eq_bitPosterior (l : ℝ) (z : ZMod 2) :
    bitNoiseProb l z = bitPosterior l (hardDecisionBit l + z) := by
  by_cases hl : l < 0
  · have habs : -|l| = l := by rw [abs_of_neg hl, neg_neg]
    have hhd : hardDecisionBit l = 1 := (hardDecisionBit_eq_one_iff l).mpr hl
    rcases zmod_two_cases z with rfl | rfl
    · rw [hhd, add_zero, bitPosterior_one, bitNoiseProb_zero, habs, bitOneProb_def]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hhd, h11, bitPosterior_zero, bitNoiseProb_one, habs, bitZeroProb_def]
  · have hnonneg : 0 ≤ l := not_lt.mp hl
    have habs : -|l| = -l := by rw [abs_of_nonneg hnonneg]
    have hhd : hardDecisionBit l = 0 := (hardDecisionBit_eq_zero_iff l).mpr hnonneg
    have hprod : Real.exp l * Real.exp (-l) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos1 : (1 + Real.exp (-l)) ≠ 0 := by positivity
    have hpos2 : (1 + Real.exp l) ≠ 0 := by positivity
    rcases zmod_two_cases z with rfl | rfl
    · rw [hhd, add_zero, bitPosterior_zero, bitNoiseProb_zero, habs, bitZeroProb_def,
        div_eq_div_iff hpos1 hpos2]
      linear_combination -hprod
    · rw [hhd, zero_add, bitPosterior_one, bitNoiseProb_one, habs, bitOneProb_def,
        div_eq_div_iff hpos1 hpos2]
      linear_combination hprod

/-- Every blockwise noise word has strictly positive probability. -/
theorem noiseProb_pos [Fintype ι] (lam : ι → ℝ) (z : ι → ZMod 2) : 0 < noiseProb lam z :=
  Finset.prod_pos fun i _ ↦ bitNoiseProb_pos (lam i) (z i)

/-- Blockwise noise probability equals the product of per-bit posteriors at
`hardDecision lam i + z i`. -/
theorem noiseProb_eq_prod_bitPosterior [Fintype ι] (lam : ι → ℝ) (z : ι → ZMod 2) :
    noiseProb lam z = ∏ i, bitPosterior (lam i) (hardDecision lam i + z i) := by
  rw [noiseProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ bitNoiseProb_eq_bitPosterior (lam i) (z i)

/-- Blockwise noise probability of `z` equals the uncoded word posterior at
`hardDecision lam + z`. -/
theorem noiseProb_eq_wordPosterior_hardDecision_add [Fintype ι] (lam : ι → ℝ)
    (z : ι → ZMod 2) :
    noiseProb lam z = wordPosterior lam (hardDecision lam + z) :=
  noiseProb_eq_prod_bitPosterior lam z

/-- Blockwise noise probability of `z` factors as `noiseProb lam 0 * exp (- ∑_{z_i ≠ 0} |lam i|)`.
-/
theorem noiseProb_eq_zero_mul_exp [Fintype ι] (lam : ι → ℝ) (z : ι → ZMod 2) :
    noiseProb lam z =
      noiseProb lam 0 * Real.exp (- ∑ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), |lam i|) := by
  classical
  have hbit : ∀ i : ι,
      bitNoiseProb (lam i) (z i) =
        bitNoiseProb (lam i) 0 * (if z i ≠ 0 then Real.exp (-|lam i|) else 1) := by
    intro i
    rcases zmod_two_cases (z i) with hz | hz
    · rw [hz]
      simp
    · rw [hz]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, bitNoiseProb_one,
        bitNoiseProb_zero]
      ring
  calc
    noiseProb lam z
      = ∏ i, (bitNoiseProb (lam i) 0 * (if z i ≠ 0 then Real.exp (-|lam i|) else 1)) := by
          rw [noiseProb_def]
          exact Finset.prod_congr rfl fun i _ ↦ hbit i
    _ = (∏ i, bitNoiseProb (lam i) 0) *
          ∏ i, (if z i ≠ 0 then Real.exp (-|lam i|) else 1) :=
          Finset.prod_mul_distrib
    _ = noiseProb lam 0 *
          ∏ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), Real.exp (-|lam i|) := by
          rw [← Finset.prod_filter]
          simp [noiseProb_def]
    _ = noiseProb lam 0 *
          Real.exp (- ∑ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), |lam i|) := by
          rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

/-- Blockwise noise probabilities sum to `1` over all `z : ι → ZMod 2`. -/
theorem sum_noiseProb_univ [Fintype ι] [Fintype (ι → ZMod 2)] (lam : ι → ℝ) :
    ∑ z : ι → ZMod 2, noiseProb lam z = 1 := by
  classical
  have hpi :
      ∑ z : ι → ZMod 2, noiseProb lam z =
        ∑ z ∈ @Finset.univ (ι → ZMod 2) Pi.instFintype,
          ∏ i, bitNoiseProb (lam i) (z i) :=
    Finset.sum_congr (by ext z; simp) fun z _ ↦ noiseProb_def lam z
  rw [hpi, ← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [sum_zmod_two, bitNoiseProb_zero_add_one]

/-- The sum of blockwise noise probabilities over any finite subset `Q` is at most `1`. -/
theorem sum_noiseProb_le_one [Fintype ι] (lam : ι → ℝ) (Q : Finset (ι → ZMod 2)) :
    ∑ z ∈ Q, noiseProb lam z ≤ 1 := by
  classical
  rw [← sum_noiseProb_univ lam]
  exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ (noiseProb_pos lam z).le

/-- The sum of blockwise noise probabilities over a proper subset `Q ≠ univ` is strictly less
than `1`. -/
theorem sum_noiseProb_lt_one_of_ne_univ [Fintype ι] [Fintype (ι → ZMod 2)] (lam : ι → ℝ)
    {Q : Finset (ι → ZMod 2)} (hQ : Q ≠ Finset.univ) :
    ∑ z ∈ Q, noiseProb lam z < 1 := by
  classical
  rw [← sum_noiseProb_univ lam]
  have hsub : Q ⊂ Finset.univ := ssubset_univ_iff.mpr hQ
  obtain ⟨z₀, hz₀_univ, hz₀_not_mem⟩ := Finset.exists_of_ssubset hsub
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ Q) hz₀_univ hz₀_not_mem
    (noiseProb_pos lam z₀) fun z _ _ ↦ (noiseProb_pos lam z).le

end BitPosteriors

/-! ### 2. Word parity, single-parity-check codes, and Gallager's parity identity -/

section ParityAndGallager

/-- The coordinate parity `∑ i, v i` in `ZMod 2` of a binary word `v : ι → ZMod 2`. -/
def wordParity [Fintype ι] (v : ι → ZMod 2) : ZMod 2 :=
  ∑ i, v i

/-- The parity `wordParity (hardDecision lam)` of the hard-decision demodulated word. -/
noncomputable def demodParity [Fintype ι] (lam : ι → ℝ) : ZMod 2 :=
  wordParity (hardDecision lam)

/-- Definitional unfolding of `wordParity`. -/
theorem wordParity_def [Fintype ι] (v : ι → ZMod 2) : wordParity v = ∑ i, v i := by
  rfl

/-- Definitional unfolding of `demodParity`. -/
theorem demodParity_def [Fintype ι] (lam : ι → ℝ) :
    demodParity lam = wordParity (hardDecision lam) := by
  rfl

@[simp, grind =]
theorem wordParity_zero [Fintype ι] : wordParity (0 : ι → ZMod 2) = 0 := by
  simp [wordParity_def]

/-- Word parity is additive on `ι → ZMod 2`. -/
theorem wordParity_add [Fintype ι] (u v : ι → ZMod 2) :
    wordParity (u + v) = wordParity u + wordParity v := by
  simp [wordParity_def, Finset.sum_add_distrib]

/-- Word parity equals Hamming weight cast to `ZMod 2`. -/
theorem wordParity_eq_hammingNorm_cast [Fintype ι] (v : ι → ZMod 2) :
    wordParity v = (hammingNorm v : ZMod 2) := by
  rw [← TauCeti.dotProduct_one_eq_hammingNorm v]
  simp [wordParity_def, dotProduct]

/-- A binary word has parity `0` iff its Hamming weight is even. -/
theorem wordParity_eq_zero_iff_even_hammingNorm [Fintype ι] (v : ι → ZMod 2) :
    wordParity v = 0 ↔ Even (hammingNorm v) := by
  rw [wordParity_eq_hammingNorm_cast, ZMod.natCast_eq_zero_iff_even]

/-- A binary word has parity `1` iff its Hamming weight is odd. -/
theorem wordParity_eq_one_iff_odd_hammingNorm [Fintype ι] (v : ι → ZMod 2) :
    wordParity v = 1 ↔ Odd (hammingNorm v) := by
  rw [zmod_two_eq_one_iff_ne_zero, ne_eq, wordParity_eq_zero_iff_even_hammingNorm,
    Nat.not_even_iff_odd]

/-- For any codeword `x` of an even binary code `C` and any noise word `N`, the parity of
`x + N` equals the parity of `N`. -/
theorem wordParity_eq_of_mem_isEven [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsEven C) {x : ι → ZMod 2} (hx : x ∈ C) (N : ι → ZMod 2) :
    wordParity (x + N) = wordParity N := by
  have hx_even : Even (hammingNorm x) := BinaryCode.isEven_iff.mp hC x hx
  rw [wordParity_add, (wordParity_eq_zero_iff_even_hammingNorm x).mpr hx_even, zero_add]

/-- For a codeword `x` of an even binary code `C`, noise `N` has even weight iff
`wordParity (x + N) = 0`. -/
theorem even_hammingNorm_noise_iff_of_mem_isEven [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsEven C) {x : ι → ZMod 2} (hx : x ∈ C) (N : ι → ZMod 2) :
    Even (hammingNorm N) ↔ wordParity (x + N) = 0 := by
  rw [wordParity_eq_of_mem_isEven hC hx N, wordParity_eq_zero_iff_even_hammingNorm]

/-- For a codeword `x` of an even binary code `C`, noise `N` has odd weight iff
`wordParity (x + N) = 1`. -/
theorem odd_hammingNorm_noise_iff_of_mem_isEven [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsEven C) {x : ι → ZMod 2} (hx : x ∈ C) (N : ι → ZMod 2) :
    Odd (hammingNorm N) ↔ wordParity (x + N) = 1 := by
  rw [wordParity_eq_of_mem_isEven hC hx N, wordParity_eq_one_iff_odd_hammingNorm]

/-- Every binary single-parity-check code is even. -/
theorem isEven_singleParityCheckCode [Fintype ι] :
    BinaryCode.IsEven (singleParityCheckCode (ZMod 2) ι) :=
  BinaryCode.isEven_iff_le_singleParityCheckCode.mpr le_rfl

/-- Membership in `singleParityCheckCode (ZMod 2) ι` is equivalent to `wordParity v = 0`. -/
theorem mem_singleParityCheckCode_iff_wordParity_eq_zero [Fintype ι] (v : ι → ZMod 2) :
    v ∈ singleParityCheckCode (ZMod 2) ι ↔ wordParity v = 0 :=
  mem_singleParityCheckCode (ZMod 2) ι

/-- Adding noise `z` to `hardDecision lam` yields an SPC codeword iff
`wordParity z = demodParity lam`. -/
theorem hardDecision_add_mem_singleParityCheckCode_iff [Fintype ι] (lam : ι → ℝ)
    (z : ι → ZMod 2) :
    hardDecision lam + z ∈ singleParityCheckCode (ZMod 2) ι ↔
      wordParity z = demodParity lam := by
  rw [mem_singleParityCheckCode_iff_wordParity_eq_zero, wordParity_add, demodParity_def]
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ b = a) (wordParity (hardDecision lam))
    (wordParity z)

/-- The dimension of `singleParityCheckCode F ι` over a field `F` is `Fintype.card ι - 1`. -/
theorem finrank_singleParityCheckCode {F : Type*} [Field F] [Fintype ι] :
    Module.finrank F (singleParityCheckCode F ι) = Fintype.card ι - 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    rw [singleParityCheckCode_eq_top_of_isEmpty, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_eq_zero]
  | inr hι =>
    let i₀ : ι := Classical.arbitrary ι
    let sumMap : (ι → F) →ₗ[F] F := ∑ i : ι, LinearMap.proj i
    have hker : LinearMap.ker sumMap = singleParityCheckCode F ι := by
      ext x
      simp [sumMap, mem_singleParityCheckCode]
    have hrange : LinearMap.range sumMap = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨Pi.single i₀ c, ?_⟩
      simp [sumMap]
    have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hker] at hrk
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega

/-- Over a nonempty finite coordinate type `ι`, the number of binary words of a prescribed parity
`rho : ZMod 2` equals `2 ^ (Fintype.card ι - 1)`. -/
theorem card_filter_wordParity_eq [Fintype ι] [Fintype (ι → ZMod 2)] [Nonempty ι]
    (rho : ZMod 2) :
    (Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = rho)).card =
      2 ^ (Fintype.card ι - 1) := by
  classical
  have hzero :
      (Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0)).card =
        2 ^ (Fintype.card ι - 1) := by
    let e : { z : ι → ZMod 2 // wordParity z = 0 } ≃ singleParityCheckCode (ZMod 2) ι :=
      { toFun := fun z ↦ ⟨z.1, (mem_singleParityCheckCode_iff_wordParity_eq_zero z.1).mpr z.2⟩
        invFun := fun z ↦ ⟨z.1, (mem_singleParityCheckCode_iff_wordParity_eq_zero z.1).mp z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hnat :
        Nat.card { z : ι → ZMod 2 // wordParity z = 0 } = 2 ^ (Fintype.card ι - 1) := by
      rw [Nat.card_congr e, natCard_singleParityCheckCode, Nat.card_zmod]
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
  rcases zmod_two_cases rho with rfl | rfl
  · exact hzero
  · let i₀ : ι := Classical.arbitrary ι
    let e₀ : ι → ZMod 2 := fun i ↦ if i = i₀ then 1 else 0
    have he₀ : wordParity e₀ = 1 := by simp [wordParity_def, e₀]
    rw [← hzero]
    refine Finset.card_bij (fun z _ ↦ z + e₀) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [wordParity_add, hz.2, he₀]
      decide
    · intro z₁ _ z₂ _ h
      exact add_right_cancel h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z + e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [wordParity_add, hz.2, he₀]
        decide
      · ext i
        change (z i + e₀ i) + e₀ i = z i
        rw [add_assoc, zmod_two_add_self, add_zero]

/-- Gallager's formula `evenNoiseProb lam = (1 + ∏ i, (1 - 2*exp(-|λ_i|)/(1+exp(-|λ_i|)))) / 2`
for the probability that an additive binary noise vector has even Hamming weight. -/
noncomputable def evenNoiseProb [Fintype ι] (lam : ι → ℝ) : ℝ :=
  (1 + ∏ i, (1 - 2 * Real.exp (-|lam i|) / (1 + Real.exp (-|lam i|)))) / 2

/-- The parity-matched total noise probability: `evenNoiseProb lam` when `demodParity lam = 0`
and `1 - evenNoiseProb lam` when `demodParity lam = 1`. -/
noncomputable def parityNoiseProb [Fintype ι] (lam : ι → ℝ) : ℝ :=
  if demodParity lam = 0 then evenNoiseProb lam else 1 - evenNoiseProb lam

/-- Definitional unfolding of `evenNoiseProb`. -/
theorem evenNoiseProb_def [Fintype ι] (lam : ι → ℝ) :
    evenNoiseProb lam =
      (1 + ∏ i, (1 - 2 * Real.exp (-|lam i|) / (1 + Real.exp (-|lam i|)))) / 2 := by
  rfl

/-- Definitional unfolding of `parityNoiseProb`. -/
theorem parityNoiseProb_def [Fintype ι] (lam : ι → ℝ) :
    parityNoiseProb lam =
      if demodParity lam = 0 then evenNoiseProb lam else 1 - evenNoiseProb lam := by
  rfl

/-- Hyperbolic-tangent product form of `evenNoiseProb`:
`evenNoiseProb lam = (1 + ∏ i, Real.tanh (|lam i| / 2)) / 2`. -/
theorem evenNoiseProb_eq_tanh [Fintype ι] (lam : ι → ℝ) :
    evenNoiseProb lam = (1 + ∏ i, Real.tanh (|lam i| / 2)) / 2 := by
  rw [evenNoiseProb_def]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← bitNoiseProb_zero_sub_one, bitNoiseProb_zero_sub_one_eq_tanh]

private lemma filter_wordParity_not_zero [Fintype ι] [Fintype (ι → ZMod 2)] :
    Finset.univ.filter (fun z : ι → ZMod 2 ↦ ¬ wordParity z = 0) =
      Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1) := by
  ext z
  simp [zmod_two_eq_one_iff_ne_zero]

/-- The signed parity sum of blockwise noise probabilities factors as
`∏ i, (1 - 2 * exp (-|lam i|) / (1 + exp (-|lam i|)))`. -/
theorem sum_signed_noiseProb [Fintype ι] [Fintype (ι → ZMod 2)] (lam : ι → ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0), noiseProb lam z) -
      (∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1), noiseProb lam z) =
      ∏ i, (1 - 2 * Real.exp (-|lam i|) / (1 + Real.exp (-|lam i|))) := by
  classical
  have hsplit :
      (∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0), noiseProb lam z) -
        (∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1), noiseProb lam z) =
      ∑ z : ι → ZMod 2, paritySign (wordParity z) * noiseProb lam z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : ι → ZMod 2 ↦ wordParity z = 0),
      filter_wordParity_not_zero]
    have h0 :
        ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0),
            paritySign (wordParity z) * noiseProb lam z =
          ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0), noiseProb lam z := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [(Finset.mem_filter.mp hz).2, paritySign_zero, one_mul]
    have h1 :
        ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1),
            paritySign (wordParity z) * noiseProb lam z =
          - ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1), noiseProb lam z := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [(Finset.mem_filter.mp hz).2, paritySign_one, neg_one_mul]
    rw [h0, h1, sub_eq_add_neg]
  rw [hsplit]
  calc
    ∑ z : ι → ZMod 2, paritySign (wordParity z) * noiseProb lam z
      = ∑ z ∈ @Finset.univ (ι → ZMod 2) Pi.instFintype,
          ∏ i, (paritySign (z i) * bitNoiseProb (lam i) (z i)) := by
          refine Finset.sum_congr (by ext z; simp) fun z _ ↦ ?_
          rw [wordParity_def, paritySign_sum, noiseProb_def, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : ZMod 2, paritySign b * bitNoiseProb (lam i) b := by
          exact (Fintype.prod_sum
            (fun i (b : ZMod 2) ↦ paritySign b * bitNoiseProb (lam i) b)).symm
    _ = ∏ i, (1 - 2 * Real.exp (-|lam i|) / (1 + Real.exp (-|lam i|))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [sum_zmod_two, paritySign_zero, paritySign_one, one_mul, neg_one_mul,
            ← sub_eq_add_neg, bitNoiseProb_zero_sub_one]

private lemma sum_noiseProb_even_add_odd [Fintype ι] [Fintype (ι → ZMod 2)] (lam : ι → ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0), noiseProb lam z) +
      (∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1), noiseProb lam z) = 1 := by
  rw [← filter_wordParity_not_zero,
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : ι → ZMod 2 ↦ wordParity z = 0),
    sum_noiseProb_univ]

/-- The total noise probability of all even-parity words equals `evenNoiseProb lam`. -/
theorem sum_noiseProb_wordParity_eq_zero [Fintype ι] [Fintype (ι → ZMod 2)] (lam : ι → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0), noiseProb lam z =
      evenNoiseProb lam := by
  have hsum := sum_noiseProb_even_add_odd lam
  have hdiff := sum_signed_noiseProb lam
  rw [evenNoiseProb_def]
  linarith

/-- The total noise probability of all odd-parity words equals `1 - evenNoiseProb lam`. -/
theorem sum_noiseProb_wordParity_eq_one [Fintype ι] [Fintype (ι → ZMod 2)] (lam : ι → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1), noiseProb lam z =
      1 - evenNoiseProb lam := by
  have hsum := sum_noiseProb_even_add_odd lam
  have heven := sum_noiseProb_wordParity_eq_zero lam
  linarith

/-- The total probability of all noise words matching `demodParity lam` equals
`parityNoiseProb lam`. -/
theorem sum_noiseProb_wordParity_eq_demodParity [Fintype ι] [Fintype (ι → ZMod 2)]
    (lam : ι → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = demodParity lam),
        noiseProb lam z =
      parityNoiseProb lam := by
  rw [parityNoiseProb_def]
  rcases zmod_two_cases (demodParity lam) with h | h
  · rw [h]
    simp [sum_noiseProb_wordParity_eq_zero]
  · rw [h]
    simp [sum_noiseProb_wordParity_eq_one]

/-- Gallager's even-noise probability `evenNoiseProb lam` is strictly positive. -/
theorem evenNoiseProb_pos [Fintype ι] (lam : ι → ℝ) : 0 < evenNoiseProb lam := by
  classical
  rw [← sum_noiseProb_wordParity_eq_zero]
  have hmem :
      (0 : ι → ZMod 2) ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 0) := by
    simp
  exact Finset.sum_pos' (fun z _ ↦ (noiseProb_pos lam z).le) ⟨0, hmem, noiseProb_pos lam 0⟩

/-- On a nonempty block index type `ι`, `evenNoiseProb lam < 1`. -/
theorem evenNoiseProb_lt_one [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    evenNoiseProb lam < 1 := by
  classical
  have hodd_pos :
      0 < ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1), noiseProb lam z := by
    let i₀ : ι := Classical.arbitrary ι
    let z₁ : ι → ZMod 2 := fun i ↦ if i = i₀ then 1 else 0
    have hz₁ :
        z₁ ∈ Finset.univ.filter (fun z : ι → ZMod 2 ↦ wordParity z = 1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [z₁, wordParity_def]⟩
    exact Finset.sum_pos' (fun z _ ↦ (noiseProb_pos lam z).le) ⟨z₁, hz₁, noiseProb_pos lam z₁⟩
  rw [sum_noiseProb_wordParity_eq_one] at hodd_pos
  linarith

/-- On a nonempty block index type `ι`, `0 < parityNoiseProb lam`. -/
theorem parityNoiseProb_pos [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    0 < parityNoiseProb lam := by
  rw [parityNoiseProb_def]
  split_ifs
  · exact evenNoiseProb_pos lam
  · linarith [evenNoiseProb_lt_one lam]

/-- On a nonempty block index type `ι`, `parityNoiseProb lam < 1`. -/
theorem parityNoiseProb_lt_one [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    parityNoiseProb lam < 1 := by
  rw [parityNoiseProb_def]
  split_ifs
  · exact evenNoiseProb_lt_one lam
  · linarith [evenNoiseProb_pos lam]

end ParityAndGallager

/-! ### 3. Gallager SPA, min-sum bounds, codebook SPC equivalence, and Tanner BP bridge -/

section SumProductAndMinSum

variable [Fintype ι]

/-- Leave-one-out hyperbolic-tangent product `∏_{j ≠ i} tanh(λ_j / 2)` for an SPC check node. -/
noncomputable def spcTanhProd (lam : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact ∏ j ∈ Finset.univ.erase i, Real.tanh (lam j / 2)

/-- Explicit `Finset.erase` formula for `spcTanhProd` under any `[DecidableEq ι]`. -/
theorem spcTanhProd_eq [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    spcTanhProd lam i = ∏ j ∈ Finset.univ.erase i, Real.tanh (lam j / 2) := by
  rw [spcTanhProd]
  congr!

/-- Definitional unfolding of `spcTanhProd`. -/
theorem spcTanhProd_def [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    spcTanhProd lam i = ∏ j ∈ Finset.univ.erase i, Real.tanh (lam j / 2) :=
  spcTanhProd_eq lam i

/-- Gallager's exact SPA extrinsic LLR `2 * artanh(spcTanhProd lam i)` for bit `i`. -/
noncomputable def spcExtrinsic (lam : ι → ℝ) (i : ι) : ℝ :=
  2 * Real.artanh (spcTanhProd lam i)

/-- Definitional unfolding of `spcExtrinsic`. -/
theorem spcExtrinsic_def (lam : ι → ℝ) (i : ι) :
    spcExtrinsic lam i = 2 * Real.artanh (spcTanhProd lam i) := by
  rfl

/-- Gallager's exact SPA a posteriori LLR `lam i + spcExtrinsic lam i` for bit `i`. -/
noncomputable def spcAPP (lam : ι → ℝ) (i : ι) : ℝ :=
  lam i + spcExtrinsic lam i

/-- Definitional unfolding of `spcAPP`. -/
theorem spcAPP_def (lam : ι → ℝ) (i : ι) :
    spcAPP lam i = lam i + spcExtrinsic lam i := by
  rfl

/-- The leave-one-out hyperbolic-tangent product satisfies `|spcTanhProd lam i| ≤ 1`. -/
theorem abs_spcTanhProd_le_one (lam : ι → ℝ) (i : ι) : |spcTanhProd lam i| ≤ 1 := by
  classical
  rw [spcTanhProd_eq, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ (Real.abs_tanh_lt_one _).le)

private lemma abs_spcTanhProd_le_abs_tanh_half (lam : ι → ℝ) {i j : ι} (hji : j ≠ i) :
    |spcTanhProd lam i| ≤ |Real.tanh (lam j / 2)| := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  rw [spcTanhProd_eq, Finset.abs_prod, ← Finset.mul_prod_erase _ _ hj]
  have hrest :
      ∏ k ∈ (Finset.univ.erase i).erase j, |Real.tanh (lam k / 2)| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ (Real.abs_tanh_lt_one _).le)
  exact (mul_le_mul_of_nonneg_left hrest (abs_nonneg _)).trans (by rw [mul_one])

/-- When `ι` has at least two elements, `|spcTanhProd lam i| < 1`. -/
theorem abs_spcTanhProd_lt_one [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    |spcTanhProd lam i| < 1 := by
  obtain ⟨j, hji⟩ := exists_ne i
  exact (abs_spcTanhProd_le_abs_tanh_half lam hji).trans_lt (Real.abs_tanh_lt_one _)

/-- When `ι` is nontrivial, `spcTanhProd lam i ∈ Set.Ioo (-1) 1`. -/
theorem spcTanhProd_mem_Ioo [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    spcTanhProd lam i ∈ Set.Ioo (-1) 1 :=
  abs_lt.mp (abs_spcTanhProd_lt_one lam i)

/-- When `ι` is nontrivial, `0 < 1 - spcTanhProd lam i`. -/
theorem one_sub_spcTanhProd_pos [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    0 < 1 - spcTanhProd lam i :=
  sub_pos.mpr (spcTanhProd_mem_Ioo lam i).2

/-- When `ι` is nontrivial, `0 < 1 + spcTanhProd lam i`. -/
theorem one_add_spcTanhProd_pos [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    0 < 1 + spcTanhProd lam i := by
  linarith [(spcTanhProd_mem_Ioo lam i).1]

/-- Log-ratio representation `spcExtrinsic lam i = log((1 + P) / (1 - P))`. -/
theorem spcExtrinsic_eq_log [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    spcExtrinsic lam i =
      Real.log ((1 + spcTanhProd lam i) / (1 - spcTanhProd lam i)) := by
  have hmem : spcTanhProd lam i ∈ Set.Icc (-1) 1 :=
    Set.Ioo_subset_Icc_self (spcTanhProd_mem_Ioo lam i)
  rw [spcExtrinsic_def, Real.artanh_eq_half_log hmem]
  ring

/-- Exponential of `spcExtrinsic lam i` as `(1 + spcTanhProd lam i) / (1 - spcTanhProd lam i)`. -/
theorem exp_spcExtrinsic [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    Real.exp (spcExtrinsic lam i) =
      (1 + spcTanhProd lam i) / (1 - spcTanhProd lam i) := by
  rw [spcExtrinsic_eq_log,
    Real.exp_log (div_pos (one_add_spcTanhProd_pos lam i) (one_sub_spcTanhProd_pos lam i))]

/-- Exponential of `spcAPP lam i`. -/
theorem exp_spcAPP [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    Real.exp (spcAPP lam i) =
      Real.exp (lam i) * ((1 + spcTanhProd lam i) / (1 - spcTanhProd lam i)) := by
  rw [spcAPP_def, Real.exp_add, exp_spcExtrinsic]

/-- Applying `tanh(· / 2)` to `spcExtrinsic lam i` recovers `spcTanhProd lam i`. -/
theorem tanh_half_spcExtrinsic [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    Real.tanh (spcExtrinsic lam i / 2) = spcTanhProd lam i := by
  rw [spcExtrinsic_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.tanh_artanh (spcTanhProd_mem_Ioo lam i)]

/-- If any other coordinate `j ≠ i` has `lam j = 0`, then `spcExtrinsic lam i = 0`. -/
theorem spcExtrinsic_eq_zero_of_exists_zero (lam : ι → ℝ) (i : ι) {j : ι} (hji : j ≠ i)
    (hj : lam j = 0) : spcExtrinsic lam i = 0 := by
  classical
  have hprod : spcTanhProd lam i = 0 := by
    rw [spcTanhProd_eq]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp [hj])
  rw [spcExtrinsic_def, hprod, Real.artanh_zero, mul_zero]

/-- Codebook-centric SPC likelihood sum over parity-matched noise words yielding bit `b` at `i`. -/
noncomputable def spcBitLikelihood (lam : ι → ℝ) (i : ι) (b : ZMod 2) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter
    (fun z : ι → ZMod 2 ↦ hardDecision lam i + z i = b ∧ wordParity z = demodParity lam),
    noiseProb lam z

/-- Definitional unfolding of `spcBitLikelihood`. -/
theorem spcBitLikelihood_def [Fintype (ι → ZMod 2)] (lam : ι → ℝ) (i : ι) (b : ZMod 2) :
    spcBitLikelihood lam i b =
      ∑ z ∈ Finset.univ.filter
        (fun z : ι → ZMod 2 ↦ hardDecision lam i + z i = b ∧ wordParity z = demodParity lam),
        noiseProb lam z := by
  rw [spcBitLikelihood]
  exact Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl

/-- Finset of SPC codewords in `singleParityCheckCode (ZMod 2) ι` with coordinate `i` equal to
`b`. -/
noncomputable def spcCodewordsWithBit (i : ι) (b : ZMod 2) : Finset (ι → ZMod 2) := by
  classical
  exact Finset.univ.filter
    (fun x : ι → ZMod 2 ↦ x i = b ∧ x ∈ singleParityCheckCode (ZMod 2) ι)

@[simp, grind =]
theorem mem_spcCodewordsWithBit {i : ι} {b : ZMod 2} {x : ι → ZMod 2} :
    x ∈ spcCodewordsWithBit i b ↔
      x i = b ∧ x ∈ singleParityCheckCode (ZMod 2) ι := by
  classical
  rw [spcCodewordsWithBit]
  simp

/-- Codebook-centric a posteriori LLR `log(spcBitLikelihood lam i 0 / spcBitLikelihood lam i 1)`.
-/
noncomputable def spcCodebookAPP (lam : ι → ℝ) (i : ι) : ℝ :=
  Real.log (spcBitLikelihood lam i 0 / spcBitLikelihood lam i 1)

/-- Definitional unfolding of `spcCodebookAPP`. -/
theorem spcCodebookAPP_def (lam : ι → ℝ) (i : ι) :
    spcCodebookAPP lam i = Real.log (spcBitLikelihood lam i 0 / spcBitLikelihood lam i 1) := by
  rfl

/-- Reindexing by `x = hardDecision lam + z` expresses `spcBitLikelihood` as a sum over parity-zero
words with `x i = b`. -/
theorem spcBitLikelihood_eq_sum_wordPosterior [Fintype (ι → ZMod 2)] (lam : ι → ℝ) (i : ι)
    (b : ZMod 2) :
    spcBitLikelihood lam i b =
      ∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b ∧ wordParity x = 0),
        wordPosterior lam x := by
  rw [spcBitLikelihood_def]
  refine Finset.sum_bij (fun z _ ↦ hardDecision lam + z) ?_ ?_ ?_ ?_
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hbit, hpar⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hbit, ?_⟩
    rw [← mem_singleParityCheckCode_iff_wordParity_eq_zero,
      hardDecision_add_mem_singleParityCheckCode_iff]
    exact hpar
  · intro z₁ _ z₂ _ h
    exact add_left_cancel h
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hbit, hpar⟩
    refine ⟨hardDecision lam + x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      have hadd : hardDecision lam + (hardDecision lam + x) = x := by
        ext j
        exact zmod_two_add_cancel_left (hardDecision lam j) (x j)
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change hardDecision lam i + (hardDecision lam i + x i) = b
        rw [zmod_two_add_cancel_left, hbit]
      · rw [← hardDecision_add_mem_singleParityCheckCode_iff, hadd,
          mem_singleParityCheckCode_iff_wordParity_eq_zero]
        exact hpar
    · ext j
      exact zmod_two_add_cancel_left (hardDecision lam j) (x j)
  · intro z _
    exact noiseProb_eq_wordPosterior_hardDecision_add lam z

/-- Codebook-sum characterization of `spcBitLikelihood lam i b` over `spcCodewordsWithBit i b`. -/
theorem spcBitLikelihood_eq_sum_codewords (lam : ι → ℝ) (i : ι) (b : ZMod 2) :
    spcBitLikelihood lam i b =
      ∑ x ∈ spcCodewordsWithBit i b, wordPosterior lam x := by
  classical
  rw [spcBitLikelihood_eq_sum_wordPosterior]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  rw [Finset.mem_filter, mem_spcCodewordsWithBit, mem_singleParityCheckCode_iff_wordParity_eq_zero]
  simp

private lemma sum_filter_coord_prod [Fintype (ι → ZMod 2)] (i : ι) (b : ZMod 2)
    (f : ι → ZMod 2 → ℝ) (P : ℝ)
    (hP : ∀ [DecidableEq ι], ∏ j ∈ Finset.univ.erase i, (f j 0 + f j 1) = P) :
    (∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b), ∏ j, f j (x j)) =
      f i b * P := by
  classical
  let f' : ι → ZMod 2 → ℝ :=
    fun j c ↦ if j = i then (if c = b then f i b else 0) else f j c
  have hpoint : ∀ x : ι → ZMod 2,
      (if x i = b then ∏ j, f j (x j) else 0) = ∏ j, f' j (x j) := by
    intro x
    by_cases hx : x i = b
    · simp only [hx, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [f']
      split_ifs with hji hcb
      · subst hji
        rw [hx]
      · subst hji
        exact (hcb hx).elim
      · rfl
    · simp only [hx, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f', hx]
  have hsum_univ :
      (∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b), ∏ j, f j (x j)) =
        ∑ x ∈ @Finset.univ (ι → ZMod 2) Pi.instFintype, ∏ j, f' j (x j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp) fun x _ ↦ hpoint x
  rw [hsum_univ, ← Fintype.prod_sum,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← hP]
  congr 1
  · rw [sum_zmod_two]
    dsimp [f']
    rcases zmod_two_cases b with rfl | rfl <;> simp
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [sum_zmod_two]
    dsimp [f']
    simp [hji]

private lemma sum_wordPosterior_coord [Fintype (ι → ZMod 2)] (lam : ι → ℝ) (i : ι) (b : ZMod 2) :
    (∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b), wordPosterior lam x) =
      bitPosterior (lam i) b := by
  simp_rw [wordPosterior_def]
  rw [sum_filter_coord_prod i b (fun j c ↦ bitPosterior (lam j) c) 1]
  · exact mul_one _
  · intro _
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [bitPosterior_zero, bitPosterior_one, bitZeroProb_add_bitOneProb]

private lemma sum_signed_wordPosterior_coord [Fintype (ι → ZMod 2)] (lam : ι → ℝ) (i : ι)
    (b : ZMod 2) :
    (∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b),
        paritySign (wordParity x) * wordPosterior lam x) =
      paritySign b * bitPosterior (lam i) b * spcTanhProd lam i := by
  have hrewrite :
      (∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b),
          paritySign (wordParity x) * wordPosterior lam x) =
        ∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b),
          ∏ j, (paritySign (x j) * bitPosterior (lam j) (x j)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [wordParity_def, paritySign_sum, wordPosterior_def, ← Finset.prod_mul_distrib]
  rw [hrewrite,
    sum_filter_coord_prod i b (fun j c ↦ paritySign c * bitPosterior (lam j) c)
      (spcTanhProd lam i)]
  intro _
  rw [spcTanhProd_eq]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [paritySign_zero, paritySign_one, one_mul, neg_one_mul, bitPosterior_zero,
    bitPosterior_one, ← sub_eq_add_neg, bitZeroProb_sub_bitOneProb]

private lemma spcBitLikelihood_eq_formula (lam : ι → ℝ) (i : ι) (b : ZMod 2) :
    spcBitLikelihood lam i b =
      bitPosterior (lam i) b * ((1 + paritySign b * spcTanhProd lam i) / 2) := by
  classical
  let s : Finset (ι → ZMod 2) := Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b)
  let s0 : Finset (ι → ZMod 2) :=
    Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b ∧ wordParity x = 0)
  let s1 : Finset (ι → ZMod 2) :=
    Finset.univ.filter (fun x : ι → ZMod 2 ↦ x i = b ∧ wordParity x = 1)
  have hs0 : s.filter (fun x : ι → ZMod 2 ↦ wordParity x = 0) = s0 := by
    ext x
    simp [s, s0]
  have hs1 : s.filter (fun x : ι → ZMod 2 ↦ ¬ wordParity x = 0) = s1 := by
    ext x
    simp [s, s1, zmod_two_eq_one_iff_ne_zero]
  have hsum :
      (∑ x ∈ s0, wordPosterior lam x) + (∑ x ∈ s1, wordPosterior lam x) =
        bitPosterior (lam i) b := by
    rw [← hs0, ← hs1, Finset.sum_filter_add_sum_filter_not, sum_wordPosterior_coord]
  have hdiff :
      (∑ x ∈ s0, wordPosterior lam x) - (∑ x ∈ s1, wordPosterior lam x) =
        paritySign b * bitPosterior (lam i) b * spcTanhProd lam i := by
    rw [← sum_signed_wordPosterior_coord lam i b]
    change (∑ x ∈ s0, wordPosterior lam x) - (∑ x ∈ s1, wordPosterior lam x) =
      ∑ x ∈ s, paritySign (wordParity x) * wordPosterior lam x
    rw [← Finset.sum_filter_add_sum_filter_not s (fun x : ι → ZMod 2 ↦ wordParity x = 0),
      hs0, hs1]
    have h0 :
        ∑ x ∈ s0, paritySign (wordParity x) * wordPosterior lam x =
          ∑ x ∈ s0, wordPosterior lam x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2.2, paritySign_zero, one_mul]
    have h1 :
        ∑ x ∈ s1, paritySign (wordParity x) * wordPosterior lam x =
          - ∑ x ∈ s1, wordPosterior lam x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2.2, paritySign_one, neg_one_mul]
    rw [h0, h1, sub_eq_add_neg]
  rw [spcBitLikelihood_eq_sum_wordPosterior]
  change (∑ x ∈ s0, wordPosterior lam x) =
    bitPosterior (lam i) b * ((1 + paritySign b * spcTanhProd lam i) / 2)
  linarith

/-- Closed-form formula for the bit-`0` SPC likelihood `spcBitLikelihood lam i 0`. -/
theorem spcBitLikelihood_zero (lam : ι → ℝ) (i : ι) :
    spcBitLikelihood lam i 0 = bitZeroProb (lam i) * ((1 + spcTanhProd lam i) / 2) := by
  rw [spcBitLikelihood_eq_formula, bitPosterior_zero, paritySign_zero, one_mul]

/-- Closed-form formula for the bit-`1` SPC likelihood `spcBitLikelihood lam i 1`. -/
theorem spcBitLikelihood_one (lam : ι → ℝ) (i : ι) :
    spcBitLikelihood lam i 1 = bitOneProb (lam i) * ((1 - spcTanhProd lam i) / 2) := by
  rw [spcBitLikelihood_eq_formula, bitPosterior_one, paritySign_one, neg_one_mul,
    ← sub_eq_add_neg]

/-- The bit-`0` and bit-`1` SPC likelihoods sum to `parityNoiseProb lam`. -/
theorem spcBitLikelihood_zero_add_one (lam : ι → ℝ) (i : ι) :
    spcBitLikelihood lam i 0 + spcBitLikelihood lam i 1 = parityNoiseProb lam := by
  classical
  rw [spcBitLikelihood_def, spcBitLikelihood_def, ← sum_noiseProb_wordParity_eq_demodParity]
  let p : (ι → ZMod 2) → Prop := fun z ↦ wordParity z = demodParity lam
  let q : (ι → ZMod 2) → Prop := fun z ↦ hardDecision lam i + z i = 0
  have h0 :
      Finset.univ.filter (fun z : ι → ZMod 2 ↦ hardDecision lam i + z i = 0 ∧ p z) =
        (Finset.univ.filter p).filter q := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, q, and_comm]
  have h1 :
      Finset.univ.filter (fun z : ι → ZMod 2 ↦ hardDecision lam i + z i = 1 ∧ p z) =
        (Finset.univ.filter p).filter (fun z ↦ ¬ q z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, q,
      zmod_two_eq_one_iff_ne_zero, and_comm]
  rw [h0, h1, Finset.sum_filter_add_sum_filter_not]

/-- When `ι` has at least two elements, `0 < spcBitLikelihood lam i 0`. -/
theorem spcBitLikelihood_zero_pos [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    0 < spcBitLikelihood lam i 0 := by
  rw [spcBitLikelihood_zero]
  exact mul_pos (bitZeroProb_pos (lam i)) (half_pos (one_add_spcTanhProd_pos lam i))

/-- When `ι` has at least two elements, `0 < spcBitLikelihood lam i 1`. -/
theorem spcBitLikelihood_one_pos [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    0 < spcBitLikelihood lam i 1 := by
  rw [spcBitLikelihood_one]
  exact mul_pos (bitOneProb_pos (lam i)) (half_pos (one_sub_spcTanhProd_pos lam i))

/-- Ratio of `spcBitLikelihood lam i 0` to `spcBitLikelihood lam i 1` equals `exp (spcAPP lam i)`.
-/
theorem spcBitLikelihood_div [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    spcBitLikelihood lam i 0 / spcBitLikelihood lam i 1 = Real.exp (spcAPP lam i) := by
  rw [spcBitLikelihood_zero, spcBitLikelihood_one, exp_spcAPP,
    ← bitZeroProb_div_bitOneProb (lam i), mul_div_mul_comm,
    div_div_div_cancel_right₀ two_ne_zero]

/-- Equivalence between the codebook-centric SPC a posteriori LLR and Gallager's SPA. -/
theorem spcCodebookAPP_eq_spcAPP [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    spcCodebookAPP lam i = spcAPP lam i := by
  rw [spcCodebookAPP_def, spcBitLikelihood_div, Real.log_exp]

/-- Subtracting `lam i` from `spcCodebookAPP lam i` recovers `spcExtrinsic lam i`. -/
theorem spcCodebookAPP_sub_eq_spcExtrinsic [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    spcCodebookAPP lam i - lam i = spcExtrinsic lam i := by
  rw [spcCodebookAPP_eq_spcAPP, spcAPP_def, add_sub_cancel_left]

/-- Leave-one-out sign product `∏_{j ≠ i} Real.sign (lam j)` using canonical `Real.sign`. -/
noncomputable def leaveOneOutSignProd (lam : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact ∏ j ∈ Finset.univ.erase i, Real.sign (lam j)

/-- Explicit `Finset.erase` formula for `leaveOneOutSignProd` under any `[DecidableEq ι]`. -/
theorem leaveOneOutSignProd_eq [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    leaveOneOutSignProd lam i = ∏ j ∈ Finset.univ.erase i, Real.sign (lam j) := by
  rw [leaveOneOutSignProd]
  congr!

/-- Definitional unfolding of `leaveOneOutSignProd`. -/
theorem leaveOneOutSignProd_def [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    leaveOneOutSignProd lam i = ∏ j ∈ Finset.univ.erase i, Real.sign (lam j) :=
  leaveOneOutSignProd_eq lam i

/-- Leave-one-out minimum magnitude `min_{j ≠ i} |lam j|` (defaulting to `0` when `erase i` is
empty). -/
noncomputable def leaveOneOutMinAbs (lam : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : (Finset.univ.erase i).Nonempty then
    (Finset.univ.erase i).inf' h (fun j ↦ |lam j|)
  else
    0

/-- Explicit `Finset.erase` formula for `leaveOneOutMinAbs` under any `[DecidableEq ι]`. -/
theorem leaveOneOutMinAbs_eq [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    leaveOneOutMinAbs lam i =
      if h : (Finset.univ.erase i).Nonempty then
        (Finset.univ.erase i).inf' h (fun j ↦ |lam j|)
      else
        0 := by
  rw [leaveOneOutMinAbs]
  congr!

/-- Definitional unfolding of `leaveOneOutMinAbs`. -/
theorem leaveOneOutMinAbs_def [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    leaveOneOutMinAbs lam i =
      if h : (Finset.univ.erase i).Nonempty then
        (Finset.univ.erase i).inf' h (fun j ↦ |lam j|)
      else
        0 :=
  leaveOneOutMinAbs_eq lam i

/-- Min-sum extrinsic LLR approximation `leaveOneOutSignProd lam i * leaveOneOutMinAbs lam i`. -/
noncomputable def minSumExtrinsic (lam : ι → ℝ) (i : ι) : ℝ :=
  leaveOneOutSignProd lam i * leaveOneOutMinAbs lam i

/-- Definitional unfolding of `minSumExtrinsic`. -/
theorem minSumExtrinsic_def (lam : ι → ℝ) (i : ι) :
    minSumExtrinsic lam i = leaveOneOutSignProd lam i * leaveOneOutMinAbs lam i := by
  rfl

/-- The sign of `Real.tanh (x / 2)` equals `Real.sign x`. -/
theorem sign_tanh_half (x : ℝ) : Real.sign (Real.tanh (x / 2)) = Real.sign x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hx2 : 0 < x / 2 := half_pos hx
    rw [Real.sign_of_pos hx, Real.sign_of_pos (tanh_pos_iff.mpr hx2)]
  · simp
  · have hx2 : x / 2 < 0 := div_neg_of_neg_of_pos hx zero_lt_two
    rw [Real.sign_of_neg hx, Real.sign_of_neg (tanh_neg_iff.mpr hx2)]

/-- `|Real.tanh (x / 2)| = Real.tanh (|x| / 2)`. -/
theorem abs_tanh_half (x : ℝ) : |Real.tanh (x / 2)| = Real.tanh (|x| / 2) := by
  rcases le_or_gt 0 x with hx | hx
  · have hx2 : 0 ≤ x / 2 := div_nonneg hx zero_le_two
    rw [abs_of_nonneg (tanh_nonneg_iff.mpr hx2), abs_of_nonneg hx]
  · have hx2 : x / 2 < 0 := div_neg_of_neg_of_pos hx zero_lt_two
    rw [abs_of_neg (tanh_neg_iff.mpr hx2), abs_of_neg hx, neg_div, Real.tanh_neg]

/-- `leaveOneOutMinAbs lam i` is always nonnegative. -/
theorem leaveOneOutMinAbs_nonneg (lam : ι → ℝ) (i : ι) : 0 ≤ leaveOneOutMinAbs lam i := by
  classical
  rw [leaveOneOutMinAbs_eq]
  split_ifs with h
  · exact Finset.le_inf' h _ fun j _ ↦ abs_nonneg (lam j)
  · exact le_rfl

/-- For every `j ≠ i`, `leaveOneOutMinAbs lam i ≤ |lam j|`. -/
theorem leaveOneOutMinAbs_le (lam : ι → ℝ) {i j : ι} (hji : j ≠ i) :
    leaveOneOutMinAbs lam i ≤ |lam j| := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hne : (Finset.univ.erase i).Nonempty := ⟨j, hj⟩
  rw [leaveOneOutMinAbs_eq, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (fun k ↦ |lam k|) hj

/-- When `ι` is nontrivial, `leaveOneOutMinAbs lam i` is attained at some `j ≠ i`. -/
theorem exists_eq_leaveOneOutMinAbs [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    ∃ j ≠ i, leaveOneOutMinAbs lam i = |lam j| := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have hne : (Finset.univ.erase i).Nonempty :=
    ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ |lam k|)
  refine ⟨j, (Finset.mem_erase.mp hj).1, ?_⟩
  rw [leaveOneOutMinAbs_eq, dite_eq_left_of_eq_true (eq_true hne), hmin]

/-- If all `lam j` (`j ≠ i`) are nonzero, `|leaveOneOutSignProd lam i| = 1`. -/
theorem abs_leaveOneOutSignProd_of_forall_ne_zero (lam : ι → ℝ) (i : ι)
    (h : ∀ j ≠ i, lam j ≠ 0) : |leaveOneOutSignProd lam i| = 1 := by
  classical
  rw [leaveOneOutSignProd_eq, Finset.abs_prod]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  exact abs_sign_of_ne_zero (h j (Finset.mem_erase.mp hj).1)

/-- If all `lam j` (`j ≠ i`) are nonzero, `|minSumExtrinsic lam i| = leaveOneOutMinAbs lam i`. -/
theorem abs_minSumExtrinsic_of_forall_ne_zero (lam : ι → ℝ) (i : ι)
    (h : ∀ j ≠ i, lam j ≠ 0) :
    |minSumExtrinsic lam i| = leaveOneOutMinAbs lam i := by
  rw [minSumExtrinsic_def, abs_mul, abs_leaveOneOutSignProd_of_forall_ne_zero lam i h, one_mul,
    abs_of_nonneg (leaveOneOutMinAbs_nonneg lam i)]

/-- Magnitude bound `|spcTanhProd lam i| ≤ Real.tanh (leaveOneOutMinAbs lam i / 2)`. -/
theorem abs_spcTanhProd_le_tanh_half_leaveOneOutMinAbs [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    |spcTanhProd lam i| ≤ Real.tanh (leaveOneOutMinAbs lam i / 2) := by
  obtain ⟨j, hji, hj⟩ := exists_eq_leaveOneOutMinAbs lam i
  rw [hj, ← abs_tanh_half]
  exact abs_spcTanhProd_le_abs_tanh_half lam hji

/-- Magnitude dominance: `|spcExtrinsic lam i| ≤ leaveOneOutMinAbs lam i`. -/
theorem abs_spcExtrinsic_le_leaveOneOutMinAbs [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    |spcExtrinsic lam i| ≤ leaveOneOutMinAbs lam i := by
  have hbound := abs_le.mp (abs_spcTanhProd_le_tanh_half_leaveOneOutMinAbs lam i)
  have hlow : -(leaveOneOutMinAbs lam i / 2) ≤ Real.artanh (spcTanhProd lam i) := by
    rw [← Real.artanh_tanh (-(leaveOneOutMinAbs lam i / 2)), Real.tanh_neg]
    exact Real.artanh_le_artanh (by linarith [Real.tanh_lt_one (leaveOneOutMinAbs lam i / 2)])
      (spcTanhProd_mem_Ioo lam i).2 hbound.1
  have hhigh : Real.artanh (spcTanhProd lam i) ≤ leaveOneOutMinAbs lam i / 2 := by
    rw [← Real.artanh_tanh (leaveOneOutMinAbs lam i / 2)]
    exact Real.artanh_le_artanh (spcTanhProd_mem_Ioo lam i).1
      (Real.tanh_lt_one (leaveOneOutMinAbs lam i / 2)) hbound.2
  rw [spcExtrinsic_def, abs_le]
  constructor <;> linarith

/-- When all `lam j` (`j ≠ i`) are nonzero, `|spcExtrinsic lam i| ≤ |minSumExtrinsic lam i|`. -/
theorem abs_spcExtrinsic_le_abs_minSumExtrinsic [Nontrivial ι] (lam : ι → ℝ) (i : ι)
    (h : ∀ j ≠ i, lam j ≠ 0) :
    |spcExtrinsic lam i| ≤ |minSumExtrinsic lam i| := by
  rw [abs_minSumExtrinsic_of_forall_ne_zero lam i h]
  exact abs_spcExtrinsic_le_leaveOneOutMinAbs lam i

private lemma sign_two_mul_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Real.sign (2 * Real.artanh x) = Real.sign x := by
  rcases lt_trichotomy 0 x with hpos | rfl | hneg
  · have ha : 0 < 2 * Real.artanh x :=
      mul_pos zero_lt_two (Real.artanh_pos ⟨hpos, hx.2⟩)
    rw [Real.sign_of_pos ha, Real.sign_of_pos hpos]
  · simp
  · have ha : 2 * Real.artanh x < 0 :=
      mul_neg_of_pos_of_neg zero_lt_two (Real.artanh_neg ⟨hx.1, hneg⟩)
    rw [Real.sign_of_neg ha, Real.sign_of_neg hneg]

/-- Sign of Gallager's exact SPA extrinsic LLR agrees with `leaveOneOutSignProd lam i`. -/
theorem sign_spcExtrinsic_eq_leaveOneOutSignProd [Nontrivial ι] (lam : ι → ℝ) (i : ι) :
    Real.sign (spcExtrinsic lam i) = leaveOneOutSignProd lam i := by
  classical
  rw [spcExtrinsic_def, sign_two_mul_artanh (spcTanhProd_mem_Ioo lam i), spcTanhProd_eq,
    leaveOneOutSignProd_eq, sign_prod]
  exact Finset.prod_congr rfl fun j _ ↦ sign_tanh_half (lam j)

/-- When all `lam j` (`j ≠ i`) are nonzero, `Real.sign (minSumExtrinsic lam i)` equals
`leaveOneOutSignProd lam i`. -/
theorem sign_minSumExtrinsic_eq_leaveOneOutSignProd [Nontrivial ι] (lam : ι → ℝ) (i : ι)
    (h : ∀ j ≠ i, lam j ≠ 0) :
    Real.sign (minSumExtrinsic lam i) = leaveOneOutSignProd lam i := by
  classical
  obtain ⟨j, hji, hj⟩ := exists_eq_leaveOneOutMinAbs lam i
  have hmin_pos : 0 < leaveOneOutMinAbs lam i := by
    rw [hj]
    exact abs_pos.mpr (h j hji)
  rw [minSumExtrinsic_def, sign_mul, Real.sign_of_pos hmin_pos, mul_one, leaveOneOutSignProd_eq,
    sign_prod]
  exact Finset.prod_congr rfl fun k _ ↦ sign_idem (lam k)

end SumProductAndMinSum

section TannerBridge

open PaperLib.InformationTheory

variable {F ρ : Type*} [Zero F] [Fintype ι] [Fintype ρ] [DecidableEq F]
  [DecidableEq ι] [DecidableEq ρ]

/-- On any Tanner graph `tannerGraph H`, the check-to-variable sum-product update
`PaperLib.InformationTheory.bpCheckToVar H mVC e` coincides with `spcExtrinsic` on the incident
edge neighborhood `chkTannerEdges H e.chk`. -/
theorem bpCheckToVar_eq_spcExtrinsic (H : Matrix ρ ι F) (mVC : TannerEdge H → ℝ)
    (e : TannerEdge H) :
    bpCheckToVar H mVC e =
      spcExtrinsic (fun e' : chkTannerEdges H e.chk ↦ mVC e'.1)
        ⟨e, (mem_chkTannerEdges_iff H e.chk e).mpr rfl⟩ := by
  rw [bpCheckToVar_def, spcExtrinsic_def, spcTanhProd_eq]
  congr 2
  refine Finset.prod_bij (fun e' _ ↦
      (⟨e', Finset.mem_erase.mp (by assumption) |>.2⟩ : chkTannerEdges H e.chk))
    ?_ ?_ ?_ ?_
  · intro e' he'
    rcases Finset.mem_erase.mp he' with ⟨hne, hmem⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩
  · intro e₁ _ e₂ _ h
    exact congrArg Subtype.val h
  · intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
    refine ⟨x.1, Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), x.2⟩, rfl⟩
  · intro e' _
    rfl

/-- On any Tanner graph `tannerGraph H`, the min-sum check-to-variable update
`PaperLib.InformationTheory.bpMinSumCheckToVar H mVC e` coincides with `minSumExtrinsic` on the
incident edge neighborhood `chkTannerEdges H e.chk`. -/
theorem bpMinSumCheckToVar_eq_minSumExtrinsic (H : Matrix ρ ι F) (mVC : TannerEdge H → ℝ)
    (e : TannerEdge H) :
    bpMinSumCheckToVar H mVC e =
      minSumExtrinsic (fun e' : chkTannerEdges H e.chk ↦ mVC e'.1)
        ⟨e, (mem_chkTannerEdges_iff H e.chk e).mpr rfl⟩ := by
  let e₀ : chkTannerEdges H e.chk := ⟨e, (mem_chkTannerEdges_iff H e.chk e).mpr rfl⟩
  let lam : chkTannerEdges H e.chk → ℝ := fun e' ↦ mVC e'.1
  rw [bpMinSumCheckToVar_def, minSumExtrinsic_def, leaveOneOutSignProd_eq, leaveOneOutMinAbs_eq]
  dsimp only
  by_cases hne : ((chkTannerEdges H e.chk).erase e).Nonempty
  · have hne' : (Finset.univ.erase e₀).Nonempty := by
      rcases hne with ⟨e', he'⟩
      rcases Finset.mem_erase.mp he' with ⟨h1, h2⟩
      exact ⟨⟨e', h2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ h1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hne'), mul_comm]
    congr 1
    · refine Finset.prod_bij (fun e' _ ↦
          (⟨e', Finset.mem_erase.mp (by assumption) |>.2⟩ : chkTannerEdges H e.chk))
        ?_ ?_ ?_ ?_
      · intro e' he'
        rcases Finset.mem_erase.mp he' with ⟨h1, h2⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ h1 (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro e₁ _ e₂ _ h
        exact congrArg Subtype.val h
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨h1, _⟩
        exact ⟨x.1, Finset.mem_erase.mpr ⟨fun h ↦ h1 (Subtype.ext h), x.2⟩, rfl⟩
      · intro e' _
        rfl
    · refine le_antisymm ?_ ?_
      · refine Finset.le_inf' hne' _ fun x hx ↦ ?_
        rcases Finset.mem_erase.mp hx with ⟨hx1, _⟩
        exact Finset.inf'_le (fun e' ↦ |mVC e'|)
          (Finset.mem_erase.mpr ⟨fun h ↦ hx1 (Subtype.ext h), x.2⟩)
      · refine Finset.le_inf' hne _ fun e' he' ↦ ?_
        rcases Finset.mem_erase.mp he' with ⟨he1, he2⟩
        exact Finset.inf'_le (fun x : chkTannerEdges H e.chk ↦ |lam x|)
          (Finset.mem_erase.mpr ⟨fun h ↦ he1 (congrArg Subtype.val h),
            Finset.mem_univ (⟨e', he2⟩ : chkTannerEdges H e.chk)⟩)
  · have hne' : ¬ (Finset.univ.erase e₀).Nonempty := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_erase.mp hx with ⟨h1, _⟩
      exact hne ⟨x.1, Finset.mem_erase.mpr ⟨fun h ↦ h1 (Subtype.ext h), x.2⟩⟩
    rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hne'),
      mul_zero]

end TannerBridge

end InformationTheory
