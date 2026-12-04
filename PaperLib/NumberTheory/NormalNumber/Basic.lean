/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NormalNumber.Cylinders

/-!
# Simple Normality, Base-`r` Normality, Word Frequencies, and Rational Obstructions

This module builds on `PaperLib.NumberTheory.NormalNumber.Cylinders` to formalize asymptotic
digit and finite-word occurrence frequencies in positional base-`r` expansions on `ℝ`:

1. **Digit and finite-word counts (`Real`)**: `Real.digitCount` counts post-radix occurrences of
   a digit `b : ℕ` among the first `N` greedy base-`r` digits of `Int.fract α`, and
   `Real.wordCount` counts occurrences of a length-`n` word `w : Fin n → Fin r` starting before
   horizon `N`, bridging directly to `Real.digits` whenever `[NeZero r]`.
2. **Normality predicates (`Real`)**: `Real.IsSimplyNormal`, `Real.IsNormalInBase`, and
   `Real.IsAbsolutelyNormal`.
3. **Structural invariance and bounded-shift reduction (`Real`)**: invariance of simple normality
   and base-`r` normality under integer translation, base-power scaling `α ↦ r ^ k * α`,
   negation, and absolute value, non-normality of terminating expansions and `r`-adic rationals,
   and bounded-shift characterization `0 ≤ m < n`.
4. **Word equidistribution (`Real`)**: `Real.IsNormalInBase.tendsto_wordCount_div` proves that
   normality in base `r > 1` implies asymptotic frequency `1 / r ^ n` for every word
   `w : Fin n → Fin r`.
5. **Rational obstruction and separation witnesses (`Real`, `Rat`)**: no rational number is
   normal in any base `r > 1`, while `1 / 3` is simply normal in base `2` yet fails simple
   normality in bases `4` and `10` (and hence is not normal in base `2`).

## Main declarations

* `Real.digitCount`, `Real.wordCount`, `Real.digitCount_eq_card_digits`,
  `Real.wordCount_eq_card_digits`.
* `Real.IsSimplyNormal`, `Real.IsNormalInBase`, `Real.IsAbsolutelyNormal`.
* `Real.isSimplyNormal_add_intCast_iff`, `Real.isNormalInBase_add_intCast_iff`,
  `Real.isSimplyNormal_pow_mul_iff`, `Real.isNormalInBase_pow_mul_iff`,
  `Real.not_isSimplyNormal_of_isTerminatingDigits`, `Real.not_isSimplyNormal_intCast_div_pow`,
  `Real.isSimplyNormal_neg_iff`, `Real.isNormalInBase_neg_iff`, `Real.isSimplyNormal_abs_iff`,
  `Real.isNormalInBase_abs_iff`, `Real.isNormalInBase_iff_lt`.
* `Real.wordCount_eq_sum_digitCount`, `Real.IsNormalInBase.tendsto_wordCount_div`.
* `Real.not_isNormalInBase_of_rat`, `Rat.not_isNormalInBase`, `Rat.not_isAbsolutelyNormal`,
  `Real.isSimplyNormal_two_one_third`, `Real.not_isSimplyNormal_four_one_third`,
  `Real.not_isSimplyNormal_ten_one_third`, `Real.not_isNormalInBase_two_one_third`.
-/

@[expose] public section

namespace Real

/-! ### Digit and word occurrence counts -/

section DigitAndWordCounts

/-- Number of occurrences of digit `b : ℕ` among the first `N` post-radix greedy base-`r` digits
of `Int.fract α`. -/
noncomputable def digitCount (r : ℕ) (α : ℝ) (b N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i ↦ ⌊Int.fract α * (r : ℝ) ^ (i + 1)⌋₊ % r = b).card

/-- Definitional expansion of `Real.digitCount`. -/
theorem digitCount_def (r : ℕ) (α : ℝ) (b N : ℕ) :
    digitCount r α b N =
      ((Finset.range N).filter fun i ↦ ⌊Int.fract α * (r : ℝ) ^ (i + 1)⌋₊ % r = b).card :=
  rfl

/-- At horizon `0`, `Real.digitCount` equals `0`. -/
@[simp, grind =]
theorem digitCount_zero (r : ℕ) (α : ℝ) (b : ℕ) : digitCount r α b 0 = 0 := by
  simp [digitCount_def]

/-- `Real.digitCount` is bounded above by the horizon `N`. -/
theorem digitCount_le (r : ℕ) (α : ℝ) (b N : ℕ) : digitCount r α b N ≤ N :=
  (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)

/-- Bridge expressing `Real.digitCount` in terms of `Real.digits` values whenever `[NeZero r]`. -/
theorem digitCount_eq_card_digits_val {r : ℕ} [NeZero r] (α : ℝ) (b N : ℕ) :
    digitCount r α b N =
      ((Finset.range N).filter fun i ↦ (digits (Int.fract α) r i : ℕ) = b).card := by
  rw [digitCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [digits]

/-- Bridge expressing `Real.digitCount` in terms of `Real.digits` for `b : Fin r`. -/
theorem digitCount_eq_card_digits {r : ℕ} [NeZero r] (α : ℝ) (b : Fin r) (N : ℕ) :
    digitCount r α (b : ℕ) N =
      ((Finset.range N).filter fun i ↦ digits (Int.fract α) r i = b).card := by
  rw [digitCount_eq_card_digits_val]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  exact Fin.ext_iff.symm

/-- On `α ∈ [0, 1)`, `Real.digitCount r α (b : ℕ) N` matches the `Real.digits α r` count used in
prefix-cylinder measure formulas. -/
theorem digitCount_Ico_eq {r : ℕ} [NeZero r] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (b : Fin r)
    (N : ℕ) :
    digitCount r α (b : ℕ) N = ((Finset.range N).filter fun i ↦ digits α r i = b).card := by
  rw [digitCount_eq_card_digits, Int.fract_eq_self.mpr hα]

/-- Any out-of-range digit `r ≤ b` (`0 < r`) has occurrence count `0`. -/
theorem digitCount_eq_zero_of_le {r : ℕ} (hr : 0 < r) (α : ℝ) {b : ℕ} (hb : r ≤ b) (N : ℕ) :
    digitCount r α b N = 0 := by
  rw [digitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact (Nat.mod_lt _ hr).not_ge (hi ▸ hb)

/-- Integer translation leaves `Real.digitCount` invariant. -/
@[simp]
theorem digitCount_add_intCast (r : ℕ) (α : ℝ) (z : ℤ) (b N : ℕ) :
    digitCount r (α + (z : ℝ)) b N = digitCount r α b N := by
  simp [digitCount_def]

/-- Scaling by `r ^ k` shifts post-radix digit counts by `k` when `1 < r`. -/
theorem digitCount_pow_mul {r : ℕ} (hr : 1 < r) (α : ℝ) (k b N : ℕ) :
    digitCount r ((r : ℝ) ^ k * α) b N + digitCount r α b k = digitCount r α b (N + k) := by
  have : NeZero r := ⟨by omega⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have hshift :
        (digits (Int.fract ((r : ℝ) ^ k * α)) r N : ℕ) =
          (digits (Int.fract α) r (N + k) : ℕ) := by
      rw [digits_fract_pow_mul hr α k N]
    rw [digitCount_eq_card_digits_val, Finset.range_add_one, Finset.filter_insert]
    rw [digitCount_eq_card_digits_val (α := α) (N := N + 1 + k),
      show N + 1 + k = N + k + 1 by ring, Finset.range_add_one, Finset.filter_insert]
    by_cases hmem : (digits (Int.fract α) r (N + k) : ℕ) = b
    · have hmem' : (digits (Int.fract ((r : ℝ) ^ k * α)) r N : ℕ) = b := hshift.trans hmem
      have hnot1 : N ∉ (Finset.range N).filter fun i ↦
          (digits (Int.fract ((r : ℝ) ^ k * α)) r i : ℕ) = b := by
        simp [Finset.mem_filter]
      have hnot2 : N + k ∉ (Finset.range (N + k)).filter fun i ↦
          (digits (Int.fract α) r i : ℕ) = b := by
        simp [Finset.mem_filter]
      simp only [hmem', ↓reduceIte, hmem, Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2,
        ← digitCount_eq_card_digits_val (r := r) (α := (r : ℝ) ^ k * α) b N,
        ← digitCount_eq_card_digits_val (r := r) (α := α) b (N + k)]
      omega
    · have hmem' : (digits (Int.fract ((r : ℝ) ^ k * α)) r N : ℕ) ≠ b := fun h ↦
        hmem (hshift.symm.trans h)
      simp only [hmem', ↓reduceIte, hmem,
        ← digitCount_eq_card_digits_val (r := r) (α := (r : ℝ) ^ k * α) b N,
        ← digitCount_eq_card_digits_val (r := r) (α := α) b (N + k), ih]

/-- Number of starting positions `i < N` at which the length-`n` finite word `w : Fin n → Fin r`
occurs consecutively in the greedy base-`r` digits of `Int.fract α`. -/
noncomputable def wordCount (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i ↦
    ∀ t : Fin n, ⌊Int.fract α * (r : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % r = (w t : ℕ)).card

/-- Definitional expansion of `Real.wordCount`. -/
theorem wordCount_def (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) :
    wordCount r α w N =
      ((Finset.range N).filter fun i ↦
        ∀ t : Fin n, ⌊Int.fract α * (r : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % r = (w t : ℕ)).card :=
  rfl

/-- At horizon `0`, `Real.wordCount` equals `0`. -/
@[simp, grind =]
theorem wordCount_zero (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) : wordCount r α w 0 = 0 := by
  simp [wordCount_def]

/-- The empty word matches at every index `i < N`, giving `Real.wordCount r α w N = N`. -/
@[simp]
theorem wordCount_zero_length (r : ℕ) (α : ℝ) (w : Fin 0 → Fin r) (N : ℕ) :
    wordCount r α w N = N := by
  simp [wordCount_def]

/-- For a length-`1` word `w : Fin 1 → Fin r`, `Real.wordCount` coincides with
`Real.digitCount`. -/
theorem wordCount_finOne (r : ℕ) (α : ℝ) (w : Fin 1 → Fin r) (N : ℕ) :
    wordCount r α w N = digitCount r α (w 0 : ℕ) N := by
  simp only [wordCount_def, digitCount_def, Fin.forall_fin_one, Fin.val_zero, add_zero]

/-- `Real.wordCount` is bounded above by the horizon `N`. -/
theorem wordCount_le (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) :
    wordCount r α w N ≤ N :=
  (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)

/-- Bridge expressing `Real.wordCount` in terms of `Real.digits` whenever `[NeZero r]`. -/
theorem wordCount_eq_card_digits {r : ℕ} [NeZero r] {n : ℕ} (α : ℝ) (w : Fin n → Fin r)
    (N : ℕ) :
    wordCount r α w N =
      ((Finset.range N).filter fun i ↦
        ∀ t : Fin n, digits (Int.fract α) r (i + (t : ℕ)) = w t).card := by
  rw [wordCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [digits, Fin.ext_iff, add_assoc]

/-- Integer translation leaves `Real.wordCount` invariant. -/
@[simp]
theorem wordCount_add_intCast (r : ℕ) (α : ℝ) (z : ℤ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) :
    wordCount r (α + (z : ℝ)) w N = wordCount r α w N := by
  simp [wordCount_def]

end DigitAndWordCounts

/-! ### Simple normality, base-`r` normality, and absolute normality -/

section NormalityPredicates

/-- A real number `α` is *simply normal in base `r`* if `1 < r` and every base-`r` digit
`b < r` appears with asymptotic relative frequency `1 / r` in `Int.fract α`. -/
def IsSimplyNormal (r : ℕ) (α : ℝ) : Prop :=
  1 < r ∧
    ∀ b : ℕ, b < r →
      Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
        (nhds (1 / (r : ℝ)))

/-- Definitional expansion of `Real.IsSimplyNormal`. -/
theorem isSimplyNormal_def (r : ℕ) (α : ℝ) :
    IsSimplyNormal r α =
      (1 < r ∧
        ∀ b : ℕ, b < r →
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
            (nhds (1 / (r : ℝ)))) :=
  rfl

/-- Characterization of `Real.IsSimplyNormal r α`. -/
@[grind =]
theorem isSimplyNormal_iff {r : ℕ} {α : ℝ} :
    IsSimplyNormal r α ↔
      1 < r ∧
        ∀ b : ℕ, b < r →
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
            (nhds (1 / (r : ℝ))) :=
  Iff.rfl

/-- Characterization of `Real.IsSimplyNormal r α` in terms of `b : Fin r` when `1 < r`. -/
theorem isSimplyNormal_iff_fin {r : ℕ} (hr : 1 < r) (α : ℝ) :
    IsSimplyNormal r α ↔
      ∀ b : Fin r,
        Filter.Tendsto (fun N : ℕ ↦ (digitCount r α (b : ℕ) N : ℝ) / (N : ℝ)) Filter.atTop
          (nhds (1 / (r : ℝ))) := by
  refine ⟨fun h b ↦ h.2 (b : ℕ) b.isLt, fun h ↦ ⟨hr, fun b hb ↦ h ⟨b, hb⟩⟩⟩

/-- Any base in which a real number is simply normal satisfies `1 < r`. -/
theorem IsSimplyNormal.one_lt {r : ℕ} {α : ℝ} (h : IsSimplyNormal r α) : 1 < r :=
  h.1

/-- Extracting digit-frequency convergence from `Real.IsSimplyNormal`. -/
theorem IsSimplyNormal.tendsto_digitCount_div {r : ℕ} {α : ℝ} (h : IsSimplyNormal r α)
    {b : ℕ} (hb : b < r) :
    Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (r : ℝ))) :=
  h.2 b hb

/-- No real number is simply normal in a base `r ≤ 1`. -/
theorem not_isSimplyNormal_of_le_one {r : ℕ} (hr : r ≤ 1) (α : ℝ) : ¬ IsSimplyNormal r α :=
  fun h ↦ hr.not_gt h.one_lt

/-- A real number `α` is *normal in base `r`* if `1 < r` and `r ^ m * α` is simply normal in
base `r ^ n` for every `n > 0` and every `m : ℕ`. -/
def IsNormalInBase (r : ℕ) (α : ℝ) : Prop :=
  1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)

/-- Definitional expansion of `Real.IsNormalInBase`. -/
theorem isNormalInBase_def (r : ℕ) (α : ℝ) :
    IsNormalInBase r α =
      (1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)) :=
  rfl

/-- Characterization of `Real.IsNormalInBase r α`. -/
@[grind =]
theorem isNormalInBase_iff {r : ℕ} {α : ℝ} :
    IsNormalInBase r α ↔
      1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) :=
  Iff.rfl

/-- Any base in which a real number is normal satisfies `1 < r`. -/
theorem IsNormalInBase.one_lt {r : ℕ} {α : ℝ} (h : IsNormalInBase r α) : 1 < r :=
  h.1

/-- Extracting block-base simple normality from `Real.IsNormalInBase`. -/
theorem IsNormalInBase.isSimplyNormal_pow_mul {r : ℕ} {α : ℝ} (h : IsNormalInBase r α)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) :=
  h.2 n hn m

/-- Every number normal in base `r` is simply normal in base `r`. -/
theorem IsNormalInBase.isSimplyNormal {r : ℕ} {α : ℝ} (h : IsNormalInBase r α) :
    IsSimplyNormal r α := by
  simpa using h.isSimplyNormal_pow_mul Nat.zero_lt_one 0

/-- No real number is normal in a base `r ≤ 1`. -/
theorem not_isNormalInBase_of_le_one {r : ℕ} (hr : r ≤ 1) (α : ℝ) : ¬ IsNormalInBase r α :=
  fun h ↦ hr.not_gt h.one_lt

/-- A real number `α` is *absolutely normal* if it is normal in every integer base `r > 1`. -/
def IsAbsolutelyNormal (α : ℝ) : Prop :=
  ∀ r : ℕ, 1 < r → IsNormalInBase r α

/-- Definitional expansion of `Real.IsAbsolutelyNormal`. -/
theorem isAbsolutelyNormal_def (α : ℝ) :
    IsAbsolutelyNormal α = ∀ r : ℕ, 1 < r → IsNormalInBase r α :=
  rfl

/-- Characterization of `Real.IsAbsolutelyNormal α`. -/
theorem isAbsolutelyNormal_iff {α : ℝ} :
    IsAbsolutelyNormal α ↔ ∀ r : ℕ, 1 < r → IsNormalInBase r α :=
  Iff.rfl

/-- Extracting base-`r` normality from `Real.IsAbsolutelyNormal`. -/
theorem IsAbsolutelyNormal.isNormalInBase {α : ℝ} (h : IsAbsolutelyNormal α)
    {r : ℕ} (hr : 1 < r) : IsNormalInBase r α :=
  h r hr

end NormalityPredicates

/-! ### Structural invariance and bounded-shift reduction -/

section StructuralInvariance

/-- Simple normality in base `r` is invariant under right translation by an integer. -/
@[simp]
theorem isSimplyNormal_add_intCast_iff {r : ℕ} {α : ℝ} (z : ℤ) :
    IsSimplyNormal r (α + (z : ℝ)) ↔ IsSimplyNormal r α := by
  simp only [isSimplyNormal_iff, digitCount_add_intCast]

/-- Simple normality in base `r` is invariant under left translation by an integer. -/
theorem isSimplyNormal_intCast_add_iff {r : ℕ} (z : ℤ) {α : ℝ} :
    IsSimplyNormal r ((z : ℝ) + α) ↔ IsSimplyNormal r α := by
  rw [add_comm, isSimplyNormal_add_intCast_iff]

/-- Normality in base `r` is invariant under right translation by an integer. -/
@[simp]
theorem isNormalInBase_add_intCast_iff {r : ℕ} {α : ℝ} (z : ℤ) :
    IsNormalInBase r (α + (z : ℝ)) ↔ IsNormalInBase r α := by
  refine and_congr_right fun _ ↦
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  have hz : (r : ℝ) ^ m * (α + (z : ℝ)) =
      (r : ℝ) ^ m * α + (((r : ℤ) ^ m * z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hz, isSimplyNormal_add_intCast_iff]

/-- Normality in base `r` is invariant under left translation by an integer. -/
theorem isNormalInBase_intCast_add_iff {r : ℕ} (z : ℤ) {α : ℝ} :
    IsNormalInBase r ((z : ℝ) + α) ↔ IsNormalInBase r α := by
  rw [add_comm, isNormalInBase_add_intCast_iff]

/-- Absolute normality is invariant under right translation by an integer. -/
@[simp]
theorem isAbsolutelyNormal_add_intCast_iff {α : ℝ} (z : ℤ) :
    IsAbsolutelyNormal (α + (z : ℝ)) ↔ IsAbsolutelyNormal α := by
  simp only [isAbsolutelyNormal_iff, isNormalInBase_add_intCast_iff]

/-- Absolute normality is invariant under left translation by an integer. -/
theorem isAbsolutelyNormal_intCast_add_iff (z : ℤ) {α : ℝ} :
    IsAbsolutelyNormal ((z : ℝ) + α) ↔ IsAbsolutelyNormal α := by
  rw [add_comm, isAbsolutelyNormal_add_intCast_iff]

private lemma tendsto_ratio_add_div_self (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
  have hk0 : Filter.Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hk0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hN0]

private lemma tendsto_self_div_add (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + k : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
  have hk0 : Filter.Tendsto (fun N : ℕ ↦ (k : ℝ) / ((N + k : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_add_atTop_iff_nat k).mpr tendsto_natCast_atTop_atTop)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hk0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNk0 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hNk0]
  ring

/-- Simple normality in base `r` is invariant under scaling by `r ^ k` (`k : ℕ`). -/
theorem isSimplyNormal_pow_mul_iff {r : ℕ} {α : ℝ} (k : ℕ) :
    IsSimplyNormal r ((r : ℝ) ^ k * α) ↔ IsSimplyNormal r α := by
  by_cases hr : 1 < r
  · refine ⟨fun ⟨_, h⟩ ↦ ⟨hr, fun b hb ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hr, fun b hb ↦ ?_⟩⟩
    · refine (Filter.tendsto_add_atTop_iff_nat k).mp ?_
      have hterm1 := (tendsto_self_div_add k).mul (h b hb)
      have hterm2 :
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b k : ℝ) / ((N + k : ℕ) : ℝ))
            Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((Filter.tendsto_add_atTop_iff_nat k).mpr tendsto_natCast_atTop_atTop)
      have hsum := hterm1.add hterm2
      rw [one_mul, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hNk0 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hcnt : (digitCount r ((r : ℝ) ^ k * α) b N : ℝ) + (digitCount r α b k : ℝ) =
          (digitCount r α b (N + k) : ℝ) := by exact_mod_cast digitCount_pow_mul hr α k b N
      field_simp [hN0, hNk0]
      linarith
    · have hshift :
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b (N + k) : ℝ) / ((N + k : ℕ) : ℝ))
            Filter.atTop (nhds (1 / (r : ℝ))) :=
        (Filter.tendsto_add_atTop_iff_nat k).mpr (h b hb)
      have hterm1 := (tendsto_ratio_add_div_self k).mul hshift
      have hterm2 :
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b k : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hdiff := hterm1.sub hterm2
      rw [one_mul, sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hNk0 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hcnt : (digitCount r ((r : ℝ) ^ k * α) b N : ℝ) + (digitCount r α b k : ℝ) =
          (digitCount r α b (N + k) : ℝ) := by exact_mod_cast digitCount_pow_mul hr α k b N
      field_simp [hN0, hNk0]
      linarith
  · exact ⟨fun h ↦ False.elim (hr h.one_lt), fun h ↦ False.elim (hr h.one_lt)⟩

/-- Normality in base `r` is invariant under scaling by `r ^ k` (`k : ℕ`). -/
theorem isNormalInBase_pow_mul_iff {r : ℕ} {α : ℝ} (k : ℕ) :
    IsNormalInBase r ((r : ℝ) ^ k * α) ↔ IsNormalInBase r α := by
  by_cases hr : 1 < r
  · constructor
    · refine fun h ↦ ⟨hr, fun n hn m ↦ ?_⟩
      have hpow_mul :
          ((r ^ n : ℕ) : ℝ) ^ k * ((r : ℝ) ^ m * α) =
            (r : ℝ) ^ (k * n + m - k) * ((r : ℝ) ^ k * α) := by
        have hk_le : k ≤ k * n + m := le_trans (Nat.le_mul_of_pos_right k hn) (Nat.le_add_right _ _)
        rw [Nat.cast_pow, ← pow_mul, mul_comm n k, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel hk_le]
      have hsn := h.isSimplyNormal_pow_mul hn (k * n + m - k)
      rw [← hpow_mul] at hsn
      exact (isSimplyNormal_pow_mul_iff k).mp hsn
    · refine fun h ↦ ⟨hr, fun n hn m ↦ ?_⟩
      rw [← mul_assoc, ← pow_add]
      exact h.isSimplyNormal_pow_mul hn (m + k)
  · exact ⟨fun h ↦ False.elim (hr h.one_lt), fun h ↦ False.elim (hr h.one_lt)⟩

/-- A real number with a terminating greedy base-`r` fractional expansion (`1 < r`) is not simply
normal in base `r`. -/
theorem not_isSimplyNormal_of_isTerminatingDigits {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ}
    (hterm : IsTerminatingDigits (digits (Int.fract α) r)) : ¬ IsSimplyNormal r α := by
  intro hsn
  obtain ⟨N₀, hN₀⟩ := hterm
  have hle : ∀ N : ℕ, (digitCount r α 1 N : ℝ) / (N : ℝ) ≤ (N₀ : ℝ) / (N : ℝ) := fun N ↦ by
    have hcard : digitCount r α 1 N ≤ N₀ := by
      rw [digitCount_eq_card_digits_val]
      refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (Finset.card_range N₀)
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      by_contra hge
      have hzero := hN₀ i (Nat.le_of_not_lt hge)
      omega
    gcongr
  have h1 := hsn.tendsto_digitCount_div hr
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (N₀ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcmp : (1 / (r : ℝ)) ≤ 0 := le_of_tendsto_of_tendsto h1 h0 (Filter.Eventually.of_forall hle)
  have hpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  linarith

/-- A real number with a terminating greedy base-`r` fractional expansion (`1 < r`) is not normal
in base `r`. -/
theorem not_isNormalInBase_of_isTerminatingDigits {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ}
    (hterm : IsTerminatingDigits (digits (Int.fract α) r)) : ¬ IsNormalInBase r α :=
  fun h ↦ not_isSimplyNormal_of_isTerminatingDigits hr hterm h.isSimplyNormal

/-- No `r`-adic rational `(u : ℝ) / (r : ℝ) ^ N` (`u : ℤ`, `N : ℕ`) is simply normal in base
`r`. -/
theorem not_isSimplyNormal_intCast_div_pow (r : ℕ) (u : ℤ) (N : ℕ) :
    ¬ IsSimplyNormal r ((u : ℝ) / (r : ℝ) ^ N) := by
  intro h
  have hr : 1 < r := h.one_lt
  have : NeZero r := ⟨by omega⟩
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hpow : (r : ℝ) ^ N * ((u : ℝ) / (r : ℝ) ^ N) = (u : ℝ) := by field_simp [hr_ne]
  have hsn : IsSimplyNormal r (u : ℝ) := hpow ▸ (isSimplyNormal_pow_mul_iff N).mpr h
  exact not_isSimplyNormal_of_isTerminatingDigits hr ⟨0, fun n _ ↦ by simp⟩ hsn

/-- No `r`-adic rational `(u : ℝ) / (r : ℝ) ^ N` (`u : ℤ`, `N : ℕ`) is normal in base `r`. -/
theorem not_isNormalInBase_intCast_div_pow (r : ℕ) (u : ℤ) (N : ℕ) :
    ¬ IsNormalInBase r ((u : ℝ) / (r : ℝ) ^ N) :=
  fun h ↦ not_isSimplyNormal_intCast_div_pow r u N h.isSimplyNormal

private lemma isSimplyNormal_neg_of_isSimplyNormal {r : ℕ} {α : ℝ} (hα : IsSimplyNormal r α) :
    IsSimplyNormal r (-α) := by
  have hr : 1 < r := hα.one_lt
  have : NeZero r := ⟨by omega⟩
  by_cases hterm : IsTerminatingDigits (digits (Int.fract α) r)
  · exact False.elim (not_isSimplyNormal_of_isTerminatingDigits hr hterm hα)
  have hfract_ne : Int.fract α ≠ 0 := fun hz ↦ hterm ⟨0, fun n _ ↦ by simp [hz]⟩
  have hfract_neg : Int.fract (-α) = 1 - Int.fract α := Int.fract_neg hfract_ne
  let complSeq : ℕ → Fin r := fun i ↦
    ⟨r - 1 - (digits (Int.fract α) r i : ℕ), by have := (digits (Int.fract α) r i).isLt; omega⟩
  have hprop_compl : IsProperDigits complSeq := fun N ↦ by
    obtain ⟨n, hn, hpos⟩ : ∃ n ≥ N, 1 ≤ (digits (Int.fract α) r n : ℕ) := by
      by_contra hno
      push Not at hno
      exact hterm ⟨N, fun n hn ↦ by have := hno n hn; omega⟩
    exact ⟨n, hn, by dsimp [complSeq]; have := (digits (Int.fract α) r n).isLt; omega⟩
  have hsum_of : ofDigits complSeq + ofDigits (digits (Int.fract α) r) = 1 := by
    rw [ofDigits, ofDigits, ← Summable.tsum_add summable_ofDigitsTerm summable_ofDigitsTerm,
      ← ofDigits_const_last_eq_one' hr, ofDigits]
    refine tsum_congr fun i ↦ ?_
    simp only [ofDigitsTerm, complSeq]
    have hi := (digits (Int.fract α) r i).isLt
    have hcast : ((r - 1 - (digits (Int.fract α) r i : ℕ) : ℕ) : ℝ) +
        ((digits (Int.fract α) r i : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r - 1 - (digits (Int.fract α) r i : ℕ) +
        (digits (Int.fract α) r i : ℕ) = r - 1)
    rw [← add_mul, hcast]
  have hdigits_neg : digits (Int.fract (-α)) r = complSeq := by
    have hdig := ofDigits_digits hr ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
    have hof_compl : ofDigits complSeq = Int.fract (-α) := by linarith
    exact hof_compl ▸ digits_ofDigits_of_isProperDigits hr hprop_compl
  refine ⟨hr, fun b hb ↦ ?_⟩
  have hcnt : ∀ N : ℕ, digitCount r (-α) b N = digitCount r α (r - 1 - b) N := fun N ↦ by
    rw [digitCount_eq_card_digits_val, digitCount_eq_card_digits_val, hdigits_neg]
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    have hi := (digits (Int.fract α) r i).isLt
    dsimp [complSeq]
    omega
  simpa only [hcnt] using hα.tendsto_digitCount_div (by omega : r - 1 - b < r)

/-- Simple normality in base `r` is invariant under negation. -/
@[simp]
theorem isSimplyNormal_neg_iff {r : ℕ} {α : ℝ} :
    IsSimplyNormal r (-α) ↔ IsSimplyNormal r α :=
  ⟨fun h ↦ by simpa using isSimplyNormal_neg_of_isSimplyNormal h,
    isSimplyNormal_neg_of_isSimplyNormal⟩

/-- Normality in base `r` is invariant under negation. -/
@[simp]
theorem isNormalInBase_neg_iff {r : ℕ} {α : ℝ} :
    IsNormalInBase r (-α) ↔ IsNormalInBase r α := by
  refine and_congr_right fun _ ↦
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  rw [mul_neg, isSimplyNormal_neg_iff]

/-- Absolute normality is invariant under negation. -/
@[simp]
theorem isAbsolutelyNormal_neg_iff {α : ℝ} :
    IsAbsolutelyNormal (-α) ↔ IsAbsolutelyNormal α := by
  simp only [isAbsolutelyNormal_iff, isNormalInBase_neg_iff]

/-- Simple normality in base `r` is invariant under absolute value. -/
@[simp]
theorem isSimplyNormal_abs_iff {r : ℕ} {α : ℝ} :
    IsSimplyNormal r |α| ↔ IsSimplyNormal r α := by
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, isSimplyNormal_neg_iff]

/-- Normality in base `r` is invariant under absolute value. -/
@[simp]
theorem isNormalInBase_abs_iff {r : ℕ} {α : ℝ} :
    IsNormalInBase r |α| ↔ IsNormalInBase r α := by
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, isNormalInBase_neg_iff]

/-- Absolute normality is invariant under absolute value. -/
@[simp]
theorem isAbsolutelyNormal_abs_iff {α : ℝ} :
    IsAbsolutelyNormal |α| ↔ IsAbsolutelyNormal α := by
  simp only [isAbsolutelyNormal_iff, isNormalInBase_abs_iff]

/-- Bounded-shift characterization of base-`r` normality: it suffices to check shifts `m < n` for
each block length `n > 0`. -/
theorem isNormalInBase_iff_lt {r : ℕ} {α : ℝ} :
    IsNormalInBase r α ↔
      1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) := by
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun n hn m _ ↦ h n hn m⟩, fun ⟨hr, h⟩ ↦ ⟨hr, fun n hn m ↦ ?_⟩⟩
  have hmod : m % n < n := Nat.mod_lt m hn
  have hm_eq : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  have hsplit : (r : ℝ) ^ m * α = ((r ^ n : ℕ) : ℝ) ^ (m / n) * ((r : ℝ) ^ (m % n) * α) := by
    conv_lhs => rw [hm_eq, pow_add, mul_assoc]
    rw [Nat.cast_pow, ← pow_mul]
  rw [hsplit, isSimplyNormal_pow_mul_iff]
  exact h n hn (m % n) hmod

/-- Constructor for `Real.IsNormalInBase` checking only bounded shifts `m < n`. -/
theorem isNormalInBase_of_isSimplyNormal_pow_mul_lt {r : ℕ} (hr : 1 < r) {α : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)) :
    IsNormalInBase r α :=
  isNormalInBase_iff_lt.mpr ⟨hr, h⟩

end StructuralInvariance

/-! ### Asymptotic frequency of arbitrary finite words -/

section WordFrequency

private lemma div_succ_eq_div_of_mod_ne {N n m : ℕ} (hn : 0 < n) (hm : m < n) (hne : m ≠ N % n) :
    (N + 1 + (n - 1 - m)) / n = (N + (n - 1 - m)) / n := by
  have hmod : N % n < n := Nat.mod_lt N hn
  let q := N / n
  let R := N % n
  have hN : N = n * q + R := (Nat.div_add_mod N n).symm
  have hnq : n * (q + 1) = n * q + n := by ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : N + 1 + (n - 1 - m) = n * (q + 1) + (R - m) := by omega
    have h2 : N + (n - 1 - m) = n * (q + 1) + (R - m - 1) := by omega
    rw [h1, h2, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (by omega : R - m < n), Nat.div_eq_of_lt (by omega : R - m - 1 < n)]
  · have h1 : N + 1 + (n - 1 - m) = n * q + (n + R - m) := by omega
    have h2 : N + (n - 1 - m) = n * q + (n + R - m - 1) := by omega
    rw [h1, h2, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (by omega : n + R - m < n), Nat.div_eq_of_lt (by omega : n + R - m - 1 < n)]

private lemma div_mod_add_sub_eq {N n : ℕ} (hn : 0 < n) :
    (N + (n - 1 - N % n)) / n = N / n ∧ (N + 1 + (n - 1 - N % n)) / n = N / n + 1 := by
  have hmod : N % n < n := Nat.mod_lt N hn
  have hN : N = n * (N / n) + N % n := (Nat.div_add_mod N n).symm
  have hnq : n * (N / n + 1) = n * (N / n) + n := by ring
  have h1 : N + (n - 1 - N % n) = n * (N / n) + (n - 1) := by omega
  have h2 : N + 1 + (n - 1 - N % n) = n * (N / n + 1) + 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]
  · rw [h2, Nat.mul_add_div hn, Nat.div_eq_of_lt hn, add_zero]

/-- Residue-class decomposition expressing `Real.wordCount r α w N` as the sum over `m < n` of
base-`r ^ n` single-digit counts in shifted fractional parts `r ^ m * α`. -/
theorem wordCount_eq_sum_digitCount {r : ℕ} (hr : 1 < r) (α : ℝ) {n : ℕ} (hn : 0 < n)
    (w : Fin n → Fin r) (N : ℕ) :
    wordCount r α w N =
      ∑ m ∈ Finset.range n,
        digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w) ((N + (n - 1 - m)) / n) := by
  have : NeZero r := ⟨by omega⟩
  have hrn_gt : 1 < r ^ n := Nat.one_lt_pow hn.ne' hr
  have : NeZero (r ^ n) := ⟨by omega⟩
  induction N with
  | zero =>
    simp only [wordCount_zero]
    refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
    have hm_lt : m < n := Finset.mem_range.mp hm
    rw [zero_add, Nat.div_eq_of_lt (by omega : n - 1 - m < n), digitCount_zero]
  | succ N ih =>
    have hlhs :
        wordCount r α w (N + 1) =
          wordCount r α w N +
            if ∀ t : Fin n, digits (Int.fract α) r (N + (t : ℕ)) = w t then 1 else 0 := by
      rw [wordCount_eq_card_digits, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hP
      · have hnot : N ∉ (Finset.range N).filter fun i ↦
            ∀ t : Fin n, digits (Int.fract α) r (i + (t : ℕ)) = w t :=
          fun h ↦ Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        rw [Finset.card_insert_of_notMem hnot, ← wordCount_eq_card_digits]
      · rw [add_zero, ← wordCount_eq_card_digits]
    let m₀ : ℕ := N % n
    let q₀ : ℕ := N / n
    have hm₀_mem : m₀ ∈ Finset.range n := Finset.mem_range.mpr (Nat.mod_lt N hn)
    have hmatch :
        (digits (Int.fract ((r : ℝ) ^ m₀ * α)) (r ^ n) q₀ : ℕ) = Fin.radixBlockToNat w ↔
          ∀ t : Fin n, digits (Int.fract α) r (N + (t : ℕ)) = w t := by
      rw [digits_fract_pow_mul_pow hr hn α m₀ q₀, Fin.val_radixBlockEquiv_apply]
      have hq₀ : q₀ * n + m₀ = N := Nat.div_add_mod' N n
      constructor
      · intro heq t
        have ht := congrFun (Fin.radixBlockToNat_injective heq) t
        rwa [hq₀] at ht
      · intro hPN
        congr 1
        ext t
        rw [hq₀]
        exact congrArg Fin.val (hPN t)
    have hterm_m₀ :
        digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
            ((N + 1 + (n - 1 - m₀)) / n) =
          digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
            ((N + (n - 1 - m₀)) / n) +
            if ∀ t : Fin n, digits (Int.fract α) r (N + (t : ℕ)) = w t then 1 else 0 := by
      obtain ⟨hdiv0, hdiv1⟩ := div_mod_add_sub_eq hn (N := N)
      change (N + (n - 1 - m₀)) / n = q₀ at hdiv0
      change (N + 1 + (n - 1 - m₀)) / n = q₀ + 1 at hdiv1
      rw [hdiv1, hdiv0, digitCount_eq_card_digits_val, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hdig hP hP
      · have hnot : q₀ ∉ (Finset.range q₀).filter fun i ↦
            (digits (Int.fract ((r : ℝ) ^ m₀ * α)) (r ^ n) i : ℕ) = Fin.radixBlockToNat w :=
          fun h ↦ Nat.lt_irrefl q₀ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        rw [Finset.card_insert_of_notMem hnot, ← digitCount_eq_card_digits_val]
      · exact False.elim (hP (hmatch.mp hdig))
      · exact False.elim (hdig (hmatch.mpr hP))
      · rw [add_zero, ← digitCount_eq_card_digits_val]
    have hsum_er :
        ∑ m ∈ (Finset.range n).erase m₀,
            digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
              ((N + 1 + (n - 1 - m)) / n) =
          ∑ m ∈ (Finset.range n).erase m₀,
            digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
              ((N + (n - 1 - m)) / n) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [div_succ_eq_div_of_mod_ne hn (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
          (Finset.ne_of_mem_erase hm)]
    have hsplit_ih :
        wordCount r α w N =
          digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
              ((N + (n - 1 - m₀)) / n) +
            ∑ m ∈ (Finset.range n).erase m₀,
              digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
                ((N + (n - 1 - m)) / n) :=
      ih.trans (Finset.add_sum_erase (Finset.range n) _ hm₀_mem).symm
    have hsplit_rhs :
        ∑ m ∈ Finset.range n,
            digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
              ((N + 1 + (n - 1 - m)) / n) =
          digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
              ((N + 1 + (n - 1 - m₀)) / n) +
            ∑ m ∈ (Finset.range n).erase m₀,
              digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
                ((N + 1 + (n - 1 - m)) / n) :=
      (Finset.add_sum_erase (Finset.range n) _ hm₀_mem).symm
    rw [hlhs, hsplit_ih, hsplit_rhs, hterm_m₀, hsum_er]
    ring

private lemma tendsto_residueCount_atTop {n m : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun N : ℕ ↦ (N + (n - 1 - m)) / n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦
    ⟨B * n, fun _ hN ↦ (Nat.le_div_iff_mul_le hn).mpr (by omega)⟩

private lemma tendsto_residueCount_div {n m : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun N : ℕ ↦ (((N + (n - 1 - m)) / n : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (n : ℝ))) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Filter.Tendsto (fun N : ℕ ↦ (1 / (n : ℝ)) - (1 : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (n : ℝ))) := by simpa using tendsto_const_nhds.sub h0
  have hhi : Filter.Tendsto (fun N : ℕ ↦ (1 / (n : ℝ)) + (1 : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (n : ℝ))) := by simpa using tendsto_const_nhds.add h0
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hlt : N < n * ((N + (n - 1 - m)) / n + 1) :=
      lt_of_le_of_lt (Nat.le_add_right N _) (Nat.lt_mul_div_succ (N + (n - 1 - m)) hn)
    have hmul : (N : ℝ) ≤ (n : ℝ) * ((((N + (n - 1 - m)) / n : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt.le
    have hle_div : 1 / (n : ℝ) ≤ ((((N + (n - 1 - m)) / n : ℕ) : ℝ) + 1) / (N : ℝ) := by
      rw [div_le_div_iff₀ hnR hN0]
      linarith
    calc
      1 / (n : ℝ) - 1 / (N : ℝ)
        ≤ ((((N + (n - 1 - m)) / n : ℕ) : ℝ) + 1) / (N : ℝ) - 1 / (N : ℝ) := by gcongr
      _ = (((N + (n - 1 - m)) / n : ℕ) : ℝ) / (N : ℝ) := by ring
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hleR : (n : ℝ) * (((N + (n - 1 - m)) / n : ℕ) : ℝ) ≤ (N : ℝ) + (n : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_div_le (N + (n - 1 - m)) n) (by omega)
    calc
      (((N + (n - 1 - m)) / n : ℕ) : ℝ) / (N : ℝ)
        = ((n : ℝ) * (((N + (n - 1 - m)) / n : ℕ) : ℝ)) / ((n : ℝ) * (N : ℝ)) := by
            field_simp [hnR.ne', hN0.ne']
      _ ≤ ((N : ℝ) + (n : ℝ)) / ((n : ℝ) * (N : ℝ)) := by gcongr
      _ = 1 / (n : ℝ) + 1 / (N : ℝ) := by field_simp [hnR.ne', hN0.ne']

/-- If `α` is normal in base `r`, every finite word `w : Fin n → Fin r` appears with asymptotic
frequency `1 / r ^ n`. -/
theorem IsNormalInBase.tendsto_wordCount_div {r : ℕ} {α : ℝ} (hα : IsNormalInBase r α)
    {n : ℕ} (w : Fin n → Fin r) :
    Filter.Tendsto (fun N : ℕ ↦ (wordCount r α w N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (r : ℝ) ^ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [wordCount_zero_length, pow_zero, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (div_self (by positivity)).symm
  · have hr : 1 < r := hα.one_lt
    have hsum_eq :
        (fun N : ℕ ↦ (wordCount r α w N : ℝ) / (N : ℝ)) = fun N : ℕ ↦
          ∑ m ∈ Finset.range n,
            (digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
                ((N + (n - 1 - m)) / n) : ℝ) / (N : ℝ) := by
      ext N
      rw [wordCount_eq_sum_digitCount hr α hn w N, Nat.cast_sum, Finset.sum_div]
    rw [hsum_eq]
    have hterm : ∀ m ∈ Finset.range n,
        Filter.Tendsto
          (fun N : ℕ ↦
            (digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
                ((N + (n - 1 - m)) / n) : ℝ) / (N : ℝ))
          Filter.atTop (nhds ((1 / (n : ℝ)) * (1 / (r : ℝ) ^ n))) := fun m _ ↦ by
      have hsn : IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) := hα.isSimplyNormal_pow_mul hn m
      have hfreq :=
        (hsn.tendsto_digitCount_div (Fin.radixBlockToNat_lt w)).comp
          (tendsto_residueCount_atTop (m := m) hn)
      have hprod := (tendsto_residueCount_div (m := m) hn).mul hfreq
      have hpow : (1 / ((r ^ n : ℕ) : ℝ)) = 1 / (r : ℝ) ^ n := by push_cast; rfl
      rw [hpow] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n] with N hN
      have hJ_pos : 0 < (N + (n - 1 - m)) / n :=
        (Nat.le_div_iff_mul_le hn).mpr (by omega)
      have hJR_ne : (((N + (n - 1 - m)) / n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
      have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_def]
      field_simp [hJR_ne, hNR_ne]
    have hsum_tend := tendsto_finsetSum (Finset.range n) hterm
    have hconst_sum : ∑ _m ∈ Finset.range n, (1 / (n : ℝ)) * (1 / (r : ℝ) ^ n) =
        1 / (r : ℝ) ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    rwa [hconst_sum] at hsum_tend

end WordFrequency

/-! ### Rational obstruction and separation witnesses -/

section RationalObstruction

/-- No rational real number is normal in any base `r`. -/
theorem not_isNormalInBase_of_rat {r : ℕ} {α : ℝ} (hα : ∃ q : ℚ, (q : ℝ) = α) :
    ¬ IsNormalInBase r α := by
  intro hnorm
  have hr : 1 < r := hnorm.one_lt
  have : NeZero r := ⟨by omega⟩
  obtain ⟨N₀, p, hp, hper⟩ :=
    (isEventuallyPeriodicDigits_digits_fract_iff_rat hr α).mpr hα
  let β : ℝ := (r : ℝ) ^ N₀ * α
  have hβ_per : Function.Periodic (digits (Int.fract β) r) p := fun i ↦ by
    rw [digits_fract_pow_mul hr α N₀ (i + p), digits_fract_pow_mul hr α N₀ i,
      show i + p + N₀ = i + N₀ + p by ring]
    exact hper (i + N₀) (Nat.le_add_left N₀ i)
  have hβ_mod : ∀ j t : ℕ, digits (Int.fract β) r (j * p + t) = digits (Int.fract β) r t := by
    intro j t
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (j + 1) * p + t = (j * p + t) + p by ring, hβ_per, ih]
  let w₀ : Fin p → Fin r := fun t ↦ digits (Int.fract β) r (t : ℕ)
  let c : ℕ := Fin.radixBlockToNat w₀
  have hc_lt : c < r ^ p := Fin.radixBlockToNat_lt w₀
  have hrp : 1 < r ^ p := Nat.one_lt_pow hp.ne' hr
  let d : ℕ := (c + 1) % r ^ p
  have hd_lt : d < r ^ p := Nat.mod_lt _ (by omega)
  have hd_ne : d ≠ c := by
    dsimp [d]
    by_cases hstep : c + 1 < r ^ p
    · rw [Nat.mod_eq_of_lt hstep]; omega
    · have hc1 : c + 1 = r ^ p := by omega
      rw [hc1, Nat.mod_self]; omega
  have : NeZero (r ^ p) := ⟨by omega⟩
  have hdigits_const : ∀ j : ℕ, (digits (Int.fract β) (r ^ p) j : ℕ) = c := fun j ↦ by
    have hstep := digits_fract_pow_mul_pow hr hp β 0 j
    simp only [pow_zero, one_mul] at hstep
    rw [hstep, Fin.val_radixBlockEquiv_apply]
    congr 1
    ext t
    exact congrArg Fin.val (hβ_mod j (t : ℕ))
  have hcnt_zero : ∀ J : ℕ, digitCount (r ^ p) β d J = 0 := fun J ↦ by
    rw [digitCount_eq_card_digits_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    rw [hdigits_const j] at hj
    exact hd_ne hj.symm
  have hlim := (hnorm.isSimplyNormal_pow_mul hp N₀).tendsto_digitCount_div hd_lt
  have hlim0 : Filter.Tendsto (fun J : ℕ ↦ (digitCount (r ^ p) β d J : ℝ) / (J : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [hcnt_zero, Nat.cast_zero, zero_div, tendsto_const_nhds]
  have hzero : (1 / ((r ^ p : ℕ) : ℝ)) = 0 := tendsto_nhds_unique hlim hlim0
  have hpos : (0 : ℝ) < 1 / ((r ^ p : ℕ) : ℝ) := by positivity
  linarith

/-- No rational number is normal in any base `r`. -/
theorem _root_.Rat.not_isNormalInBase (r : ℕ) (q : ℚ) : ¬ IsNormalInBase r (q : ℝ) :=
  not_isNormalInBase_of_rat ⟨q, rfl⟩

/-- No rational real number is absolutely normal. -/
theorem not_isAbsolutelyNormal_of_rat {α : ℝ} (hα : ∃ q : ℚ, (q : ℝ) = α) :
    ¬ IsAbsolutelyNormal α :=
  fun h ↦ not_isNormalInBase_of_rat hα (h.isNormalInBase one_lt_two)

/-- No rational number is absolutely normal. -/
theorem _root_.Rat.not_isAbsolutelyNormal (q : ℚ) : ¬ IsAbsolutelyNormal (q : ℝ) :=
  not_isAbsolutelyNormal_of_rat ⟨q, rfl⟩

/-- Greedy binary digits of `1 / 3` follow the alternating sequence `thirdBinaryDigits`. -/
theorem digits_one_third_two : digits (1 / 3 : ℝ) 2 = thirdBinaryDigits := by
  rw [← ofDigits_thirdBinaryDigits]
  exact digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_thirdBinaryDigits

private lemma card_filter_thirdBinaryDigits (d N : ℕ) (hd : d < 2) :
    ((Finset.range N).filter fun i ↦ (thirdBinaryDigits i : ℕ) = d).card =
      (N + (1 - d)) / 2 := by
  induction N with
  | zero =>
    have hd0 : 1 - d < 2 := by omega
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add,
      Nat.div_eq_of_lt hd0]
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hmem : N ∉ (Finset.range N).filter fun i ↦ (thirdBinaryDigits i : ℕ) = d :=
      fun h ↦ Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    by_cases hval : (thirdBinaryDigits N : ℕ) = d
    · simp only [hval, ↓reduceIte, Finset.card_insert_of_notMem hmem, ih]
      simp only [thirdBinaryDigits_apply] at hval
      split_ifs at hval with hmod <;> simp at hval <;> omega
    · simp only [hval, ↓reduceIte, ih]
      simp only [thirdBinaryDigits_apply] at hval
      split_ifs at hval with hmod <;> simp at hval <;> omega

/-- Separation witness: `1 / 3` is simply normal in base `2`. -/
theorem isSimplyNormal_two_one_third : IsSimplyNormal 2 (1 / 3 : ℝ) := by
  refine ⟨one_lt_two, fun b hb ↦ ?_⟩
  have hfract : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hcnt : ∀ N : ℕ, digitCount 2 (1 / 3 : ℝ) b N = (N + (2 - 1 - b)) / 2 := fun N ↦ by
    rw [digitCount_eq_card_digits_val, hfract, digits_one_third_two,
      card_filter_thirdBinaryDigits b N hb]
  simpa only [hcnt, Nat.cast_ofNat] using tendsto_residueCount_div (n := 2) (m := b) two_pos

private lemma one_third_digits_const {r : ℕ} [NeZero r] (hr : 1 < r) {c : ℕ} (hc : c < r)
    (hdiv : (c : ℝ) / ((r : ℝ) - 1) = 1 / 3) :
    digits (1 / 3 : ℝ) r = fun _ ↦ (⟨c, hc⟩ : Fin r) := by
  have hprop : IsProperDigits (fun _ : ℕ ↦ (⟨c, hc⟩ : Fin r)) := fun N ↦ ⟨N, le_rfl, by
    dsimp only
    by_contra hle
    have heq : c = r - 1 := by omega
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < r := by exact_mod_cast hr
      linarith
    rw [heq, Nat.cast_sub hr.le, Nat.cast_one, div_self hr1] at hdiv
    norm_num at hdiv⟩
  have hof : ofDigits (fun _ : ℕ ↦ (⟨c, hc⟩ : Fin r)) = 1 / 3 := by
    have h := ofDigits_eq_div_of_periodic hr Nat.zero_lt_one (a := fun _ : ℕ ↦ (⟨c, hc⟩ : Fin r))
      (fun _ ↦ rfl)
    simpa [hdiv] using h
  rw [← hof]
  exact digits_ofDigits_of_isProperDigits hr hprop

private lemma not_isSimplyNormal_one_third_of_const_nz {r : ℕ} [NeZero r] (hr : 1 < r)
    {c : ℕ} (hc : c < r) (hc0 : c ≠ 0) (hdiv : (c : ℝ) / ((r : ℝ) - 1) = 1 / 3) :
    ¬ IsSimplyNormal r (1 / 3 : ℝ) := by
  intro hsn
  have hdig := one_third_digits_const hr hc hdiv
  have hfract : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hcnt : ∀ N : ℕ, digitCount r (1 / 3 : ℝ) 0 N = 0 := fun N ↦ by
    rw [digitCount_eq_card_digits_val, hfract, hdig]
    simp [hc0]
  have hlim := hsn.tendsto_digitCount_div (by omega : 0 < r)
  have hlim0 : Filter.Tendsto (fun N : ℕ ↦ (digitCount r (1 / 3 : ℝ) 0 N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [hcnt, Nat.cast_zero, zero_div, tendsto_const_nhds]
  have hzero : (1 / (r : ℝ)) = 0 := tendsto_nhds_unique hlim hlim0
  have hpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  linarith

/-- Greedy base-`4` digits of `1 / 3` are identically `1`. -/
theorem digits_one_third_four : digits (1 / 3 : ℝ) 4 = fun _ ↦ (1 : Fin 4) :=
  one_third_digits_const (by decide) (by decide) (by norm_num)

/-- Separation witness: `1 / 3` is not simply normal in base `4`. -/
theorem not_isSimplyNormal_four_one_third : ¬ IsSimplyNormal 4 (1 / 3 : ℝ) :=
  not_isSimplyNormal_one_third_of_const_nz (c := 1) (by decide) (by decide) one_ne_zero
    (by norm_num)

/-- Greedy base-`10` digits of `1 / 3` are identically `3`. -/
theorem digits_one_third_ten : digits (1 / 3 : ℝ) 10 = fun _ ↦ (3 : Fin 10) :=
  one_third_digits_const (by decide) (by decide) (by norm_num)

/-- Separation witness: `1 / 3` is not simply normal in base `10`. -/
theorem not_isSimplyNormal_ten_one_third : ¬ IsSimplyNormal 10 (1 / 3 : ℝ) :=
  not_isSimplyNormal_one_third_of_const_nz (c := 3) (by decide) (by decide) (by decide)
    (by norm_num)

/-- Separation witness: `1 / 3` is simply normal in base `2` yet not normal in base `2`. -/
theorem not_isNormalInBase_two_one_third : ¬ IsNormalInBase 2 (1 / 3 : ℝ) :=
  fun h ↦ not_isSimplyNormal_four_one_third (by simpa using h.isSimplyNormal_pow_mul two_pos 0)

end RationalObstruction

end Real
