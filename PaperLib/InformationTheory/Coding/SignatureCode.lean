/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Int.Interval
import PaperLib.InformationTheory.Coding.PlotkinGriesmer

/-!
# Signature Codes for Noisy Adder Channels

Combinatorial theory of $q$-ary $t$-error-correcting signature codes (uniquely decodable codes for
the $n$-user noisy integer adder channel), including the ternary-difference characterization, the
Plotkin and box-packing converse bounds, block-diagonal composition, the recursive Cantor–Mills
construction of noiseless binary signature codes, and concrete non-vacuity and sharpness witnesses.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `InformationTheory.IsQaryMatrix`: predicate stating that every entry of a `k × n` integer matrix
  lies in `[0, q)`.
* `InformationTheory.IsBinaryVec`, `InformationTheory.IsTernaryVec`: coordinatewise `{0, 1}` and
  `{-1, 0, 1}` integer vector predicates.
* `InformationTheory.IsSignatureCode`: $q$-ary $t$-error-correcting signature-code predicate
  requiring disjoint radius-$t$ Hamming balls around `M *ᵥ u` for distinct binary vectors `u`.
* `InformationTheory.blockDiagRepeat`: $s$-fold block-diagonal repetition of an integer matrix.
* `InformationTheory.cantorMillsRows`, `InformationTheory.cantorMillsCols`,
  `InformationTheory.cantorMillsStep`, `InformationTheory.cantorMillsMatrix`: recursive row counts
  `2 ^ (m + 1) - 1`, column counts `m * 2 ^ m + 1`, doubling step, and Cantor–Mills binary
  signature matrices.
* `InformationTheory.ternaryTwoErrorMatrix`: concrete `5 × 2` ternary `2`-error-correcting witness
  attaining `k = 2 * t + 1`.

## Main results

* `InformationTheory.isSignatureCode_iff_ternary`: a $q$-ary matrix `M` is a $t$-error-correcting
  signature code if and only if `2 * t + 1 ≤ hammingNorm (M *ᵥ z)` for all nonzero ternary `z`.
* `InformationTheory.IsSignatureCode.two_mul_add_one_le_length`,
  `InformationTheory.IsSignatureCode.col_injective`: block-length lower bound `2 * t + 1 ≤ k` and
  column injectivity.
* `InformationTheory.IsSignatureCode.plotkin_mul_le`: Plotkin converse bound
  `q * (n - 1) * (2 * t + 1) ≤ k * (q - 1) * n` for `2 ≤ n` and `2 ≤ q`.
* `InformationTheory.IsSignatureCode.card_subset_mul_sum_choose_le`,
  `InformationTheory.IsSignatureCode.two_pow_mul_sum_choose_le`: box-packing / Hamming-ball
  counting converse bounds.
* `InformationTheory.IsSignatureCode.reindex`,
  `InformationTheory.IsSignatureCode.submatrix_cols`,
  `InformationTheory.IsSignatureCode.blockDiag`,
  `InformationTheory.IsSignatureCode.blockDiagRepeat`: closure of signature codes under reindexing,
  column restriction, and block-diagonal stacking.
* `InformationTheory.isSignatureCode_cantorMillsMatrix`,
  `InformationTheory.exists_cantorMills_block_signatureCode`: noiseless binary decodability of
  every Cantor–Mills matrix and arbitrary-user block-diagonal signature codes.
* `InformationTheory.isSignatureCode_cantorMillsMatrix_one`,
  `InformationTheory.isSignatureCode_ternaryTwoErrorMatrix`,
  `InformationTheory.not_isSignatureCode_allOnes_fin_two`: concrete positive and negative witnesses.

## References

* [D. G. Cantor and W. H. Mills, *Determination of a Subset from Certain Combinatorial
  Properties*, Canadian Journal of Mathematics 18 (1966), 42–48,
  doi:10.4153/CJM-1966-007-2]
* [M. Plotkin, *Binary codes with specified minimum distance*, IRE Transactions on Information
  Theory 6 (1960), 445–450, doi:10.1109/TIT.1960.1057584]
* [T. Kasami, S. Lin, V. K. Wei, and S. Yamamura, *Graph theoretic approaches to the code
  construction for the two-user multiple-access binary adder channel*, IEEE Transactions on
  Information Theory 29 (1983), 114–130, doi:10.1109/TIT.1983.1056614]
* [J. Fan, Y. Gu, M. Hachimori, and Y. Miao, *Signature Codes for Weighted Binary Adder Channel
  and Multimedia Fingerprinting*, IEEE Transactions on Information Theory 67 (2021), 200–216,
  doi:10.1109/TIT.2020.3033445]
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3]
* [W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7]
-/

public section

open scoped Matrix

namespace InformationTheory

/-! ### $q$-ary matrices, binary/ternary vectors, and signature codes -/

section Definitions

/-- An integer matrix `M : Matrix (Fin k) (Fin n) ℤ` is $q$-ary if `0 ≤ M i j < q` for all
entries. -/
@[expose]
def IsQaryMatrix {k n : ℕ} (q : ℕ) (M : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  ∀ i j, 0 ≤ M i j ∧ M i j < (q : ℤ)

/-- Definitional expansion of `InformationTheory.IsQaryMatrix`. -/
theorem isQaryMatrix_def {k n : ℕ} (q : ℕ) (M : Matrix (Fin k) (Fin n) ℤ) :
    IsQaryMatrix q M = ∀ i j, 0 ≤ M i j ∧ M i j < (q : ℤ) := (rfl)

/-- Unfolding characterization of `InformationTheory.IsQaryMatrix`. -/
theorem isQaryMatrix_iff {k n q : ℕ} {M : Matrix (Fin k) (Fin n) ℤ} :
    IsQaryMatrix q M ↔ ∀ i j, 0 ≤ M i j ∧ M i j < (q : ℤ) := Iff.rfl

/-- Every `k × 0` integer matrix is vacuously $q$-ary. -/
@[simp]
theorem isQaryMatrix_zero_cols {k q : ℕ} (M : Matrix (Fin k) (Fin 0) ℤ) : IsQaryMatrix q M :=
  fun _ j ↦ Fin.elim0 j

/-- Monotonicity of `IsQaryMatrix` in `q`. -/
theorem IsQaryMatrix.mono {k n q₁ q₂ : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (hM : IsQaryMatrix q₁ M) (hq : q₁ ≤ q₂) : IsQaryMatrix q₂ M := fun i j ↦
  ⟨(hM i j).1, lt_of_lt_of_le (hM i j).2 (Nat.cast_le.mpr hq)⟩

/-- An integer vector `u : Fin n → ℤ` is binary if every coordinate equals `0` or `1`. -/
@[expose]
def IsBinaryVec {n : ℕ} (u : Fin n → ℤ) : Prop := ∀ j, u j = 0 ∨ u j = 1

/-- Definitional expansion of `InformationTheory.IsBinaryVec`. -/
theorem isBinaryVec_def {n : ℕ} (u : Fin n → ℤ) : IsBinaryVec u = ∀ j, u j = 0 ∨ u j = 1 := (rfl)

/-- Unfolding characterization of `InformationTheory.IsBinaryVec`. -/
theorem isBinaryVec_iff {n : ℕ} {u : Fin n → ℤ} : IsBinaryVec u ↔ ∀ j, u j = 0 ∨ u j = 1 := Iff.rfl

/-- The zero vector is binary. -/
@[simp]
theorem isBinaryVec_zero {n : ℕ} : IsBinaryVec (0 : Fin n → ℤ) := fun _ ↦ Or.inl rfl

/-- A standard unit basis vector `Pi.single j 1` is binary. -/
@[simp]
theorem isBinaryVec_single {n : ℕ} (j : Fin n) : IsBinaryVec (Pi.single j (1 : ℤ) : Fin n → ℤ) :=
  fun i ↦ by by_cases hij : i = j <;> simp [hij]

/-- Entrywise complement `fun j ↦ 1 - u j` preserves binary vectors. -/
theorem IsBinaryVec.one_sub {n : ℕ} {u : Fin n → ℤ} (hu : IsBinaryVec u) :
    IsBinaryVec (fun j ↦ 1 - u j) := fun j ↦ by rcases hu j with h | h <;> simp [h]

/-- An integer vector `z : Fin n → ℤ` is ternary if every coordinate lies in `{-1, 0, 1}`. -/
@[expose]
def IsTernaryVec {n : ℕ} (z : Fin n → ℤ) : Prop := ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1

/-- Definitional expansion of `InformationTheory.IsTernaryVec`. -/
theorem isTernaryVec_def {n : ℕ} (z : Fin n → ℤ) :
    IsTernaryVec z = ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1 := (rfl)

/-- Unfolding characterization of `InformationTheory.IsTernaryVec`. -/
theorem isTernaryVec_iff {n : ℕ} {z : Fin n → ℤ} :
    IsTernaryVec z ↔ ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1 := Iff.rfl

/-- The zero vector is ternary. -/
@[simp]
theorem isTernaryVec_zero {n : ℕ} : IsTernaryVec (0 : Fin n → ℤ) := fun _ ↦ Or.inr (Or.inl rfl)

/-- A positive unit vector `Pi.single j 1` is ternary. -/
@[simp]
theorem isTernaryVec_single_one {n : ℕ} (j : Fin n) :
    IsTernaryVec (Pi.single j (1 : ℤ) : Fin n → ℤ) :=
  fun i ↦ by by_cases hij : i = j <;> simp [hij]

/-- Negation preserves ternary vectors. -/
theorem IsTernaryVec.neg {n : ℕ} {z : Fin n → ℤ} (hz : IsTernaryVec z) : IsTernaryVec (-z) :=
  fun j ↦ by rcases hz j with h | h | h <;> simp [h]

/-- The difference of two binary vectors is ternary. -/
theorem IsBinaryVec.sub_isTernaryVec {n : ℕ} {u₁ u₂ : Fin n → ℤ}
    (h₁ : IsBinaryVec u₁) (h₂ : IsBinaryVec u₂) : IsTernaryVec (u₁ - u₂) := fun j ↦ by
  simp only [Pi.sub_apply]
  rcases h₁ j with ha | ha <;> rcases h₂ j with hb | hb <;> omega

/-- Every ternary vector `z` is the difference `u₁ - u₂` of two binary vectors. -/
theorem exists_sub_eq_of_isTernaryVec {n : ℕ} {z : Fin n → ℤ} (hz : IsTernaryVec z) :
    ∃ u₁ u₂ : Fin n → ℤ, IsBinaryVec u₁ ∧ IsBinaryVec u₂ ∧ u₁ - u₂ = z :=
  ⟨fun j ↦ if z j = 1 then 1 else 0, fun j ↦ if z j = -1 then 1 else 0,
    fun j ↦ by dsimp only; split_ifs <;> simp, fun j ↦ by dsimp only; split_ifs <;> simp,
    by ext j; simp only [Pi.sub_apply]; rcases hz j with h | h | h <;> simp [h]⟩

/-- A $q$-ary matrix `M : Matrix (Fin k) (Fin n) ℤ` is a $q$-ary $t$-error-correcting
signature code if distinct binary vectors `u₁ ≠ u₂` produce disjoint Hamming balls of radius `t`
around `M *ᵥ u₁` and `M *ᵥ u₂` in `ℤ^k`. -/
@[expose]
def IsSignatureCode {k n : ℕ} (q t : ℕ) (M : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  IsQaryMatrix q M ∧ ∀ u₁ u₂ : Fin n → ℤ, IsBinaryVec u₁ → IsBinaryVec u₂ → u₁ ≠ u₂ →
    ∀ e₁ e₂ : Fin k → ℤ, hammingNorm e₁ ≤ t → hammingNorm e₂ ≤ t → M *ᵥ u₁ + e₁ ≠ M *ᵥ u₂ + e₂

/-- Definitional expansion of `InformationTheory.IsSignatureCode`. -/
theorem isSignatureCode_def {k n : ℕ} (q t : ℕ) (M : Matrix (Fin k) (Fin n) ℤ) :
    IsSignatureCode q t M = (IsQaryMatrix q M ∧ ∀ u₁ u₂ : Fin n → ℤ, IsBinaryVec u₁ →
      IsBinaryVec u₂ → u₁ ≠ u₂ → ∀ e₁ e₂ : Fin k → ℤ, hammingNorm e₁ ≤ t → hammingNorm e₂ ≤ t →
        M *ᵥ u₁ + e₁ ≠ M *ᵥ u₂ + e₂) := (rfl)

/-- Unfolding characterization of `InformationTheory.IsSignatureCode`. -/
theorem isSignatureCode_iff {k n q t : ℕ} {M : Matrix (Fin k) (Fin n) ℤ} :
    IsSignatureCode q t M ↔ IsQaryMatrix q M ∧ ∀ u₁ u₂ : Fin n → ℤ, IsBinaryVec u₁ →
      IsBinaryVec u₂ → u₁ ≠ u₂ → ∀ e₁ e₂ : Fin k → ℤ, hammingNorm e₁ ≤ t → hammingNorm e₂ ≤ t →
        M *ᵥ u₁ + e₁ ≠ M *ᵥ u₂ + e₂ := Iff.rfl

/-- Every `k × 0` matrix is vacuously a signature code for any `q` and `t`. -/
@[simp]
theorem isSignatureCode_zero_cols {k q t : ℕ} (M : Matrix (Fin k) (Fin 0) ℤ) :
    IsSignatureCode q t M :=
  ⟨isQaryMatrix_zero_cols M, fun u₁ u₂ _ _ hne ↦ False.elim (hne (Subsingleton.elim u₁ u₂))⟩

/-- The `k × n` zero matrix is a signature code if and only if `n = 0`. -/
@[simp, grind =]
theorem isSignatureCode_zero_iff {k n q t : ℕ} :
    IsSignatureCode q t (0 : Matrix (Fin k) (Fin n) ℤ) ↔ n = 0 := by
  refine ⟨fun hM ↦ ?_, fun h0 ↦ h0 ▸ isSignatureCode_zero_cols 0⟩
  by_contra hn
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hne : (0 : Fin n → ℤ) ≠ Pi.single j₀ (1 : ℤ) :=
    fun heq ↦ by have h0 := congrFun heq j₀; simp at h0
  have hcontra := hM.2 0 (Pi.single j₀ (1 : ℤ) : Fin n → ℤ)
    isBinaryVec_zero (isBinaryVec_single j₀) hne 0 0 (by simp) (by simp)
  simp only [Matrix.zero_mulVec, add_zero] at hcontra
  exact hcontra rfl

/-- Error-correction monotonicity: a $t₂$-error-correcting signature code is also
$t₁$-error-correcting for `t₁ ≤ t₂`. -/
theorem IsSignatureCode.mono_t {k n q t₁ t₂ : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (hM : IsSignatureCode q t₂ M) (ht : t₁ ≤ t₂) : IsSignatureCode q t₁ M :=
  ⟨hM.1, fun u₁ u₂ hu₁ hu₂ hne e₁ e₂ he₁ he₂ ↦
    hM.2 u₁ u₂ hu₁ hu₂ hne e₁ e₂ (he₁.trans ht) (he₂.trans ht)⟩

/-- Alphabet monotonicity: a $q₁$-ary signature code is also $q₂$-ary for `q₁ ≤ q₂`. -/
theorem IsSignatureCode.mono_q {k n q₁ q₂ t : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (hM : IsSignatureCode q₁ t M) (hq : q₁ ≤ q₂) : IsSignatureCode q₂ t M :=
  ⟨hM.1.mono hq, hM.2⟩

end Definitions

/-! ### Ternary-difference equivalence and elementary corollaries -/

section TernaryCharacterization

/-- Characterization of $q$-ary $t$-error-correcting signature codes via ternary differences:
`M` is a signature code if and only if `M` is $q$-ary and `hammingNorm (M *ᵥ z) ≥ 2 * t + 1`
for every nonzero ternary vector `z : Fin n → ℤ`. -/
theorem isSignatureCode_iff_ternary {k n : ℕ} (q t : ℕ) (M : Matrix (Fin k) (Fin n) ℤ) :
    IsSignatureCode q t M ↔ IsQaryMatrix q M ∧
      ∀ z : Fin n → ℤ, IsTernaryVec z → z ≠ 0 → 2 * t + 1 ≤ hammingNorm (M *ᵥ z) := by
  classical
  refine ⟨fun hM ↦ ⟨hM.1, fun z hz hz0 ↦ ?_⟩,
    fun ⟨hQ, hT⟩ ↦ ⟨hQ, fun u₁ u₂ hu₁ hu₂ hu12 e₁ e₂ he₁ he₂ heq ↦ ?_⟩⟩
  · -- Step 1: decompose ternary `z` as `u₁ - u₂` and split the support of `M *ᵥ z` into two
    -- disjoint pieces of size at most `t`.
    obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := exists_sub_eq_of_isTernaryVec hz
    have hu12 : u₁ ≠ u₂ := sub_ne_zero.mp hz0
    by_contra hlt
    have hle : hammingNorm (M *ᵥ (u₁ - u₂)) ≤ 2 * t := by omega
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ (M *ᵥ (u₁ - u₂)) i ≠ 0
    have hScard : S.card ≤ 2 * t := hle
    have hsplit : ∃ S₁ S₂ : Finset (Fin k),
        S₁ ∪ S₂ = S ∧ Disjoint S₁ S₂ ∧ S₁.card ≤ t ∧ S₂.card ≤ t := by
      rcases le_or_gt S.card t with hst | hts
      · exact ⟨S, ∅, Finset.union_empty S, Finset.disjoint_empty_right S, hst, Nat.zero_le t⟩
      · obtain ⟨S₁, hS₁S, hS₁card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hts)
        exact ⟨S₁, S \ S₁, Finset.union_sdiff_of_subset hS₁S, Finset.disjoint_sdiff,
          le_of_eq hS₁card, by rw [Finset.card_sdiff_of_subset hS₁S]; omega⟩
    obtain ⟨S₁, S₂, hSunion, hSdisj, hS₁t, hS₂t⟩ := hsplit
    -- Step 2: construct colliding noise vectors `e₁`, `e₂` supported on `S₁`, `S₂`.
    let e₁ : Fin k → ℤ := fun i ↦ if i ∈ S₁ then -(M *ᵥ (u₁ - u₂)) i else 0
    let e₂ : Fin k → ℤ := fun i ↦ if i ∈ S₂ then (M *ᵥ (u₁ - u₂)) i else 0
    have hsub (T : Finset (Fin k)) (g : Fin k → ℤ) (hg : ∀ i, i ∉ T → g i = 0) :
        hammingNorm g ≤ T.card := Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiT
      exact hi (hg i hiT)
    refine hM.2 u₁ u₂ hu₁ hu₂ hu12 e₁ e₂
      ((hsub S₁ e₁ fun i hi ↦ by simp [e₁, hi]).trans hS₁t)
      ((hsub S₂ e₂ fun i hi ↦ by simp [e₂, hi]).trans hS₂t) ?_
    ext i
    have hdiff : (M *ᵥ u₁) i - (M *ᵥ u₂) i = (M *ᵥ (u₁ - u₂)) i := by
      rw [Matrix.mulVec_sub]; rfl
    simp only [Pi.add_apply, e₁, e₂]
    by_cases hi₁ : i ∈ S₁
    · have hi₂ : i ∉ S₂ := Finset.disjoint_left.mp hSdisj hi₁
      simp only [hi₁, ↓reduceIte, hi₂]; omega
    · by_cases hi₂ : i ∈ S₂
      · simp only [hi₁, ↓reduceIte, hi₂]; omega
      · have hiS : i ∉ S := by rw [← hSunion, Finset.mem_union]; tauto
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, S] at hiS
        simp only [hi₁, ↓reduceIte, hi₂]; omega
  · -- Converse: apply the Hamming-distance triangle inequality to `M *ᵥ (u₁ - u₂) = -e₁ + e₂`.
    have hnorm := hT (u₁ - u₂) (hu₁.sub_isTernaryVec hu₂) (sub_ne_zero.mpr hu12)
    have hmul : M *ᵥ (u₁ - u₂) = -e₁ + e₂ := by
      ext i
      have hi : (M *ᵥ u₁) i + e₁ i = (M *ᵥ u₂) i + e₂ i := congrFun heq i
      have hsub : (M *ᵥ (u₁ - u₂)) i = (M *ᵥ u₁) i - (M *ᵥ u₂) i := by rw [Matrix.mulVec_sub]; rfl
      simp only [Pi.add_apply, Pi.neg_apply]; omega
    have htri : hammingNorm (-e₁ + e₂) ≤ 2 * t := by
      rw [← hammingDist_eq_hammingNorm]
      have hd := hammingDist_triangle_left e₁ e₂ 0
      simp only [hammingDist_zero_left] at hd; omega
    rw [hmul] at hnorm; omega

/-- The identity matrix `1 : Matrix (Fin n) (Fin n) ℤ` is a noiseless $q$-ary signature code
whenever `2 ≤ q`. -/
theorem isSignatureCode_one {n q : ℕ} (hq : 2 ≤ q) :
    IsSignatureCode q 0 (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [isSignatureCode_iff_ternary]
  refine ⟨fun i j ↦ ?_, fun z _ hz0 ↦ ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> omega
  · rw [Matrix.one_mulVec]; have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0; omega

/-- For nonempty dimension `n`, the identity matrix is a $q$-ary $t$-error-correcting signature
code if and only if `2 ≤ q` and `t = 0`. -/
@[simp, grind =]
theorem isSignatureCode_one_iff {n q t : ℕ} [NeZero n] :
    IsSignatureCode q t (1 : Matrix (Fin n) (Fin n) ℤ) ↔ 2 ≤ q ∧ t = 0 := by
  refine ⟨fun hM ↦ ?_, fun ⟨hq, ht⟩ ↦ ht ▸ isSignatureCode_one hq⟩
  have hq : 2 ≤ q := by have h00 := hM.1 0 0; rw [Matrix.one_apply_eq] at h00; omega
  have hnorm : hammingNorm (Pi.single 0 (1 : ℤ) : Fin n → ℤ) = 1 := by
    rw [hammingNorm, Finset.card_eq_one]; refine ⟨0, ?_⟩; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : i = 0 <;> simp [hi]
  have htern := ((isSignatureCode_iff_ternary q t 1).mp hM).2
    (Pi.single 0 (1 : ℤ) : Fin n → ℤ) (isTernaryVec_single_one 0)
    (fun heq ↦ by have h0 := congrFun heq (0 : Fin n); simp at h0)
  rw [Matrix.one_mulVec, hnorm] at htern; exact ⟨hq, by omega⟩

private lemma two_mul_add_one_le_length_of_pos {k n q t : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) (hn : 0 < n) : 2 * t + 1 ≤ k := by
  let j₀ : Fin n := ⟨0, hn⟩
  have h1 := ((isSignatureCode_iff_ternary q t M).mp hM).2
    (Pi.single j₀ (1 : ℤ) : Fin n → ℤ) (isTernaryVec_single_one j₀)
    (fun heq ↦ by have h0 := congrFun heq j₀; simp at h0)
  exact h1.trans ((hammingNorm_le_card_fintype (x := M *ᵥ _)).trans_eq (Fintype.card_fin k))

private lemma pos_of_isSignatureCode {k n q t : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) (hn : 0 < n) : 0 < q := by
  have hk : 0 < k := by have hlen := two_mul_add_one_le_length_of_pos hM hn; omega
  have h00 := hM.1 ⟨0, hk⟩ ⟨0, hn⟩; omega

/-- Any $q$-ary $t$-error-correcting signature code with `n ≥ 2` columns requires block length
`k ≥ 2 * t + 1`. -/
theorem IsSignatureCode.two_mul_add_one_le_length {k n q t : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) (hn : 2 ≤ n) : 2 * t + 1 ≤ k :=
  two_mul_add_one_le_length_of_pos hM (by omega)

/-- The columns of any signature code are pairwise distinct. -/
theorem IsSignatureCode.col_injective {k n q t : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (hM : IsSignatureCode q t M) :
    Function.Injective (fun j : Fin n ↦ fun i : Fin k ↦ M i j) := by
  intro j₁ j₂ hcol; by_contra hne
  let z : Fin n → ℤ := Pi.single j₁ 1 - Pi.single j₂ 1
  have hmul : M *ᵥ z = 0 := by
    ext i; have hi : M i j₁ = M i j₂ := congrFun hcol i
    simp only [z, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply]; omega
  have hnorm := ((isSignatureCode_iff_ternary q t M).mp hM).2 z
    ((isBinaryVec_single j₁).sub_isTernaryVec (isBinaryVec_single j₂))
    (fun heq ↦ by have h1 := congrFun heq j₁; simp [z, Ne.symm hne] at h1)
  rw [hmul, hammingNorm_zero] at hnorm; omega

end TernaryCharacterization

/-! ### Plotkin converse bound for $q$-ary signature codes -/

section PlotkinBound

/-- Plotkin converse bound for $q$-ary $t$-error-correcting signature codes: for `2 ≤ n` and
`2 ≤ q`, `q * (n - 1) * (2 * t + 1) ≤ k * (q - 1) * n`. -/
theorem IsSignatureCode.plotkin_mul_le {k n q t : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (hM : IsSignatureCode q t M) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    q * (n - 1) * (2 * t + 1) ≤ k * (q - 1) * n := by
  let colFin : Fin n → (Fin k → Fin q) := fun j i ↦
    ⟨(M i j).toNat, by have hij := hM.1 i j; omega⟩
  have hcol_eq : ∀ j₁ j₂ i, colFin j₁ i = colFin j₂ i ↔ M i j₁ = M i j₂ := by
    intro j₁ j₂ i; have h₁ := hM.1 i j₁; have h₂ := hM.1 i j₂
    simp only [colFin, Fin.mk.injEq]; omega
  have hinj : Function.Injective colFin := fun j₁ j₂ heq ↦
    hM.col_injective (funext fun i ↦ (hcol_eq j₁ j₂ i).mp (congrFun heq i))
  let C : Set (Fin k → Fin q) := Set.range colFin
  have hcard : Nat.card C = n := by
    rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hC_nontriv : C.Nontrivial := by
    let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
    exact ⟨colFin j₀, ⟨j₀, rfl⟩, colFin j₁, ⟨j₁, rfl⟩,
      hinj.ne fun heq ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val heq; omega⟩
  have hdist : 2 * t + 1 ≤ C.hammingMinDist := by
    refine (Set.le_hammingMinDist_iff hC_nontriv).mpr ?_
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    have hj12 : j₁ ≠ j₂ := fun h ↦ hne (congrArg colFin h)
    let z : Fin n → ℤ := Pi.single j₁ 1 - Pi.single j₂ 1
    have hnorm := ((isSignatureCode_iff_ternary q t M).mp hM).2 z
      ((isBinaryVec_single j₁).sub_isTernaryVec (isBinaryVec_single j₂))
      (fun heq ↦ by have h1 := congrFun heq j₁; simp [z, Ne.symm hj12] at h1)
    have hsame : hammingNorm (M *ᵥ z) = hammingDist (colFin j₁) (colFin j₂) := by
      simp only [hammingNorm, hammingDist]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hcol_eq]
      have hmul_i : (M *ᵥ z) i = M i j₁ - M i j₂ := by simp [z, Matrix.mulVec_sub]
      rw [hmul_i]; exact sub_ne_zero
    exact hsame ▸ hnorm
  have hplot := TauCeti.plotkin_mul_sub_one_le C
  simp only [Fintype.card_fin, hcard] at hplot
  calc q * (n - 1) * (2 * t + 1) = q * (2 * t + 1) * (n - 1) := by ring
    _ ≤ q * C.hammingMinDist * (n - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q hdist)
    _ ≤ k * (q - 1) * n := hplot

end PlotkinBound

/-! ### Box-packing / Hamming-ball counting converse bound -/

section BoxPackingBound

private lemma card_box_ball {k D t : ℕ} (ht : t ≤ k) (a x : Fin k → ℤ)
    (hx : ∀ i : Fin k, a i ≤ x i ∧ x i ≤ a i + (D : ℤ)) :
    ((Fintype.piFinset fun i : Fin k ↦ Finset.Icc (a i) (a i + (D : ℤ))).filter
      fun y ↦ hammingDist y x ≤ t).card =
      ∑ j ∈ Finset.range (t + 1), k.choose j * D ^ j := by
  classical
  let I : Fin k → Finset ℤ := fun i ↦ Finset.Icc (a i) (a i + (D : ℤ))
  let ball : Finset (Fin k → ℤ) := (Fintype.piFinset I).filter fun y ↦ hammingDist y x ≤ t
  let supp : (Fin k → ℤ) → Finset (Fin k) := fun y ↦ Finset.univ.filter fun i ↦ y i ≠ x i
  let P : Finset (Finset (Fin k)) :=
    (Finset.univ : Finset (Fin k)).powerset.filter fun S ↦ S.card ≤ t
  have hx_mem (i : Fin k) : x i ∈ I i := by simp only [I, Finset.mem_Icc]; exact hx i
  -- Step 1: partition `ball` by disagreement support `supp y ∈ P`, with fiber size `D ^ S.card`.
  have hmaps : ∀ y ∈ ball, supp y ∈ P := fun y hy ↦ by
    simp only [ball, P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      at hy ⊢
    exact hy.2
  have hfiber (S : Finset (Fin k)) (hSP : S ∈ P) :
      (ball.filter fun y ↦ supp y = S).card = D ^ S.card := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hSP
    have hfib_eq : (ball.filter fun y ↦ supp y = S) =
        Fintype.piFinset fun i : Fin k ↦ if i ∈ S then (I i).erase (x i) else {x i} := by
      ext y; simp only [Finset.mem_filter, ball, Fintype.mem_piFinset]
      refine ⟨fun ⟨⟨hyI, _⟩, rfl⟩ i ↦ ?_, fun hy ↦ ?_⟩
      · by_cases hi : i ∈ supp y
        · rw [ite_eq_left hi]
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_erase.mpr ⟨hi, hyI i⟩
        · rw [ite_eq_right hi]
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact Finset.mem_singleton.mpr hi
      · have hsupp : supp y = S := by
          ext i; specialize hy i
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · rw [ite_eq_left hi, Finset.mem_erase] at hy; simp [hi, hy.1]
          · rw [ite_eq_right hi, Finset.mem_singleton] at hy; simp [hi, hy]
        refine ⟨⟨fun i ↦ ?_, ?_⟩, hsupp⟩
        · specialize hy i; by_cases hi : i ∈ S
          · rw [ite_eq_left hi] at hy; exact Finset.mem_of_mem_erase hy
          · rw [ite_eq_right hi, Finset.mem_singleton] at hy; exact hy ▸ hx_mem i
        · change (supp y).card ≤ t; rw [hsupp]; exact hSP
    have herase (i : Fin k) : ((I i).erase (x i)).card = D := by
      rw [Finset.card_erase_of_mem (hx_mem i)]; simp only [I, Int.card_Icc]; omega
    rw [hfib_eq, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_singleton, herase]
    rw [Finset.prod_ite _ _]; simp
  -- Step 2: group subsets `S ∈ P` by cardinality `j ≤ t` to obtain `∑ j ≤ t, k.choose j * D ^ j`.
  calc ball.card = ∑ S ∈ P, D ^ S.card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]; exact Finset.sum_congr rfl hfiber
    _ = ∑ j ∈ Finset.range (k + 1), ∑ S ∈ P with S.card = j, D ^ S.card :=
        (Finset.sum_fiberwise_of_maps_to (fun S _ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))) _).symm
    _ = ∑ j ∈ Finset.range (t + 1), ∑ S ∈ P with S.card = j, D ^ S.card := by
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ht)) ?_).symm
        intro j hj hjt; simp only [Finset.mem_range, not_lt] at hj hjt
        have hemp : (P.filter fun S ↦ S.card = j) = ∅ := by
          ext S; simp only [P, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hcard; omega
        simp [hemp]
    _ = ∑ j ∈ Finset.range (t + 1), k.choose j * D ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hfilt : (P.filter fun S ↦ S.card = j) =
            Finset.powersetCard j (Finset.univ : Finset (Fin k)) := by
          ext S; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_powersetCard]; omega
        rw [hfilt, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- Box-packing / Hamming-ball counting converse bound: for any subset `U` of binary vectors
whose images `M *ᵥ u` lie in the coordinatewise box `a i ≤ (M *ᵥ u) i ≤ a i + D`,
`U.card * ∑ j ∈ range (t + 1), k.choose j * D ^ j ≤ (D + 1) ^ k`. -/
theorem IsSignatureCode.card_subset_mul_sum_choose_le {k n q t D : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) (ht : t ≤ k)
    (U : Finset (Fin n → ℤ)) (hU_bin : ∀ u ∈ U, IsBinaryVec u) (a : Fin k → ℤ)
    (hU_box : ∀ u ∈ U, ∀ i : Fin k, a i ≤ (M *ᵥ u) i ∧ (M *ᵥ u) i ≤ a i + (D : ℤ)) :
    U.card * (∑ j ∈ Finset.range (t + 1), k.choose j * D ^ j) ≤ (D + 1) ^ k := by
  classical
  let I : Fin k → Finset ℤ := fun i ↦ Finset.Icc (a i) (a i + (D : ℤ))
  let box : Finset (Fin k → ℤ) := Fintype.piFinset I
  let ball : (Fin n → ℤ) → Finset (Fin k → ℤ) :=
    fun u ↦ box.filter fun y ↦ hammingDist y (M *ᵥ u) ≤ t
  have hbox_card : box.card = (D + 1) ^ k := by
    rw [Fintype.card_piFinset]
    have hI (i : Fin k) : (I i).card = D + 1 := by simp only [I, Int.card_Icc]; omega
    simp [hI]
  have hdisj : Set.PairwiseDisjoint (U : Set (Fin n → ℤ)) ball := by
    intro u₁ hu₁ u₂ hu₂ hne; change Disjoint (ball u₁) (ball u₂); rw [Finset.disjoint_left]
    intro y hy₁ hy₂; simp only [ball, Finset.mem_filter] at hy₁ hy₂
    have hdn (v : Fin k → ℤ) : hammingNorm (y - v) = hammingDist y v := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_neg_add]
    exact hM.2 u₁ u₂ (hU_bin u₁ hu₁) (hU_bin u₂ hu₂) hne
      (y - M *ᵥ u₁) (y - M *ᵥ u₂) (hdn _ ▸ hy₁.2) (hdn _ ▸ hy₂.2) (by ext i; simp)
  have hsub : U.biUnion ball ⊆ box := fun y hy ↦ by
    obtain ⟨u, _, hyu⟩ := Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp hyu).1
  calc U.card * (∑ j ∈ Finset.range (t + 1), k.choose j * D ^ j)
      = ∑ _u ∈ U, (∑ j ∈ Finset.range (t + 1), k.choose j * D ^ j) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ U, (ball u).card :=
        (Finset.sum_congr rfl fun u hu ↦ card_box_ball ht a (M *ᵥ u) (hU_box u hu)).symm
    _ = (U.biUnion ball).card := (Finset.card_biUnion hdisj).symm
    _ ≤ box.card := Finset.card_le_card hsub
    _ = (D + 1) ^ k := hbox_card

/-- Full binary-input box-packing converse bound for $q$-ary $t$-error-correcting signature
codes: `2 ^ n * ∑ j ∈ range (t + 1), k.choose j * (n * (q - 1)) ^ j ≤ (n * (q - 1) + 1) ^ k`. -/
theorem IsSignatureCode.two_pow_mul_sum_choose_le {k n q t : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) (hq : 1 ≤ q) :
    2 ^ n * (∑ j ∈ Finset.range (t + 1), k.choose j * (n * (q - 1)) ^ j) ≤
      (n * (q - 1) + 1) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_mul, zero_mul, zero_add, one_pow]
    rw [Finset.sum_eq_single 0 _ (fun h0 ↦ by simp at h0)]
    · simp
    · intro j _ hj0; simp [hj0]
  · have ht : t ≤ k := by have hk := two_mul_add_one_le_length_of_pos hM hn; omega
    let U : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℤ)
    have hU_card : U.card = 2 ^ n := by
      rw [Fintype.card_piFinset, Finset.card_pair zero_ne_one]; simp
    have hU_bin : ∀ u ∈ U, IsBinaryVec u := fun u hu j ↦ by simpa using Fintype.mem_piFinset.mp hu j
    have hU_box : ∀ u ∈ U, ∀ i : Fin k,
        (0 : ℤ) ≤ (M *ᵥ u) i ∧ (M *ᵥ u) i ≤ 0 + ((n * (q - 1) : ℕ) : ℤ) := by
      intro u hu i; have hbin := hU_bin u hu
      change (0 : ℤ) ≤ ∑ j : Fin n, M i j * u j ∧
        ∑ j : Fin n, M i j * u j ≤ 0 + ((n * (q - 1) : ℕ) : ℤ)
      refine ⟨Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
      · have hMij := hM.1 i j; rcases hbin j with h0 | h1
        · simp [h0]
        · simp [h1, hMij.1]
      · rw [zero_add]
        have hsum := Finset.sum_le_card_nsmul Finset.univ (fun j ↦ M i j * u j)
          ((q - 1 : ℕ) : ℤ) fun j _ ↦ by
            have hMij := hM.1 i j; rcases hbin j with h0 | h1
            · simp only [h0, mul_zero]; exact Nat.cast_nonneg (q - 1)
            · simp only [h1, mul_one]; omega
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; exact hsum
    simpa only [hU_card] using hM.card_subset_mul_sum_choose_le ht U hU_bin 0 hU_box

end BoxPackingBound

/-! ### Block-diagonal composition and Cantor–Mills recursive binary signature codes -/

section CompositionAndCantorMills

private lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (v : β → ℤ) (e : α ≃ β) : hammingNorm (v ∘ e) = hammingNorm v := by
  simp only [hammingNorm, Finset.card_filter]
  exact Equiv.sum_comp e fun b ↦ if v b ≠ 0 then 1 else 0

private lemma hammingNorm_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (v₁ : α → ℤ) (v₂ : β → ℤ) :
    hammingNorm (Sum.elim v₁ v₂) = hammingNorm v₁ + hammingNorm v₂ := by
  simp only [hammingNorm, Finset.card_filter]
  convert Fintype.sum_sum_type (fun x : α ⊕ β ↦ if Sum.elim v₁ v₂ x ≠ 0 then 1 else 0) <;> simp

private lemma reindex_mulVec {m₁ n₁ m₂ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (eᵣ : m₁ ≃ m₂) (e_c : n₁ ≃ n₂) (M : Matrix m₁ n₁ ℤ) (z : n₂ → ℤ) :
    Matrix.reindex eᵣ e_c M *ᵥ z = (M *ᵥ (z ∘ e_c)) ∘ eᵣ.symm := by
  ext i; simp only [Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct,
    Function.comp_apply]
  rw [← Equiv.sum_comp e_c.symm]; simp

/-- Reindexing the rows and columns of a signature code by equivalences preserves the signature-code
property. -/
theorem IsSignatureCode.reindex {k₁ n₁ k₂ n₂ q t : ℕ}
    {M : Matrix (Fin k₁) (Fin n₁) ℤ} (hM : IsSignatureCode q t M)
    (eᵣ : Fin k₁ ≃ Fin k₂) (e_c : Fin n₁ ≃ Fin n₂) :
    IsSignatureCode q t (Matrix.reindex eᵣ e_c M) := by
  rw [isSignatureCode_iff_ternary]
  refine ⟨fun i j ↦ hM.1 (eᵣ.symm i) (e_c.symm j), fun z hz hz0 ↦ ?_⟩
  let z₁ : Fin n₁ → ℤ := z ∘ e_c
  rw [reindex_mulVec, hammingNorm_comp_equiv]
  exact ((isSignatureCode_iff_ternary q t M).mp hM).2 z₁ (fun j ↦ hz (e_c j))
    (fun heq ↦ hz0 (funext fun j ↦ by have hj := congrFun heq (e_c.symm j); simpa [z₁] using hj))

/-- Restricting a signature code to an injective subset of columns preserves the signature-code
property. -/
theorem IsSignatureCode.submatrix_cols {k n n' q t : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) (f : Fin n' ↪ Fin n) :
    IsSignatureCode q t (M.submatrix id f) := by
  classical
  rw [isSignatureCode_iff_ternary]
  refine ⟨fun i j' ↦ hM.1 i (f j'), fun z' hz' hz'0 ↦ ?_⟩
  let z : Fin n → ℤ := fun j ↦ ∑ j' : Fin n', if f j' = j then z' j' else 0
  have hz_eval : ∀ j' : Fin n', z (f j') = z' j' := fun j' ↦ by
    simp only [z]
    rw [Finset.sum_eq_single j' (fun j'' _ hne ↦ by simp [f.injective.ne hne])
      (fun hmem ↦ by simp at hmem)]; simp
  have hz : IsTernaryVec z := fun j ↦ by
    by_cases hex : ∃ j' : Fin n', f j' = j
    · obtain ⟨j', rfl⟩ := hex; rw [hz_eval j']; exact hz' j'
    · push Not at hex; exact Or.inr (Or.inl (Finset.sum_eq_zero fun j' _ ↦ ite_eq_right (hex j')))
  have hmul : (M.submatrix id f) *ᵥ z' = M *ᵥ z := by
    ext i; simp only [Matrix.mulVec, Matrix.submatrix_apply, id_eq, dotProduct, z, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ ↦ by simp
  rw [hmul]; exact ((isSignatureCode_iff_ternary q t M).mp hM).2 z hz
    (fun heq ↦ hz'0 (funext fun j' ↦ by have hj := congrFun heq (f j'); rwa [hz_eval j'] at hj))

/-- Block-diagonal composition of two $q$-ary $t$-error-correcting signature codes. -/
theorem IsSignatureCode.blockDiag {k₁ n₁ k₂ n₂ q t : ℕ}
    {M₁ : Matrix (Fin k₁) (Fin n₁) ℤ} {M₂ : Matrix (Fin k₂) (Fin n₂) ℤ}
    (h₁ : IsSignatureCode q t M₁) (h₂ : IsSignatureCode q t M₂) :
    IsSignatureCode q t
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)) := by
  let B : Matrix (Fin k₁ ⊕ Fin k₂) (Fin n₁ ⊕ Fin n₂) ℤ := Matrix.fromBlocks M₁ 0 0 M₂
  rw [isSignatureCode_iff_ternary]
  refine ⟨?_, fun z hz hz0 ↦ ?_⟩
  · intro i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
    · exact h₁.1 i₁ j₁
    · have hq : 0 < q := pos_of_isSignatureCode h₂ j₂.pos
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, le_refl, true_and]; omega
    · have hq : 0 < q := pos_of_isSignatureCode h₁ j₁.pos
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, le_refl, true_and]; omega
    · exact h₂.1 i₂ j₂
  · let z' : Fin n₁ ⊕ Fin n₂ → ℤ := z ∘ finSumFinEquiv
    let z₁ : Fin n₁ → ℤ := z' ∘ Sum.inl; let z₂ : Fin n₂ → ℤ := z' ∘ Sum.inr
    have hmul : B *ᵥ z' = Sum.elim (M₁ *ᵥ z₁) (M₂ *ᵥ z₂) := by
      dsimp only [B]
      rw [← Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.fromRows_mulVec,
        Matrix.fromCols_mulVec, Matrix.fromCols_mulVec]; simp [z₁, z₂]
    have hne_or : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hz0; ext j
      rw [← finSumFinEquiv.apply_symm_apply j]
      rcases finSumFinEquiv.symm j with j₁ | j₂
      · exact congrFun hboth.1 j₁
      · exact congrFun hboth.2 j₂
    rw [reindex_mulVec, hammingNorm_comp_equiv, hmul, hammingNorm_sum_elim]
    rcases hne_or with hz₁0 | hz₂0
    · exact le_trans (((isSignatureCode_iff_ternary q t M₁).mp h₁).2 z₁
        (fun j ↦ hz (finSumFinEquiv (Sum.inl j))) hz₁0) (Nat.le_add_right _ _)
    · exact le_trans (((isSignatureCode_iff_ternary q t M₂).mp h₂).2 z₂
        (fun j ↦ hz (finSumFinEquiv (Sum.inr j))) hz₂0) (Nat.le_add_left _ _)

/-- `s`-fold block-diagonal repetition of an integer matrix `M : Matrix (Fin k) (Fin n) ℤ`,
producing a matrix of size `(s * k) × (s * n)`. -/
@[expose]
def blockDiagRepeat (s : ℕ) {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin (s * k)) (Fin (s * n)) ℤ :=
  Matrix.reindex
    ((Equiv.prodComm (Fin k) (Fin s)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin n) (Fin s)).trans finProdFinEquiv)
    (Matrix.blockDiagonal fun _ : Fin s ↦ M)

/-- Definitional expansion of `InformationTheory.blockDiagRepeat`. -/
theorem blockDiagRepeat_def (s : ℕ) {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) :
    blockDiagRepeat s M =
      Matrix.reindex
        ((Equiv.prodComm (Fin k) (Fin s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin n) (Fin s)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun _ : Fin s ↦ M) := (rfl)

/-- Entrywise evaluation of `InformationTheory.blockDiagRepeat`. -/
@[simp, grind =]
theorem blockDiagRepeat_apply (s : ℕ) {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ)
    (i : Fin (s * k)) (j : Fin (s * n)) :
    blockDiagRepeat s M i j = if i.divNat = j.divNat then M i.modNat j.modNat else 0 := by
  simp [blockDiagRepeat_def, Matrix.blockDiagonal_apply]

/-- Zero-fold block-diagonal repetition is the empty `0 × 0` matrix. -/
@[simp, grind =]
theorem blockDiagRepeat_zero {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) :
    blockDiagRepeat 0 M = 0 := by
  ext i; exact Fin.elim0 (Fin.cast (Nat.zero_mul k) i)

/-- `s`-fold block-diagonal repetition preserves the $q$-ary $t$-error-correcting signature-code
property. -/
theorem IsSignatureCode.blockDiagRepeat (s : ℕ) {k n q t : ℕ}
    {M : Matrix (Fin k) (Fin n) ℤ} (hM : IsSignatureCode q t M) :
    IsSignatureCode q t (InformationTheory.blockDiagRepeat s M) := by
  classical
  rw [isSignatureCode_iff_ternary]
  refine ⟨fun i j ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · rw [blockDiagRepeat_apply]; split_ifs
    · exact hM.1 i.modNat j.modNat
    · have hq : 0 < q := pos_of_isSignatureCode hM j.modNat.pos; omega
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz0
    let r₀ : Fin s := j₀.divNat
    let z₀ : Fin n → ℤ := fun c ↦ z (finProdFinEquiv (r₀, c))
    have hdiv (r : Fin s) {m : ℕ} (x : Fin m) : (finProdFinEquiv (r, x)).divNat = r :=
      congrArg Prod.fst (finProdFinEquiv.left_inv _)
    have hmod (r : Fin s) {m : ℕ} (x : Fin m) : (finProdFinEquiv (r, x)).modNat = x :=
      congrArg Prod.snd (finProdFinEquiv.left_inv _)
    have hz₀_ne : z₀ ≠ 0 := by
      intro heq; apply hj₀; have h0 := congrFun heq j₀.modNat
      have hinv : finProdFinEquiv (r₀, j₀.modNat) = j₀ := finProdFinEquiv.apply_symm_apply j₀
      simpa only [z₀, hinv, Pi.zero_apply] using h0
    have hmul : ∀ i : Fin k,
        (InformationTheory.blockDiagRepeat s M *ᵥ z) (finProdFinEquiv (r₀, i)) =
          (M *ᵥ z₀) i := by
      intro i; simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₀
        (fun r _ hne ↦ Finset.sum_eq_zero fun c _ ↦ by
          simp [blockDiagRepeat_apply, hdiv, Ne.symm hne])
        (fun hmem ↦ by simp at hmem)]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [blockDiagRepeat_apply, hdiv, hmod, z₀]
    have hle :
        hammingNorm (M *ᵥ z₀) ≤ hammingNorm (InformationTheory.blockDiagRepeat s M *ᵥ z) := by
      simp only [hammingNorm]
      refine Finset.card_le_card_of_injOn (fun i ↦ finProdFinEquiv (r₀, i)) ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [hmul i]
      · intro i₁ _ i₂ _ heq; exact congrArg Prod.snd (finProdFinEquiv.injective heq)
    exact le_trans (((isSignatureCode_iff_ternary q t M).mp hM).2 z₀
      (fun c ↦ hz (finProdFinEquiv (r₀, c))) hz₀_ne) hle

/-- Number of rows `2^(m + 1) - 1` of the `m`-th Cantor–Mills binary signature matrix. -/
@[expose]
def cantorMillsRows : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 * cantorMillsRows m + 1

/-- Base value `cantorMillsRows 0 = 1`. -/
@[simp, grind =]
theorem cantorMillsRows_zero : cantorMillsRows 0 = 1 := (rfl)

/-- Recursive step `cantorMillsRows (m + 1) = 2 * cantorMillsRows m + 1`. -/
@[simp, grind =]
theorem cantorMillsRows_succ (m : ℕ) :
    cantorMillsRows (m + 1) = 2 * cantorMillsRows m + 1 := (rfl)

/-- Closed form `cantorMillsRows m = 2 ^ (m + 1) - 1`. -/
theorem cantorMillsRows_eq (m : ℕ) : cantorMillsRows m = 2 ^ (m + 1) - 1 := by
  induction m with | zero => rfl | succ m ih =>
    rw [cantorMillsRows_succ, ih]; have := Nat.one_le_two_pow (n := m + 1)
    have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    omega

/-- `cantorMillsRows m` is strictly positive for all `m`. -/
theorem cantorMillsRows_pos (m : ℕ) : 0 < cantorMillsRows m := by cases m <;> simp

/-- Number of columns `m * 2^m + 1` of the `m`-th Cantor–Mills binary signature matrix. -/
@[expose]
def cantorMillsCols : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 * cantorMillsCols m + cantorMillsRows m

/-- Base value `cantorMillsCols 0 = 1`. -/
@[simp, grind =]
theorem cantorMillsCols_zero : cantorMillsCols 0 = 1 := (rfl)

/-- Recursive step `cantorMillsCols (m + 1) = 2 * cantorMillsCols m + cantorMillsRows m`. -/
@[simp, grind =]
theorem cantorMillsCols_succ (m : ℕ) :
    cantorMillsCols (m + 1) = 2 * cantorMillsCols m + cantorMillsRows m := (rfl)

/-- Closed form `cantorMillsCols m = m * 2 ^ m + 1`. -/
theorem cantorMillsCols_eq (m : ℕ) : cantorMillsCols m = m * 2 ^ m + 1 := by
  induction m with | zero => rfl | succ m ih =>
    rw [cantorMillsCols_succ, ih, cantorMillsRows_eq, pow_succ']
    have := Nat.one_le_two_pow (n := m)
    calc 2 * (m * 2 ^ m + 1) + (2 * 2 ^ m - 1) = 2 * (m * 2 ^ m) + 2 * 2 ^ m + 1 := by omega
      _ = (m + 1) * (2 * 2 ^ m) + 1 := by ring

/-- `cantorMillsCols m` is strictly positive for all `m`. -/
theorem cantorMillsCols_pos (m : ℕ) : 0 < cantorMillsCols m := by
  cases m with | zero => simp | succ m => simp [cantorMillsRows_pos]

/-- One recursive Cantor–Mills doubling step sending an `r × c` matrix `M` to the
`(2 * r + 1) × (2 * c + r)` block matrix `[[M, M, I_r], [M, 1 - M, 0], [0, 1, 0]]`. -/
@[expose]
def cantorMillsStep {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℤ) :
    Matrix (Fin (2 * r + 1)) (Fin (2 * c + r)) ℤ :=
  Matrix.reindex
    (((finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
      (finCongr (congrArg (· + 1) (two_mul r).symm)))
    (((finSumFinEquiv.sumCongr (Equiv.refl (Fin r))).trans finSumFinEquiv).trans
      (finCongr (congrArg (· + r) (two_mul c).symm)))
    (Matrix.fromRows
      (Matrix.fromRows (Matrix.fromCols (Matrix.fromCols M M) 1)
        (Matrix.fromCols (Matrix.fromCols M (Matrix.of fun i j ↦ 1 - M i j)) 0))
      (Matrix.fromCols (Matrix.fromCols 0 (Matrix.of fun (_ : Fin 1) (_ : Fin c) ↦ (1 : ℤ))) 0))

/-- Recursive Cantor–Mills binary signature matrix `M_m` of size
`(2^(m + 1) - 1) × (m * 2^m + 1)`: `M_0 = (1)` and `M_{m + 1} = cantorMillsStep M_m`. -/
@[expose]
def cantorMillsMatrix : (m : ℕ) → Matrix (Fin (cantorMillsRows m)) (Fin (cantorMillsCols m)) ℤ
  | 0 => Matrix.of fun _ _ ↦ 1
  | m + 1 => cantorMillsStep (cantorMillsMatrix m)

/-- Base `1 × 1` Cantor–Mills matrix `cantorMillsMatrix 0 = (1)`. -/
@[simp, grind =]
theorem cantorMillsMatrix_zero : cantorMillsMatrix 0 = Matrix.of (fun _ _ ↦ 1) := (rfl)

/-- Recursive step `cantorMillsMatrix (m + 1) = cantorMillsStep (cantorMillsMatrix m)`. -/
@[simp, grind =]
theorem cantorMillsMatrix_succ (m : ℕ) :
    cantorMillsMatrix (m + 1) = cantorMillsStep (cantorMillsMatrix m) := (rfl)

private lemma isQaryMatrix_cantorMillsStep {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℤ}
    (hM : IsQaryMatrix 2 M) : IsQaryMatrix 2 (cantorMillsStep M) := by
  intro i j; rw [cantorMillsStep, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (((finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
      (finCongr (congrArg (· + 1) (two_mul r).symm))).symm i with (i₁ | i₂) | i₃ <;>
    rcases (((finSumFinEquiv.sumCongr (Equiv.refl (Fin r))).trans finSumFinEquiv).trans
      (finCongr (congrArg (· + r) (two_mul c).symm))).symm j with (j₁ | j₂) | j₃ <;>
    first
    | exact hM _ _
    | (simp only [Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply]
       split_ifs <;> omega)
    | (have hij := hM i₂ j₂
       simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
         Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply]; omega)
    | simp

private lemma mulVec_eq_zero_of_cantorMillsStep {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℤ}
    (hM : ∀ u : Fin c → ℤ, IsTernaryVec u → M *ᵥ u = 0 → u = 0)
    {z : Fin (2 * c + r) → ℤ} (hz : IsTernaryVec z) (hzero : cantorMillsStep M *ᵥ z = 0) :
    z = 0 := by
  let e_r : (Fin r ⊕ Fin r) ⊕ Fin 1 ≃ Fin (2 * r + 1) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
      (finCongr (congrArg (· + 1) (two_mul r).symm))
  let e_c : (Fin c ⊕ Fin c) ⊕ Fin r ≃ Fin (2 * c + r) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin r))).trans finSumFinEquiv).trans
      (finCongr (congrArg (· + r) (two_mul c).symm))
  let B : Matrix ((Fin r ⊕ Fin r) ⊕ Fin 1) ((Fin c ⊕ Fin c) ⊕ Fin r) ℤ :=
    Matrix.fromRows
      (Matrix.fromRows (Matrix.fromCols (Matrix.fromCols M M) 1)
        (Matrix.fromCols (Matrix.fromCols M (Matrix.of fun i j ↦ 1 - M i j)) 0))
      (Matrix.fromCols (Matrix.fromCols 0 (Matrix.of fun (_ : Fin 1) (_ : Fin c) ↦ (1 : ℤ))) 0)
  -- Step 1: unpack `z` into `(x, y, w)` and expand the three block rows of `B *ᵥ (x, y, w) = 0`.
  let x : Fin c → ℤ := fun j ↦ z (e_c (Sum.inl (Sum.inl j)))
  let y : Fin c → ℤ := fun j ↦ z (e_c (Sum.inl (Sum.inr j)))
  let w : Fin r → ℤ := fun j ↦ z (e_c (Sum.inr j))
  have hz_eq : z ∘ e_c = Sum.elim (Sum.elim x y) w := by ext ((j | j) | j) <;> rfl
  have hB_zero : B *ᵥ Sum.elim (Sum.elim x y) w = 0 := by
    change Matrix.reindex e_r e_c B *ᵥ z = 0 at hzero; rw [reindex_mulVec] at hzero; ext idx
    have h1 := congrFun hzero (e_r idx)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] at h1
    simpa [hz_eq] using h1
  have hB_eval : B *ᵥ Sum.elim (Sum.elim x y) w =
      Sum.elim (Sum.elim (M *ᵥ x + M *ᵥ y + w) (M *ᵥ x + (Matrix.of fun i j ↦ 1 - M i j) *ᵥ y))
        ((Matrix.of fun (_ : Fin 1) (_ : Fin c) ↦ (1 : ℤ)) *ᵥ y) := by
    simp only [B, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, add_zero]
  rw [hB_eval] at hB_zero
  -- Step 2: deduce `∑ y = 0`, `M *ᵥ y = M *ᵥ x`, then parity forces `w = 0` and `M *ᵥ x = 0`.
  have hsum_y : ∑ j : Fin c, y j = 0 := by
    have h0 := congrFun hB_zero (Sum.inr 0); simpa [Matrix.mulVec, dotProduct] using h0
  have hcomp_y : (Matrix.of fun i j ↦ 1 - M i j) *ᵥ y = -(M *ᵥ y) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.neg_apply]
    have hsub : ∑ j : Fin c, (1 - M i j) * y j =
        (∑ j : Fin c, y j) - ∑ j : Fin c, M i j * y j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsub, hsum_y, zero_sub]
  have hxy : M *ᵥ y = M *ᵥ x := by
    ext i
    have hi := congrFun hB_zero (Sum.inl (Sum.inr i))
    rw [hcomp_y] at hi
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
    omega
  have hw_zero : w = 0 := by
    ext i
    have hi : (M *ᵥ x) i + (M *ᵥ y) i + w i = 0 := congrFun hB_zero (Sum.inl (Sum.inl i))
    have hxy_i : (M *ᵥ y) i = (M *ᵥ x) i := congrFun hxy i
    have hwi : w i = -1 ∨ w i = 0 ∨ w i = 1 := hz (e_c (Sum.inr i))
    simp only [Pi.zero_apply]; omega
  have hMx_zero : M *ᵥ x = 0 := by
    ext i
    have hi : (M *ᵥ x) i + (M *ᵥ y) i + w i = 0 := congrFun hB_zero (Sum.inl (Sum.inl i))
    have hxy_i : (M *ᵥ y) i = (M *ᵥ x) i := congrFun hxy i
    have hwi : w i = 0 := congrFun hw_zero i
    simp only [Pi.zero_apply]; omega
  -- Step 3: apply the inductive kernel hypothesis to `x` and `y`, reassembling `z = 0`.
  have hx_zero : x = 0 := hM x (fun j ↦ hz (e_c (Sum.inl (Sum.inl j)))) hMx_zero
  have hy_zero : y = 0 := hM y (fun j ↦ hz (e_c (Sum.inl (Sum.inr j)))) (hxy.trans hMx_zero)
  ext j; have hj : z j = (z ∘ e_c) (e_c.symm j) := by simp
  rw [hj, hz_eq, hx_zero, hy_zero, hw_zero]; rcases e_c.symm j with (j₁ | j₂) | j₃ <;> rfl

/-- Every Cantor–Mills matrix `cantorMillsMatrix m` is a noiseless binary signature code
(`IsSignatureCode 2 0`). -/
theorem isSignatureCode_cantorMillsMatrix (m : ℕ) :
    IsSignatureCode 2 0 (cantorMillsMatrix m) := by
  induction m with
  | zero =>
      change IsSignatureCode 2 0 (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ))
      rw [isSignatureCode_iff_ternary]; refine ⟨fun i j ↦ by simp, fun z _ hz0 ↦ ?_⟩
      have h0 : z 0 ≠ 0 := fun h ↦ hz0 (funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h)
      have hmul : ((Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)) *ᵥ z) 0 = z 0 := by
        simp [Matrix.mulVec, dotProduct]
      have hpos : 0 < hammingNorm ((Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)) *ᵥ z) := by
        rw [hammingNorm_pos_iff]; intro heq; exact h0 (hmul ▸ congrFun heq 0)
      omega
  | succ m ih =>
      rw [isSignatureCode_iff_ternary] at ih ⊢
      refine ⟨isQaryMatrix_cantorMillsStep ih.1, fun z hz hz0 ↦ ?_⟩
      have hpos : 0 < hammingNorm (cantorMillsMatrix (m + 1) *ᵥ z) := by
        rw [hammingNorm_pos_iff, cantorMillsMatrix_succ]
        exact fun hzero ↦ hz0 (mulVec_eq_zero_of_cantorMillsStep (fun u hu hu0 ↦ by
          by_contra hu_ne; have hnorm := ih.2 u hu hu_ne
          rw [hu0, hammingNorm_zero] at hnorm; omega) hz hzero)
      omega

/-- For any `m : ℕ` and `1 ≤ n`, stacking block-diagonal copies of `cantorMillsMatrix m` and
restricting to `n` columns yields a noiseless binary signature code of length
`k ≤ (n / cantorMillsCols m + 1) * cantorMillsRows m`. -/
theorem exists_cantorMills_block_signatureCode (m n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ (n / cantorMillsCols m + 1) * cantorMillsRows m ∧
      ∃ M : Matrix (Fin k) (Fin n) ℤ, IsSignatureCode 2 0 M := by
  let c := cantorMillsCols m; let r := cantorMillsRows m; let s := (n - 1) / c + 1
  have hle_cols : n ≤ s * c := by
    have hmod : (n - 1) % c < c := Nat.mod_lt (n - 1) (cantorMillsCols_pos m)
    have hdiv : c * ((n - 1) / c) + (n - 1) % c = n - 1 := Nat.div_add_mod (n - 1) c
    have hlt : n - 1 < s * c := by
      calc n - 1 = (n - 1) / c * c + (n - 1) % c := by rw [mul_comm, hdiv]
        _ < (n - 1) / c * c + c := Nat.add_lt_add_left hmod _
        _ = s * c := by simp [s, Nat.succ_mul]
    rw [← Nat.sub_add_cancel hn]; exact Nat.succ_le_of_lt hlt
  refine ⟨s * r,
    Nat.mul_le_mul_right r (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le n 1)) 1),
    (blockDiagRepeat s (cantorMillsMatrix m)).submatrix id (Fin.castLEEmb hle_cols),
    ((isSignatureCode_cantorMillsMatrix m).blockDiagRepeat s).submatrix_cols
      (Fin.castLEEmb hle_cols)⟩

end CompositionAndCantorMills

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- The `3 × 3` Cantor–Mills binary matrix `cantorMillsMatrix 1` is a noiseless binary signature
code (`IsSignatureCode 2 0`). -/
theorem isSignatureCode_cantorMillsMatrix_one : IsSignatureCode 2 0 (cantorMillsMatrix 1) :=
  isSignatureCode_cantorMillsMatrix 1

/-- A `5 × 2` ternary matrix with all rows equal to `(1, 2)`, witnessing `2`-error correction
(`t = 2`) with block length `k = 2 * t + 1 = 5`. -/
@[expose]
def ternaryTwoErrorMatrix : Matrix (Fin 5) (Fin 2) ℤ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 2

/-- Definitional expansion of `InformationTheory.ternaryTwoErrorMatrix`. -/
theorem ternaryTwoErrorMatrix_def :
    ternaryTwoErrorMatrix = Matrix.of (fun _ j ↦ if j = 0 then (1 : ℤ) else 2) := (rfl)

/-- Entrywise evaluation of `InformationTheory.ternaryTwoErrorMatrix`. -/
@[simp, grind =]
theorem ternaryTwoErrorMatrix_apply (i : Fin 5) (j : Fin 2) :
    ternaryTwoErrorMatrix i j = if j = 0 then 1 else 2 := (rfl)

/-- `ternaryTwoErrorMatrix` is a ternary `2`-error-correcting signature code (`IsSignatureCode 3 2`)
attaining the block-length lower bound `k = 2 * t + 1 = 5`. -/
theorem isSignatureCode_ternaryTwoErrorMatrix : IsSignatureCode 3 2 ternaryTwoErrorMatrix := by
  rw [isSignatureCode_iff_ternary]
  refine ⟨fun i j ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · rw [ternaryTwoErrorMatrix_apply]; split_ifs <;> omega
  · have hrow : ∀ i : Fin 5, (ternaryTwoErrorMatrix *ᵥ z) i = z 0 + 2 * z 1 := fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ternaryTwoErrorMatrix_apply]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hz0; ext j
      fin_cases j <;> [exact hboth.1; exact hboth.2]
    have hz0_val := hz 0; have hz1_val := hz 1; have hsum_ne : z 0 + 2 * z 1 ≠ 0 := by omega
    have hsupp : (Finset.univ.filter fun i : Fin 5 ↦ (ternaryTwoErrorMatrix *ᵥ z) i ≠ 0) =
        Finset.univ := by ext i; simp [hrow i, hsum_ne]
    simp [hammingNorm, hsupp]

/-- The `2 × 2` all-ones binary matrix is not a signature code (`¬ IsSignatureCode 2 0`). -/
theorem not_isSignatureCode_allOnes_fin_two :
    ¬ IsSignatureCode 2 0 (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℤ)) := by
  intro hM
  have hne : (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) ≠ Pi.single 1 1 :=
    fun heq ↦ by have h0 := congrFun heq 0; simp at h0
  exact hM.2 (Pi.single 0 1) (Pi.single 1 1) (isBinaryVec_single 0) (isBinaryVec_single 1) hne
    0 0 (by simp) (by simp) (by ext i; simp)

end Witnesses

end InformationTheory
