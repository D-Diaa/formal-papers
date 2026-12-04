/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import TauCeti.InformationTheory.Coding.Puncture.Coherence

import Mathlib.Data.Nat.Bitwise
import PaperLib.InformationTheory.Coding.SymmetricOuterProduct
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Binary Self-Orthogonality Matrix, Punctured Reed–Muller Covering Radius, and Shortest Embeddings

This module develops the binary self-orthogonality matrix $SO_k$, its characterization of Euclidean
self-orthogonality via column parity vectors, its identification with shortened and punctured
binary Reed–Muller codes, the exact covering radius of punctured $\mathcal{R}_2(k - 3, k)$, the
full row rank of $SO_k$, and optimal-length self-orthogonal embeddings of binary linear codes, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.Coding.UpperPair`: upper-triangular index set
  `{(i, j) : Fin k × Fin k // i ≤ j}`.
* `InformationTheory.Coding.bitVecVal`, `InformationTheory.Coding.nonzeroBitVecEquivFin`,
  `InformationTheory.Coding.bitVecEquivFin`,
  `InformationTheory.Coding.optionNonzeroBitVecComplEquiv`: big-endian bit-vector value and
  canonical coordinate bijections.
* `InformationTheory.Coding.binarySimplexMatrix`,
  `InformationTheory.Coding.selfOrthogonalityMatrix`,
  `InformationTheory.Coding.binarySimplexFinMatrix`,
  `InformationTheory.Coding.selfOrthogonalityFinMatrix`: binary simplex matrix $H_k$ and
  self-orthogonality matrix $SO_k$ in `NonzeroBitVec k` and `Fin (2 ^ k - 1)` coordinates.
* `InformationTheory.Coding.colMultiplicity`, `InformationTheory.Coding.colParityVec`,
  `InformationTheory.Coding.rowSupportSet`: column multiplicity, column parity vector $\ell(G)$, and
  row support sets of a binary matrix.
* `InformationTheory.Coding.shortestSOEmbeddingCols`, `InformationTheory.Coding.appendColsMatrix`:
  coset-leader column set and column-appended matrix for shortest self-orthogonal embeddings.

## Main results

* `InformationTheory.Coding.card_upperPair`: `Fintype.card (UpperPair k) = k * (k + 1) / 2`.
* `InformationTheory.Coding.generatedBy_isSelfOrthogonal_iff_even_inter`,
  `InformationTheory.Coding.mulVec_selfOrthogonalityMatrix_colParityVec`,
  `InformationTheory.Coding.generatedBy_isSelfOrthogonal_iff_mulVec_selfOrthogonalityMatrix`,
  `InformationTheory.Coding.generatedBy_isSelfOrthogonal_iff_colParityVec_mem_dual`: row-support
  intersection and column-parity characterizations of Euclidean self-orthogonality.
* `InformationTheory.Coding.shortenAt_reedMullerCode_two_eq_generatedBy`,
  `InformationTheory.Coding.checkedBy_selfOrthogonalityMatrix_eq_punctureAt_reedMullerCode`:
  identifications with shortened $\mathcal{R}_2(2, k)$ and punctured $\mathcal{R}_2(k - 3, k)$.
* `InformationTheory.Coding.coveringRadius_reindex`,
  `InformationTheory.Coding.coveringRadius_checkedBy_selfOrthogonalityMatrix`,
  `InformationTheory.Coding.coveringRadius_punctureAt_reedMullerCode`: exact covering radius
  ($k + 1$ for even $k \ge 1$, $k$ for odd $k \ge 1$).
* `InformationTheory.Coding.linearIndependent_row_selfOrthogonalityMatrix`,
  `InformationTheory.Coding.rank_selfOrthogonalityMatrix`: full row rank $k(k + 1) / 2$ of $SO_k$.
* `InformationTheory.Coding.card_shortestSOEmbeddingCols_le`,
  `InformationTheory.Coding.isSelfOrthogonal_appendColsMatrix_shortestSOEmbeddingCols`,
  `InformationTheory.Coding.rank_appendColsMatrix`,
  `InformationTheory.Coding.hammingMinDist_le_hammingMinDist_appendColsMatrix`,
  `InformationTheory.Coding.card_shortestSOEmbeddingCols_le_of_isSelfOrthogonal`,
  `InformationTheory.Coding.shortestSOEmbedding_one_two`: length bound, rank and minimum-distance
  preservation, and optimality of shortest self-orthogonal embeddings.

## References

* J.-L. Kim and W.-H. Choi, "Self-Orthogonality Matrix and Reed–Muller Codes",
  *IEEE Trans. Inform. Theory* **68** (2022), no. 10, 6489–6497,
  `doi:10.1109/tit.2022.3186316`.
* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*,
  North-Holland Mathematical Library, vol. 54, Elsevier, Amsterdam, 1997, ISBN 0-444-82511-8.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, Cambridge, 2003, ISBN 978-0-521-78280-7.

## Tags

self-orthogonality matrix, Reed–Muller codes, covering radius, binary linear codes,
self-orthogonal embedding
-/

public section

open Finset Function Matrix Set
open scoped BigOperators

namespace InformationTheory.Coding

open TauCeti

/-! ### 1. Upper-triangular pair index and big-endian nonzero bit-vectors -/

section UpperPairAndBitVec

/-- Upper-triangular pair index `{(i, j) : Fin k × Fin k // i ≤ j}` indexing the rows of the
binary self-orthogonality matrix $SO_k$. -/
abbrev UpperPair (k : ℕ) : Type := {p : Fin k × Fin k // p.1 ≤ p.2}

/-- Extensionality for `UpperPair k` via its first and second coordinates. -/
theorem UpperPair.ext {k : ℕ} {p q : UpperPair k}
    (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

private lemma sum_fin_succ_eq (k : ℕ) : ∑ j : Fin k, (j.1 + 1) = k * (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide)]

/-- The cardinality of `UpperPair k` is $k(k + 1) / 2$. -/
theorem card_upperPair (k : ℕ) : Fintype.card (UpperPair k) = k * (k + 1) / 2 := by
  let e : UpperPair k ≃ Σ j : Fin k, Fin (j.1 + 1) :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.1, Nat.lt_succ_of_le p.2⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩, j), Nat.lt_succ_iff.mp i.2⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun ⟨j, i⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact sum_fin_succ_eq k

/-- Big-endian natural-number value $\sum_{i=0}^{k-1} x_i 2^{k-1-i} \in \{0, \dots, 2^k - 1\}$ of a
length-$k$ binary vector `x : Fin k → ZMod 2`. -/
@[expose]
def bitVecVal (k : ℕ) (x : Fin k → ZMod 2) : ℕ :=
  ∑ i : Fin k, (x i).val * 2 ^ (k - 1 - i.1)

/-- Definitional formula for `InformationTheory.Coding.bitVecVal`. -/
theorem bitVecVal_def (k : ℕ) (x : Fin k → ZMod 2) :
    bitVecVal k x = ∑ i : Fin k, (x i).val * 2 ^ (k - 1 - i.1) := rfl

private lemma bitVecVal_zero (k : ℕ) : bitVecVal k 0 = 0 := by simp [bitVecVal]

private lemma bitVecVal_succ (k : ℕ) (x : Fin (k + 1) → ZMod 2) :
    bitVecVal (k + 1) x = (x 0).val * 2 ^ k + bitVecVal k (x ∘ Fin.succ) := by
  rw [bitVecVal, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, bitVecVal, Function.comp_apply]
  refine congrArg ((x 0).val * 2 ^ k + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 2; omega

/-- The big-endian value of a length-$k$ binary vector is strictly less than $2^k$. -/
theorem bitVecVal_lt (k : ℕ) (x : Fin k → ZMod 2) : bitVecVal k x < 2 ^ k := by
  induction k with
  | zero => simp [bitVecVal]
  | succ k ih =>
    rw [bitVecVal_succ, pow_succ']
    have hmul : (x 0).val * 2 ^ k ≤ 1 * 2 ^ k :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (ZMod.val_lt (x 0)))
    have ih' := ih (x ∘ Fin.succ); omega

private lemma bitVecVal_eq_zero_iff (k : ℕ) (x : Fin k → ZMod 2) : bitVecVal k x = 0 ↔ x = 0 := by
  induction k with
  | zero => simp [bitVecVal, Subsingleton.elim x 0]
  | succ k ih =>
    rw [bitVecVal_succ, Nat.add_eq_zero_iff, mul_eq_zero,
      or_iff_left (pow_ne_zero k (by decide)), ZMod.val_eq_zero, ih]
    exact ⟨fun ⟨h0, hs⟩ ↦ funext (Fin.cases h0 (fun j ↦ congrFun hs j)),
      fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

private lemma testBit_bitVecVal (k : ℕ) (x : Fin k → ZMod 2) (i : Fin k) :
    Nat.testBit (bitVecVal k x) (k - 1 - i.1) = decide (x i = 1) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [bitVecVal_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq, add_comm,
        Nat.add_mul_div_right _ _ (pow_pos (by decide) k),
        Nat.div_eq_of_lt (bitVecVal_lt k (x ∘ Fin.succ)), zero_add]
      generalize x 0 = a; revert a; decide
    · have ih' := ih (x ∘ Fin.succ) j; simp only [Function.comp_apply] at ih'
      rw [show (k + 1) - 1 - j.succ.1 = k - 1 - j.1 by simp only [Fin.val_succ]; omega, ← ih']
      set m := k - 1 - j.1
      have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← mul_assoc, mul_right_comm _ (2 ^ m) _,
        add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide) m)]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - m by omega)
      have hpow2 : 2 ^ (k - m) = 2 * 2 ^ d := by
        rw [hd, add_comm, pow_add, pow_one, mul_comm]
      rw [hpow2, ← mul_assoc, mul_comm ((x 0).val) 2, mul_assoc 2, Nat.add_mul_mod_self_left]

/-- Evaluating `bitVecVal` on the big-endian bit-expansion of `n < 2^k` recovers `n`. -/
theorem bitVecVal_of_testBit (k : ℕ) {n : ℕ} (hn : n < 2 ^ k) :
    bitVecVal k (fun i : Fin k ↦ if Nat.testBit n (k - 1 - i.1) then 1 else 0) = n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [bitVecVal]
  | succ k ih =>
    rw [bitVecVal_succ]
    have hmod : bitVecVal k
        (fun j : Fin k ↦
          if Nat.testBit n ((k + 1) - 1 - j.succ.1) then 1 else 0) = n % 2 ^ k := by
      have hfn : (fun j : Fin k ↦
            if Nat.testBit n ((k + 1) - 1 - j.succ.1) then (1 : ZMod 2) else 0) =
          fun j : Fin k ↦ if Nat.testBit (n % 2 ^ k) (k - 1 - j.1) then 1 else 0 := by
        ext j; rw [show (k + 1) - 1 - j.succ.1 = k - 1 - j.1 by simp only [Fin.val_succ]; omega,
          Nat.testBit_mod_two_pow]
        simp [show k - 1 - j.1 < k by omega]
      rw [hfn]; exact ih (Nat.mod_lt n (pow_pos (by decide) k))
    change (if Nat.testBit n ((k + 1) - 1 - 0) then (1 : ZMod 2) else 0).val * 2 ^ k +
        bitVecVal k
          (fun j : Fin k ↦ if Nat.testBit n ((k + 1) - 1 - j.succ.1) then 1 else 0) = n
    rw [hmod]
    have hdiv_lt : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) k)]; simpa [pow_succ'] using hn
    have htop :
        (if Nat.testBit n ((k + 1) - 1 - 0) then (1 : ZMod 2) else 0).val = n / 2 ^ k := by
      rw [show (k + 1) - 1 - 0 = k by omega, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt) with hq | hq
      · rw [hq]; decide
      · rw [hq]; decide
    rw [htop, mul_comm, Nat.div_add_mod]

/-- Canonical big-endian bijection `NonzeroBitVec k ≃ Fin (2 ^ k - 1)`, mapping
`t : Fin (2 ^ k - 1)` to the big-endian binary digits of `t.1 + 1`. -/
@[expose]
def nonzeroBitVecEquivFin (k : ℕ) : NonzeroBitVec k ≃ Fin (2 ^ k - 1) where
  toFun v := ⟨bitVecVal k v.1 - 1, by
    have hpos : 0 < bitVecVal k v.1 :=
      Nat.pos_of_ne_zero (mt (bitVecVal_eq_zero_iff k v.1).mp v.2)
    have hlt : bitVecVal k v.1 < 2 ^ k := bitVecVal_lt k v.1
    omega⟩
  invFun t :=
    ⟨fun i : Fin k ↦ if Nat.testBit (t.1 + 1) (k - 1 - i.1) then 1 else 0, fun h0 ↦ by
      have hval := bitVecVal_of_testBit k (n := t.1 + 1) (by omega)
      have h0' : (fun i : Fin k ↦
          if Nat.testBit (t.1 + 1) (k - 1 - i.1) then (1 : ZMod 2) else 0) = 0 := h0
      rw [h0', bitVecVal_zero] at hval; omega⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    dsimp only
    have hpos : 1 ≤ bitVecVal k v.1 :=
      Nat.pos_of_ne_zero (mt (bitVecVal_eq_zero_iff k v.1).mp v.2)
    rw [show (bitVecVal k v.1 - 1) + 1 = bitVecVal k v.1 from Nat.sub_add_cancel hpos,
      testBit_bitVecVal]
    generalize v.1 i = a; revert a; decide
  right_inv t := Fin.ext <| by
    dsimp only
    simp only [bitVecVal_of_testBit k (n := t.1 + 1) (by omega), Nat.add_sub_cancel]

/-- Coordinate evaluation of `(nonzeroBitVecEquivFin k).symm t` in big-endian binary order. -/
@[simp]
theorem nonzeroBitVecEquivFin_symm_apply_coe (k : ℕ) (t : Fin (2 ^ k - 1)) (i : Fin k) :
    ((nonzeroBitVecEquivFin k).symm t).1 i =
      if Nat.testBit (t.1 + 1) (k - 1 - i.1) then 1 else 0 := rfl

/-- Canonical big-endian bijection `(Fin k → ZMod 2) ≃ Fin (2 ^ k)`, mapping `0` to `0` and
`v.1` to `⟨(nonzeroBitVecEquivFin k v).1 + 1, ...⟩`. -/
@[expose]
def bitVecEquivFin (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) where
  toFun x := ⟨bitVecVal k x, bitVecVal_lt k x⟩
  invFun t := fun i : Fin k ↦ if Nat.testBit t.1 (k - 1 - i.1) then 1 else 0
  left_inv x := funext fun i ↦ by
    simp only [testBit_bitVecVal]; generalize x i = a; revert a; decide
  right_inv t := Fin.ext (bitVecVal_of_testBit k t.2)

/-- `bitVecEquivFin k` sends the zero vector to `0`. -/
@[simp]
theorem bitVecEquivFin_zero (k : ℕ) : bitVecEquivFin k 0 = 0 :=
  Fin.ext (bitVecVal_zero k)

/-- `bitVecEquivFin k` sends a nonzero binary vector `v` to `(nonzeroBitVecEquivFin k v).1 + 1`. -/
@[simp]
theorem bitVecEquivFin_nonzero (k : ℕ) (v : NonzeroBitVec k) :
    bitVecEquivFin k v.1 =
      ⟨(nonzeroBitVecEquivFin k v).1 + 1, by
        have hlt := (nonzeroBitVecEquivFin k v).2; omega⟩ := by
  refine Fin.ext ?_
  have hpos : 1 ≤ bitVecVal k v.1 :=
    Nat.pos_of_ne_zero (mt (bitVecVal_eq_zero_iff k v.1).mp v.2)
  change bitVecVal k v.1 = (bitVecVal k v.1 - 1) + 1; omega

/-- Coordinate evaluation of `(bitVecEquivFin k).symm t` in big-endian binary order. -/
@[simp]
theorem bitVecEquivFin_symm_apply (k : ℕ) (t : Fin (2 ^ k)) (i : Fin k) :
    (bitVecEquivFin k).symm t i = if Nat.testBit t.1 (k - 1 - i.1) then 1 else 0 := rfl

/-- Canonical bijection identifying the complement of `none` in `Option (NonzeroBitVec k)` with
`NonzeroBitVec k`. -/
@[expose]
def optionNonzeroBitVecComplEquiv (k : ℕ) :
    ({(none : Option (NonzeroBitVec k))}ᶜ : Set (Option (NonzeroBitVec k))) ≃
      NonzeroBitVec k where
  toFun x := match h : x.1 with
    | none => absurd h x.2
    | some v => v
  invFun v := ⟨some v, by simp⟩
  left_inv x := by rcases x with ⟨o, ho⟩; cases o with | none => exact absurd rfl ho | some _ => rfl
  right_inv _ := rfl

/-- Evaluation of `(optionNonzeroBitVecComplEquiv k).symm v`. -/
@[simp]
theorem optionNonzeroBitVecComplEquiv_symm_apply (k : ℕ) (v : NonzeroBitVec k) :
    (optionNonzeroBitVecComplEquiv k).symm v = ⟨some v, by simp⟩ := rfl

end UpperPairAndBitVec

/-! ### 2. Binary simplex matrix and self-orthogonality matrix -/

section Matrices

/-- The binary simplex matrix $H_k \in \mathbb{F}_2^{k \times (2^k - 1)}$ indexed by
`NonzeroBitVec k`, whose columns are all nonzero binary vectors of length $k$. -/
@[expose]
def binarySimplexMatrix (k : ℕ) : Matrix (Fin k) (NonzeroBitVec k) (ZMod 2) :=
  Matrix.of fun i v ↦ v.1 i

/-- The binary self-orthogonality matrix $SO_k \in \mathbb{F}_2^{\binom{k+1}{2} \times (2^k - 1)}$
indexed by `UpperPair k` and `NonzeroBitVec k`, with entry $v_{i} v_{j}$ at row `(i, j)` and
column `v`. -/
@[expose]
def selfOrthogonalityMatrix (k : ℕ) : Matrix (UpperPair k) (NonzeroBitVec k) (ZMod 2) :=
  Matrix.of fun p v ↦ v.1 p.1.1 * v.1 p.1.2

/-- Big-endian `Fin (2 ^ k - 1)`-indexed binary simplex matrix. -/
@[expose]
def binarySimplexFinMatrix (k : ℕ) : Matrix (Fin k) (Fin (2 ^ k - 1)) (ZMod 2) :=
  (binarySimplexMatrix k).submatrix id (nonzeroBitVecEquivFin k).symm

/-- Big-endian `Fin (2 ^ k - 1)`-indexed binary self-orthogonality matrix. -/
@[expose]
def selfOrthogonalityFinMatrix (k : ℕ) : Matrix (UpperPair k) (Fin (2 ^ k - 1)) (ZMod 2) :=
  (selfOrthogonalityMatrix k).submatrix id (nonzeroBitVecEquivFin k).symm

/-- Entrywise evaluation of `binarySimplexMatrix`. -/
@[simp]
theorem binarySimplexMatrix_apply (k : ℕ) (i : Fin k) (v : NonzeroBitVec k) :
    binarySimplexMatrix k i v = v.1 i := rfl

/-- Entrywise evaluation of `selfOrthogonalityMatrix`. -/
@[simp]
theorem selfOrthogonalityMatrix_apply (k : ℕ) (p : UpperPair k) (v : NonzeroBitVec k) :
    selfOrthogonalityMatrix k p v = v.1 p.1.1 * v.1 p.1.2 := rfl

/-- On diagonal rows `(i, i)`, `selfOrthogonalityMatrix k` agrees with `binarySimplexMatrix k`. -/
theorem selfOrthogonalityMatrix_diag (k : ℕ) (i : Fin k) (v : NonzeroBitVec k) :
    selfOrthogonalityMatrix k ⟨(i, i), le_rfl⟩ v = v.1 i := by
  rw [selfOrthogonalityMatrix_apply]; generalize v.1 i = a; revert a; decide

/-- Entrywise evaluation of `binarySimplexFinMatrix`. -/
@[simp]
theorem binarySimplexFinMatrix_apply (k : ℕ) (i : Fin k) (t : Fin (2 ^ k - 1)) :
    binarySimplexFinMatrix k i t =
      if Nat.testBit (t.1 + 1) (k - 1 - i.1) then 1 else 0 := rfl

/-- Entrywise evaluation of `selfOrthogonalityFinMatrix`. -/
@[simp]
theorem selfOrthogonalityFinMatrix_apply (k : ℕ) (p : UpperPair k) (t : Fin (2 ^ k - 1)) :
    selfOrthogonalityFinMatrix k p t =
      if Nat.testBit (t.1 + 1) (k - 1 - p.1.1.1) &&
          Nat.testBit (t.1 + 1) (k - 1 - p.1.2.1) then 1 else 0 := by
  simp only [selfOrthogonalityFinMatrix, Matrix.submatrix_apply, selfOrthogonalityMatrix_apply,
    nonzeroBitVecEquivFin_symm_apply_coe, id_eq]
  by_cases h1 : Nat.testBit (t.1 + 1) (k - 1 - p.1.1.1) <;>
    by_cases h2 : Nat.testBit (t.1 + 1) (k - 1 - p.1.2.1) <;> simp [h1, h2]

end Matrices

/-! ### 3. Column parity vector and self-orthogonality characterization -/

section ColParity

/-- Number of columns of `G` equal to `v.1`. -/
@[expose]
def colMultiplicity {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (v : NonzeroBitVec k) : ℕ :=
  (Finset.univ.filter fun c : ι ↦ (fun i ↦ G i c) = v.1).card

/-- Definitional formula for `InformationTheory.Coding.colMultiplicity`. -/
theorem colMultiplicity_def {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (v : NonzeroBitVec k) :
    colMultiplicity G v = (Finset.univ.filter fun c : ι ↦ (fun i ↦ G i c) = v.1).card := rfl

/-- Column parity vector $\ell(G) : \mathrm{NonzeroBitVec}\, k \to \mathbb{F}_2$, recording the
multiplicity modulo $2$ of each nonzero column vector in `G`. -/
@[expose]
def colParityVec {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) : NonzeroBitVec k → ZMod 2 :=
  fun v ↦ (colMultiplicity G v : ZMod 2)

/-- Definitional formula for `InformationTheory.Coding.colParityVec`. -/
theorem colParityVec_def {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) :
    colParityVec G = fun v ↦ (colMultiplicity G v : ZMod 2) := rfl

/-- Coordinate evaluation of `colParityVec G`. -/
@[simp, grind =]
theorem colParityVec_apply {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (v : NonzeroBitVec k) :
    colParityVec G v = (colMultiplicity G v : ZMod 2) := rfl

/-- Support set of row `j` of a binary matrix `G`, i.e., the set of columns `c` with
`G j c = 1`. -/
@[expose]
def rowSupportSet {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (j : Fin k) : Finset ι :=
  Finset.univ.filter fun c ↦ G j c = 1

/-- Definitional formula for `InformationTheory.Coding.rowSupportSet`. -/
theorem rowSupportSet_def {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (j : Fin k) :
    rowSupportSet G j = Finset.univ.filter fun c ↦ G j c = 1 := rfl

/-- Membership characterization for `rowSupportSet G j`. -/
@[simp, grind =]
theorem mem_rowSupportSet_iff {k : ℕ} {ι : Type*} [Fintype ι]
    {G : Matrix (Fin k) ι (ZMod 2)} {j : Fin k} {c : ι} :
    c ∈ rowSupportSet G j ↔ G j c = 1 := by simp [rowSupportSet]

private lemma zmod_two_ite_one_eq_mul (a b : ZMod 2) :
    (if a = 1 ∧ b = 1 then (1 : ZMod 2) else 0) = a * b := by revert a b; decide

/-- Modulo `2`, the cardinality of the intersection of the supports of rows `j` and `j'` of `G`
equals the Gram matrix entry `(G * Gᵀ) j j'`. -/
theorem card_inter_rowSupportSet_cast {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (j j' : Fin k) :
    ((rowSupportSet G j ∩ rowSupportSet G j').card : ZMod 2) = (G * Gᵀ) j j' := by
  have hinter : rowSupportSet G j ∩ rowSupportSet G j' =
      Finset.univ.filter fun c ↦ G j c = 1 ∧ G j' c = 1 := by ext c; simp [rowSupportSet]
  rw [hinter, Finset.card_filter, Nat.cast_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Matrix.transpose_apply]
  exact zmod_two_ite_one_eq_mul (G j c) (G j' c)

/-- A binary generator matrix `G` generates a self-orthogonal code if and only if every pair of
rows `j ≤ j'` has even support intersection. -/
theorem generatedBy_isSelfOrthogonal_iff_even_inter {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin k) ι (ZMod 2)) :
    G.generatedBy.IsSelfOrthogonal ↔
      ∀ j j' : Fin k, j ≤ j' → Even (rowSupportSet G j ∩ rowSupportSet G j').card := by
  rw [Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero]
  constructor
  · intro h j j' _
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp
      ((card_inter_rowSupportSet_cast G j j').trans (congrFun (congrFun h j) j')))
  · intro h
    ext j j'
    rw [← card_inter_rowSupportSet_cast]
    rcases le_total j j' with hle | hle
    · exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp (h j j' hle))
    · rw [Finset.inter_comm]
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp (h j' j hle))

/-- Multiplying the self-orthogonality matrix $SO_k$ by the column parity vector $\ell(G)$
computes the upper-triangular Gram entries `(G * Gᵀ) p.1.1 p.1.2`. -/
theorem mulVec_selfOrthogonalityMatrix_colParityVec {k : ℕ} {ι : Type*} [Fintype ι]
    (G : Matrix (Fin k) ι (ZMod 2)) (p : UpperPair k) :
    (selfOrthogonalityMatrix k *ᵥ colParityVec G) p = (G * Gᵀ) p.1.1 p.1.2 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 p.1.1
  rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  let nzCols : Finset ι := Finset.univ.filter fun c : ι ↦ (fun i ↦ G i c) ≠ 0
  have hsplit : ∑ c : ι, G p.1.1 c * Gᵀ c p.1.2 = ∑ c ∈ nzCols, G p.1.1 c * Gᵀ c p.1.2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
    have hc0 : (fun i ↦ G i c) = 0 :=
      by_contra fun hne ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
    simp [congrFun hc0 p.1.1]
  rw [hsplit]
  let dflt : NonzeroBitVec k :=
    ⟨fun _ ↦ 1, fun h0 ↦ by have h := congrFun h0 ⟨0, hk⟩; simp at h⟩
  let toNZ : ι → NonzeroBitVec k :=
    fun c ↦ if hc : (fun i ↦ G i c) ≠ 0 then ⟨fun i ↦ G i c, hc⟩ else dflt
  rw [← Finset.sum_fiberwise_of_maps_to (s := nzCols) (t := Finset.univ)
    (g := toNZ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfilt : (nzCols.filter fun c ↦ toNZ c = v) =
      Finset.univ.filter fun c : ι ↦ (fun i ↦ G i c) = v.1 := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, nzCols, toNZ]
    constructor
    · rintro ⟨hc, hcv⟩
      have hif : (if hc' : (fun i ↦ G i c) ≠ 0 then ⟨fun i ↦ G i c, hc'⟩ else dflt) =
          (⟨fun i ↦ G i c, hc⟩ : NonzeroBitVec k) :=
        dite_eq_left_of_eq_true (eq_true hc)
      rw [hif] at hcv
      exact congrArg Subtype.val hcv
    · intro hcv; have hc : (fun i ↦ G i c) ≠ 0 := hcv ▸ v.2
      have hif : (if hc' : (fun i ↦ G i c) ≠ 0 then ⟨fun i ↦ G i c, hc'⟩ else dflt) =
          (⟨fun i ↦ G i c, hc⟩ : NonzeroBitVec k) :=
        dite_eq_left_of_eq_true (eq_true hc)
      refine ⟨hc, ?_⟩
      rw [hif]
      exact Subtype.ext hcv
  have hterm : ∑ c ∈ nzCols with toNZ c = v,
      G p.1.1 c * Gᵀ c p.1.2 =
      ∑ _c ∈ Finset.univ.filter fun c : ι ↦ (fun i ↦ G i c) = v.1,
        v.1 p.1.1 * v.1 p.1.2 := by
    rw [hfilt]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcv := (Finset.mem_filter.mp hc).2
    rw [Matrix.transpose_apply, ← congrFun hcv p.1.1, ← congrFun hcv p.1.2]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, selfOrthogonalityMatrix_apply, colParityVec_apply,
    colMultiplicity_def, mul_comm]

/-- A binary generator matrix `G` generates a self-orthogonal code if and only if
`selfOrthogonalityMatrix k *ᵥ colParityVec G = 0`. -/
theorem generatedBy_isSelfOrthogonal_iff_mulVec_selfOrthogonalityMatrix {k : ℕ} {ι : Type*}
    [Fintype ι] (G : Matrix (Fin k) ι (ZMod 2)) :
    G.generatedBy.IsSelfOrthogonal ↔ selfOrthogonalityMatrix k *ᵥ colParityVec G = 0 := by
  classical
  rw [generatedBy_isSelfOrthogonal_iff_even_inter]
  constructor
  · intro h; ext p
    rw [Pi.zero_apply, mulVec_selfOrthogonalityMatrix_colParityVec,
      ← card_inter_rowSupportSet_cast]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp (h p.1.1 p.1.2 p.2))
  · intro h j j' hle
    have hp := congrFun h ⟨(j, j'), hle⟩
    rw [Pi.zero_apply, mulVec_selfOrthogonalityMatrix_colParityVec,
      ← card_inter_rowSupportSet_cast] at hp
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hp)

/-- A binary generator matrix `G` generates a self-orthogonal code if and only if its column
parity vector `colParityVec G` belongs to the Euclidean dual of the code generated by
`selfOrthogonalityMatrix k`. -/
theorem generatedBy_isSelfOrthogonal_iff_colParityVec_mem_dual {k : ℕ} {ι : Type*}
    [Fintype ι] (G : Matrix (Fin k) ι (ZMod 2)) :
    G.generatedBy.IsSelfOrthogonal ↔
      colParityVec G ∈ (selfOrthogonalityMatrix k).generatedBy.euclideanDual := by
  rw [generatedBy_isSelfOrthogonal_iff_mulVec_selfOrthogonalityMatrix,
    ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]

end ColParity

/-! ### 4. Reed–Muller shortening and puncturing identifications -/

section ReedMullerBridge

private lemma monomialFun_single_add_single_zmod_two {k : ℕ} (i j : Fin k)
    (x : Fin k → ZMod 2) :
    monomialFun (ZMod 2) (Pi.single i 1 + Pi.single j 1) x = x i * x j := by
  rw [monomialFun_add]; simp only [Pi.mul_apply, monomialFun_apply, Pi.single_apply]
  have hsingle : ∀ m : Fin k, (∏ r : Fin k, x r ^ (if r = m then 1 else 0)) = x m := fun m ↦ by
    rw [Fintype.prod_eq_single m (fun r hr ↦ by simp [hr])]; simp
  rw [hsingle i, hsingle j]

private lemma sum_single_add_single_le_two {k : ℕ} (i j : Fin k) :
    ∑ m : Fin k, (Pi.single i 1 + Pi.single j 1 : Fin k → ℕ) m ≤ 2 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have h1 : ∀ r : Fin k, (∑ m : Fin k, (Pi.single r (1 : ℕ) m)) = 1 :=
    fun r ↦ by simp [Pi.single_apply]
  rw [h1 i, h1 j]

private lemma monomialFun_mem_span_quad_zmod_two {k : ℕ} {e : Fin k → ℕ}
    (he : e ∈ reducedExponentsLE 2 2 k) :
    monomialFun (ZMod 2) e ∈
      Submodule.span (ZMod 2)
        ({(1 : (Fin k → ZMod 2) → ZMod 2)} ∪
          Set.range fun p : UpperPair k ↦ fun x : Fin k → ZMod 2 ↦ x p.1.1 * x p.1.2) := by
  rcases mem_reducedExponentsLE_iff.mp he with ⟨hlt, hsum⟩
  let s : Finset (Fin k) := Finset.univ.filter fun m ↦ e m ≠ 0
  have he_eq : ∀ m : Fin k, e m = if m ∈ s then 1 else 0 := fun m ↦ by
    have hm := hlt m
    by_cases hmem : m ∈ s
    · have hne : e m ≠ 0 := (Finset.mem_filter.mp hmem).2; simp [hmem]; omega
    · have he0 : e m = 0 :=
        by_contra fun hne ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
      simp [hmem, he0]
  have hcard : s.card ≤ 2 := by
    have hsum_nat : ∑ m : Fin k, e m = s.card := by
      simp_rw [he_eq]
      simp
    have hsum' : ∑ m : Fin k, e m ≤ 2 := Int.ofNat_le.mp (by simpa [Nat.cast_sum] using hsum)
    omega
  rcases Nat.le_succ_iff.mp hcard with hcard1 | hcard2
  · rcases Nat.le_succ_iff.mp hcard1 with hcard0 | hcard1
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
      rw [show e = 0 from funext fun m ↦ by simp [he_eq m, hs0], monomialFun_zero]
      exact Submodule.subset_span (Or.inl rfl)
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      have he1 : e = Pi.single i 1 := funext fun m ↦ by simp [he_eq m, hi, Pi.single_apply]
      have hmon : monomialFun (ZMod 2) e = fun x : Fin k → ZMod 2 ↦ x i * x i := by
        ext x; rw [he1]; simp only [monomialFun_apply, Pi.single_apply]
        rw [Fintype.prod_eq_single i (fun r hr ↦ by simp [hr])]
        simp only [↓reduceIte, pow_one]
        generalize x i = a; revert a; decide
      rw [hmon]; exact Submodule.subset_span (Or.inr ⟨⟨(i, i), le_rfl⟩, rfl⟩)
  · obtain ⟨i, j, hij, hs2⟩ := Finset.card_eq_two.mp hcard2
    have he2 : e = Pi.single i 1 + Pi.single j 1 := funext fun m ↦ by
      rw [he_eq m, hs2, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hij, Ne.symm hij]
    have hmon : monomialFun (ZMod 2) e = fun x : Fin k → ZMod 2 ↦ x i * x j := by
      ext x; rw [he2, monomialFun_single_add_single_zmod_two i j x]
    rw [hmon]
    rcases le_total i j with hle | hle
    · exact Submodule.subset_span (Or.inr ⟨⟨(i, j), hle⟩, rfl⟩)
    · rw [show (fun x : Fin k → ZMod 2 ↦ x i * x j) = fun x : Fin k → ZMod 2 ↦ x j * x i from
        funext fun x ↦ mul_comm _ _]
      exact Submodule.subset_span (Or.inr ⟨⟨(j, i), hle⟩, rfl⟩)

/-- Shortening the second-order binary Reed–Muller code $\mathcal{R}_2(2, k)$ at
$0 \in \mathbb{F}_2^k$ recovers the linear code generated by the rows of
`selfOrthogonalityMatrix k`. -/
theorem shortenAt_reedMullerCode_two_eq_generatedBy (k : ℕ) :
    reindex
      (shortenAt (reindex (reedMullerCode (ZMod 2) 2 k) (optionNonzeroBitVecEquiv k)) none)
      (optionNonzeroBitVecComplEquiv k).symm =
    (selfOrthogonalityMatrix k).generatedBy := by
  ext y
  simp_rw [mem_reindex, mem_shortenAt, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨z, ⟨w, hw, hw0, hwz⟩, hzy⟩
    obtain ⟨f, hfRM, hfw⟩ := mem_reindex.mp hw
    have hf0 : f 0 = 0 := by
      have h1 := hfw none; rw [optionNonzeroBitVecEquiv_none] at h1; exact h1.trans hw0
    have hfy : ∀ v : NonzeroBitVec k, f v.1 = y v := fun v ↦ by
      have h1 := hfw (some v); rw [optionNonzeroBitVecEquiv_some] at h1
      have h2 := hwz ⟨some v, by simp⟩
      have h3 := hzy v; rw [optionNonzeroBitVecComplEquiv_symm_apply] at h3
      exact h1.trans (h2.trans h3)
    let Q : LinearCode (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2)
      ({(1 : (Fin k → ZMod 2) → ZMod 2)} ∪
        Set.range fun p : UpperPair k ↦ fun x : Fin k → ZMod 2 ↦ x p.1.1 * x p.1.2)
    have hfQ : f ∈ Q := by
      rw [reedMullerCode_def] at hfRM
      refine Submodule.span_induction ?_ (Submodule.zero_mem Q)
        (fun _ _ _ _ hx hy ↦ Submodule.add_mem Q hx hy)
        (fun c _ _ hx ↦ Submodule.smul_mem Q c hx) hfRM
      rintro _ ⟨e, he, rfl⟩
      dsimp only [Q]
      simpa [ZMod.card] using monomialFun_mem_span_quad_zmod_two (k := k) he
    dsimp only [Q] at hfQ
    rw [Submodule.span_union, Submodule.mem_sup] at hfQ
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hfQ
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hf₁
    obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hf₂
    have hc₀ : c₀ = 0 := by
      have h0' : (c₀ • (1 : (Fin k → ZMod 2) → ZMod 2) + f₂) 0 = 0 := hf0
      rw [← ha] at h0'
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, Finset.sum_apply,
        smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h0'
      exact h0'
    refine ⟨a, funext fun v ↦ ?_⟩
    rw [Matrix.vecMul, dotProduct]
    have hfv := hfy v
    rw [← ha] at hfv
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_apply, hc₀, zero_smul,
      zero_add, smul_eq_mul] at hfv
    rw [← hfv]; refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [selfOrthogonalityMatrix_apply]
  · rintro ⟨a, rfl⟩
    let f : (Fin k → ZMod 2) → ZMod 2 :=
      fun x ↦ ∑ p : UpperPair k, a p * (x p.1.1 * x p.1.2)
    have hfRM : f ∈ reedMullerCode (ZMod 2) 2 k := by
      have hf_eq : f = ∑ p : UpperPair k,
          a p • monomialFun (ZMod 2) (Pi.single p.1.1 1 + Pi.single p.1.2 1) := by
        ext x; simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          monomialFun_single_add_single_zmod_two]
      rw [hf_eq]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
        (monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2)
          (sum_single_add_single_le_two p.1.1 p.1.2))
    let w : Option (NonzeroBitVec k) → ZMod 2 := f ∘ optionNonzeroBitVecEquiv k
    refine ⟨fun u ↦ w u.1, ⟨w, mem_reindex.mpr ⟨f, hfRM, fun _ ↦ rfl⟩,
      by simp [w, f], fun _ ↦ rfl⟩, fun v ↦ ?_⟩
    simp only [w, optionNonzeroBitVecComplEquiv_symm_apply, Function.comp_apply,
      optionNonzeroBitVecEquiv_some, f, Matrix.vecMul, dotProduct, selfOrthogonalityMatrix_apply]

/-- The code checked by `selfOrthogonalityMatrix k` coincides with the binary Reed–Muller code
$\mathcal{R}_2(k - 3, k)$ punctured at $0 \in \mathbb{F}_2^k$. -/
theorem checkedBy_selfOrthogonalityMatrix_eq_punctureAt_reedMullerCode (k : ℕ) :
    (selfOrthogonalityMatrix k).checkedBy =
      reindex
        (punctureAt (reindex (reedMullerCode (ZMod 2) ((k : ℤ) - 3) k)
          (optionNonzeroBitVecEquiv k)) none)
        (optionNonzeroBitVecComplEquiv k).symm := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy,
    ← shortenAt_reedMullerCode_two_eq_generatedBy k,
    euclideanDual_reindex, euclideanDual_shortenAt, euclideanDual_reindex,
    euclideanDual_reedMullerCode]
  simp only [ZMod.card]; ring_nf

end ReedMullerBridge

/-! ### 5. Covering radius of punctured Reed–Muller codes and rank of $SO_k$ -/

section CoveringRadiusAndRank

private lemma zmod_two_add_eq_sub (a b : ZMod 2) : a + b = a - b := by revert a b; decide

private lemma hammingDistInf_reindex {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) (y : κ → F) :
    hammingDistInf y (reindex C e : Set (κ → F)) =
      hammingDistInf (y ∘ e.symm) (C : Set (ι → F)) := by
  rw [hammingDistInf_def, hammingDistInf_def]
  congr 1; ext d; constructor
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨c, hc, hce⟩ := mem_reindex.mp hc'
    have hc'_eq : c' = c ∘ e := funext fun j ↦ (hce j).symm
    refine ⟨c, hc, ?_⟩; subst hc'_eq
    rw [← Equiv.hammingDist_comp e (y ∘ e.symm) c]; congr 1; ext j; simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e, mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩, ?_⟩
    rw [← Equiv.hammingDist_comp e (y ∘ e.symm) c]; congr 1; ext j; simp

/-- Relabelling coordinates along an equivalence preserves the covering radius of a linear code. -/
theorem coveringRadius_reindex {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    coveringRadius (reindex C e : Set (κ → F)) = coveringRadius (C : Set (ι → F)) := by
  classical
  rw [coveringRadius_def, coveringRadius_def]
  have hne1 : (reindex C e : Set (κ → F)).Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hne2 : (C : Set (ι → F)).Nonempty := ⟨0, Submodule.zero_mem _⟩
  simp only [hne1, hne2, ↓reduceIte]
  congr 1; ext d; constructor
  · rintro ⟨y, rfl⟩; exact ⟨y ∘ e.symm, (hammingDistInf_reindex C e y).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ∘ e, ?_⟩
    dsimp only; rw [hammingDistInf_reindex]; congr 1; ext i; simp

private lemma zmodTwo_ne_zero_eq_one {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a; decide

private lemma mulVec_selfOrthogonalityMatrix_indicator (k : ℕ)
    (S : Finset (NonzeroBitVec k)) (p : UpperPair k) :
    (selfOrthogonalityMatrix k *ᵥ fun v ↦ if v ∈ S then (1 : ZMod 2) else 0) p =
      (∑ v ∈ S, Matrix.vecMulVec v.1 v.1) p.1.1 p.1.2 := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (v : NonzeroBitVec k) :
      selfOrthogonalityMatrix k p v * (if v ∈ S then (1 : ZMod 2) else 0) =
        if v ∈ S then v.1 p.1.1 * v.1 p.1.2 else 0 := by
    by_cases hv : v ∈ S <;> simp [hv]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Exact covering radius of `(selfOrthogonalityMatrix k).checkedBy`: for `1 ≤ k`, it equals
`k + 1` when `k` is even and `k` when `k` is odd. -/
theorem coveringRadius_checkedBy_selfOrthogonalityMatrix {k : ℕ} (hk : 1 ≤ k) :
    coveringRadius
      ((selfOrthogonalityMatrix k).checkedBy : Set (NonzeroBitVec k → ZMod 2)) =
      if Even k then k + 1 else k := by
  refine le_antisymm ?_ ?_
  · -- Step 1: Upper bound via symmetric outer-product decomposition of the syndrome matrix.
    rw [coveringRadius_le_iff ⟨0, Submodule.zero_mem _⟩]
    intro y
    let A : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j ↦
      if h : i ≤ j then (selfOrthogonalityMatrix k *ᵥ y) ⟨(i, j), h⟩
      else (selfOrthogonalityMatrix k *ᵥ y) ⟨(j, i), le_of_not_ge h⟩
    have hA : Aᵀ = A := by
      ext i j; simp only [Matrix.transpose_apply, A, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij.le, not_le.mpr hij]
      · simp
      · simp [not_le.mpr hij, hij.le]
    obtain ⟨S, hS_sum, hS_card⟩ := exists_finset_vecMulVec_eq_of_transpose_eq hA
    let e : NonzeroBitVec k → ZMod 2 := fun v ↦ if v ∈ S then 1 else 0
    have he_norm : hammingNorm e ≤ S.card := by
      rw [hammingNorm]
      refine Finset.card_le_card fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hv
      by_contra hvS; simp [hvS] at hv
    have he_mulVec : selfOrthogonalityMatrix k *ᵥ e = selfOrthogonalityMatrix k *ᵥ y := by
      ext p
      rw [mulVec_selfOrthogonalityMatrix_indicator, hS_sum]
      have hp_eq : (⟨(p.1.1, p.1.2), p.2⟩ : UpperPair k) = p := UpperPair.ext rfl rfl
      simp only [A, Matrix.of_apply]
      rw [dite_eq_left p.2, hp_eq]
    refine ⟨y - e, ?_, ?_⟩
    · rw [SetLike.mem_coe, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, he_mulVec, sub_self]
    · rw [mem_hammingBall, hammingDist_comm, hammingDist_eq_hammingNorm_sub, sub_sub_cancel]
      exact he_norm.trans hS_card
  · -- Step 2: Lower bound via the identity (odd `k`) or zero-diagonal involution (even `k`).
    have hex_mat : ∃ A : Matrix (Fin k) (Fin k) (ZMod 2),
        Aᵀ = A ∧ ∀ S : Finset (NonzeroBitVec k),
          ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A → (if Even k then k + 1 else k) ≤ S.card := by
      by_cases heven : Even k
      · obtain ⟨A, hA, hcard⟩ := exists_symm_involution_matrix_card_ge_add_one hk heven
        exact ⟨A, hA, fun S hS ↦ by simpa [heven] using hcard S hS⟩
      · exact ⟨1, Matrix.transpose_one, fun S hS ↦ by
          simpa [heven] using card_ge_of_sum_vecMulVec_mul_self_eq_one
            (Matrix.mul_one (1 : Matrix (Fin k) (Fin k) (ZMod 2))) S hS⟩
    obtain ⟨A, hA, hmin_card⟩ := hex_mat
    obtain ⟨S₀, hS₀_sum, _⟩ := exists_finset_vecMulVec_eq_of_transpose_eq hA
    let y₀ : NonzeroBitVec k → ZMod 2 := fun v ↦ if v ∈ S₀ then 1 else 0
    have h0_mem : (0 : NonzeroBitVec k → ZMod 2) ∈
        ((selfOrthogonalityMatrix k).checkedBy : Set (NonzeroBitVec k → ZMod 2)) :=
      Submodule.zero_mem _
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y₀ ⟨0, h0_mem⟩
    let e := y₀ - c
    let S : Finset (NonzeroBitVec k) := Finset.univ.filter fun v ↦ e v ≠ 0
    have he_eq : e = fun v ↦ if v ∈ S then 1 else 0 := funext fun v ↦ by
      by_cases hv : v ∈ S
      · simp [hv, zmodTwo_ne_zero_eq_one (Finset.mem_filter.mp hv).2]
      · have he0 : e v = 0 :=
          by_contra fun hne ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
        simp [hv, he0]
    have hS_sum : ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A := by
      have he_mv : selfOrthogonalityMatrix k *ᵥ e = selfOrthogonalityMatrix k *ᵥ y₀ := by
        rw [Matrix.mulVec_sub, Matrix.mem_checkedBy_iff.mp hc, sub_zero]
      have hS_eq : ∀ p : UpperPair k,
          (∑ v ∈ S, Matrix.vecMulVec v.1 v.1) p.1.1 p.1.2 = A p.1.1 p.1.2 := fun p ↦ by
        have hp := congrFun he_mv p
        rw [he_eq, mulVec_selfOrthogonalityMatrix_indicator,
          mulVec_selfOrthogonalityMatrix_indicator, hS₀_sum] at hp
        exact hp
      ext i j
      rcases le_total i j with hle | hle
      · exact hS_eq ⟨(i, j), hle⟩
      · have hsymmS : (∑ v ∈ S, Matrix.vecMulVec v.1 v.1) i j =
            (∑ v ∈ S, Matrix.vecMulVec v.1 v.1) j i := by
          simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
          exact Finset.sum_congr rfl fun v _ ↦ mul_comm (v.1 i) (v.1 j)
        have hsymmA : A i j = A j i := by rw [← Matrix.transpose_apply A j i, hA]
        rw [hsymmS, hsymmA]; exact hS_eq ⟨(j, i), hle⟩
    have hcard_le : S.card ≤ coveringRadius
        ((selfOrthogonalityMatrix k).checkedBy : Set (NonzeroBitVec k → ZMod 2)) := by
      have hnorm : S.card = hammingDist y₀ c := by rw [hammingDist_eq_hammingNorm_sub, hammingNorm]
      rw [hnorm, hdist]
      exact hammingDistInf_le_coveringRadius ⟨0, h0_mem⟩ y₀
    exact (hmin_card S hS_sum).trans hcard_le

/-- Exact covering radius of the punctured binary Reed–Muller code
`punctureAt (reedMullerCode (ZMod 2) ((k : ℤ) - 3) k) 0`: for `1 ≤ k`, it equals
`k + 1` when `k` is even and `k` when `k` is odd. -/
theorem coveringRadius_punctureAt_reedMullerCode {k : ℕ} (hk : 1 ≤ k) :
    coveringRadius
      (punctureAt (reedMullerCode (ZMod 2) ((k : ℤ) - 3) k) (0 : Fin k → ZMod 2) :
        Set (({(0 : Fin k → ZMod 2)}ᶜ : Set (Fin k → ZMod 2)) → ZMod 2)) =
      if Even k then k + 1 else k := by
  have h1 := checkedBy_selfOrthogonalityMatrix_eq_punctureAt_reedMullerCode k
  rw [punctureAt_reindex] at h1
  have hcov := congrArg (fun C : LinearCode (ZMod 2) (NonzeroBitVec k) ↦
    coveringRadius (C : Set (NonzeroBitVec k → ZMod 2))) h1
  rw [coveringRadius_checkedBy_selfOrthogonalityMatrix hk, coveringRadius_reindex,
    coveringRadius_reindex] at hcov
  have h0 : ∀ (C : LinearCode (ZMod 2) (Fin k → ZMod 2)) (z : Fin k → ZMod 2),
      z = 0 → coveringRadius (punctureAt C z : Set (({z}ᶜ : Set (Fin k → ZMod 2)) → ZMod 2)) =
        coveringRadius (punctureAt C 0 : Set (({(0 : Fin k → ZMod 2)}ᶜ : Set _) → ZMod 2)) :=
    fun _ _ hz ↦ hz ▸ rfl
  rw [h0 _ _ (optionNonzeroBitVecEquiv_none k)] at hcov
  exact hcov.symm

/-- The rows of `selfOrthogonalityMatrix k` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_selfOrthogonalityMatrix (k : ℕ) :
    LinearIndependent (ZMod 2) (selfOrthogonalityMatrix k).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha p
  -- Step 1: Evaluate at standard basis vectors `e_i` to kill all diagonal coefficients.
  have hdiag : ∀ i : Fin k, a (⟨(i, i), le_rfl⟩ : UpperPair k) = 0 := fun i ↦ by
    let ei : NonzeroBitVec k := ⟨Pi.single i 1, fun h ↦ by simpa using congrFun h i⟩
    have hval := congrFun ha ei
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, selfOrthogonalityMatrix_apply,
      smul_eq_mul, Pi.zero_apply] at hval
    rw [Fintype.sum_eq_single (⟨(i, i), le_rfl⟩ : UpperPair k)] at hval
    · simpa [ei] using hval
    · intro q hq
      have hne : q.1.1 ≠ i ∨ q.1.2 ≠ i :=
        by_contra fun h ↦ by push Not at h; exact hq (UpperPair.ext h.1 h.2)
      rcases hne with hne | hne <;> simp [ei, hne]
  -- Step 2: For `p.1.1 < p.1.2`, evaluate at `e_{p.1.1} + e_{p.1.2}`.
  rcases eq_or_lt_of_le p.2 with heq | hlt
  · exact (UpperPair.ext rfl heq.symm : p = ⟨(p.1.1, p.1.1), le_rfl⟩) ▸ hdiag p.1.1
  · let eij : NonzeroBitVec k := ⟨Pi.single p.1.1 1 + Pi.single p.1.2 1, fun h ↦ by
      have h0 := congrFun h p.1.1; simp [hlt.ne] at h0⟩
    have hval := congrFun ha eij
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, selfOrthogonalityMatrix_apply,
      smul_eq_mul, Pi.zero_apply] at hval
    rw [Fintype.sum_eq_single p] at hval
    · simpa [eij, hlt.ne, hlt.ne.symm] using hval
    · intro q hqp
      by_cases hq1 : q = (⟨(p.1.1, p.1.1), le_rfl⟩ : UpperPair k)
      · rw [hq1, hdiag p.1.1, zero_mul]
      · by_cases hq2 : q = (⟨(p.1.2, p.1.2), le_rfl⟩ : UpperPair k)
        · rw [hq2, hdiag p.1.2, zero_mul]
        · have hprod : eij.1 q.1.1 * eij.1 q.1.2 = 0 := by
            by_contra hne
            have hmem (r : Fin k) (hr : eij.1 r ≠ 0) : r = p.1.1 ∨ r = p.1.2 := by
              by_contra hnot; push Not at hnot; exact hr (by simp [eij, hnot.1, hnot.2])
            rcases hmem q.1.1 (left_ne_zero_of_mul hne) with h1 | h1 <;>
              rcases hmem q.1.2 (right_ne_zero_of_mul hne) with h2 | h2
            · exact hq1 (UpperPair.ext h1 h2)
            · exact hqp (UpperPair.ext h1 h2)
            · exact not_lt.mpr (h1 ▸ h2 ▸ q.2) hlt
            · exact hq2 (UpperPair.ext h1 h2)
          rw [hprod, mul_zero]

/-- The rank of `selfOrthogonalityMatrix k` over $\mathbb{F}_2$ is $k(k + 1) / 2$. -/
@[simp]
theorem rank_selfOrthogonalityMatrix (k : ℕ) :
    (selfOrthogonalityMatrix k).rank = k * (k + 1) / 2 := by
  rw [(linearIndependent_row_selfOrthogonalityMatrix k).rank_matrix, card_upperPair]

end CoveringRadiusAndRank

/-! ### 6. Shortest self-orthogonal embedding -/

section ShortestEmbedding

private noncomputable def shortestSOEmbeddingLeader {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) : NonzeroBitVec k → ZMod 2 :=
  Classical.choose
    (LinearCode.exists_isCosetLeader_mk_eq (selfOrthogonalityMatrix k).checkedBy
      (Submodule.Quotient.mk (colParityVec G)))

private lemma shortestSOEmbeddingLeader_mk {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (Submodule.Quotient.mk (shortestSOEmbeddingLeader G) :
      (NonzeroBitVec k → ZMod 2) ⧸ (selfOrthogonalityMatrix k).checkedBy) =
      Submodule.Quotient.mk (colParityVec G) :=
  (Classical.choose_spec
    (LinearCode.exists_isCosetLeader_mk_eq (selfOrthogonalityMatrix k).checkedBy
      (Submodule.Quotient.mk (colParityVec G)))).1

private lemma isCosetLeader_shortestSOEmbeddingLeader {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    LinearCode.IsCosetLeader (selfOrthogonalityMatrix k).checkedBy
      (shortestSOEmbeddingLeader G) :=
  (Classical.choose_spec
    (LinearCode.exists_isCosetLeader_mk_eq (selfOrthogonalityMatrix k).checkedBy
      (Submodule.Quotient.mk (colParityVec G)))).2

/-- Optimal set of nonzero columns appended to `G` to form a shortest self-orthogonal embedding,
defined as the support of a chosen coset leader of `colParityVec G` modulo
`(selfOrthogonalityMatrix k).checkedBy`. -/
@[expose]
noncomputable def shortestSOEmbeddingCols {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) : Finset (NonzeroBitVec k) :=
  Finset.univ.filter fun v ↦
    Classical.choose (LinearCode.exists_isCosetLeader_mk_eq (selfOrthogonalityMatrix k).checkedBy
      (Submodule.Quotient.mk (colParityVec G))) v ≠ 0

/-- Appending the columns indexed by `S : Finset (NonzeroBitVec k)` to `G`. -/
@[expose]
def appendColsMatrix {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (NonzeroBitVec k)) : Matrix (Fin k) (Fin n ⊕ S) (ZMod 2) :=
  Matrix.fromCols G (Matrix.of fun i (v : S) ↦ v.1.1 i)

/-- Left-block column evaluation of `appendColsMatrix`. -/
@[simp]
theorem appendColsMatrix_apply_inl {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (NonzeroBitVec k)) (i : Fin k) (j : Fin n) :
    appendColsMatrix G S i (Sum.inl j) = G i j := rfl

/-- Right-block column evaluation of `appendColsMatrix`. -/
@[simp]
theorem appendColsMatrix_apply_inr {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (NonzeroBitVec k)) (i : Fin k) (v : S) :
    appendColsMatrix G S i (Sum.inr v) = v.1.1 i := rfl

private lemma shortestSOEmbeddingCols_eq_filter {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    shortestSOEmbeddingCols G = Finset.univ.filter fun v ↦ shortestSOEmbeddingLeader G v ≠ 0 :=
  rfl

private lemma card_shortestSOEmbeddingCols_eq_cosetWeight {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (shortestSOEmbeddingCols G).card =
      LinearCode.cosetWeight (selfOrthogonalityMatrix k).checkedBy
        (Submodule.Quotient.mk (colParityVec G)) := by
  have hnorm : (shortestSOEmbeddingCols G).card = hammingNorm (shortestSOEmbeddingLeader G) := by
    rw [shortestSOEmbeddingCols_eq_filter, hammingNorm]
  rw [hnorm,
    LinearCode.isCosetLeader_iff_cosetWeight.mp (isCosetLeader_shortestSOEmbeddingLeader G),
    shortestSOEmbeddingLeader_mk]

/-- For `2 ≤ k`, the shortest self-orthogonal embedding appends at most `k + 1` columns when `k`
is even and at most `k` columns when `k` is odd. -/
theorem card_shortestSOEmbeddingCols_le {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (shortestSOEmbeddingCols G).card ≤ if Even k then k + 1 else k := by
  rw [card_shortestSOEmbeddingCols_eq_cosetWeight, LinearCode.cosetWeight_mk_eq_hammingDistInf,
    ← coveringRadius_checkedBy_selfOrthogonalityMatrix (by omega : 1 ≤ k)]
  exact hammingDistInf_le_coveringRadius ⟨0, Submodule.zero_mem _⟩ (colParityVec G)

private lemma colParityVec_fromCols {k : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix (Fin k) ι₁ (ZMod 2)) (B : Matrix (Fin k) ι₂ (ZMod 2)) :
    colParityVec (Matrix.fromCols G B) = colParityVec G + colParityVec B := by
  classical
  ext v
  simp only [colParityVec_apply, colMultiplicity_def, Pi.add_apply]
  have heq : (Finset.univ.filter fun c : ι₁ ⊕ ι₂ ↦
        (fun i ↦ Matrix.fromCols G B i c) = v.1) =
      (Finset.univ.filter fun c : ι₁ ↦ (fun i ↦ G i c) = v.1).disjSum
        (Finset.univ.filter fun c : ι₂ ↦ (fun i ↦ B i c) = v.1) := by
    ext (c₁ | c₂) <;> simp
  rw [heq, Finset.card_disjSum, Nat.cast_add]

private lemma colParityVec_colsMatrix {k : ℕ} (S : Finset (NonzeroBitVec k)) :
    colParityVec (Matrix.of fun i (v : S) ↦ v.1.1 i) =
      fun w : NonzeroBitVec k ↦ if w ∈ S then 1 else 0 := by
  classical
  ext w
  have hcol : ∀ v : S, (fun i ↦ (Matrix.of fun i (u : S) ↦ u.1.1 i) i v) = v.1.1 := fun _ ↦ rfl
  rw [colParityVec_apply, colMultiplicity_def]
  simp_rw [hcol]
  by_cases hw : w ∈ S
  · have hfilt : (Finset.univ.filter fun v : S ↦ v.1.1 = w.1) = {⟨w, hw⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ by rw [h]⟩
    rw [hfilt]; simp [hw]
  · have hfilt : (Finset.univ.filter fun v : S ↦ v.1.1 = w.1) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        hw ((Subtype.ext (Finset.mem_filter.mp hv).2 : v.1 = w) ▸ v.2)
    rw [hfilt]; simp [hw]

/-- Appending `shortestSOEmbeddingCols G` to `G` produces a generator matrix of a Euclidean
self-orthogonal binary linear code. -/
theorem isSelfOrthogonal_appendColsMatrix_shortestSOEmbeddingCols {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (appendColsMatrix G (shortestSOEmbeddingCols G)).generatedBy.IsSelfOrthogonal := by
  rw [generatedBy_isSelfOrthogonal_iff_mulVec_selfOrthogonalityMatrix]
  have hcp : colParityVec (appendColsMatrix G (shortestSOEmbeddingCols G)) =
      colParityVec G + shortestSOEmbeddingLeader G := by
    rw [appendColsMatrix, colParityVec_fromCols, colParityVec_colsMatrix]
    congr 1; ext v
    by_cases hv : v ∈ shortestSOEmbeddingCols G
    · have hv' : v ∈ Finset.univ.filter fun u ↦ shortestSOEmbeddingLeader G u ≠ 0 := by
        rw [← shortestSOEmbeddingCols_eq_filter]; exact hv
      simp [hv, zmodTwo_ne_zero_eq_one (Finset.mem_filter.mp hv').2]
    · have h0 : shortestSOEmbeddingLeader G v = 0 := by
        by_contra hne
        exact hv (shortestSOEmbeddingCols_eq_filter G ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
      simp [hv, h0]
  have hmem : colParityVec G + shortestSOEmbeddingLeader G ∈
      (selfOrthogonalityMatrix k).checkedBy := by
    have hq := (Submodule.Quotient.eq (selfOrthogonalityMatrix k).checkedBy).mp
      (shortestSOEmbeddingLeader_mk G).symm
    have heq : colParityVec G + shortestSOEmbeddingLeader G =
        colParityVec G - shortestSOEmbeddingLeader G :=
      funext fun v ↦ zmod_two_add_eq_sub _ _
    rwa [heq]
  rw [hcp]
  exact Matrix.mem_checkedBy_iff.mp hmem

/-- Appending columns to a full-row-rank binary matrix `G` preserves its matrix rank. -/
theorem rank_appendColsMatrix {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hG : G.rank = k) (S : Finset (NonzeroBitVec k)) :
    (appendColsMatrix G S).rank = G.rank := by
  refine le_antisymm ?_ ?_
  · rw [hG]; simpa using Matrix.rank_le_card_height (appendColsMatrix G S)
  · have hsub : G = (appendColsMatrix G S).submatrix id Sum.inl := by ext i j; rfl
    rw [hsub]; exact Matrix.rank_submatrix_le (appendColsMatrix G S) id Sum.inl

/-- Appending columns to a full-row-rank binary matrix `G` does not decrease the minimum Hamming
distance of its generated code. -/
theorem hammingMinDist_le_hammingMinDist_appendColsMatrix {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hG : G.rank = k)
    (S : Finset (NonzeroBitVec k)) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist ≤
      ((appendColsMatrix G S).generatedBy : Set (Fin n ⊕ S → ZMod 2)).hammingMinDist := by
  let M := appendColsMatrix G S
  by_cases hM : M.generatedBy = ⊥
  · have hdimG : Module.finrank (ZMod 2) G.generatedBy = 0 := by
      rw [Matrix.finrank_generatedBy, ← rank_appendColsMatrix G hG S,
        ← Matrix.finrank_generatedBy, hM, finrank_bot]
    have hGbot : G.generatedBy = ⊥ := Submodule.finrank_eq_zero.mp hdimG
    rw [hGbot]; simp
  · have hM_add : M.generatedBy.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hM (Submodule.toAddSubgroup_injective h)
    change (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist ≤
      (M.generatedBy.toAddSubgroup : Set (Fin n ⊕ S → ZMod 2)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hM_add]
    intro c hc hc0
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    have ha0 : a ≠ 0 := fun ha ↦ hc0 (by simp [ha])
    have hli : LinearIndependent (ZMod 2) G.row := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      change Fintype.card (Fin k) =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range G.row))
      rw [← G.rank_eq_finrank_span_row, hG, Fintype.card_fin]
    have haG0 : a ᵥ* G ≠ 0 := fun h0 ↦ ha0 (funext ((Fintype.linearIndependent_iff.mp hli) a (by
      ext j; simpa [Matrix.vecMul, dotProduct, mul_comm] using congrFun h0 j)))
    have hle1 : (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist ≤
        hammingNorm (a ᵥ* G) :=
      Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
        (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) haG0
    have hsplit : a ᵥ* M = Sum.elim (a ᵥ* G) (a ᵥ* Matrix.of fun i (v : S) ↦ v.1.1 i) := by
      ext (j | v) <;> rfl
    rw [hsplit, hammingNorm_sumElim]
    omega

/-- Optimality of `shortestSOEmbeddingCols`: for any `m : ℕ` and any matrix `B` of `m` columns
such that `Matrix.fromCols G B` generates a self-orthogonal code,
`(shortestSOEmbeddingCols G).card ≤ m`. -/
theorem card_shortestSOEmbeddingCols_le_of_isSelfOrthogonal {k n m : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (B : Matrix (Fin k) (Fin m) (ZMod 2))
    (hSO : (Matrix.fromCols G B).generatedBy.IsSelfOrthogonal) :
    (shortestSOEmbeddingCols G).card ≤ m := by
  classical
  rw [generatedBy_isSelfOrthogonal_iff_mulVec_selfOrthogonalityMatrix, colParityVec_fromCols] at hSO
  have hmem : colParityVec G - colParityVec B ∈ (selfOrthogonalityMatrix k).checkedBy := by
    have hsub_add : colParityVec G - colParityVec B = colParityVec G + colParityVec B :=
      funext fun v ↦ (zmod_two_add_eq_sub _ _).symm
    rw [Matrix.mem_checkedBy_iff, hsub_add]
    exact hSO
  have hmk : (Submodule.Quotient.mk (colParityVec G) :
      (NonzeroBitVec k → ZMod 2) ⧸ (selfOrthogonalityMatrix k).checkedBy) =
      Submodule.Quotient.mk (colParityVec B) :=
    (Submodule.Quotient.eq (selfOrthogonalityMatrix k).checkedBy).mpr hmem
  have hle_norm : (shortestSOEmbeddingCols G).card ≤ hammingNorm (colParityVec B) := by
    rw [card_shortestSOEmbeddingCols_eq_cosetWeight, hmk]
    exact LinearCode.cosetWeight_mk_le _ _
  refine hle_norm.trans ?_
  let suppB : Finset (NonzeroBitVec k) :=
    Finset.univ.filter fun v : NonzeroBitVec k ↦ colParityVec B v ≠ 0
  have hsub : suppB.image some ⊆ Finset.univ.image
      (fun j : Fin m ↦ if h : (fun i ↦ B i j) = 0 then none
        else some (⟨fun i ↦ B i j, h⟩ : NonzeroBitVec k)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    have hne : colParityVec B v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hpos : 0 < colMultiplicity B v := by
      by_contra h0
      have h0' : colMultiplicity B v = 0 := by omega
      simp [colParityVec_apply, h0'] at hne
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hcol : (fun i ↦ B i j) = v.1 := (Finset.mem_filter.mp hj).2
    have hcol_ne : (fun i ↦ B i j) ≠ 0 := hcol ▸ v.2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [hcol_ne, ↓reduceDIte]
    exact congrArg some (Subtype.ext hcol)
  calc
    hammingNorm (colParityVec B) = (suppB.image some).card :=
      (Finset.card_image_of_injective suppB (Option.some_injective (NonzeroBitVec k))).symm
    _ ≤ m := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Benchmark witness: embedding the $2 \times 2$ identity matrix $I_2$ via
`shortestSOEmbeddingCols` yields a self-orthogonal code of rank $2$ and length at most $5$. -/
theorem shortestSOEmbedding_one_two :
    let G : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    (appendColsMatrix G (shortestSOEmbeddingCols G)).generatedBy.IsSelfOrthogonal ∧
      (appendColsMatrix G (shortestSOEmbeddingCols G)).rank = 2 ∧
      (shortestSOEmbeddingCols G).card ≤ 3 := by
  intro G
  have hrank : G.rank = 2 := by simp [G]
  exact ⟨isSelfOrthogonal_appendColsMatrix_shortestSOEmbeddingCols G,
    (rank_appendColsMatrix G hrank _).trans hrank,
    by simpa using card_shortestSOEmbeddingCols_le (by decide : 2 ≤ 2) G⟩

end ShortestEmbedding

end InformationTheory.Coding
