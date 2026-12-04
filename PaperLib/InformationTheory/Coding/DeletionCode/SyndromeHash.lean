module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.DeletionCode.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Deletion Synchronization Hashes and Systematic Reed–Solomon Parity Maps

This module constructs four coding-theoretic building blocks for deletion and insertion–deletion
synchronization. All results are proved under standard Lean axioms.

1. **Binary bit-packing and uniform block concatenation (`PaperLib.DeletionCode.natToBits`,
   `PaperLib.DeletionCode.bitsToNat`, `PaperLib.DeletionCode.concatBlocks`,
   `PaperLib.DeletionCode.splitBlock`)**: round-trip bijections between naturals `< 2 ^ b` and
   `Fin b → Bool`, and between `Fin m → Fin b → Bool` and `Fin (m * b) → Bool`.
2. **Greedy graph-coloring deletion and insdel synchronization hash
   (`PaperLib.DeletionCode.greedyHashLen`, `PaperLib.DeletionCode.greedyDeletionHash`,
   `PaperLib.DeletionCode.greedyDeletionDecode`, `PaperLib.DeletionCode.greedyInsdelDecode`)**:
   colors `confusabilityGraph n k` with `2 * n ^ (2 * k) + 1` colors (`≤ 2 * k * ⌈log₂ n⌉ + 2`
   bits) so that `x : Fin n → Bool` is uniquely recovered from `(y, greedyDeletionHash k x)` for
   any `y ∈ deletionChannel k x` (and from `(w, greedyDeletionHash m x)` whenever
   `insdelDist (List.ofFn x) w ≤ m`).
3. **Block-slicing synchronization hash (`PaperLib.DeletionCode.numBlocks`,
   `PaperLib.DeletionCode.blockDeletionHash`, `PaperLib.DeletionCode.blockDeletionDecodeEmbedded`,
   `PaperLib.DeletionCode.blockDeletionDecode`, `PaperLib.DeletionCode.blockInsdelHash`,
   `PaperLib.DeletionCode.blockInsdelDecodeEmbedded`,
   `PaperLib.DeletionCode.blockInsdelDecode`)**: slices `s : Fin n → Bool` into `⌈n / B⌉` blocks
   of length `≤ B` (for `B = ⌈log₂ n⌉`, redundancy `(2 + o(1)) k n log₂ log₂ n / log₂ n`),
   recovering `s` under `k` deletions or (via `4k`-deletion block hashes) under `k` deletions and
   `k` insertions even when embedded inside a larger word.
4. **Systematic Reed–Solomon parity map and binary `GF(2 ^ r)` syndrome hash
   (`PaperLib.DeletionCode.systematicRSParity`, `PaperLib.DeletionCode.systematicRSCodeword`,
   `PaperLib.DeletionCode.systematicRSDecode`, `PaperLib.DeletionCode.binaryRSSyndrome`,
   `PaperLib.DeletionCode.binaryRSDecode`)**: Lagrange-interpolated systematic parity symbols over
   `F` and `GaloisField 2 r` (`n + 2 * k ≤ 2 ^ r`), achieving minimum Hamming distance `2 * k + 1`
   and exact recovery from up to `k` symbol substitutions in `2 * k * r` bits.

## Main definitions

- `PaperLib.DeletionCode.natToBits`, `PaperLib.DeletionCode.bitsToNat`,
  `PaperLib.DeletionCode.concatBlocks`, `PaperLib.DeletionCode.splitBlock`: binary bit-packing and
  uniform block-concatenation maps.
- `PaperLib.DeletionCode.greedyHashLen`, `PaperLib.DeletionCode.canonicalConfusabilityColoring`,
  `PaperLib.DeletionCode.greedyDeletionHash`, `PaperLib.DeletionCode.greedyDeletionDecode`,
  `PaperLib.DeletionCode.greedyInsdelDecode`: confusability-coloring synchronization hash and
  deletion / insertion–deletion candidate-scan decoders.
- `PaperLib.DeletionCode.numBlocks`, `PaperLib.DeletionCode.padSliceBlock`,
  `PaperLib.DeletionCode.blockDeletionHash`, `PaperLib.DeletionCode.blockDeletionDecodeEmbedded`,
  `PaperLib.DeletionCode.blockDeletionDecode`, `PaperLib.DeletionCode.blockInsdelHash`,
  `PaperLib.DeletionCode.blockInsdelDecodeEmbedded`, `PaperLib.DeletionCode.blockInsdelDecode`:
  block-slicing deletion and insertion–deletion hashes with embedded and standalone decoders.
- `PaperLib.DeletionCode.systematicRSCodeword`, `PaperLib.DeletionCode.systematicRSParity`,
  `PaperLib.DeletionCode.systematicRSDecode`, `PaperLib.DeletionCode.gf2Node`,
  `PaperLib.DeletionCode.gf2ToBits`, `PaperLib.DeletionCode.bitsToGf2`,
  `PaperLib.DeletionCode.binaryRSSyndrome`, `PaperLib.DeletionCode.binaryRSDecode`: systematic
  Reed–Solomon parity syndrome maps and bounded-distance decoders over arbitrary fields and
  `GaloisField 2 r`.

## Main results

- `PaperLib.DeletionCode.bitsToNat_lt_two_pow`, `PaperLib.DeletionCode.bitsToNat_natToBits_of_lt`,
  `PaperLib.DeletionCode.natToBits_bitsToNat`, `PaperLib.DeletionCode.splitBlock_concatBlocks`
- `PaperLib.DeletionCode.greedyHashLen_le`,
  `PaperLib.DeletionCode.colorable_confusabilityGraph_all`,
  `PaperLib.DeletionCode.greedyDeletionDecode_eq`, `PaperLib.DeletionCode.greedyInsdelDecode_eq`
- `PaperLib.DeletionCode.blockDeletionHash_len_le`,
  `PaperLib.DeletionCode.blockDeletionDecodeEmbedded_eq`,
  `PaperLib.DeletionCode.blockDeletionDecode_eq`,
  `PaperLib.DeletionCode.blockInsdelDecodeEmbedded_eq`,
  `PaperLib.DeletionCode.blockInsdelDecode_eq`
- `PaperLib.DeletionCode.systematicRSCodeword_info`,
  `PaperLib.DeletionCode.systematicRSCodeword_mem_reedSolomonCode`,
  `PaperLib.DeletionCode.two_mul_add_one_le_ncard_ne_systematicRSCodeword`,
  `PaperLib.DeletionCode.two_mul_add_one_le_hammingDist_systematicRSCodeword`,
  `PaperLib.DeletionCode.systematicRSDecode_eq`, `PaperLib.DeletionCode.binaryRSDecode_eq`

## References

- V. Guruswami and R. Li, *Polynomial Time Decodable Codes for the Binary Deletion Channel*,
  IEEE Transactions on Information Theory 65 (2019; early access 2018), 2171–2178,
  doi:10.1109/tit.2018.2876861.
- V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Doklady Akademii Nauk SSSR 163 (1965), 845–848 (English translation: Soviet Physics Doklady 10
  (1966), 707–710), Zbl 0149.15905.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
-/

public section

open Finset Function Polynomial

namespace PaperLib.DeletionCode

section BitPacking

/-- Binary bit-vector representation of `v : ℕ` in `b` bits (`i ↦ v.testBit i.1`). -/
def natToBits (b v : ℕ) : Fin b → Bool :=
  fun i ↦ v.testBit i.1

/-- Definitional unfolding of `PaperLib.DeletionCode.natToBits`. -/
lemma natToBits_def (b v : ℕ) : natToBits b v = fun i ↦ v.testBit i.1 := by rfl

/-- Decodes a `b`-bit Boolean vector `w : Fin b → Bool` to `< 2 ^ b` in `ℕ`. -/
def bitsToNat {b : ℕ} (w : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if w i then 2 ^ i.1 else 0

/-- Definitional unfolding of `PaperLib.DeletionCode.bitsToNat`. -/
lemma bitsToNat_def {b : ℕ} (w : Fin b → Bool) :
    bitsToNat w = ∑ i : Fin b, if w i then 2 ^ i.1 else 0 := by rfl

/-- Strict upper bound `bitsToNat w < 2 ^ b`. -/
theorem bitsToNat_lt_two_pow : ∀ {b : ℕ} (w : Fin b → Bool), bitsToNat w < 2 ^ b
  | 0, _ => by simp [bitsToNat]
  | b + 1, w => by
    rw [bitsToNat_def, Fin.sum_univ_succ]
    have ih := bitsToNat_lt_two_pow (fun i : Fin b ↦ w i.succ)
    have htail : (∑ i : Fin b, if w i.succ then 2 ^ (i.succ).1 else 0) =
        2 * bitsToNat (fun i : Fin b ↦ w i.succ) := by
      rw [bitsToNat_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases w i.succ <;> simp [pow_succ']
    rw [htail]
    cases w 0 <;> simp [pow_succ'] <;> omega

/-- Exact round-trip `bitsToNat (natToBits b v) = v` whenever `v < 2 ^ b`. -/
theorem bitsToNat_natToBits_of_lt : ∀ {b v : ℕ}, v < 2 ^ b → bitsToNat (natToBits b v) = v
  | 0, v, hv => by simp [bitsToNat] at hv ⊢; omega
  | b + 1, v, hv => by
    rw [bitsToNat_def, Fin.sum_univ_succ]
    have hdiv_lt : v / 2 < 2 ^ b := by rw [pow_succ'] at hv; omega
    have ih := bitsToNat_natToBits_of_lt hdiv_lt
    have htail : (∑ i : Fin b, if natToBits (b + 1) v i.succ then 2 ^ (i.succ).1 else 0) =
        2 * bitsToNat (natToBits b (v / 2)) := by
      rw [bitsToNat_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htb : natToBits (b + 1) v i.succ = natToBits b (v / 2) i := by
        simp [natToBits, Nat.testBit_succ]
      rw [htb]
      cases natToBits b (v / 2) i <;> simp [pow_succ']
    have h0 : (if natToBits (b + 1) v 0 then 2 ^ (0 : Fin (b + 1)).1 else 0) = v % 2 := by
      simp only [natToBits, Fin.val_zero, pow_zero, Nat.testBit_zero]
      by_cases hm : v % 2 = 1
      · simp [hm]
      · simp [hm]; omega
    rw [h0, htail, ih]
    omega

/-- Exact inverse `natToBits b (bitsToNat w) = w`. -/
@[simp]
theorem natToBits_bitsToNat : ∀ {b : ℕ} (w : Fin b → Bool), natToBits b (bitsToNat w) = w
  | 0, w => funext fun i ↦ i.elim0
  | b + 1, w => by
    have hsum : bitsToNat w =
        (if w 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin b ↦ w i.succ) := by
      rw [bitsToNat_def, Fin.sum_univ_succ]
      congr 1
      rw [bitsToNat_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases w i.succ <;> simp [pow_succ']
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [natToBits, Fin.val_zero, hsum, Nat.testBit_zero]
      cases w 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [natToBits, Fin.val_succ, hsum, Nat.testBit_succ]
      have hdiv : ((if w 0 then 1 else 0) + 2 * bitsToNat (fun q : Fin b ↦ w q.succ)) / 2 =
          bitsToNat (fun q : Fin b ↦ w q.succ) := by
        cases w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [hdiv]
      exact congrFun (natToBits_bitsToNat (fun q : Fin b ↦ w q.succ)) j

/-- Concatenates `m` uniform `b`-bit blocks `Fin m → Fin b → Bool` into `Fin (m * b) → Bool`. -/
def concatBlocks {m b : ℕ} (blocks : Fin m → Fin b → Bool) : Fin (m * b) → Bool :=
  fun q ↦
    if hb : 0 < b then
      blocks ⟨q.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr q.isLt⟩ ⟨q.1 % b, Nat.mod_lt q.1 hb⟩
    else false

/-- Definitional unfolding of `PaperLib.DeletionCode.concatBlocks`. -/
lemma concatBlocks_def {m b : ℕ} (blocks : Fin m → Fin b → Bool) :
    concatBlocks blocks = fun q ↦
      if hb : 0 < b then
        blocks ⟨q.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr q.isLt⟩ ⟨q.1 % b, Nat.mod_lt q.1 hb⟩
      else false := by rfl

/-- Extracts the `j`-th `b`-bit block from `w : Fin (m * b) → Bool`. -/
def splitBlock {m b : ℕ} (w : Fin (m * b) → Bool) (j : Fin m) : Fin b → Bool :=
  fun t ↦ w ⟨j.1 * b + t.1, by
    have hjb : (j.1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b j.isLt
    have := t.isLt; rw [Nat.add_mul, Nat.one_mul] at hjb; omega⟩

/-- Definitional unfolding of `PaperLib.DeletionCode.splitBlock`. -/
lemma splitBlock_def {m b : ℕ} (w : Fin (m * b) → Bool) (j : Fin m) :
    splitBlock w j = fun t ↦ w ⟨j.1 * b + t.1, by
      have hjb : (j.1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b j.isLt
      have := t.isLt; rw [Nat.add_mul, Nat.one_mul] at hjb; omega⟩ := by rfl

/-- Extracting the `j`-th block of `concatBlocks blocks` recovers `blocks j`. -/
@[simp]
theorem splitBlock_concatBlocks {m b : ℕ} (blocks : Fin m → Fin b → Bool) (j : Fin m) :
    splitBlock (concatBlocks blocks) j = blocks j := by
  ext t
  have hb : 0 < b := Nat.zero_lt_of_lt t.isLt
  simp only [splitBlock_def, concatBlocks_def, hb, ↓reduceDIte]
  have hdiv : (j.1 * b + t.1) / b = j.1 := by
    rw [mul_comm j.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, add_zero]
  have hmod : (j.1 * b + t.1) % b = t.1 := by
    rw [mul_comm j.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  congr 1 <;> ext <;> simp [hdiv, hmod]

end BitPacking

section GreedyDeletionHash

/-- Bit-length `⌈log₂(2 n ^ (2 k) + 1)⌉` of the greedy confusability-coloring hash. -/
def greedyHashLen (n k : ℕ) : ℕ :=
  Nat.clog 2 (2 * n ^ (2 * k) + 1)

/-- Definitional unfolding of `PaperLib.DeletionCode.greedyHashLen`. -/
lemma greedyHashLen_def (n k : ℕ) :
    greedyHashLen n k = Nat.clog 2 (2 * n ^ (2 * k) + 1) := by rfl

/-- Logarithmic redundancy bound `greedyHashLen n k ≤ 2 * k * Nat.clog 2 n + 2`. -/
theorem greedyHashLen_le (n k : ℕ) :
    greedyHashLen n k ≤ 2 * k * Nat.clog 2 n + 2 := by
  rw [greedyHashLen_def, Nat.clog_le_iff_le_pow (by omega)]
  have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
  have hpow : n ^ (2 * k) ≤ 2 ^ (2 * k * Nat.clog 2 n) := by
    calc n ^ (2 * k) ≤ (2 ^ Nat.clog 2 n) ^ (2 * k) := Nat.pow_le_pow_left hn_le (2 * k)
      _ = 2 ^ (2 * k * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
  have h1 : 1 ≤ 2 ^ (2 * k * Nat.clog 2 n) := Nat.one_le_two_pow
  calc 2 * n ^ (2 * k) + 1
      ≤ 2 * 2 ^ (2 * k * Nat.clog 2 n) + 2 * 2 ^ (2 * k * Nat.clog 2 n) := by omega
    _ = 2 ^ (2 * k * Nat.clog 2 n + 2) := by rw [pow_add]; ring

/-- Unconditional `(2 * n ^ (2 * k) + 1)`-colorability of `confusabilityGraph n k` for all
`n, k : ℕ` (extending `colorable_confusabilityGraph` to `n = 0` and `k = 0`). -/
theorem colorable_confusabilityGraph_all (n k : ℕ) :
    (confusabilityGraph n k).Colorable (2 * n ^ (2 * k) + 1) := by
  by_cases hn : 1 ≤ n
  · by_cases hk : 1 ≤ k
    · exact colorable_confusabilityGraph hn hk
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin (2 * n ^ 0 + 1))) ?_⟩
      intro x₁ x₂ hadj
      exfalso
      rw [confusabilityGraph_adj_def, Set.not_disjoint_iff] at hadj
      obtain ⟨hne, y, hy₁, hy₂⟩ := hadj
      have h1 : y = x₁ := List.ofFn_injective (List.Sublist.eq_of_length
        (mem_deletionChannel_iff.mp hy₁) (by simp))
      have h2 : y = x₂ := List.ofFn_injective (List.Sublist.eq_of_length
        (mem_deletionChannel_iff.mp hy₂) (by simp))
      exact hne (h1.symm.trans h2)
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, by omega⟩) ?_⟩
    intro x₁ x₂ hadj
    rw [confusabilityGraph_adj_def] at hadj
    exact absurd (Subsingleton.elim x₁ x₂) hadj.1

/-- Canonical proper `(2 * n ^ (2 * k) + 1)`-coloring of `confusabilityGraph n k`. -/
noncomputable def canonicalConfusabilityColoring (n k : ℕ) :
    (confusabilityGraph n k).Coloring (Fin (2 * n ^ (2 * k) + 1)) :=
  Classical.choice (colorable_confusabilityGraph_all n k)

/-- Explicit greedy-coloring synchronization hash `greedyDeletionHash k x` of length
`greedyHashLen n k ≤ 2 * k * ⌈log₂ n⌉ + 2`. -/
noncomputable def greedyDeletionHash (k : ℕ) {n : ℕ} (x : Fin n → Bool) :
    Fin (greedyHashLen n k) → Bool :=
  natToBits (greedyHashLen n k) (canonicalConfusabilityColoring n k x).1

/-- Definitional unfolding of `PaperLib.DeletionCode.greedyDeletionHash`. -/
lemma greedyDeletionHash_def (k : ℕ) {n : ℕ} (x : Fin n → Bool) :
    greedyDeletionHash k x =
      natToBits (greedyHashLen n k) (canonicalConfusabilityColoring n k x).1 := by rfl

private lemma canonicalColor_eq_of_greedyDeletionHash_eq {k n : ℕ} {x₁ x₂ : Fin n → Bool}
    (h : greedyDeletionHash k x₁ = greedyDeletionHash k x₂) :
    canonicalConfusabilityColoring n k x₁ = canonicalConfusabilityColoring n k x₂ := by
  have hub : 2 * n ^ (2 * k) + 1 ≤ 2 ^ greedyHashLen n k :=
    Nat.le_pow_clog (by omega) _
  have h1 := bitsToNat_natToBits_of_lt
    ((canonicalConfusabilityColoring n k x₁).isLt.trans_le hub)
  have h2 := bitsToNat_natToBits_of_lt
    ((canonicalConfusabilityColoring n k x₂).isLt.trans_le hub)
  rw [← greedyDeletionHash_def, h, greedyDeletionHash_def, h2] at h1
  exact Fin.ext h1.symm

/-- Candidate-scan decoder recovering `x : Fin n → Bool` from `(y, greedyDeletionHash k x)` for any
`y ∈ deletionChannel k x`. -/
noncomputable def greedyDeletionDecode (k : ℕ) {n : ℕ} (y : Fin (n - k) → Bool)
    (h : Fin (greedyHashLen n k) → Bool) : Fin n → Bool := by
  classical
  exact if hex : ∃ s : Fin n → Bool, y ∈ deletionChannel k s ∧ greedyDeletionHash k s = h then
    Classical.choose hex
  else fun _ ↦ false

/-- Definitional unfolding of `PaperLib.DeletionCode.greedyDeletionDecode`. -/
lemma greedyDeletionDecode_def (k : ℕ) {n : ℕ} (y : Fin (n - k) → Bool)
    (h : Fin (greedyHashLen n k) → Bool) :
    greedyDeletionDecode k y h = by
      classical
      exact if hex : ∃ s : Fin n → Bool, y ∈ deletionChannel k s ∧ greedyDeletionHash k s = h then
        Classical.choose hex
      else fun _ ↦ false := by rfl

/-- Exact `k`-deletion synchronization recovery via `PaperLib.DeletionCode.greedyDeletionHash`. -/
theorem greedyDeletionDecode_eq {k n : ℕ} (x : Fin n → Bool) {y : Fin (n - k) → Bool}
    (hy : y ∈ deletionChannel k x) :
    greedyDeletionDecode k y (greedyDeletionHash k x) = x := by
  classical
  have hex : ∃ s : Fin n → Bool, y ∈ deletionChannel k s ∧
      greedyDeletionHash k s = greedyDeletionHash k x := ⟨x, hy, rfl⟩
  rw [greedyDeletionDecode_def]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hys, hhash⟩ := Classical.choose_spec hex
  have hcol := canonicalColor_eq_of_greedyDeletionHash_eq hhash
  by_contra hne
  have hadj : (confusabilityGraph n k).Adj (Classical.choose hex) x :=
    (confusabilityGraph_adj_def n k _ _).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨y, hys, hy⟩⟩
  exact (canonicalConfusabilityColoring n k).valid hadj hcol

/-- Candidate-scan decoder recovering `x : Fin n → Bool` from `(w, greedyDeletionHash m x)` for any
variable-length word `w : List Bool` within `insdelDist (List.ofFn x) w ≤ m`. -/
noncomputable def greedyInsdelDecode (m : ℕ) {n : ℕ} (w : List Bool)
    (h : Fin (greedyHashLen n m) → Bool) : Fin n → Bool := by
  classical
  exact if hex : ∃ s : Fin n → Bool,
      insdelDist (List.ofFn s) w ≤ m ∧ greedyDeletionHash m s = h then
    Classical.choose hex
  else fun _ ↦ false

/-- Definitional unfolding of `PaperLib.DeletionCode.greedyInsdelDecode`. -/
lemma greedyInsdelDecode_def (m : ℕ) {n : ℕ} (w : List Bool)
    (h : Fin (greedyHashLen n m) → Bool) :
    greedyInsdelDecode m w h = by
      classical
      exact if hex : ∃ s : Fin n → Bool,
          insdelDist (List.ofFn s) w ≤ m ∧ greedyDeletionHash m s = h then
        Classical.choose hex
      else fun _ ↦ false := by rfl

/-- Exact `m`-insdel synchronization recovery via `PaperLib.DeletionCode.greedyDeletionHash` and
Levenshtein's insertion–deletion equivalence. -/
theorem greedyInsdelDecode_eq {m n : ℕ} (x : Fin n → Bool) {w : List Bool}
    (hw : insdelDist (List.ofFn x) w ≤ m) :
    greedyInsdelDecode m w (greedyDeletionHash m x) = x := by
  classical
  have hex : ∃ s : Fin n → Bool,
      insdelDist (List.ofFn s) w ≤ m ∧
        greedyDeletionHash m s = greedyDeletionHash m x := ⟨x, hw, rfl⟩
  rw [greedyInsdelDecode_def]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hws, hhash⟩ := Classical.choose_spec hex
  let c := canonicalConfusabilityColoring n m x
  let C_col : Set (Fin n → Bool) := {z | canonicalConfusabilityColoring n m z = c}
  have hdel_code : IsDeletionCode m C_col := by
    rw [← isIndepSet_confusabilityGraph_iff_isDeletionCode]
    intro z₁ hz₁ z₂ hz₂ _ hadj
    exact (canonicalConfusabilityColoring n m).valid hadj (hz₁.trans hz₂.symm)
  have hins_code : IsInsdelCode m C_col :=
    (isDeletionCode_iff_isInsdelCode C_col).mp hdel_code
  rw [isInsdelCode_def] at hins_code
  have hs_mem : Classical.choose hex ∈ C_col :=
    canonicalColor_eq_of_greedyDeletionHash_eq hhash
  have hx_mem : x ∈ C_col := rfl
  by_contra hne
  exact hins_code (Classical.choose hex) hs_mem x hx_mem hne w ⟨hws, hw⟩

end GreedyDeletionHash

section BlockDeletionAndInsdelHash

/-- Number of length-`B` blocks `⌈n / B⌉ = (n + B - 1) / B` partitioning a length-`n` word. -/
def numBlocks (n B : ℕ) : ℕ :=
  (n + B - 1) / B

/-- Definitional unfolding of `PaperLib.DeletionCode.numBlocks`. -/
lemma numBlocks_def (n B : ℕ) : numBlocks n B = (n + B - 1) / B := by rfl

/-- Every coordinate `p : Fin n` maps to a valid block index `p.1 / B < numBlocks n B` (`0 < B`). -/
lemma div_lt_numBlocks {n B : ℕ} (hB : 0 < B) (p : Fin n) :
    p.1 / B < numBlocks n B := by
  rw [numBlocks_def]
  have hp_le : (p.1 / B + 1) * B ≤ n + B - 1 := by
    have hdiv := Nat.div_mul_le_self p.1 B
    have := p.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hB).mpr hp_le)

/-- Left-zero-padded `i`-th slice of `s : Fin n → Bool` of uniform length `B`. -/
def padSliceBlock {n : ℕ} (s : Fin n → Bool) (B : ℕ) (i : Fin (numBlocks n B)) : Fin B → Bool :=
  let j := i.1 * B
  let j' := min n ((i.1 + 1) * B)
  let ℓ := j' - j
  fun t ↦
    if t.1 < B - ℓ then false
    else if hlt : j + (t.1 - (B - ℓ)) < n then s ⟨j + (t.1 - (B - ℓ)), hlt⟩
    else false

/-- Definitional unfolding of `PaperLib.DeletionCode.padSliceBlock`. -/
lemma padSliceBlock_def {n : ℕ} (s : Fin n → Bool) (B : ℕ) (i : Fin (numBlocks n B)) :
    padSliceBlock s B i =
      let j := i.1 * B
      let j' := min n ((i.1 + 1) * B)
      let ℓ := j' - j
      fun t ↦
        if t.1 < B - ℓ then false
        else if hlt : j + (t.1 - (B - ℓ)) < n then s ⟨j + (t.1 - (B - ℓ)), hlt⟩
        else false := by rfl

private lemma ofFn_padSliceBlock {n B : ℕ} (s : Fin n → Bool) (i : Fin (numBlocks n B)) :
    List.ofFn (padSliceBlock s B i) =
      List.replicate (B - (min n ((i.1 + 1) * B) - i.1 * B)) false ++
        List.ofFn (fun t : Fin (min n ((i.1 + 1) * B) - i.1 * B) ↦
          s ⟨i.1 * B + t.1, by
            have := t.isLt; have := min_le_left n ((i.1 + 1) * B); omega⟩) := by
  let j := i.1 * B
  let j' := min n ((i.1 + 1) * B)
  let ℓ := j' - j
  have hℓ_le : ℓ ≤ B := by
    have h1 : j' ≤ (i.1 + 1) * B := min_le_right _ _
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp [ℓ, j]; omega
  change List.ofFn (padSliceBlock s B i) =
    List.replicate (B - ℓ) false ++ List.ofFn (fun t : Fin ℓ ↦ s ⟨j + t.1, _⟩)
  refine List.ext_getElem (by simp; omega) fun q hq₁ hq₂ ↦ ?_
  rw [List.getElem_ofFn]
  change (if q < B - ℓ then false
    else if hlt : j + (q - (B - ℓ)) < n then s ⟨j + (q - (B - ℓ)), hlt⟩ else false) = _
  by_cases hq : q < B - ℓ
  · simp only [hq, ↓reduceIte]
    rw [List.getElem_append_left (by simp [hq]), List.getElem_replicate]
  · have hge : B - ℓ ≤ q := not_lt.mp hq
    simp only [List.length_ofFn] at hq₁
    have hlt_n : j + (q - (B - ℓ)) < n := by
      have : j' ≤ n := min_le_left _ _
      dsimp [ℓ] at hge hℓ_le; omega
    simp only [hq, ↓reduceIte, hlt_n, ↓reduceDIte]
    rw [List.getElem_append_right (by simp [hge]), List.getElem_ofFn]
    simp

/-- Block-slicing `k`-deletion synchronization hash of bit-length
`numBlocks n B * greedyHashLen B k`. -/
noncomputable def blockDeletionHash (k B : ℕ) {n : ℕ} (s : Fin n → Bool) :
    Fin (numBlocks n B * greedyHashLen B k) → Bool :=
  concatBlocks fun i ↦ greedyDeletionHash k (padSliceBlock s B i)

/-- Definitional unfolding of `PaperLib.DeletionCode.blockDeletionHash`. -/
lemma blockDeletionHash_def (k B : ℕ) {n : ℕ} (s : Fin n → Bool) :
    blockDeletionHash k B s =
      concatBlocks fun i ↦ greedyDeletionHash k (padSliceBlock s B i) := by rfl

/-- Logarithmic-block redundancy bound at `B = Nat.clog 2 n`: total hash length is at
most `numBlocks n (Nat.clog 2 n) * (2 * k * Nat.clog 2 (Nat.clog 2 n) + 2)`. -/
theorem blockDeletionHash_len_le (n k : ℕ) :
    numBlocks n (Nat.clog 2 n) * greedyHashLen (Nat.clog 2 n) k ≤
      numBlocks n (Nat.clog 2 n) * (2 * k * Nat.clog 2 (Nat.clog 2 n) + 2) :=
  Nat.mul_le_mul_left _ (greedyHashLen_le (Nat.clog 2 n) k)

/-- Decoder for `blockDeletionHash k B s` when `List.ofFn s` was embedded at offset `off` inside a
larger codeword that suffered at most `k` deletions. -/
noncomputable def blockDeletionDecodeEmbedded (k B off n : ℕ) (X' : List Bool)
    (h : Fin (numBlocks n B * greedyHashLen B k) → Bool) : Fin n → Bool :=
  fun p ↦
    if hB : 0 < B then
      let idx_blk : Fin (numBlocks n B) := ⟨p.1 / B, div_lt_numBlocks hB p⟩
      let j := idx_blk.1 * B
      let j' := min n ((idx_blk.1 + 1) * B)
      let ℓ := j' - j
      let y_slice := (X'.drop (off + j)).take (ℓ - k)
      let w_pad := (List.replicate (B - ℓ) false ++ y_slice).take (B - k)
      let y_pad : Fin (B - k) → Bool := fun t ↦ w_pad.getD t.1 false
      let blk_dec := greedyDeletionDecode k y_pad (splitBlock h idx_blk)
      if ht : B - ℓ + p.1 % B < B then blk_dec ⟨B - ℓ + p.1 % B, ht⟩ else false
    else false

/-- Definitional unfolding of `PaperLib.DeletionCode.blockDeletionDecodeEmbedded`. -/
lemma blockDeletionDecodeEmbedded_def (k B off n : ℕ) (X' : List Bool)
    (h : Fin (numBlocks n B * greedyHashLen B k) → Bool) :
    blockDeletionDecodeEmbedded k B off n X' h = fun p ↦
      if hB : 0 < B then
        let idx_blk : Fin (numBlocks n B) := ⟨p.1 / B, div_lt_numBlocks hB p⟩
        let j := idx_blk.1 * B
        let j' := min n ((idx_blk.1 + 1) * B)
        let ℓ := j' - j
        let y_slice := (X'.drop (off + j)).take (ℓ - k)
        let w_pad := (List.replicate (B - ℓ) false ++ y_slice).take (B - k)
        let y_pad : Fin (B - k) → Bool := fun t ↦ w_pad.getD t.1 false
        let blk_dec := greedyDeletionDecode k y_pad (splitBlock h idx_blk)
        if ht : B - ℓ + p.1 % B < B then blk_dec ⟨B - ℓ + p.1 % B, ht⟩ else false
      else false := by rfl

/-- Exact embedded `k`-deletion recovery for `PaperLib.DeletionCode.blockDeletionHash`
(`0 < B`). -/
theorem blockDeletionDecodeEmbedded_eq {k B n : ℕ} (hB : 0 < B) (A C : List Bool)
    (s : Fin n → Bool) {X' : List Bool}
    (hsub : List.Sublist X' (A ++ List.ofFn s ++ C))
    (hlen : A.length + n + C.length - k ≤ X'.length) :
    blockDeletionDecodeEmbedded k B A.length n X' (blockDeletionHash k B s) = s := by
  let X := A ++ List.ofFn s ++ C
  have hX_len : X.length = A.length + n + C.length := by
    simp only [X, List.length_append, List.length_ofFn]
  obtain ⟨g, hg_mono, hg_eq⟩ := ofFn_sublist_ofFn_iff.mp
    (show List.Sublist (List.ofFn fun q : Fin X'.length ↦ X'[q.1])
      (List.ofFn fun q : Fin X.length ↦ X[q.1]) by
        rw [List.ofFn_getElem, List.ofFn_getElem]; exact hsub)
  funext p
  rw [blockDeletionDecodeEmbedded_def]
  simp only [hB, ↓reduceDIte]
  let idx_blk : Fin (numBlocks n B) := ⟨p.1 / B, div_lt_numBlocks hB p⟩
  let j := idx_blk.1 * B
  let j' := min n ((idx_blk.1 + 1) * B)
  let ℓ := j' - j
  have hj_le : j ≤ p.1 := Nat.div_mul_le_self p.1 B
  have hp_lt_j' : p.1 < j' := by
    have hmod := Nat.mod_lt p.1 hB
    have hdiv := Nat.div_add_mod p.1 B
    refine lt_min p.isLt ?_
    change p.1 < (p.1 / B + 1) * B
    rw [Nat.add_mul, Nat.one_mul, mul_comm]; omega
  have hℓ_le : ℓ ≤ B := by
    have h1 : j' ≤ (idx_blk.1 + 1) * B := min_le_right _ _
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp [ℓ, j]; omega
  let y_slice := (X'.drop (A.length + j)).take (ℓ - k)
  have hys_len : y_slice.length = ℓ - k := by
    by_cases hkℓ : ℓ ≤ k
    · have h0 : ℓ - k = 0 := by omega
      simp [y_slice, h0]
    · have : j' ≤ n := min_le_left _ _
      simp only [y_slice, List.length_take, List.length_drop]
      dsimp [ℓ]; omega
  have hys_sub : List.Sublist y_slice
      (List.ofFn fun t : Fin ℓ ↦ s ⟨j + t.1, by
        have := t.isLt; have := min_le_left n ((idx_blk.1 + 1) * B); omega⟩) := by
    by_cases hkℓ : ℓ ≤ k
    · have h0 : ℓ - k = 0 := by omega
      have hnil : y_slice = [] := by simp [y_slice, h0]
      rw [hnil]; exact List.nil_sublist _
    · have hj'_le : j' ≤ n := min_le_left _ _
      have hy_ofFn : y_slice = List.ofFn (fun t : Fin (ℓ - k) ↦
          y_slice[t.1]'(by rw [hys_len]; exact t.isLt)) :=
        (List.ext_getElem (by rw [List.length_ofFn, hys_len]) (fun _ _ _ ↦ by simp)).symm
      rw [hy_ofFn, ofFn_sublist_ofFn_iff]
      have hq_lt : ∀ t : Fin (ℓ - k), A.length + j + t.1 < X'.length := fun t ↦ by
        have := t.isLt; dsimp [ℓ] at this; omega
      have hg_in : ∀ t : Fin (ℓ - k),
          A.length + j ≤ (g ⟨A.length + j + t.1, hq_lt t⟩).1 ∧
            (g ⟨A.length + j + t.1, hq_lt t⟩).1 - (A.length + j) < ℓ := fun t ↦ by
        obtain ⟨hlb, hub⟩ := strictMono_fin_bounds hg_mono ⟨A.length + j + t.1, hq_lt t⟩
        have hlb' : A.length + j + t.1 ≤ (g ⟨A.length + j + t.1, hq_lt t⟩).1 := hlb
        have hub' : (g ⟨A.length + j + t.1, hq_lt t⟩).1 ≤
            A.length + j + t.1 + (X.length - X'.length) := hub
        have ht_lt := t.isLt; dsimp [ℓ] at ht_lt ⊢; omega
      refine ⟨fun t ↦ ⟨(g ⟨A.length + j + t.1, hq_lt t⟩).1 - (A.length + j), (hg_in t).2⟩,
        fun t₁ t₂ ht ↦ ?_, fun t ↦ ?_⟩
      · have hlt : (g ⟨A.length + j + t₁.1, hq_lt t₁⟩).1 <
            (g ⟨A.length + j + t₂.1, hq_lt t₂⟩).1 :=
          hg_mono (Fin.lt_def.mpr (by dsimp; omega))
        have := (hg_in t₁).1; have := (hg_in t₂).1
        exact Fin.lt_def.mpr (by dsimp; omega)
      · let q : Fin X'.length := ⟨A.length + j + t.1, hq_lt t⟩
        have hgq_lt : (g q).1 < A.length + n := by
          have h1 := (hg_in t).1; have h2 := (hg_in t).2
          change A.length + j ≤ (g q).1 at h1
          change (g q).1 - (A.length + j) < j' - j at h2
          omega
        have hgq_ge : A.length ≤ (g q).1 := by
          have h1 : A.length + j ≤ (g q).1 := (hg_in t).1
          omega
        have hys_get : y_slice[t.1]'(by rw [hys_len]; exact t.isLt) = X'[q.1] := by
          simp [y_slice, q]
        rw [hys_get, ← hg_eq q]
        have h1 : X[(g q).1] = (A ++ List.ofFn s)[(g q).1]'(by simp; omega) :=
          List.getElem_append_left (by simp; omega)
        rw [h1]
        have h2 : (A ++ List.ofFn s)[(g q).1]'(by simp; omega) =
            (List.ofFn s)[(g q).1 - A.length]'(by simp; omega) :=
          List.getElem_append_right hgq_ge
        rw [h2, List.getElem_ofFn]
        congr 1; ext
        have h1 : A.length + j ≤ (g ⟨A.length + j + t.1, hq_lt t⟩).1 := (hg_in t).1
        dsimp [q]; omega
  let w_pad := (List.replicate (B - ℓ) false ++ y_slice).take (B - k)
  have hwp_len : w_pad.length = B - k := by
    simp [w_pad, hys_len]; omega
  have hwp_sub : List.Sublist w_pad (List.ofFn (padSliceBlock s B idx_blk)) := by
    rw [ofFn_padSliceBlock s idx_blk]
    exact (List.take_sublist _ _).trans (List.Sublist.append (List.Sublist.refl _) hys_sub)
  let y_pad : Fin (B - k) → Bool := fun t ↦ w_pad.getD t.1 false
  have hyp_ofFn : List.ofFn y_pad = w_pad := by
    refine List.ext_getElem (by simp [hwp_len]) fun t ht₁ ht₂ ↦ ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem w_pad false ht₂
  have hyp_mem : y_pad ∈ deletionChannel k (padSliceBlock s B idx_blk) := by
    rw [mem_deletionChannel_iff, hyp_ofFn]; exact hwp_sub
  have hsplit : splitBlock (blockDeletionHash k B s) idx_blk =
      greedyDeletionHash k (padSliceBlock s B idx_blk) := by
    rw [blockDeletionHash_def, splitBlock_concatBlocks]
  have hdec : greedyDeletionDecode k y_pad (splitBlock (blockDeletionHash k B s) idx_blk) =
      padSliceBlock s B idx_blk := by
    rw [hsplit]; exact greedyDeletionDecode_eq _ hyp_mem
  have hdiv_mod : j + p.1 % B = p.1 := by
    dsimp [j, idx_blk]; rw [mul_comm]; exact Nat.div_add_mod p.1 B
  have ht_lt : B - ℓ + p.1 % B < B := by
    dsimp [ℓ]; omega
  split_ifs with ht_goal
  · change greedyDeletionDecode k y_pad (splitBlock (blockDeletionHash k B s) idx_blk)
      ⟨B - ℓ + p.1 % B, ht_goal⟩ = s p
    rw [hdec]
    change (if B - ℓ + p.1 % B < B - ℓ then false
      else if hlt : j + (B - ℓ + p.1 % B - (B - ℓ)) < n then
        s ⟨j + (B - ℓ + p.1 % B - (B - ℓ)), hlt⟩ else false) = s p
    have hnot_lt : ¬ B - ℓ + p.1 % B < B - ℓ := by omega
    have hidx_eq : j + (B - ℓ + p.1 % B - (B - ℓ)) = p.1 := by omega
    have hlt_p : j + (B - ℓ + p.1 % B - (B - ℓ)) < n := by rw [hidx_eq]; exact p.isLt
    simp only [hnot_lt, ↓reduceIte, hlt_p, ↓reduceDIte]
    congr 1; ext; exact hidx_eq
  · exact (ht_goal ht_lt).elim

/-- Standalone decoder for `blockDeletionHash k B s` from `y ∈ deletionChannel k s`. -/
noncomputable def blockDeletionDecode (k B : ℕ) {n : ℕ} (y : Fin (n - k) → Bool)
    (h : Fin (numBlocks n B * greedyHashLen B k) → Bool) : Fin n → Bool :=
  blockDeletionDecodeEmbedded k B 0 n (List.ofFn y) h

/-- Definitional unfolding of `PaperLib.DeletionCode.blockDeletionDecode`. -/
lemma blockDeletionDecode_def (k B : ℕ) {n : ℕ} (y : Fin (n - k) → Bool)
    (h : Fin (numBlocks n B * greedyHashLen B k) → Bool) :
    blockDeletionDecode k B y h =
      blockDeletionDecodeEmbedded k B 0 n (List.ofFn y) h := by rfl

/-- Exact standalone `k`-deletion recovery via `PaperLib.DeletionCode.blockDeletionHash`
(`0 < B`). -/
theorem blockDeletionDecode_eq {k B n : ℕ} (hB : 0 < B) (s : Fin n → Bool)
    {y : Fin (n - k) → Bool} (hy : y ∈ deletionChannel k s) :
    blockDeletionDecode k B y (blockDeletionHash k B s) = s := by
  rw [blockDeletionDecode_def]
  have hsub : List.Sublist (List.ofFn y) ([] ++ List.ofFn s ++ []) := by
    simpa using mem_deletionChannel_iff.mp hy
  exact blockDeletionDecodeEmbedded_eq hB [] [] s hsub (by simp)

/-- Block-slicing `k`-insertion–deletion synchronization hash using `4k`-deletion block hashes on
each length-`B` slice. -/
noncomputable def blockInsdelHash (k B : ℕ) {n : ℕ} (s : Fin n → Bool) :
    Fin (numBlocks n B * greedyHashLen B (4 * k)) → Bool :=
  blockDeletionHash (4 * k) B s

/-- Definitional unfolding of `PaperLib.DeletionCode.blockInsdelHash`. -/
lemma blockInsdelHash_def (k B : ℕ) {n : ℕ} (s : Fin n → Bool) :
    blockInsdelHash k B s = blockDeletionHash (4 * k) B s := by rfl

/-- Embedded insertion–deletion decoder for `blockInsdelHash k B s` at offset `off` inside a
codeword suffering at most `k` deletions and `k` insertions. -/
noncomputable def blockInsdelDecodeEmbedded (k B off n : ℕ) (X' : List Bool)
    (h : Fin (numBlocks n B * greedyHashLen B (4 * k)) → Bool) : Fin n → Bool :=
  fun p ↦
    if hB : 0 < B then
      let idx_blk : Fin (numBlocks n B) := ⟨p.1 / B, div_lt_numBlocks hB p⟩
      let j := idx_blk.1 * B
      let j' := min n ((idx_blk.1 + 1) * B)
      let ℓ := j' - j
      let w_slice := (X'.drop (off + j + k)).take (ℓ - 2 * k)
      let w_pad := (List.replicate (B - ℓ) false ++ w_slice).take (B - 2 * k)
      let blk_dec := greedyInsdelDecode (4 * k) w_pad (splitBlock h idx_blk)
      if ht : B - ℓ + p.1 % B < B then blk_dec ⟨B - ℓ + p.1 % B, ht⟩ else false
    else false

/-- Definitional unfolding of `PaperLib.DeletionCode.blockInsdelDecodeEmbedded`. -/
lemma blockInsdelDecodeEmbedded_def (k B off n : ℕ) (X' : List Bool)
    (h : Fin (numBlocks n B * greedyHashLen B (4 * k)) → Bool) :
    blockInsdelDecodeEmbedded k B off n X' h = fun p ↦
      if hB : 0 < B then
        let idx_blk : Fin (numBlocks n B) := ⟨p.1 / B, div_lt_numBlocks hB p⟩
        let j := idx_blk.1 * B
        let j' := min n ((idx_blk.1 + 1) * B)
        let ℓ := j' - j
        let w_slice := (X'.drop (off + j + k)).take (ℓ - 2 * k)
        let w_pad := (List.replicate (B - ℓ) false ++ w_slice).take (B - 2 * k)
        let blk_dec := greedyInsdelDecode (4 * k) w_pad (splitBlock h idx_blk)
        if ht : B - ℓ + p.1 % B < B then blk_dec ⟨B - ℓ + p.1 % B, ht⟩ else false
      else false := by rfl

private lemma exists_window_common_sublist {k n j ℓ : ℕ} (A C : List Bool) (s : Fin n → Bool)
    {U X' : List Bool} (hU_sub : List.Sublist U (A ++ List.ofFn s ++ C))
    (hU_len : A.length + n + C.length - k ≤ U.length)
    (hX'_sub : List.Sublist U X') (hX'_len : X'.length ≤ U.length + k)
    (hjℓ : j + ℓ ≤ n) (hℓ_gt : 2 * k < ℓ) :
    ∃ u_sub : List Bool,
      ℓ - 3 * k ≤ u_sub.length ∧
        List.Sublist u_sub (List.ofFn fun t : Fin ℓ ↦ s ⟨j + t.1, by omega⟩) ∧
        List.Sublist u_sub ((X'.drop (A.length + j + k)).take (ℓ - 2 * k)) := by
  let X := A ++ List.ofFn s ++ C
  have hX_len : X.length = A.length + n + C.length := by
    simp only [X, List.length_append, List.length_ofFn]
  have hUX_len : U.length ≤ X'.length := hX'_sub.length_le
  let w_slice := (X'.drop (A.length + j + k)).take (ℓ - 2 * k)
  have hws_len : w_slice.length = ℓ - 2 * k := by
    simp only [w_slice, List.length_take, List.length_drop]; omega
  obtain ⟨g₁, hg₁_mono, hg₁_eq⟩ := ofFn_sublist_ofFn_iff.mp
    (show List.Sublist (List.ofFn fun u : Fin U.length ↦ U[u.1])
      (List.ofFn fun q : Fin X.length ↦ X[q.1]) by
        rw [List.ofFn_getElem, List.ofFn_getElem]; exact hU_sub)
  obtain ⟨g₂, hg₂_mono, hg₂_eq⟩ := ofFn_sublist_ofFn_iff.mp
    (show List.Sublist (List.ofFn fun u : Fin U.length ↦ U[u.1])
      (List.ofFn fun q : Fin X'.length ↦ X'[q.1]) by
        rw [List.ofFn_getElem, List.ofFn_getElem]; exact hX'_sub)
  let Q_win : Finset (Fin X'.length) := Finset.univ.filter fun q' ↦
    A.length + j + k ≤ q'.1 ∧ q'.1 < A.length + j + k + (ℓ - 2 * k)
  have hQ_card : Q_win.card = ℓ - 2 * k := by
    rw [← Finset.card_range (ℓ - 2 * k)]
    refine (Finset.card_bij (fun (t : ℕ) ht ↦
      (⟨A.length + j + k + t, by have := Finset.mem_range.mp ht; omega⟩ : Fin X'.length))
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun q' hq' ↦ ?_)).symm
    · have := Finset.mem_range.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · have hv := congrArg Fin.val h; dsimp at hv; omega
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hq'
      exact ⟨q'.1 - (A.length + j + k), Finset.mem_range.mpr (by omega),
        Fin.ext (by dsimp; omega)⟩
  let Img₂ := Finset.univ.image g₂
  have hImg_compl : (Finset.univ \ Img₂).card ≤ k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_image_of_injective _ hg₂_mono.injective, Finset.card_fin]; omega
  let U_surv : Finset (Fin U.length) := Finset.univ.filter fun u ↦ g₂ u ∈ Q_win
  have hUs_card : ℓ - 3 * k ≤ U_surv.card := by
    have hbij : U_surv.card = (Q_win ∩ Img₂).card := by
      refine Finset.card_bij (fun u _ ↦ g₂ u)
        (fun u hu ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hu).2, Finset.mem_image_of_mem g₂ (Finset.mem_univ u)⟩)
        (fun _ _ _ _ h ↦ hg₂_mono.injective h)
        (fun q' hq' ↦ ?_)
      obtain ⟨hqw, hqi⟩ := Finset.mem_inter.mp hq'
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hqi
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hqw⟩, rfl⟩
    have hpart : Q_win ⊆ (Q_win ∩ Img₂) ∪ (Finset.univ \ Img₂) := fun q' hq' ↦
      if hi : q' ∈ Img₂ then Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq', hi⟩)
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q', hi⟩)
    have hle_u := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
    rw [hQ_card, ← hbij] at hle_u; omega
  let m_s := U_surv.card
  let e_u : Fin m_s ↪o Fin U.length := U_surv.orderEmbOfFin rfl
  have heu_mem : ∀ t : Fin m_s, g₂ (e_u t) ∈ Q_win := fun t ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem U_surv rfl t)).2
  have hg₁_bounds : ∀ t : Fin m_s,
      A.length + j ≤ (g₁ (e_u t)).1 ∧ (g₁ (e_u t)).1 - (A.length + j) < ℓ := fun t ↦ by
    obtain ⟨_, h2_lb, h2_ub⟩ := Finset.mem_filter.mp (heu_mem t)
    obtain ⟨hlb₂, hub₂⟩ := strictMono_fin_bounds hg₂_mono (e_u t)
    obtain ⟨hlb₁, hub₁⟩ := strictMono_fin_bounds hg₁_mono (e_u t)
    have : (g₂ (e_u t)).1 ≤ (e_u t).1 + (X'.length - U.length) := hub₂
    have : (e_u t).1 ≤ (g₁ (e_u t)).1 := hlb₁
    have : (g₁ (e_u t)).1 ≤ (e_u t).1 + (X.length - U.length) := hub₁
    have : (e_u t).1 ≤ (g₂ (e_u t)).1 := hlb₂
    omega
  let u_vec : Fin m_s → Bool := fun t ↦ U[(e_u t).1]
  refine ⟨List.ofFn u_vec, by simpa [m_s] using hUs_card, ?_, ?_⟩
  · rw [ofFn_sublist_ofFn_iff]
    refine ⟨fun t ↦ ⟨(g₁ (e_u t)).1 - (A.length + j), (hg₁_bounds t).2⟩,
      fun t₁ t₂ ht ↦ ?_, fun t ↦ ?_⟩
    · have hlt : (g₁ (e_u t₁)).1 < (g₁ (e_u t₂)).1 := hg₁_mono (e_u.strictMono ht)
      have := (hg₁_bounds t₁).1; have := (hg₁_bounds t₂).1
      exact Fin.lt_def.mpr (by dsimp; omega)
    · dsimp [u_vec]
      rw [← hg₁_eq (e_u t)]
      have h1_lt : (g₁ (e_u t)).1 < A.length + n := by
        have := (hg₁_bounds t).1; have := (hg₁_bounds t).2; omega
      have h1_ge : A.length ≤ (g₁ (e_u t)).1 := by have := (hg₁_bounds t).1; omega
      have h1 : X[(g₁ (e_u t)).1] = (A ++ List.ofFn s)[(g₁ (e_u t)).1]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      rw [h1]
      have h2 : (A ++ List.ofFn s)[(g₁ (e_u t)).1]'(by simp; omega) =
          (List.ofFn s)[(g₁ (e_u t)).1 - A.length]'(by simp; omega) :=
        List.getElem_append_right h1_ge
      rw [h2, List.getElem_ofFn]
      congr 1; ext; dsimp; have := (hg₁_bounds t).1; omega
  · have hws_ofFn : w_slice = List.ofFn (fun t : Fin (ℓ - 2 * k) ↦
        w_slice[t.1]'(by rw [hws_len]; exact t.isLt)) :=
      (List.ext_getElem (by rw [List.length_ofFn, hws_len]) (fun _ _ _ ↦ by simp)).symm
    change List.Sublist (List.ofFn u_vec) w_slice
    rw [hws_ofFn, ofFn_sublist_ofFn_iff]
    have hg₂_bounds : ∀ t : Fin m_s,
        A.length + j + k ≤ (g₂ (e_u t)).1 ∧
          (g₂ (e_u t)).1 - (A.length + j + k) < ℓ - 2 * k := fun t ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (heu_mem t)
      exact ⟨h1, by omega⟩
    refine ⟨fun t ↦ ⟨(g₂ (e_u t)).1 - (A.length + j + k), (hg₂_bounds t).2⟩,
      fun t₁ t₂ ht ↦ ?_, fun t ↦ ?_⟩
    · have hlt : (g₂ (e_u t₁)).1 < (g₂ (e_u t₂)).1 := hg₂_mono (e_u.strictMono ht)
      have := (hg₂_bounds t₁).1; have := (hg₂_bounds t₂).1
      exact Fin.lt_def.mpr (by dsimp; omega)
    · dsimp [u_vec]
      rw [← hg₂_eq (e_u t)]
      simp only [w_slice, List.getElem_take, List.getElem_drop]
      congr 1; have := (hg₂_bounds t).1; omega

private lemma blockInsdel_window_dist_le {k B n : ℕ} (A C : List Bool) (s : Fin n → Bool)
    {U X' : List Bool} (hU_sub : List.Sublist U (A ++ List.ofFn s ++ C))
    (hU_len : A.length + n + C.length - k ≤ U.length)
    (hX'_sub : List.Sublist U X') (hX'_len : X'.length ≤ U.length + k)
    (idx_blk : Fin (numBlocks n B)) :
    let j := idx_blk.1 * B
    let j' := min n ((idx_blk.1 + 1) * B)
    let ℓ := j' - j
    let w_slice := (X'.drop (A.length + j + k)).take (ℓ - 2 * k)
    let w_pad := (List.replicate (B - ℓ) false ++ w_slice).take (B - 2 * k)
    insdelDist (List.ofFn (padSliceBlock s B idx_blk)) w_pad ≤ 4 * k := by
  intro j j' ℓ w_slice w_pad
  have hℓ_le : ℓ ≤ B := by
    have h1 : j' ≤ (idx_blk.1 + 1) * B := min_le_right _ _
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp [ℓ, j]; omega
  by_cases hℓ_small : ℓ ≤ 2 * k
  · have hws_nil : w_slice = [] := by
      have h0 : ℓ - 2 * k = 0 := by omega
      simp [w_slice, h0]
    have hwp_sub : List.Sublist w_pad (List.ofFn (padSliceBlock s B idx_blk)) := by
      rw [ofFn_padSliceBlock s idx_blk]
      have h1 : List.Sublist w_pad (List.replicate (B - ℓ) false) := by
        simp only [w_pad, hws_nil, List.append_nil]
        exact List.take_sublist (B - 2 * k) (List.replicate (B - ℓ) false)
      exact h1.trans (List.sublist_append_left _ _)
    have hwp_len : w_pad.length = B - 2 * k := by
      simp [w_pad, hws_nil]; omega
    have hlcs := length_le_lcsLength_of_sublist hwp_sub (List.Sublist.refl w_pad)
    have hmin := lcsLength_le_min (List.ofFn (padSliceBlock s B idx_blk)) w_pad
    rw [List.length_ofFn, hwp_len] at hmin
    rw [hwp_len] at hlcs
    rw [insdelDist_def, List.length_ofFn, hwp_len]
    omega
  · have hℓ_gt : 2 * k < ℓ := not_le.mp hℓ_small
    have : j' ≤ n := min_le_left _ _
    have hjℓ : j + ℓ ≤ n := by dsimp [ℓ]; omega
    have hUX_len : U.length ≤ X'.length := hX'_sub.length_le
    have hws_len : w_slice.length = ℓ - 2 * k := by
      simp only [w_slice, List.length_take, List.length_drop]; omega
    have hwp_eq : w_pad = List.replicate (B - ℓ) false ++ w_slice := by
      have hlen_tot : (List.replicate (B - ℓ) false ++ w_slice).length = B - 2 * k := by
        simp [hws_len]; omega
      simp only [w_pad]
      exact List.take_of_length_le (le_of_eq hlen_tot)
    obtain ⟨u_sub, hu_len, hu_s, hu_w⟩ :=
      exists_window_common_sublist A C s hU_sub hU_len hX'_sub hX'_len hjℓ hℓ_gt
    let z_pad := List.replicate (B - ℓ) false ++ u_sub
    have hz_s : List.Sublist z_pad (List.ofFn (padSliceBlock s B idx_blk)) := by
      rw [ofFn_padSliceBlock s idx_blk]
      exact List.Sublist.append (List.Sublist.refl _) hu_s
    have hz_w : List.Sublist z_pad w_pad := by
      rw [hwp_eq]
      exact List.Sublist.append (List.Sublist.refl _) hu_w
    have hlcs := length_le_lcsLength_of_sublist hz_s hz_w
    have hmin := lcsLength_le_min (List.ofFn (padSliceBlock s B idx_blk)) w_pad
    have hzp_len : z_pad.length = B - ℓ + u_sub.length := by simp [z_pad]
    have hwp_len : w_pad.length = B - 2 * k := by simp [hwp_eq, hws_len]; omega
    rw [List.length_ofFn, hwp_len] at hmin
    rw [hzp_len] at hlcs
    rw [insdelDist_def, List.length_ofFn, hwp_len]
    omega

/-- Exact embedded insertion–deletion recovery for `PaperLib.DeletionCode.blockInsdelHash`
(`0 < B`). -/
theorem blockInsdelDecodeEmbedded_eq {k B n : ℕ} (hB : 0 < B) (A C : List Bool)
    (s : Fin n → Bool) {U X' : List Bool}
    (hU_sub : List.Sublist U (A ++ List.ofFn s ++ C))
    (hU_len : A.length + n + C.length - k ≤ U.length)
    (hX'_sub : List.Sublist U X') (hX'_len : X'.length ≤ U.length + k) :
    blockInsdelDecodeEmbedded k B A.length n X' (blockInsdelHash k B s) = s := by
  funext p
  rw [blockInsdelDecodeEmbedded_def]
  simp only [hB, ↓reduceDIte]
  let idx_blk : Fin (numBlocks n B) := ⟨p.1 / B, div_lt_numBlocks hB p⟩
  let j := idx_blk.1 * B
  let j' := min n ((idx_blk.1 + 1) * B)
  let ℓ := j' - j
  have hp_lt_j' : p.1 < j' := by
    have hmod := Nat.mod_lt p.1 hB
    have hdiv := Nat.div_add_mod p.1 B
    refine lt_min p.isLt ?_
    change p.1 < (p.1 / B + 1) * B
    rw [Nat.add_mul, Nat.one_mul, mul_comm]; omega
  have hℓ_le : ℓ ≤ B := by
    have h1 : j' ≤ (idx_blk.1 + 1) * B := min_le_right _ _
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp [ℓ, j]; omega
  have hdist := blockInsdel_window_dist_le A C s hU_sub hU_len hX'_sub hX'_len idx_blk
  have hsplit : splitBlock (blockInsdelHash k B s) idx_blk =
      greedyDeletionHash (4 * k) (padSliceBlock s B idx_blk) := by
    rw [blockInsdelHash_def, blockDeletionHash_def, splitBlock_concatBlocks]
  let w_pad := (List.replicate (B - ℓ) false ++
    (X'.drop (A.length + j + k)).take (ℓ - 2 * k)).take (B - 2 * k)
  have hdec : greedyInsdelDecode (4 * k) w_pad
      (splitBlock (blockInsdelHash k B s) idx_blk) = padSliceBlock s B idx_blk := by
    rw [hsplit]
    exact greedyInsdelDecode_eq _ hdist
  have hdiv_mod : j + p.1 % B = p.1 := by
    dsimp [j, idx_blk]; rw [mul_comm]; exact Nat.div_add_mod p.1 B
  have ht_lt : B - ℓ + p.1 % B < B := by dsimp [ℓ]; omega
  split_ifs with ht_goal
  · change greedyInsdelDecode (4 * k) w_pad (splitBlock (blockInsdelHash k B s) idx_blk)
      ⟨B - ℓ + p.1 % B, ht_goal⟩ = s p
    rw [hdec]
    change (if B - ℓ + p.1 % B < B - ℓ then false
      else if hlt : j + (B - ℓ + p.1 % B - (B - ℓ)) < n then
        s ⟨j + (B - ℓ + p.1 % B - (B - ℓ)), hlt⟩ else false) = s p
    have hnot_lt : ¬ B - ℓ + p.1 % B < B - ℓ := by omega
    have hidx_eq : j + (B - ℓ + p.1 % B - (B - ℓ)) = p.1 := by omega
    have hlt_p : j + (B - ℓ + p.1 % B - (B - ℓ)) < n := by rw [hidx_eq]; exact p.isLt
    simp only [hnot_lt, ↓reduceIte, hlt_p, ↓reduceDIte]
    congr 1; ext; exact hidx_eq
  · exact (ht_goal ht_lt).elim

/-- Standalone decoder for `blockInsdelHash k B s` from any `X' : List Bool` with
`insdelDist (List.ofFn s) X' ≤ k`. -/
noncomputable def blockInsdelDecode (k B : ℕ) {n : ℕ} (X' : List Bool)
    (h : Fin (numBlocks n B * greedyHashLen B (4 * k)) → Bool) : Fin n → Bool :=
  blockInsdelDecodeEmbedded k B 0 n X' h

/-- Definitional unfolding of `PaperLib.DeletionCode.blockInsdelDecode`. -/
lemma blockInsdelDecode_def (k B : ℕ) {n : ℕ} (X' : List Bool)
    (h : Fin (numBlocks n B * greedyHashLen B (4 * k)) → Bool) :
    blockInsdelDecode k B X' h = blockInsdelDecodeEmbedded k B 0 n X' h := by rfl

/-- Exact standalone `k`-insdel recovery via `PaperLib.DeletionCode.blockInsdelHash` (`0 < B`). -/
theorem blockInsdelDecode_eq {k B n : ℕ} (hB : 0 < B) (s : Fin n → Bool)
    {X' : List Bool} (hdist : insdelDist (List.ofFn s) X' ≤ k) :
    blockInsdelDecode k B X' (blockInsdelHash k B s) = s := by
  obtain ⟨a, b, u, ha, hb, hab, hus, hux, hlen₁, hlen₂⟩ :=
    insdelDist_le_iff_exists_sublist.mp hdist
  rw [List.length_ofFn] at ha hlen₁
  rw [blockInsdelDecode_def]
  have hsub : List.Sublist u ([] ++ List.ofFn s ++ []) := by simpa using hus
  exact blockInsdelDecodeEmbedded_eq hB [] [] s hsub (by simp; omega) hux (by omega)

end BlockDeletionAndInsdelHash

section SystematicReedSolomon

/-- Systematic Reed–Solomon codeword map `(Fin n → F) →ₗ[F] (Fin (n + 2 * k) → F)` obtained by
Lagrange interpolation on the first `n` evaluation nodes of `α : Fin (n + 2 * k) → F`. -/
noncomputable def systematicRSCodeword {F : Type*} [Field F] {n k : ℕ}
    (α : Fin (n + 2 * k) → F) : (Fin n → F) →ₗ[F] (Fin (n + 2 * k) → F) := by
  classical
  let interp := Lagrange.interpolate (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ α ⟨i.1, by omega⟩)
  exact
    { toFun := fun x q ↦ (interp x).eval (α q)
      map_add' := fun x₁ x₂ ↦ funext fun q ↦ by rw [map_add interp, Polynomial.eval_add]; rfl
      map_smul' := fun c x ↦ funext fun q ↦ by
        rw [map_smul interp, Polynomial.eval_smul, smul_eq_mul]; rfl }

/-- Definitional evaluation of `PaperLib.DeletionCode.systematicRSCodeword`. -/
lemma systematicRSCodeword_apply {F : Type*} [Field F] {n k : ℕ}
    (α : Fin (n + 2 * k) → F) (x : Fin n → F) (q : Fin (n + 2 * k)) :
    systematicRSCodeword α x q = by
      classical
      exact (Lagrange.interpolate Finset.univ (fun i : Fin n ↦ α ⟨i.1, by omega⟩) x).eval
        (α q) := by rfl

/-- Systematic Reed–Solomon parity map `(Fin n → F) →ₗ[F] (Fin (2 * k) → F)` evaluating the
interpolating polynomial at the `2 * k` parity nodes `α ⟨n + j.1, _⟩`. -/
noncomputable def systematicRSParity {F : Type*} [Field F] {n k : ℕ}
    (α : Fin (n + 2 * k) → F) : (Fin n → F) →ₗ[F] (Fin (2 * k) → F) where
  toFun x j := systematicRSCodeword α x ⟨n + j.1, by omega⟩
  map_add' x₁ x₂ := funext fun j ↦ congrFun (map_add (systematicRSCodeword α) x₁ x₂) _
  map_smul' c x := funext fun j ↦ congrFun (map_smul (systematicRSCodeword α) c x) _

/-- Definitional unfolding of `PaperLib.DeletionCode.systematicRSParity`. -/
lemma systematicRSParity_apply {F : Type*} [Field F] {n k : ℕ}
    (α : Fin (n + 2 * k) → F) (x : Fin n → F) (j : Fin (2 * k)) :
    systematicRSParity α x j = systematicRSCodeword α x ⟨n + j.1, by omega⟩ := by rfl

/-- Systematic property on the `n` message coordinates (`i : Fin n`). -/
@[simp]
theorem systematicRSCodeword_info {F : Type*} [Field F] {n k : ℕ}
    {α : Fin (n + 2 * k) → F} (hα : Function.Injective α) (x : Fin n → F) (i : Fin n) :
    systematicRSCodeword α x ⟨i.1, by omega⟩ = x i := by
  classical
  have hinj : Set.InjOn (fun q : Fin n ↦ α ⟨q.1, by omega⟩) ↑(Finset.univ : Finset (Fin n)) :=
    fun q₁ _ q₂ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp (hα h))
  rw [systematicRSCodeword_apply]
  exact Lagrange.eval_interpolate_at_node x hinj (Finset.mem_univ i)

/-- Every `systematicRSCodeword α x` lies in `TauCeti.reedSolomonCode α n`. -/
theorem systematicRSCodeword_mem_reedSolomonCode {F : Type*} [Field F] {n k : ℕ}
    {α : Fin (n + 2 * k) → F} (hα : Function.Injective α) (x : Fin n → F) :
    systematicRSCodeword α x ∈ TauCeti.reedSolomonCode α n := by
  classical
  have hinj : Set.InjOn (fun q : Fin n ↦ α ⟨q.1, by omega⟩) ↑(Finset.univ : Finset (Fin n)) :=
    fun q₁ _ q₂ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp (hα h))
  rw [TauCeti.mem_reedSolomonCode]
  refine ⟨Lagrange.interpolate Finset.univ (fun q : Fin n ↦ α ⟨q.1, by omega⟩) x, ?_,
    fun q ↦ rfl⟩
  rw [Polynomial.mem_degreeLT]
  simpa using Lagrange.degree_interpolate_lt x hinj

/-- Minimum distance `2 * k + 1` between distinct systematic Reed–Solomon codewords: for `x₁ ≠ x₂`,
at least `2 * k + 1` coordinates of `Fin (n + 2 * k)` differ. -/
theorem two_mul_add_one_le_ncard_ne_systematicRSCodeword {F : Type*} [Field F] {n k : ℕ}
    {α : Fin (n + 2 * k) → F} (hα : Function.Injective α) {x₁ x₂ : Fin n → F} (hne : x₁ ≠ x₂) :
    2 * k + 1 ≤
      {q : Fin (n + 2 * k) | systematicRSCodeword α x₁ q ≠ systematicRSCodeword α x₂ q}.ncard := by
  classical
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hne (Subsingleton.elim x₁ x₂)
  have hmem : systematicRSCodeword α (x₁ - x₂) ∈ TauCeti.reedSolomonCode α n :=
    systematicRSCodeword_mem_reedSolomonCode hα (x₁ - x₂)
  rw [TauCeti.reedSolomonCode_def, TauCeti.grsCode_def, LinearMap.mem_range] at hmem
  obtain ⟨f, hf_eq⟩ := hmem
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hcw0 : systematicRSCodeword α (x₁ - x₂) = 0 := by rw [← hf_eq, hf0, map_zero]
    refine hne (sub_eq_zero.mp (funext fun i ↦ ?_))
    have hi := congrFun hcw0 ⟨i.1, by omega⟩
    rw [systematicRSCodeword_info hα] at hi
    exact hi
  have hwt := TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap hα 1 hn1
    (by simp : n ≤ Fintype.card (Fin (n + 2 * k))) hf_ne
  rw [hf_eq, Fintype.card_fin] at hwt
  have hnorm_eq : hammingNorm (systematicRSCodeword α (x₁ - x₂)) =
      {q : Fin (n + 2 * k) | systematicRSCodeword α x₁ q ≠ systematicRSCodeword α x₂ q}.ncard := by
    change (Finset.univ.filter fun q : Fin (n + 2 * k) ↦
      systematicRSCodeword α (x₁ - x₂) q ≠ 0).card = _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext q
    simp [map_sub, sub_ne_zero]
  omega

/-- Equivalent `hammingDist` formulation when `[DecidableEq F]` is available. -/
theorem two_mul_add_one_le_hammingDist_systematicRSCodeword {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} {α : Fin (n + 2 * k) → F} (hα : Function.Injective α)
    {x₁ x₂ : Fin n → F} (hne : x₁ ≠ x₂) :
    2 * k + 1 ≤ hammingDist (systematicRSCodeword α x₁) (systematicRSCodeword α x₂) := by
  have hnc := two_mul_add_one_le_ncard_ne_systematicRSCodeword hα hne
  have heq : hammingDist (systematicRSCodeword α x₁) (systematicRSCodeword α x₂) =
      {q : Fin (n + 2 * k) | systematicRSCodeword α x₁ q ≠ systematicRSCodeword α x₂ q}.ncard := by
    rw [hammingDist, ← Set.ncard_coe_finset]
    congr 1; ext q; simp
  omega

/-- Unique `k`-substitution decoder recovering `x : Fin n → F` from corrupted `z : Fin n → F`
(`{i | z i ≠ x i}.ncard ≤ k`) and clean parity symbols `p = systematicRSParity α x`. -/
noncomputable def systematicRSDecode {F : Type*} [Field F] {n k : ℕ}
    (α : Fin (n + 2 * k) → F) (z : Fin n → F) (p : Fin (2 * k) → F) : Fin n → F := by
  classical
  exact if hex : ∃ x : Fin n → F,
      systematicRSParity α x = p ∧ {i : Fin n | z i ≠ x i}.ncard ≤ k then
    Classical.choose hex
  else z

/-- Definitional unfolding of `PaperLib.DeletionCode.systematicRSDecode`. -/
lemma systematicRSDecode_def {F : Type*} [Field F] {n k : ℕ}
    (α : Fin (n + 2 * k) → F) (z : Fin n → F) (p : Fin (2 * k) → F) :
    systematicRSDecode α z p = by
      classical
      exact if hex : ∃ x : Fin n → F,
          systematicRSParity α x = p ∧ {i : Fin n | z i ≠ x i}.ncard ≤ k then
        Classical.choose hex
      else z := by rfl

/-- Exact recovery of `x : Fin n → F` from `(z, systematicRSParity α x)` whenever `z` differs from
`x` on at most `k` coordinates. -/
theorem systematicRSDecode_eq {F : Type*} [Field F] {n k : ℕ}
    {α : Fin (n + 2 * k) → F} (hα : Function.Injective α)
    (x z : Fin n → F) (herr : {i : Fin n | z i ≠ x i}.ncard ≤ k) :
    systematicRSDecode α z (systematicRSParity α x) = x := by
  classical
  have hex : ∃ x' : Fin n → F,
      systematicRSParity α x' = systematicRSParity α x ∧
        {i : Fin n | z i ≠ x' i}.ncard ≤ k := ⟨x, rfl, herr⟩
  rw [systematicRSDecode_def]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hpar, herr'⟩ := Classical.choose_spec hex
  let x' := Classical.choose hex
  by_contra hne
  have hlb := two_mul_add_one_le_ncard_ne_systematicRSCodeword hα hne
  let Diff_cw := {q : Fin (n + 2 * k) |
    systematicRSCodeword α x' q ≠ systematicRSCodeword α x q}
  let E₁ := {i : Fin n | z i ≠ x' i}
  let E₂ := {i : Fin n | z i ≠ x i}
  let emb_info : Fin n → Fin (n + 2 * k) := fun i ↦ ⟨i.1, by omega⟩
  have hsub_info : Diff_cw ⊆ emb_info '' (E₁ ∪ E₂) := by
    intro q hq
    by_cases hqn : q.1 < n
    · let i : Fin n := ⟨q.1, hqn⟩
      have hqi : emb_info i = q := Fin.ext rfl
      have hne_i : x' i ≠ x i := by
        have h1 := systematicRSCodeword_info hα x' i
        have h2 := systematicRSCodeword_info hα x i
        change systematicRSCodeword α x' (emb_info i) = x' i at h1
        change systematicRSCodeword α x (emb_info i) = x i at h2
        rw [hqi] at h1 h2
        intro heq; exact hq (h1.trans (heq.trans h2.symm))
      have hmem_u : i ∈ E₁ ∪ E₂ := by
        by_cases hzx : z i = x i
        · exact Or.inl (fun hzx' ↦ hne_i (hzx'.symm.trans hzx))
        · exact Or.inr hzx
      exact ⟨i, hmem_u, hqi⟩
    · let j : Fin (2 * k) := ⟨q.1 - n, by omega⟩
      have hqj : (⟨n + j.1, by omega⟩ : Fin (n + 2 * k)) = q := Fin.ext (by dsimp [j]; omega)
      have hpj := congrFun hpar j
      rw [systematicRSParity_apply, systematicRSParity_apply, hqj] at hpj
      exact (hq hpj).elim
  have hub_cw : Diff_cw.ncard ≤ 2 * k := by
    calc Diff_cw.ncard
        ≤ (emb_info '' (E₁ ∪ E₂)).ncard := Set.ncard_le_ncard hsub_info (Set.toFinite _)
      _ ≤ (E₁ ∪ E₂).ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ E₁.ncard + E₂.ncard := Set.ncard_union_le E₁ E₂
      _ ≤ k + k := add_le_add herr' herr
      _ = 2 * k := (two_mul k).symm
  change 2 * k + 1 ≤ Diff_cw.ncard at hlb
  omega

/-- Canonical injection of `Fin m` (`m ≤ 2 ^ r`) into `GaloisField 2 r`. -/
noncomputable def gf2Node {r m : ℕ} (hr : r ≠ 0) (hm : m ≤ 2 ^ r) :
    Fin m → GaloisField 2 r :=
  let e := Finite.equivFin (GaloisField 2 r)
  have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r hr
  fun q ↦ e.symm ⟨q.1, by rw [hcard]; exact lt_of_lt_of_le q.isLt hm⟩

/-- Definitional unfolding of `PaperLib.DeletionCode.gf2Node`. -/
lemma gf2Node_def {r m : ℕ} (hr : r ≠ 0) (hm : m ≤ 2 ^ r) :
    gf2Node hr hm =
      let e := Finite.equivFin (GaloisField 2 r)
      have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r hr
      fun q ↦ e.symm ⟨q.1, by rw [hcard]; exact lt_of_lt_of_le q.isLt hm⟩ := by rfl

private lemma gf2Node_injective {r m : ℕ} (hr : r ≠ 0) (hm : m ≤ 2 ^ r) :
    Function.Injective (gf2Node hr hm) := by
  intro q₁ q₂ h
  dsimp [gf2Node] at h
  exact Fin.ext (Fin.mk.inj_iff.mp ((Finite.equivFin (GaloisField 2 r)).symm.injective h))

/-- Encodes an element of `GaloisField 2 r` (`r ≠ 0`) as an `r`-bit Boolean vector. -/
noncomputable def gf2ToBits {r : ℕ} (x : GaloisField 2 r) : Fin r → Bool :=
  natToBits r (Finite.equivFin (GaloisField 2 r) x).1

/-- Definitional unfolding of `PaperLib.DeletionCode.gf2ToBits`. -/
lemma gf2ToBits_def {r : ℕ} (x : GaloisField 2 r) :
    gf2ToBits x = natToBits r (Finite.equivFin (GaloisField 2 r) x).1 := by rfl

private lemma gf2ToBits_injective {r : ℕ} (hr : r ≠ 0) :
    Function.Injective (gf2ToBits (r := r)) := by
  intro x₁ x₂ h
  let e := Finite.equivFin (GaloisField 2 r)
  have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r hr
  have h1 := bitsToNat_natToBits_of_lt (by rw [← hcard]; exact (e x₁).isLt)
  have h2 := bitsToNat_natToBits_of_lt (by rw [← hcard]; exact (e x₂).isLt)
  rw [← gf2ToBits_def, h, gf2ToBits_def, h2] at h1
  exact e.injective (Fin.ext h1.symm)

/-- Injectively embeds a `b`-bit vector (`b ≤ r`, `r ≠ 0`) into `GaloisField 2 r`. -/
noncomputable def bitsToGf2 {b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r)
    (w : Fin b → Bool) : GaloisField 2 r :=
  have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r hr
  (Finite.equivFin (GaloisField 2 r)).symm ⟨bitsToNat w, by
    rw [hcard]
    exact lt_of_lt_of_le (bitsToNat_lt_two_pow w) (Nat.pow_le_pow_right (by omega) hbr)⟩

/-- Definitional unfolding of `PaperLib.DeletionCode.bitsToGf2`. -/
lemma bitsToGf2_def {b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r) (w : Fin b → Bool) :
    bitsToGf2 hr hbr w =
      have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r hr
      (Finite.equivFin (GaloisField 2 r)).symm ⟨bitsToNat w, by
        rw [hcard]
        exact lt_of_lt_of_le (bitsToNat_lt_two_pow w) (Nat.pow_le_pow_right (by omega) hbr)⟩ := by
  rfl

private lemma bitsToGf2_injective {b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r) :
    Function.Injective (bitsToGf2 hr hbr) := by
  intro w₁ w₂ h
  dsimp [bitsToGf2] at h
  have hv : bitsToNat w₁ = bitsToNat w₂ :=
    Fin.mk.inj_iff.mp ((Finite.equivFin (GaloisField 2 r)).symm.injective h)
  rw [← natToBits_bitsToNat w₁, hv, natToBits_bitsToNat]

/-- Binary `(2 * k * r)`-bit systematic Reed–Solomon syndrome over `GaloisField 2 r` for `n` blocks
of `b`-bit strings (`r ≠ 0`, `b ≤ r`, `n + 2 * k ≤ 2 ^ r`). -/
noncomputable def binaryRSSyndrome {n k b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r)
    (hfield : n + 2 * k ≤ 2 ^ r) (w : Fin n → Fin b → Bool) : Fin (2 * k * r) → Bool :=
  let par := systematicRSParity (gf2Node hr hfield) (fun i ↦ bitsToGf2 hr hbr (w i))
  concatBlocks fun j ↦ gf2ToBits (par j)

/-- Definitional unfolding of `PaperLib.DeletionCode.binaryRSSyndrome`. -/
lemma binaryRSSyndrome_def {n k b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r)
    (hfield : n + 2 * k ≤ 2 ^ r) (w : Fin n → Fin b → Bool) :
    binaryRSSyndrome hr hbr hfield w =
      let par := systematicRSParity (gf2Node hr hfield) (fun i ↦ bitsToGf2 hr hbr (w i))
      concatBlocks fun j ↦ gf2ToBits (par j) := by rfl

/-- Decoder recovering `w : Fin n → Fin b → Bool` from `w' : Fin n → Fin b → Bool` (differing on at
most `k` indices) and the `(2 * k * r)`-bit syndrome `binaryRSSyndrome hr hbr hfield w`. -/
noncomputable def binaryRSDecode {n k b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r)
    (hfield : n + 2 * k ≤ 2 ^ r) (w' : Fin n → Fin b → Bool)
    (synd : Fin (2 * k * r) → Bool) : Fin n → Fin b → Bool := by
  classical
  exact if hex : ∃ w : Fin n → Fin b → Bool,
      binaryRSSyndrome hr hbr hfield w = synd ∧ {i : Fin n | w' i ≠ w i}.ncard ≤ k then
    Classical.choose hex
  else w'

/-- Definitional unfolding of `PaperLib.DeletionCode.binaryRSDecode`. -/
lemma binaryRSDecode_def {n k b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r)
    (hfield : n + 2 * k ≤ 2 ^ r) (w' : Fin n → Fin b → Bool)
    (synd : Fin (2 * k * r) → Bool) :
    binaryRSDecode hr hbr hfield w' synd = by
      classical
      exact if hex : ∃ w : Fin n → Fin b → Bool,
          binaryRSSyndrome hr hbr hfield w = synd ∧ {i : Fin n | w' i ≠ w i}.ncard ≤ k then
        Classical.choose hex
      else w' := by rfl

/-- Exact recovery of `n` binary `b`-bit blocks from up to `k` corrupted blocks via
`PaperLib.DeletionCode.binaryRSSyndrome` of bit-length `2 * k * r`. -/
theorem binaryRSDecode_eq {n k b r : ℕ} (hr : r ≠ 0) (hbr : b ≤ r)
    (hfield : n + 2 * k ≤ 2 ^ r) (w w' : Fin n → Fin b → Bool)
    (herr : {i : Fin n | w' i ≠ w i}.ncard ≤ k) :
    binaryRSDecode hr hbr hfield w' (binaryRSSyndrome hr hbr hfield w) = w := by
  classical
  have hex : ∃ v : Fin n → Fin b → Bool,
      binaryRSSyndrome hr hbr hfield v = binaryRSSyndrome hr hbr hfield w ∧
        {i : Fin n | w' i ≠ v i}.ncard ≤ k := ⟨w, rfl, herr⟩
  rw [binaryRSDecode_def]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hsynd, herr_v⟩ := Classical.choose_spec hex
  let v := Classical.choose hex
  let x_v : Fin n → GaloisField 2 r := fun i ↦ bitsToGf2 hr hbr (v i)
  let x_w : Fin n → GaloisField 2 r := fun i ↦ bitsToGf2 hr hbr (w i)
  let z' : Fin n → GaloisField 2 r := fun i ↦ bitsToGf2 hr hbr (w' i)
  have hpar_eq : systematicRSParity (gf2Node hr hfield) x_v =
      systematicRSParity (gf2Node hr hfield) x_w := by
    ext j
    have hj : splitBlock (binaryRSSyndrome hr hbr hfield v) j =
        splitBlock (binaryRSSyndrome hr hbr hfield w) j := by rw [hsynd]
    rw [binaryRSSyndrome_def, binaryRSSyndrome_def,
      splitBlock_concatBlocks, splitBlock_concatBlocks] at hj
    exact gf2ToBits_injective hr hj
  have herr_zv : {i : Fin n | z' i ≠ x_v i}.ncard ≤ k := by
    have hsub : {i : Fin n | z' i ≠ x_v i} ⊆ {i : Fin n | w' i ≠ v i} :=
      fun i (hi : z' i ≠ x_v i) hvw ↦ hi (congrArg (bitsToGf2 hr hbr) hvw)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans herr_v
  have herr_zw : {i : Fin n | z' i ≠ x_w i}.ncard ≤ k := by
    have hsub : {i : Fin n | z' i ≠ x_w i} ⊆ {i : Fin n | w' i ≠ w i} :=
      fun i (hi : z' i ≠ x_w i) hvw ↦ hi (congrArg (bitsToGf2 hr hbr) hvw)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans herr
  have hdec_v := systematicRSDecode_eq (gf2Node_injective hr hfield) x_v z' herr_zv
  have hdec_w := systematicRSDecode_eq (gf2Node_injective hr hfield) x_w z' herr_zw
  rw [hpar_eq] at hdec_v
  have hxv_eq_xw : x_v = x_w := hdec_v.symm.trans hdec_w
  funext i
  exact bitsToGf2_injective hr hbr (congrFun hxv_eq_xw i)

end SystematicReedSolomon

end PaperLib.DeletionCode
