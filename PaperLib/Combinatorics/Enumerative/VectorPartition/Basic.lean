/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Garvan Vector Partitions, Partition Crank, and Unimodal Compositions

This module develops the foundational combinatorial structures, statistics, and generating series
connecting integer compositions, unimodal compositions, the Andrews--Garvan partition crank, and
Garvan's vector partitions on canonical shared carriers (`Composition`, `IsUnimodalFin`,
`Nat.Partition`, `PowerSeries`) under standard Lean axioms.

## Main definitions

* `PaperLib.Composition.maxPart`, `PaperLib.Composition.maxPartCount`: maximal part and
  maximal-part multiplicity of an integer composition `c : Composition n`.
* `PaperLib.Combinatorics.instDecidableIsModeOfFin`,
  `PaperLib.Combinatorics.instDecidableIsUnimodalFin`: computable decidability of `IsModeOfFin`
  and `IsUnimodalFin` over any decidable preorder.
* `PaperLib.Combinatorics.unimodalCompositionsZero`,
  `PaperLib.Combinatorics.unimodalCompositionsMult`, `PaperLib.Combinatorics.unimodalCount`,
  `PaperLib.Combinatorics.unimodalSeries`: finite sets $\mathcal{U}_0(n)$ and $\mathcal{U}_m(n)$
  of unimodal compositions, counts $u_m(n)$, and formal generating series
  $\sum_{n=0}^\infty u_m(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$.
* `PaperLib.Nat.Partition.onesCount`, `PaperLib.Nat.Partition.partsGtOnesCount`,
  `PaperLib.Nat.Partition.crank`: multiplicity of $1$, number of parts strictly larger than
  $\omega(\lambda)$, and the Andrews--Garvan crank $c(\lambda)$ on `Nat.Partition n`.
* `PaperLib.Combinatorics.VectorPartition`, `PaperLib.Combinatorics.vectorPartitionEquivSigma`,
  `PaperLib.Combinatorics.instFintypeVectorPartition`, `PaperLib.Combinatorics.vectorCrank`,
  `PaperLib.Combinatorics.weightedVectorCount`: Garvan vector partitions
  $\pi = (\pi_1, \pi_2, \pi_3)$, finite enumeration, vector crank
  $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$, and weighted counts $N_V(k, n)$.

## Main results

* `PaperLib.Composition.maxPart_eq_iff`, `PaperLib.Composition.maxPart_eq_of_isModeOfFin`,
  `PaperLib.Composition.maxPart_reverse`, `PaperLib.Composition.maxPartCount_eq_card_filter`,
  `PaperLib.Composition.maxPartCount_mul_le`, `PaperLib.Composition.maxPartCount_reverse`:
  extremal characterizations, bounds, and reversal invariance of composition maximal parts.
* `PaperLib.Combinatorics.unimodalCompositionsZero_zero`,
  `PaperLib.Combinatorics.unimodalCompositionsMult_zero_right`,
  `PaperLib.Combinatorics.unimodalCount_zero_zero`,
  `PaperLib.Combinatorics.unimodalCount_pos_zero`, `PaperLib.Combinatorics.coeff_unimodalSeries`:
  boundary evaluations and coefficient extraction for unimodal compositions.
* `PaperLib.Nat.Partition.crank_of_onesCount_eq_zero`,
  `PaperLib.Nat.Partition.crank_of_onesCount_pos`, `PaperLib.Nat.Partition.crank_zero`,
  `PaperLib.Nat.Partition.crank_one`: branch characterizations and small-size evaluations of the
  Andrews--Garvan crank.
* `PaperLib.Combinatorics.weightedVectorCount_neg`,
  `PaperLib.Combinatorics.weightedVectorCount_natAbs`: sign-reversal symmetry
  $N_V(-k, n) = N_V(k, n)$ and absolute-value reduction $N_V(|k|, n) = N_V(k, n)$.

## References

* G. E. Andrews and F. G. Garvan, *Dyson's crank of a partition*, Bull. Amer. Math. Soc. (N.S.)
  **18** (1988), no. 2, 167--171, doi:10.1090/S0273-0979-1988-15637-6, MR929094.
* F. G. Garvan, *New combinatorial interpretations of Ramanujan's partition congruences mod 5, 7
  and 11*, Trans. Amer. Math. Soc. **305** (1988), no. 1, 47--77,
  doi:10.1090/S0002-9947-1988-0920146-8, MR920146.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  University Press, Ch. 1, ISBN 978-1-107-01542-5.

## Tags

vector partition, Garvan crank, Andrews--Garvan crank, unimodal composition, integer partition
-/

public section

open Finset

namespace PaperLib

/-! ### Maximal Part and Multiplicity on `Composition` -/

namespace Composition

/-- The maximal part of a composition `c` of `n`, equal to `0` on the empty composition of `0`. -/
def maxPart {n : ℕ} (c : _root_.Composition n) : ℕ :=
  Finset.univ.sup c.blocksFun

/-- Definitional unfolding of `PaperLib.Composition.maxPart`. -/
theorem maxPart_def {n : ℕ} (c : _root_.Composition n) :
    maxPart c = Finset.univ.sup c.blocksFun := by rfl

/-- The maximal part of the empty composition of `0` is `0`. -/
@[simp]
theorem maxPart_zero (c : _root_.Composition 0) : maxPart c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl
  rw [maxPart_def]
  convert Finset.sup_empty
  ext ⟨i, hi⟩
  omega

/-- Every entry `c.blocksFun i` is bounded above by `maxPart c`. -/
theorem blocksFun_le_maxPart {n : ℕ} (c : _root_.Composition n) (i : Fin c.length) :
    c.blocksFun i ≤ maxPart c :=
  Finset.le_sup (f := c.blocksFun) (Finset.mem_univ i)

/-- Every part belonging to `c.blocks` is bounded above by `maxPart c`. -/
theorem mem_blocks_le_maxPart {n : ℕ} {c : _root_.Composition n} {x : ℕ} (hx : x ∈ c.blocks) :
    x ≤ maxPart c := by
  rw [← c.ofFn_blocksFun, List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact blocksFun_le_maxPart c i

/-- For `n > 0`, `maxPart c` is attained at some block index of `c`. -/
theorem exists_blocksFun_eq_maxPart {n : ℕ} (hn : 0 < n) (c : _root_.Composition n) :
    ∃ i : Fin c.length, c.blocksFun i = maxPart c := by
  have hpos : 0 < c.length := c.length_pos_iff.mpr hn
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty :=
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne c.blocksFun
  exact ⟨i, hi.symm⟩

/-- For `n > 0`, `maxPart c` belongs to `c.blocks`. -/
theorem maxPart_mem_blocks {n : ℕ} (hn : 0 < n) (c : _root_.Composition n) :
    maxPart c ∈ c.blocks := by
  obtain ⟨i, hi⟩ := exists_blocksFun_eq_maxPart hn c
  rw [← hi]
  exact c.blocksFun_mem_blocks i

/-- For `n > 0`, `maxPart c` is strictly positive. -/
theorem maxPart_pos {n : ℕ} (hn : 0 < n) (c : _root_.Composition n) :
    0 < maxPart c :=
  c.blocks_pos (maxPart_mem_blocks hn c)

/-- The maximal part of a composition of `n` is at most `n`. -/
theorem maxPart_le {n : ℕ} (c : _root_.Composition n) : maxPart c ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact c.blocks_le (maxPart_mem_blocks hn c)

/-- For `m > 0`, `maxPart c = m` iff `m` appears in `c.blocks` and dominates every part. -/
theorem maxPart_eq_iff {n m : ℕ} (hm : 0 < m) {c : _root_.Composition n} :
    maxPart c = m ↔ m ∈ c.blocks ∧ ∀ x ∈ c.blocks, x ≤ m := by
  constructor
  · rintro rfl
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hm
    exact ⟨maxPart_mem_blocks hn c, fun _ hx ↦ mem_blocks_le_maxPart hx⟩
  · rintro ⟨hmem, hle⟩
    apply le_antisymm
    · rw [maxPart_def]
      exact Finset.sup_le fun i _ ↦ hle _ (c.blocksFun_mem_blocks i)
    · exact mem_blocks_le_maxPart hmem

/-- If `t` is a mode of `c.blocksFun`, then `maxPart c = c.blocksFun t`. -/
theorem maxPart_eq_of_isModeOfFin {n : ℕ} {c : _root_.Composition n} {t : Fin c.length}
    (ht : IsModeOfFin c.blocksFun t) :
    maxPart c = c.blocksFun t := by
  apply le_antisymm
  · rw [maxPart_def]
    exact Finset.sup_le fun i _ ↦ ht.le_mode i
  · exact blocksFun_le_maxPart c t

/-- For `n > 0`, the maximal part of the all-ones composition `Composition.ones n` is `1`. -/
@[simp]
theorem maxPart_ones {n : ℕ} (hn : 0 < n) :
    maxPart (_root_.Composition.ones n) = 1 := by
  rw [maxPart_eq_iff Nat.one_pos]
  simp [_root_.Composition.ones_blocks, hn.ne']

/-- For `n > 0`, the maximal part of `Composition.single n hn` is `n`. -/
@[simp]
theorem maxPart_single {n : ℕ} (hn : 0 < n) :
    maxPart (_root_.Composition.single n hn) = n := by
  rw [maxPart_eq_iff hn]
  simp [_root_.Composition.single_blocks]

/-- Reversing the blocks of a composition preserves its maximal part. -/
@[simp]
theorem maxPart_reverse {n : ℕ} (c : _root_.Composition n) :
    maxPart c.reverse = maxPart c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [maxPart_eq_iff (maxPart_pos hn c)]
    refine ⟨?_, ?_⟩
    · have hmem := maxPart_mem_blocks hn c
      simpa [_root_.Composition.reverse] using hmem
    · intro x hx
      have hx' : x ∈ c.blocks := by simpa [_root_.Composition.reverse] using hx
      exact mem_blocks_le_maxPart hx'

/-- The multiplicity with which the maximal part occurs in a composition `c`. -/
def maxPartCount {n : ℕ} (c : _root_.Composition n) : ℕ :=
  c.blocks.count (maxPart c)

/-- Definitional unfolding of `PaperLib.Composition.maxPartCount`. -/
theorem maxPartCount_def {n : ℕ} (c : _root_.Composition n) :
    maxPartCount c = c.blocks.count (maxPart c) := by rfl

private theorem list_count_ofFn {k : ℕ} (f : Fin k → ℕ) (x : ℕ) :
    (List.ofFn f).count x = #{i : Fin k | f i = x} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ']
    by_cases h0 : f 0 = x <;> simp [h0, Nat.add_comm]

/-- `maxPartCount c` equals the number of block indices attaining `maxPart c`. -/
theorem maxPartCount_eq_card_filter {n : ℕ} (c : _root_.Composition n) :
    maxPartCount c = #{i : Fin c.length | c.blocksFun i = maxPart c} := by
  rw [maxPartCount_def, ← c.ofFn_blocksFun, list_count_ofFn]

/-- For `n > 0`, the maximal part occurs with strictly positive multiplicity. -/
theorem maxPartCount_pos {n : ℕ} (hn : 0 < n) (c : _root_.Composition n) :
    0 < maxPartCount c :=
  List.count_pos_iff.mpr (maxPart_mem_blocks hn c)

/-- The product of `maxPartCount c` and `maxPart c` is bounded above by `n`. -/
theorem maxPartCount_mul_le {n : ℕ} (c : _root_.Composition n) :
    maxPartCount c * maxPart c ≤ n := by
  calc maxPartCount c * maxPart c
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin c.length ↦ c.blocksFun i = maxPart c),
          maxPart c := by
          rw [maxPartCount_eq_card_filter c, Finset.sum_const, smul_eq_mul]
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ c.blocksFun i = maxPart c),
          c.blocksFun i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi.symm
    _ ≤ ∑ i : Fin c.length, c.blocksFun i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ Finset.univ)
    _ = n := c.sum_blocksFun

/-- For `n > 0`, the maximal-part multiplicity of `Composition.ones n` is `n`. -/
@[simp]
theorem maxPartCount_ones {n : ℕ} (hn : 0 < n) :
    maxPartCount (_root_.Composition.ones n) = n := by
  rw [maxPartCount_def, maxPart_ones hn, _root_.Composition.ones_blocks, List.count_replicate_self]

/-- Reversing the blocks of a composition preserves its maximal-part multiplicity. -/
@[simp]
theorem maxPartCount_reverse {n : ℕ} (c : _root_.Composition n) :
    maxPartCount c.reverse = maxPartCount c := by
  rw [maxPartCount_def, maxPart_reverse, maxPartCount_def]
  simp [_root_.Composition.reverse]

end Composition

/-! ### Unimodal Compositions and Generating Series -/

namespace Combinatorics

open PowerSeries

/-- Computable decidability of `IsModeOfFin` over a decidable preorder. -/
scoped instance instDecidableIsModeOfFin {k : ℕ} {α : Type*} [Preorder α]
    [DecidableRel (α := α) (· ≤ ·)] (a : Fin k → α) (t : Fin k) :
    Decidable (IsModeOfFin a t) :=
  decidable_of_iff _ isModeOfFin_iff.symm

/-- Computable decidability of `IsUnimodalFin` over a decidable preorder. -/
scoped instance instDecidableIsUnimodalFin {k : ℕ} {α : Type*} [Preorder α]
    [DecidableRel (α := α) (· ≤ ·)] (a : Fin k → α) :
    Decidable (IsUnimodalFin a) :=
  decidable_of_iff _ isUnimodalFin_iff.symm

/-- The finite set $\mathcal{U}_0(n)$ of unimodal compositions of $n$. -/
def unimodalCompositionsZero (n : ℕ) : Finset (_root_.Composition n) :=
  Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun

/-- Definitional unfolding of `PaperLib.Combinatorics.unimodalCompositionsZero`. -/
theorem unimodalCompositionsZero_def (n : ℕ) :
    unimodalCompositionsZero n = Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun := by rfl

/-- Membership in `unimodalCompositionsZero n` is equivalent to unimodality of `c.blocksFun`. -/
@[simp, grind =]
theorem mem_unimodalCompositionsZero_iff {n : ℕ} {c : _root_.Composition n} :
    c ∈ unimodalCompositionsZero n ↔ IsUnimodalFin c.blocksFun := by
  simp [unimodalCompositionsZero_def]

/-- There are no unimodal compositions of `0`, because `Fin 0` has no mode. -/
@[simp]
theorem unimodalCompositionsZero_zero : unimodalCompositionsZero 0 = ∅ := by
  ext c
  simp only [mem_unimodalCompositionsZero_iff, Finset.notMem_empty, iff_false, isUnimodalFin_iff]
  rintro ⟨⟨i, hi⟩, _⟩
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl
  omega

/-- The finite set $\mathcal{U}_m(n)$ of unimodal compositions of $n + m$ in which the maximal part
appears with multiplicity $m$. -/
def unimodalCompositionsMult (m n : ℕ) : Finset (_root_.Composition (n + m)) :=
  Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun ∧ PaperLib.Composition.maxPartCount c = m

/-- Definitional unfolding of `PaperLib.Combinatorics.unimodalCompositionsMult`. -/
theorem unimodalCompositionsMult_def (m n : ℕ) :
    unimodalCompositionsMult m n =
      Finset.univ.filter fun c ↦
        IsUnimodalFin c.blocksFun ∧ PaperLib.Composition.maxPartCount c = m := by rfl

/-- Membership in `unimodalCompositionsMult m n` characterizes unimodal compositions of `n + m`
with maximal-part multiplicity `m`. -/
theorem mem_unimodalCompositionsMult_iff {m n : ℕ} {c : _root_.Composition (n + m)} :
    c ∈ unimodalCompositionsMult m n ↔
      IsUnimodalFin c.blocksFun ∧ PaperLib.Composition.maxPartCount c = m := by
  simp [unimodalCompositionsMult_def]

/-- For `m > 0`, the unique unimodal composition of `0 + m` with maximal-part multiplicity `m` is
the all-ones composition. -/
theorem unimodalCompositionsMult_zero_right {m : ℕ} (hm : 0 < m) :
    unimodalCompositionsMult m 0 = {(_root_.Composition.ones m).cast (Nat.zero_add m).symm} := by
  ext c
  simp only [mem_unimodalCompositionsMult_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcnt⟩
    have hm' : 0 < 0 + m := by omega
    have hmul := PaperLib.Composition.maxPartCount_mul_le c
    have hpos := PaperLib.Composition.maxPart_pos hm' c
    have hmax1 : PaperLib.Composition.maxPart c = 1 := by rw [hcnt] at hmul; nlinarith
    have hc_ones : c = _root_.Composition.ones (0 + m) := by
      rw [_root_.Composition.eq_ones_iff]
      intro x hx
      have h1 : 1 ≤ x := c.one_le_blocks hx
      have h2 : x ≤ 1 := hmax1 ▸ PaperLib.Composition.mem_blocks_le_maxPart hx
      omega
    ext1; simp [hc_ones, _root_.Composition.cast, _root_.Composition.ones_blocks]
  · rintro rfl
    have hc_eq :
        (_root_.Composition.ones m).cast (Nat.zero_add m).symm =
          _root_.Composition.ones (0 + m) := by
      ext1; simp [_root_.Composition.cast, _root_.Composition.ones_blocks]
    rw [hc_eq]
    refine ⟨?_, by simpa using PaperLib.Composition.maxPartCount_ones (by omega : 0 < 0 + m)⟩
    rw [isUnimodalFin_iff]
    have hlen : (_root_.Composition.ones (0 + m)).length = 0 + m :=
      _root_.Composition.ones_length _
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [isModeOfFin_iff]; simp [_root_.Composition.ones_blocksFun]

/-- Unimodal composition count $u_m(n)$:
* $u_0(n)$ counts unimodal compositions of $n$ (with $u_0(0) = 0$);
* for $m > 0$, $u_m(n)$ counts unimodal compositions of $n + m$ whose maximal part appears
  $m$ times (with $u_m(0) = 1$). -/
def unimodalCount (m n : ℕ) : ℕ :=
  if m = 0 then #(unimodalCompositionsZero n) else #(unimodalCompositionsMult m n)

/-- Definitional unfolding of `PaperLib.Combinatorics.unimodalCount`. -/
theorem unimodalCount_def (m n : ℕ) :
    unimodalCount m n =
      if m = 0 then #(unimodalCompositionsZero n) else #(unimodalCompositionsMult m n) := by rfl

/-- At `m = 0`, `unimodalCount 0 n` equals the cardinality of `unimodalCompositionsZero n`. -/
@[simp]
theorem unimodalCount_zero_left (n : ℕ) :
    unimodalCount 0 n = #(unimodalCompositionsZero n) := by rfl

/-- For `m > 0`, `unimodalCount m n` equals the cardinality of `unimodalCompositionsMult m n`. -/
theorem unimodalCount_of_pos {m : ℕ} (hm : 0 < m) (n : ℕ) :
    unimodalCount m n = #(unimodalCompositionsMult m n) := by
  simp [unimodalCount_def, hm.ne']

/-- At `m + 1`, `unimodalCount (m + 1) n` equals `#(unimodalCompositionsMult (m + 1) n)`. -/
@[simp]
theorem unimodalCount_succ_left (m n : ℕ) :
    unimodalCount (m + 1) n = #(unimodalCompositionsMult (m + 1) n) := by rfl

/-- The unimodal composition count `u_0(0)` equals `0`. -/
theorem unimodalCount_zero_zero : unimodalCount 0 0 = 0 := by simp

/-- For `m > 0`, the unimodal composition count `u_m(0)` equals `1`. -/
theorem unimodalCount_pos_zero {m : ℕ} (hm : 0 < m) : unimodalCount m 0 = 1 := by
  rw [unimodalCount_of_pos hm, unimodalCompositionsMult_zero_right hm, Finset.card_singleton]

/-- Formal power series $\sum_{n=0}^\infty u_m(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
def unimodalSeries (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (unimodalCount m n : ℤ)

/-- Definitional unfolding of `PaperLib.Combinatorics.unimodalSeries`. -/
theorem unimodalSeries_def (m : ℕ) :
    unimodalSeries m = PowerSeries.mk fun n ↦ (unimodalCount m n : ℤ) := by rfl

/-- The `n`-th coefficient of `unimodalSeries m` is `unimodalCount m n`. -/
@[simp]
theorem coeff_unimodalSeries (m n : ℕ) :
    PowerSeries.coeff n (unimodalSeries m) = (unimodalCount m n : ℤ) := by
  simp [unimodalSeries_def]

end Combinatorics

/-! ### Andrews--Garvan Partition Crank -/

namespace Nat.Partition

/-- Number $\omega(\lambda)$ of parts equal to $1$ in an integer partition $\lambda$. -/
def onesCount {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.count 1

/-- Definitional unfolding of `PaperLib.Nat.Partition.onesCount`. -/
theorem onesCount_def {n : ℕ} (p : n.Partition) : onesCount p = p.parts.count 1 := by rfl

/-- The empty partition of `0` has `0` parts equal to `1`. -/
@[simp]
theorem onesCount_zero (p : _root_.Nat.Partition 0) : onesCount p = 0 := by
  rw [onesCount_def, _root_.Nat.Partition.partition_zero_parts p]
  rfl

/-- The unique partition of `1` has `1` part equal to `1`. -/
@[simp]
theorem onesCount_one (p : _root_.Nat.Partition 1) : onesCount p = 1 := by
  rw [onesCount_def, _root_.Nat.Partition.partition_one_parts p]
  rfl

/-- Number $\mu(\lambda)$ of parts strictly larger than $\omega(\lambda)$ in a partition
$\lambda$. -/
def partsGtOnesCount {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (onesCount p < ·)).card

/-- Definitional unfolding of `PaperLib.Nat.Partition.partsGtOnesCount`. -/
theorem partsGtOnesCount_def {n : ℕ} (p : n.Partition) :
    partsGtOnesCount p = (p.parts.filter (onesCount p < ·)).card := by rfl

/-- The empty partition of `0` has `0` parts exceeding `onesCount`. -/
@[simp]
theorem partsGtOnesCount_zero (p : _root_.Nat.Partition 0) : partsGtOnesCount p = 0 := by
  rw [partsGtOnesCount_def, _root_.Nat.Partition.partition_zero_parts p]
  rfl

/-- The unique partition of `1` has `0` parts exceeding `onesCount`. -/
@[simp]
theorem partsGtOnesCount_one (p : _root_.Nat.Partition 1) : partsGtOnesCount p = 0 := by
  rw [partsGtOnesCount_def, onesCount_one, _root_.Nat.Partition.partition_one_parts p]
  rfl

/-- The Andrews--Garvan crank $c(\lambda) \in \mathbb{Z}$ of an integer partition $\lambda$:
equal to the largest part $\lambda_1$ if $\omega(\lambda) = 0$, and to
$\mu(\lambda) - \omega(\lambda)$ if $\omega(\lambda) > 0$. -/
def crank {n : ℕ} (p : n.Partition) : ℤ :=
  if onesCount p = 0 then
    (p.largestPart : ℤ)
  else
    (partsGtOnesCount p : ℤ) - (onesCount p : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.Partition.crank`. -/
theorem crank_def {n : ℕ} (p : n.Partition) :
    crank p =
      if onesCount p = 0 then (p.largestPart : ℤ)
      else (partsGtOnesCount p : ℤ) - (onesCount p : ℤ) := by rfl

/-- When `onesCount p = 0`, the Andrews--Garvan crank equals the largest part of `p`. -/
theorem crank_of_onesCount_eq_zero {n : ℕ} {p : n.Partition} (h : onesCount p = 0) :
    crank p = (p.largestPart : ℤ) := by
  simp [crank_def, h]

/-- When `onesCount p > 0`, the Andrews--Garvan crank equals
`(partsGtOnesCount p : ℤ) - (onesCount p : ℤ)`. -/
theorem crank_of_onesCount_pos {n : ℕ} {p : n.Partition} (h : 0 < onesCount p) :
    crank p = (partsGtOnesCount p : ℤ) - (onesCount p : ℤ) := by
  simp [crank_def, h.ne']

/-- The Andrews--Garvan crank of the empty partition of `0` is `0`. -/
@[simp]
theorem crank_zero (p : _root_.Nat.Partition 0) : crank p = 0 := by
  simp [crank_def, _root_.Nat.Partition.largestPart_zero]

/-- The Andrews--Garvan crank of the unique partition of `1` is `-1`. -/
@[simp]
theorem crank_one (p : _root_.Nat.Partition 1) : crank p = -1 := by
  simp [crank_def]

end Nat.Partition

/-! ### Garvan Vector Partitions and Weighted Crank Counts -/

namespace Combinatorics

/-- A Garvan vector partition $\pi = (\pi_1, \pi_2, \pi_3)$ of $n$: $\pi_1$ has distinct parts,
$\pi_2$ and $\pi_3$ are unrestricted partitions, and $|\pi_1| + |\pi_2| + |\pi_3| = n$. -/
@[ext]
structure VectorPartition (n : ℕ) where
  /-- Size $|\pi_1|$ of the distinct-parts component. -/
  size₁ : ℕ
  /-- Size $|\pi_2|$ of the second component. -/
  size₂ : ℕ
  /-- Size $|\pi_3|$ of the third component. -/
  size₃ : ℕ
  /-- First partition $\pi_1$ (with distinct parts). -/
  part₁ : size₁.Partition
  /-- Second unrestricted partition $\pi_2$. -/
  part₂ : size₂.Partition
  /-- Third unrestricted partition $\pi_3$. -/
  part₃ : size₃.Partition
  /-- Distinct-parts condition on $\pi_1$. -/
  part₁_distinct : part₁ ∈ _root_.Nat.Partition.distincts size₁
  /-- Total size relation $|\pi_1| + |\pi_2| + |\pi_3| = n$. -/
  size_sum : size₁ + size₂ + size₃ = n
deriving DecidableEq

/-- Equivalence packaging `VectorPartition n` as a finite dependent tuple over `Finset.Iic n`. -/
def vectorPartitionEquivSigma (n : ℕ) :
    VectorPartition n ≃
      Σ ab : {p : ℕ × ℕ // p ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter fun p ↦ p.1 + p.2 ≤ n},
        {p₁ : ab.1.1.Partition // p₁ ∈ _root_.Nat.Partition.distincts ab.1.1} ×
          ab.1.2.Partition × (n - ab.1.1 - ab.1.2).Partition where
  toFun π :=
    ⟨⟨(π.size₁, π.size₂), by
        have hs := π.size_sum
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
        omega⟩,
      ⟨π.part₁, π.part₁_distinct⟩, π.part₂,
      Equiv.cast
        (congrArg _root_.Nat.Partition
          (by have hs := π.size_sum; omega : π.size₃ = n - π.size₁ - π.size₂))
        π.part₃⟩
  invFun x :=
    { size₁ := x.1.1.1
      size₂ := x.1.1.2
      size₃ := n - x.1.1.1 - x.1.1.2
      part₁ := x.2.1.1
      part₂ := x.2.2.1
      part₃ := x.2.2.2
      part₁_distinct := x.2.1.2
      size_sum := by
        have h := x.1.2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at h
        omega }
  left_inv π := by
    rcases π with ⟨s₁, s₂, s₃, p₁, p₂, p₃, hd, hsum⟩
    have hs₃ : n - s₁ - s₂ = s₃ := by omega
    subst hs₃
    rfl
  right_inv x := by
    rcases x with ⟨⟨⟨s₁, s₂⟩, hmem⟩, ⟨p₁, hd⟩, p₂, p₃⟩
    rfl

/-- Finite enumeration of Garvan vector partitions of $n$. -/
instance instFintypeVectorPartition (n : ℕ) : Fintype (VectorPartition n) :=
  Fintype.ofEquiv _ (vectorPartitionEquivSigma n).symm

/-- Garvan's crank $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$ of a vector partition $\pi$. -/
def vectorCrank {n : ℕ} (π : VectorPartition n) : ℤ :=
  (π.part₂.parts.card : ℤ) - (π.part₃.parts.card : ℤ)

/-- Definitional unfolding of `PaperLib.Combinatorics.vectorCrank`. -/
theorem vectorCrank_def {n : ℕ} (π : VectorPartition n) :
    vectorCrank π = (π.part₂.parts.card : ℤ) - (π.part₃.parts.card : ℤ) := by rfl

/-- Weighted count $N_V(k, n) = \sum_{|\pi| = n,\, r(\pi) = k} (-1)^{\ell(\pi_1)}$ of vector
partitions of $n$ with crank $k$. -/
def weightedVectorCount (k : ℤ) (n : ℕ) : ℤ :=
  ∑ π ∈ Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = k),
    (-1 : ℤ) ^ π.part₁.parts.card

/-- Definitional unfolding of `PaperLib.Combinatorics.weightedVectorCount`. -/
theorem weightedVectorCount_def (k : ℤ) (n : ℕ) :
    weightedVectorCount k n =
      ∑ π ∈ Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = k),
        (-1 : ℤ) ^ π.part₁.parts.card := by rfl

private def vectorPartitionSwap {n : ℕ} (π : VectorPartition n) : VectorPartition n :=
  ⟨π.size₁, π.size₃, π.size₂, π.part₁, π.part₃, π.part₂, π.part₁_distinct,
    by have := π.size_sum; omega⟩

/-- Symmetry $N_V(-k, n) = N_V(k, n)$ of Garvan's weighted vector-partition count. -/
theorem weightedVectorCount_neg (k : ℤ) (n : ℕ) :
    weightedVectorCount (-k) n = weightedVectorCount k n := by
  rw [weightedVectorCount_def, weightedVectorCount_def]
  refine Finset.sum_nbij' vectorPartitionSwap vectorPartitionSwap
    (fun π hπ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vectorCrank_def,
        vectorPartitionSwap] at hπ ⊢
      omega)
    (fun π hπ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vectorCrank_def,
        vectorPartitionSwap] at hπ ⊢
      omega)
    (fun π _ ↦ by cases π; rfl)
    (fun π _ ↦ by cases π; rfl)
    (fun _ _ ↦ rfl)

/-- Absolute-value reduction $N_V(|k|, n) = N_V(k, n)$. -/
theorem weightedVectorCount_natAbs (k : ℤ) (n : ℕ) :
    weightedVectorCount (k.natAbs : ℤ) n = weightedVectorCount k n := by
  rcases Int.natAbs_eq k with h | h
  · rw [← h]
  · conv_rhs => rw [h]
    exact (weightedVectorCount_neg _ n).symm

/-! ### Non-Degenerate Separation and Evaluation Witnesses -/

private theorem vectorPartition_crank_unimodal_witnesses :
    (∃ c ∈ unimodalCompositionsZero 4, c.blocks = [1, 2, 1]) ∧
    (∃ c : _root_.Composition 5, c.blocks = [2, 1, 2] ∧ c ∉ unimodalCompositionsZero 5) ∧
    (∃ c ∈ unimodalCompositionsMult 2 2, c.blocks = [2, 2]) ∧
    (∃ p : _root_.Nat.Partition 5, p.parts = {5} ∧ PaperLib.Nat.Partition.crank p = 5) ∧
    (∃ p : _root_.Nat.Partition 5, p.parts = {4, 1} ∧ PaperLib.Nat.Partition.crank p = 0) ∧
    (∃ p : _root_.Nat.Partition 5, p.parts = {3, 1, 1} ∧ PaperLib.Nat.Partition.crank p = -1) ∧
    (∃ π : VectorPartition 4, π.size₁ = 1 ∧ π.size₂ = 2 ∧ π.size₃ = 1 ∧ vectorCrank π = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let c : _root_.Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩
    refine ⟨c, ?_, rfl⟩
    rw [mem_unimodalCompositionsZero_iff, isUnimodalFin_iff]
    refine ⟨⟨1, by decide⟩, ?_⟩
    rw [isModeOfFin_iff]
    decide
  · let c : _root_.Composition 5 := ⟨[2, 1, 2], by decide, by decide⟩
    refine ⟨c, rfl, ?_⟩
    rw [mem_unimodalCompositionsZero_iff]
    intro hc
    rw [isUnimodalFin_iff] at hc
    rcases hc with ⟨t, ht⟩
    rw [isModeOfFin_iff] at ht
    revert t ht
    decide
  · let c : _root_.Composition (2 + 2) := ⟨[2, 2], by decide, by decide⟩
    refine ⟨c, ?_, rfl⟩
    rw [mem_unimodalCompositionsMult_iff]
    refine ⟨?_, ?_⟩
    · rw [isUnimodalFin_iff]
      refine ⟨⟨0, by decide⟩, ?_⟩
      rw [isModeOfFin_iff]
      decide
    · have hmax : PaperLib.Composition.maxPart c = 2 := by
        rw [PaperLib.Composition.maxPart_eq_iff (by decide)]
        refine ⟨by decide, fun x hx ↦ ?_⟩
        have hx' : x = 2 := by simpa [c] using hx
        omega
      rw [PaperLib.Composition.maxPartCount_def, hmax]
      decide
  · refine ⟨_root_.Nat.Partition.indiscrete 5, _root_.Nat.Partition.indiscrete_parts (by decide),
      ?_⟩
    have hw : PaperLib.Nat.Partition.onesCount (_root_.Nat.Partition.indiscrete 5) = 0 := by
      rw [PaperLib.Nat.Partition.onesCount_def, _root_.Nat.Partition.indiscrete_parts (by decide)]
      decide
    rw [PaperLib.Nat.Partition.crank_of_onesCount_eq_zero hw,
      _root_.Nat.Partition.largestPart_indiscrete]
    rfl
  · let p : _root_.Nat.Partition 5 := ⟨{4, 1}, by decide, by decide⟩
    refine ⟨p, rfl, ?_⟩
    have hw : PaperLib.Nat.Partition.onesCount p = 1 := by
      rw [PaperLib.Nat.Partition.onesCount_def]; decide
    have hmu : PaperLib.Nat.Partition.partsGtOnesCount p = 1 := by
      rw [PaperLib.Nat.Partition.partsGtOnesCount_def, hw]; decide
    rw [PaperLib.Nat.Partition.crank_of_onesCount_pos (by omega), hw, hmu]
    rfl
  · let p : _root_.Nat.Partition 5 := ⟨{3, 1, 1}, by decide, by decide⟩
    refine ⟨p, rfl, ?_⟩
    have hw : PaperLib.Nat.Partition.onesCount p = 2 := by
      rw [PaperLib.Nat.Partition.onesCount_def]; decide
    have hmu : PaperLib.Nat.Partition.partsGtOnesCount p = 1 := by
      rw [PaperLib.Nat.Partition.partsGtOnesCount_def, hw]; decide
    rw [PaperLib.Nat.Partition.crank_of_onesCount_pos (by omega), hw, hmu]
    rfl
  · let p₁ : _root_.Nat.Partition 1 := ⟨{1}, by decide, by decide⟩
    let p₂ : _root_.Nat.Partition 2 := ⟨{1, 1}, by decide, by decide⟩
    let p₃ : _root_.Nat.Partition 1 := ⟨{1}, by decide, by decide⟩
    have hp₁ : p₁ ∈ _root_.Nat.Partition.distincts 1 := by
      rw [_root_.Nat.Partition.distincts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by decide⟩
    let π : VectorPartition 4 := ⟨1, 2, 1, p₁, p₂, p₃, hp₁, rfl⟩
    refine ⟨π, rfl, rfl, rfl, ?_⟩
    simp [vectorCrank_def, π, p₂, p₃]

end Combinatorics

end PaperLib
