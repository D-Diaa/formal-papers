/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SmoothOrbitalTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedTransferFactor

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Shalika Germ Expansions, Nilpotent Orbits, and Local Character Expansions

Canonical textbook theory of nilpotent orbits in $\mathfrak{gl}_n$, twisted Shalika germ
expansions, Harish-Chandra--Howe local character expansions, Whittaker genericity extraction, and
twisted-to-unitary endoscopic germ transfer for $\mathrm{GL}_n(E_v) \rtimes \theta$ and
$\mathrm{U}(n)(F_v)$ (Arthur--Clozel 1989, Ch. 1; Rogawski 1990, Ch. 4--5; Labesse 2011,
Ch. `[L.IV.A]` §3; Mok 2015, §3; Kottwitz 1988, 1983).

## Main results

- **Nilpotent orbits (`Nat.Partition n`)**: conjugate sum-of-squares
  (`nilpCentralizerDim_eq_conjugate_sq_sum`), evenness (`even_nilpOrbitDim`), closed forms for
  zero/regular/subregular/minimal/two-block orbits, transpose anti-automorphism
  (`nilpDominanceLE_conjugate_iff`), and strict dimension drop
  (`nilpOrbitDim_add_two_le_of_dominance_ne`).
- **Twisted Shalika germs**: uniqueness (`shalikaGerm_unique_of_linearIndependent`),
  twisted-conjugacy invariance, scaling homogeneity, and regular/zero isolation.
- **Local character expansions**: uniqueness, asymptotic Whittaker extraction
  (`localCharExp_regular_asymptotic_tendsto`), and unique-genericity sign extraction.
- **Endoscopic germ transfer**: `transferredOrbitalIntegral_eq_of_germTransfer`,
  Kottwitz zero-germ rescaling, `rogawski_u3_zeroGerm_definite_flip`, low-rank tables
  ($n = 1, 2, 3, 4$), and five sharpness counterexamples.
-/

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

public noncomputable section

open scoped BigOperators Topology

/-! ### Section 1: Nilpotent Orbits via Partitions, Transpose Conjugate, and Dimension Theory -/

section NilpotentOrbits

/-- Zero nilpotent orbit partition $(1^n) \vdash n$. -/
def nilpOrbitZero (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos hi := by rw [Multiset.mem_replicate] at hi; omega
  parts_sum := by simp
@[simp] theorem nilpOrbitZero_parts (n : ℕ) :
    (nilpOrbitZero n).parts = Multiset.replicate n 1 := by rfl
/-- Regular nilpotent orbit partition $(n) \vdash n$. -/
def nilpOrbitRegular (n : ℕ) : Nat.Partition n := Nat.Partition.indiscrete n
@[simp] theorem nilpOrbitRegular_parts {n : ℕ} (hn : n ≠ 0) :
    (nilpOrbitRegular n).parts = {n} := Nat.Partition.indiscrete_parts hn
/-- Subregular nilpotent orbit partition $(n - 1, 1) \vdash n$ for $n \ge 2$. -/
def nilpOrbitSubregular {n : ℕ} (hn : 2 ≤ n) : Nat.Partition n where
  parts := (n - 1) ::ₘ ({1} : Multiset ℕ)
  parts_pos hi := by simp only [Multiset.mem_cons, Multiset.mem_singleton] at hi; omega
  parts_sum := by simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega
@[simp] theorem nilpOrbitSubregular_parts {n : ℕ} (hn : 2 ≤ n) :
    (nilpOrbitSubregular hn).parts = (n - 1) ::ₘ ({1} : Multiset ℕ) := by rfl
/-- Minimal nonzero nilpotent orbit partition $(2, 1^{n - 2}) \vdash n$ for $n \ge 2$. -/
def nilpOrbitMinimal {n : ℕ} (hn : 2 ≤ n) : Nat.Partition n where
  parts := 2 ::ₘ Multiset.replicate (n - 2) 1
  parts_pos hi := by simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi; omega
  parts_sum := by simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
@[simp] theorem nilpOrbitMinimal_parts {n : ℕ} (hn : 2 ≤ n) :
    (nilpOrbitMinimal hn).parts = 2 ::ₘ Multiset.replicate (n - 2) 1 := by rfl
/-- Two-block nilpotent orbit partition $(a, b) \vdash (a + b)$ for $a, b > 0$. -/
def nilpOrbitTwoBlock {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Nat.Partition (a + b) where
  parts := a ::ₘ ({b} : Multiset ℕ)
  parts_pos hi := by simp only [Multiset.mem_cons, Multiset.mem_singleton] at hi; omega
  parts_sum := by simp
@[simp] theorem nilpOrbitTwoBlock_parts {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (nilpOrbitTwoBlock ha hb).parts = a ::ₘ ({b} : Multiset ℕ) := by rfl

/-- Weakly decreasing list of parts of $\lambda \vdash n$. -/
def nilpOrbitSortedParts {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)
/-- Weakly decreasing list of parts of the transpose conjugate partition $\lambda' \vdash n$. -/
def nilpOrbitConjParts {n : ℕ} (p : Nat.Partition n) : List ℕ := p.conjugate.parts.sort (· ≥ ·)
/-- Centralizer dimension $\dim Z_{\mathfrak{gl}_n}(X_\lambda) = \sum_{a, b \in \lambda}
\min(a, b)$. -/
def nilpCentralizerDim {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.map fun a => (p.parts.map fun b => min a b).sum).sum
/-- Nilpotent coadjoint orbit dimension $\dim \mathcal{O}_\lambda = n^2 - \dim Z(\lambda)$. -/
def nilpOrbitDim {n : ℕ} (p : Nat.Partition n) : ℕ := n ^ 2 - nilpCentralizerDim p
/-- Half-dimension $\dim \mathcal{O}_\lambda / 2 \in \mathbb{N}$ of the nilpotent orbit. -/
def nilpOrbitHalfDim {n : ℕ} (p : Nat.Partition n) : ℕ := nilpOrbitDim p / 2
/-- Half-codimension $(n (n - 1) - \dim \mathcal{O}_\lambda) / 2$ in the nilpotent cone. -/
def nilpOrbitCodimHalf {n : ℕ} (p : Nat.Partition n) : ℕ := (n * (n - 1) - nilpOrbitDim p) / 2
/-- Partial prefix sum $\sum_{i < k} \lambda_i$ of the weakly decreasing row lengths. -/
def nilpPrefixSum {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition p).rowLen i
/-- Gerstenhaber--Hesselink dominance partial order $\lambda \trianglelefteq \mu$. -/
def nilpDominanceLE {n : ℕ} (p q : Nat.Partition n) : Prop :=
  ∀ k : ℕ, nilpPrefixSum p k ≤ nilpPrefixSum q k

private lemma sort_ge_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := List.mergeSort_eq_self (· ≥ ·) h
private lemma pairwise_pair {a b : ℕ} (h : b ≤ a) : [a, b].Pairwise (· ≥ ·) :=
  List.pairwise_cons.mpr ⟨fun _ hx => by simp at hx; omega, List.pairwise_singleton _ _⟩
private lemma pairwise_triple {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) : [a, b, c].Pairwise (· ≥ ·) :=
  List.pairwise_cons.mpr ⟨fun _ hx => by simp at hx; omega, pairwise_pair h2⟩
private lemma partition_eq_of_sort_eq {n : ℕ} {p q : Nat.Partition n}
    (h : p.parts.sort (· ≥ ·) = q.parts.sort (· ≥ ·)) : p = q := by
  ext; rw [← Multiset.sort_eq (· ≥ ·) (s := p.parts), ← Multiset.sort_eq (· ≥ ·) (s := q.parts), h]
private lemma partition_eq_of_sorted_list {n : ℕ} {p q : Nat.Partition n} {l : List ℕ}
    (hp : p.parts.sort (· ≥ ·) = l) (hq : q.parts = (l : Multiset ℕ)) (hl : l.Pairwise (· ≥ ·)) :
    p = q := partition_eq_of_sort_eq (hp.trans (by rw [hq, sort_ge_of_pairwise hl]))
private lemma list_map_range_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]
private lemma ofPartition_injective {n : ℕ} {p q : Nat.Partition n}
    (h : YoungDiagram.ofPartition p = YoungDiagram.ofPartition q) : p = q := by
  have h1 := congrArg YoungDiagram.rowLens h
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts] at h1
  exact partition_eq_of_sort_eq h1
private lemma rowLen_zero_of_ge_colLen {n : ℕ} (p : Nat.Partition n) {i : ℕ}
    (hi : (YoungDiagram.ofPartition p).colLen 0 ≤ i) :
    (YoungDiagram.ofPartition p).rowLen i = 0 := by
  by_contra hne
  have := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega
private lemma colLen_zero_ofPartition_le {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).colLen 0 ≤ n := by
  set Y := YoungDiagram.ofPartition p
  have hle : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hp; have := hp a (by simp); have := ih fun x hx => hp x (by simp [hx])
      simp only [List.length_cons, List.sum_cons]; omega
  have h1 := hle Y.rowLens fun x hx => Y.pos_of_mem_rowLens x hx
  simpa [YoungDiagram.length_rowLens, YoungDiagram.sum_rowLens_eq_card, Y] using h1
private lemma multiset_map_sum_eq_sum_rowLen {n : ℕ} (p : Nat.Partition n) (f : ℕ → ℕ) :
    (p.parts.map f).sum =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
        f ((YoungDiagram.ofPartition p).rowLen i) := by
  have hsort : ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) = p.parts := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [← hsort, Multiset.map_coe, Multiset.sum_coe, YoungDiagram.rowLens, List.map_map]
  exact list_map_range_sum _ (fun i => f ((YoungDiagram.ofPartition p).rowLen i))
private lemma sum_range_rowLen_eq_n {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Finset.range n, (YoungDiagram.ofPartition p).rowLen i = n := by
  have h1 := multiset_map_sum_eq_sum_rowLen p id; rw [Multiset.map_id, p.parts_sum] at h1
  exact (Finset.sum_subset (Finset.range_mono (colLen_zero_ofPartition_le p)) fun i _ hi =>
    rowLen_zero_of_ge_colLen p (not_lt.mp (by simpa using hi))).symm.trans h1.symm
private lemma colLen_eq_sum_indicator {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    (YoungDiagram.ofPartition p).colLen j =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
        if j < (YoungDiagram.ofPartition p).rowLen i then 1 else 0 := by
  have hle := (YoungDiagram.ofPartition p).colLen_anti 0 j (Nat.zero_le j)
  have hf : (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).filter
      (fun i => j < (YoungDiagram.ofPartition p).rowLen i) =
      Finset.range ((YoungDiagram.ofPartition p).colLen j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hf, Finset.card_range]
private lemma min_eq_sum_range_ite {a b M : ℕ} (ha : a ≤ M) :
    min a b = ∑ j ∈ Finset.range M, (if j < a then 1 else 0) * (if j < b then 1 else 0) := by
  have hf : (Finset.range M).filter (fun j => j < a ∧ j < b) = Finset.range (min a b) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h.1 ha, h⟩⟩
  simp_rw [show ∀ j, (if j < a then (1 : ℕ) else 0) * (if j < b then 1 else 0) =
    if j < a ∧ j < b then 1 else 0 from fun j => by
      by_cases h1 : j < a <;> by_cases h2 : j < b <;> simp [h1, h2]]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hf, Finset.card_range]

/-- **Conjugate-Partition Sum-of-Squares Identity**:
$\dim Z_{\mathfrak{gl}_n}(X_\lambda) = \sum_{a, b \in \lambda} \min(a, b) =
\sum_j (\lambda'_j)^2$. -/
theorem nilpCentralizerDim_eq_conjugate_sq_sum {n : ℕ} (p : Nat.Partition n) :
    nilpCentralizerDim p = (p.conjugate.parts.map fun k => k ^ 2).sum := by
  set Y := YoungDiagram.ofPartition p with hY
  have hconj : (p.conjugate.parts.map fun k => k ^ 2).sum =
      ∑ j ∈ Finset.range (Y.rowLen 0), (Y.colLen j) ^ 2 := by
    have htr : YoungDiagram.ofPartition p.conjugate = Y.transpose := by
      simp [Nat.Partition.conjugate, hY]
    simpa only [htr, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose] using
      multiset_map_sum_eq_sum_rowLen p.conjugate (· ^ 2)
  rw [hconj, nilpCentralizerDim, multiset_map_sum_eq_sum_rowLen p, Finset.sum_congr rfl fun i₁ _ =>
    multiset_map_sum_eq_sum_rowLen p (fun b => min (Y.rowLen i₁) b)]
  calc ∑ i₁ ∈ Finset.range (Y.colLen 0), ∑ i₂ ∈ Finset.range (Y.colLen 0),
          min (Y.rowLen i₁) (Y.rowLen i₂)
      = ∑ i₁ ∈ Finset.range (Y.colLen 0), ∑ j ∈ Finset.range (Y.rowLen 0),
          ∑ i₂ ∈ Finset.range (Y.colLen 0),
            (if j < Y.rowLen i₁ then 1 else 0) * (if j < Y.rowLen i₂ then 1 else 0) :=
        Finset.sum_congr rfl fun i₁ _ => (Finset.sum_congr rfl fun _ _ =>
          min_eq_sum_range_ite (Y.rowLen_anti 0 i₁ (Nat.zero_le i₁))).trans Finset.sum_comm
    _ = _ := Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ => by
          rw [sq, colLen_eq_sum_indicator p j, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
/-- Expression of `nilpCentralizerDim p` via `nilpOrbitConjParts p`. -/
theorem nilpCentralizerDim_eq_conjParts_sq_sum {n : ℕ} (p : Nat.Partition n) :
    nilpCentralizerDim p = ((nilpOrbitConjParts p).map fun k => k ^ 2).sum := by
  rw [nilpCentralizerDim_eq_conjugate_sq_sum, nilpOrbitConjParts, ← Multiset.sum_coe,
    ← Multiset.map_coe, Multiset.sort_eq]

/-- Closed forms for zero $(1^n)$, regular $(n)$, subregular $(n-1, 1)$, minimal $(2, 1^{n-2})$,
and two-block $(a, b)$ nilpotent orbits. -/
theorem nilpCentralizerDim_zero (n : ℕ) : nilpCentralizerDim (nilpOrbitZero n) = n ^ 2 := by
  rw [nilpCentralizerDim, nilpOrbitZero_parts]; simp [sq]
@[simp] theorem nilpOrbitDim_zero (n : ℕ) : nilpOrbitDim (nilpOrbitZero n) = 0 := by
  rw [nilpOrbitDim, nilpCentralizerDim_zero, Nat.sub_self]
@[simp] theorem nilpOrbitHalfDim_zero (n : ℕ) : nilpOrbitHalfDim (nilpOrbitZero n) = 0 := by
  rw [nilpOrbitHalfDim, nilpOrbitDim_zero]
@[simp] theorem nilpOrbitCodimHalf_zero (n : ℕ) :
    nilpOrbitCodimHalf (nilpOrbitZero n) = n * (n - 1) / 2 := by
  rw [nilpOrbitCodimHalf, nilpOrbitDim_zero, Nat.sub_zero]
theorem nilpCentralizerDim_regular (n : ℕ) : nilpCentralizerDim (nilpOrbitRegular n) = n := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [nilpCentralizerDim, nilpOrbitRegular, *]
@[simp] theorem nilpOrbitDim_regular (n : ℕ) : nilpOrbitDim (nilpOrbitRegular n) = n * (n - 1) := by
  rw [nilpOrbitDim, nilpCentralizerDim_regular, sq, Nat.mul_sub_left_distrib, mul_one]
@[simp] theorem nilpOrbitHalfDim_regular (n : ℕ) :
    nilpOrbitHalfDim (nilpOrbitRegular n) = n * (n - 1) / 2 := by
  rw [nilpOrbitHalfDim, nilpOrbitDim_regular]
@[simp] theorem nilpOrbitCodimHalf_regular (n : ℕ) :
    nilpOrbitCodimHalf (nilpOrbitRegular n) = 0 := by
  rw [nilpOrbitCodimHalf, nilpOrbitDim_regular, Nat.sub_self, Nat.zero_div]
theorem nilpCentralizerDim_subregular {n : ℕ} (hn : 2 ≤ n) :
    nilpCentralizerDim (nilpOrbitSubregular hn) = n + 2 := by
  rw [nilpCentralizerDim, nilpOrbitSubregular_parts]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    min_self, min_eq_right (by omega : 1 ≤ n - 1), min_eq_left (by omega : 1 ≤ n - 1)]; omega
theorem nilpOrbitDim_subregular {n : ℕ} (hn : 2 ≤ n) :
    nilpOrbitDim (nilpOrbitSubregular hn) = n ^ 2 - n - 2 ∧
      nilpOrbitDim (nilpOrbitSubregular hn) = (n - 2) * (n + 1) := by
  rw [nilpOrbitDim, nilpCentralizerDim_subregular hn]
  have : (n - 2) * (n + 1) + (n + 2) = n ^ 2 := by zify [hn]; ring
  exact ⟨by omega, by omega⟩
@[simp] theorem nilpOrbitCodimHalf_subregular {n : ℕ} (hn : 2 ≤ n) :
    nilpOrbitCodimHalf (nilpOrbitSubregular hn) = 1 := by
  rw [nilpOrbitCodimHalf, (nilpOrbitDim_subregular hn).1,
    show n * (n - 1) = n ^ 2 - n by rw [sq, Nat.mul_sub_left_distrib, mul_one]]
  have : n + 2 ≤ n ^ 2 := by rw [sq]; have := Nat.mul_le_mul_right n hn; omega
  omega
theorem nilpCentralizerDim_minimal {n : ℕ} (hn : 2 ≤ n) :
    nilpCentralizerDim (nilpOrbitMinimal hn) = n ^ 2 - 2 * (n - 1) := by
  rw [nilpCentralizerDim, nilpOrbitMinimal_parts]
  have h1 : (Multiset.replicate (n - 2) 1).map (min 2) = Multiset.replicate (n - 2) 1 := by
    rw [Multiset.map_replicate]; rfl
  have h2 : (Multiset.replicate (n - 2) 1).map (min 1) = Multiset.replicate (n - 2) 1 := by
    rw [Multiset.map_replicate]; rfl
  have h3 : (Multiset.replicate (n - 2) 1).map
      (fun a => min a 2 + ((Multiset.replicate (n - 2) 1).map fun b => min a b).sum) =
      Multiset.replicate (n - 2) (1 + (n - 2)) := by rw [Multiset.map_replicate, h2]; simp
  simp only [Multiset.map_cons, Multiset.sum_cons, min_self, h1, h3,
    Multiset.sum_replicate, smul_eq_mul, mul_one]
  have hsq : 2 * (n - 1) ≤ n ^ 2 := by rw [sq]; have := Nat.mul_le_mul_right n hn; omega
  have h1n : 1 ≤ n := by omega
  zify [hn, h1n, hsq]; ring
theorem nilpOrbitDim_minimal {n : ℕ} (hn : 2 ≤ n) :
    nilpOrbitDim (nilpOrbitMinimal hn) = 2 * (n - 1) := by
  rw [nilpOrbitDim, nilpCentralizerDim_minimal hn]
  have : 2 * (n - 1) ≤ n ^ 2 := by rw [sq]; have := Nat.mul_le_mul_right n hn; omega
  omega
theorem nilpOrbitDim_twoBlock {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    nilpCentralizerDim (nilpOrbitTwoBlock ha hb) = a + b + 2 * min a b ∧
      nilpOrbitDim (nilpOrbitTwoBlock ha hb) = (a + b) ^ 2 - (a + b + 2 * min a b) := by
  have hc : nilpCentralizerDim (nilpOrbitTwoBlock ha hb) = a + b + 2 * min a b := by
    rw [nilpCentralizerDim, nilpOrbitTwoBlock_parts]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      min_self, min_comm b a]; omega
  exact ⟨hc, by rw [nilpOrbitDim, hc]⟩

private lemma nilpOrbitZero_sort (n : ℕ) :
    (nilpOrbitZero n).parts.sort (· ≥ ·) = List.replicate n 1 :=
  sort_ge_of_pairwise (List.pairwise_replicate.mpr (Or.inr (le_refl 1)))

/-- Conjugate of $(1^n)$ is $(n)$, and vice versa. -/
theorem nilpOrbitZero_conjugate (n : ℕ) : (nilpOrbitZero n).conjugate = nilpOrbitRegular n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Subsingleton.elim _ _
  · ext; have hsort := nilpOrbitZero_sort n
    have hcol0 : (YoungDiagram.ofPartition (nilpOrbitZero n)).colLen 0 = n := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts, hsort,
        List.length_replicate]
    have hrow0 : (YoungDiagram.ofPartition (nilpOrbitZero n)).rowLen 0 = 1 := by
      rw [← YoungDiagram.get_rowLens (h := by
        rw [YoungDiagram.length_rowLens, hcol0]; exact Nat.pos_of_ne_zero hn)]
      simp only [YoungDiagram.rowLens_ofPartition_eq_sort_parts, hsort, List.getElem_replicate]
    simp only [Nat.Partition.conjugate, YoungDiagram.toPartition, YoungDiagram.rowLens,
      YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, hrow0, List.range_one,
      List.map_cons, List.map_nil, hcol0, nilpOrbitRegular_parts hn]; rfl
theorem nilpOrbitRegular_conjugate (n : ℕ) : (nilpOrbitRegular n).conjugate = nilpOrbitZero n := by
  rw [← nilpOrbitZero_conjugate n, Nat.Partition.conjugate_conjugate]

/-! #### Dominance Partial Order, Transposition Anti-Automorphism, and Dimension Monotonicity -/

/-- Prefix sum coincides with the sum of the first $k$ sorted parts of `p`. -/
theorem nilpPrefixSum_eq_take_sum {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    nilpPrefixSum p k = ((nilpOrbitSortedParts p).take k).sum := by
  rw [nilpPrefixSum, nilpOrbitSortedParts, ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.rowLens, ← List.map_take, List.take_range, list_map_range_sum]
  exact (Finset.sum_subset (Finset.range_mono (min_le_left k _)) fun i hi hnot => by
    rw [Finset.mem_range] at hi hnot; exact rowLen_zero_of_ge_colLen p (by omega)).symm

theorem nilpPrefixSum_le_n {n : ℕ} (p : Nat.Partition n) (k : ℕ) : nilpPrefixSum p k ≤ n := by
  rw [nilpPrefixSum]; by_cases hk : k ≤ n
  · exact (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans_eq (sum_range_rowLen_eq_n p)
  · exact le_of_eq <| (Finset.sum_subset (Finset.range_mono (by omega)) fun _ _ hi =>
      rowLen_zero_of_ge_colLen p ((colLen_zero_ofPartition_le p).trans
        (not_lt.mp (by simpa using hi)))).symm.trans (sum_range_rowLen_eq_n p)
theorem nilpDominanceLE_refl {n : ℕ} (p : Nat.Partition n) : nilpDominanceLE p p := fun _ => le_rfl
theorem nilpDominanceLE_trans {n : ℕ} {p q r : Nat.Partition n}
    (hpq : nilpDominanceLE p q) (hqr : nilpDominanceLE q r) : nilpDominanceLE p r :=
  fun k => (hpq k).trans (hqr k)
theorem nilpDominanceLE_antisymm {n : ℕ} {p q : Nat.Partition n}
    (hpq : nilpDominanceLE p q) (hqp : nilpDominanceLE q p) : p = q := by
  have hpre : ∀ k, nilpPrefixSum p k = nilpPrefixSum q k := fun k => le_antisymm (hpq k) (hqp k)
  have hrow : ∀ i, (YoungDiagram.ofPartition p).rowLen i =
      (YoungDiagram.ofPartition q).rowLen i := fun i => by
    have h1 := hpre i; have h2 := hpre (i + 1)
    simp only [nilpPrefixSum, Finset.sum_range_succ] at h1 h2; omega
  exact ofPartition_injective <| by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow i]

/-- The zero orbit $(1^n)$ is minimum and the regular orbit $(n)$ is maximum in dominance order. -/
theorem nilpDominanceLE_zero_le {n : ℕ} (p : Nat.Partition n) :
    nilpDominanceLE (nilpOrbitZero n) p := by
  intro k
  rw [nilpPrefixSum_eq_take_sum (nilpOrbitZero n), nilpOrbitSortedParts, nilpOrbitZero_sort,
    List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one, nilpPrefixSum]
  by_cases hk : k ≤ (YoungDiagram.ofPartition p).colLen 0
  · refine (min_le_left k n).trans ?_
    calc k = ∑ _i ∈ Finset.range k, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition p).rowLen i :=
        Finset.sum_le_sum fun i hi => YoungDiagram.mem_iff_lt_rowLen.mp <|
          YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
  · have h1 := multiset_map_sum_eq_sum_rowLen p id; rw [Multiset.map_id, p.parts_sum] at h1
    have hck : (YoungDiagram.ofPartition p).colLen 0 ≤ k := by omega
    rw [(Finset.sum_subset (Finset.range_mono hck) fun _ _ hi =>
      rowLen_zero_of_ge_colLen p (not_lt.mp (by simpa using hi))).symm.trans h1.symm]
    exact min_le_right k n
theorem nilpDominanceLE_le_regular {n : ℕ} (p : Nat.Partition n) :
    nilpDominanceLE p (nilpOrbitRegular n) := by
  intro k; rcases eq_or_ne k 0 with rfl | hk
  · simp [nilpPrefixSum]
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [Subsingleton.elim p (nilpOrbitRegular 0)]
    · have hreg : nilpPrefixSum (nilpOrbitRegular n) k = n := by
        rw [nilpPrefixSum_eq_take_sum, nilpOrbitSortedParts, nilpOrbitRegular_parts hn,
          show ({n} : Multiset ℕ).sort (· ≥ ·) = [n] from
            sort_ge_of_pairwise (List.pairwise_singleton _ _)]
        cases k with | zero => exact absurd rfl hk | succ _ => simp
      rw [hreg]; exact nilpPrefixSum_le_n p k

/-- Every non-regular nilpotent orbit lies below $(n - 1, 1)$ in dominance order. -/
theorem nilpDominanceLE_le_subregular_of_ne {n : ℕ} (hn : 2 ≤ n) {p : Nat.Partition n}
    (hne : p ≠ nilpOrbitRegular n) : nilpDominanceLE p (nilpOrbitSubregular hn) := by
  have hsub : nilpOrbitSortedParts (nilpOrbitSubregular hn) = [n - 1, 1] := by
    rw [nilpOrbitSortedParts, nilpOrbitSubregular_parts]
    exact sort_ge_of_pairwise (pairwise_pair (by omega))
  intro k
  match k with
  | 0 => simp [nilpPrefixSum]
  | 1 =>
    rw [nilpPrefixSum_eq_take_sum (nilpOrbitSubregular hn) 1, hsub]
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
    have hle := nilpPrefixSum_le_n p 1; by_contra hgt
    have heq : nilpPrefixSum p 1 = n := by omega
    apply hne; refine nilpDominanceLE_antisymm (nilpDominanceLE_le_regular p) fun j => ?_
    cases j with
    | zero => simp [nilpPrefixSum]
    | succ m =>
      have hmono : nilpPrefixSum p 1 ≤ nilpPrefixSum p (m + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [heq] at hmono; exact (nilpPrefixSum_le_n (nilpOrbitRegular n) (m + 1)).trans hmono
  | r + 2 =>
    rw [nilpPrefixSum_eq_take_sum (nilpOrbitSubregular hn) (r + 2), hsub]
    have hsum : (([n - 1, 1] : List ℕ).take (r + 2)).sum = n := by
      simp only [List.take_succ_cons, List.take_nil, List.sum_cons, List.sum_nil, add_zero]; omega
    rw [hsum]; exact nilpPrefixSum_le_n p (r + 2)

private lemma nilpPrefixSum_conjugate_eq_sum_min {n : ℕ} (p : Nat.Partition n) (l : ℕ) :
    nilpPrefixSum p.conjugate l =
      ∑ i ∈ Finset.range n, min ((YoungDiagram.ofPartition p).rowLen i) l := by
  set Y := YoungDiagram.ofPartition p with hY
  have hlhs : nilpPrefixSum p.conjugate l = ∑ j ∈ Finset.range l, Y.colLen j :=
    Finset.sum_congr rfl fun _ _ => by
      simp only [Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.rowLen_transpose, hY]
  have hcol : ∀ j, Y.colLen j = ∑ i ∈ Finset.range n, if j < Y.rowLen i then 1 else 0 := fun j =>
    (colLen_eq_sum_indicator p j).trans <|
      Finset.sum_subset (Finset.range_mono (colLen_zero_ofPartition_le p)) fun i _ hi => by
        simp [rowLen_zero_of_ge_colLen p (not_lt.mp (by simpa using hi))]
  rw [hlhs]; simp_rw [hcol]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : (Finset.range l).filter (fun j => j < Y.rowLen i) =
      Finset.range (min (Y.rowLen i) l) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hf, Finset.card_range]

/-- **Transposition Anti-Automorphism of Dominance Order**: $\lambda \trianglelefteq \mu \iff
\mu' \trianglelefteq \lambda'$. -/
theorem nilpDominanceLE_conjugate {n : ℕ} {p q : Nat.Partition n}
    (h : nilpDominanceLE p q) : nilpDominanceLE q.conjugate p.conjugate := by
  intro l; rw [nilpPrefixSum_conjugate_eq_sum_min q l, nilpPrefixSum_conjugate_eq_sum_min p l]
  set Yp := YoungDiagram.ofPartition p; set Yq := YoungDiagram.ofPartition q; set k := Yp.colLen l
  have hk : k ≤ n := (Yp.colLen_anti 0 l (Nat.zero_le l)).trans (colLen_zero_ofPartition_le p)
  have hsp := (Finset.sum_range_add_sum_Ico (fun i => min (Yp.rowLen i) l) hk).symm
  have hsq := (Finset.sum_range_add_sum_Ico (fun i => min (Yq.rowLen i) l) hk).symm
  have hp1 : ∑ i ∈ Finset.range k, min (Yp.rowLen i) l = k * l := by
    rw [Finset.sum_congr rfl fun i hi => min_eq_right (YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))).le,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hp2 : ∑ i ∈ Finset.Ico k n, min (Yp.rowLen i) l = ∑ i ∈ Finset.Ico k n, Yp.rowLen i :=
    Finset.sum_congr rfl fun i hi => min_eq_left <| not_lt.mp fun hlt => by
      have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
      have := (Finset.mem_Ico.mp hi).1; omega
  have hq1 : ∑ i ∈ Finset.range k, min (Yq.rowLen i) l ≤ k * l :=
    (Finset.sum_le_sum fun _ _ => min_le_right _ _).trans_eq (by simp)
  have hq2 : ∑ i ∈ Finset.Ico k n, min (Yq.rowLen i) l ≤ ∑ i ∈ Finset.Ico k n, Yq.rowLen i :=
    Finset.sum_le_sum fun _ _ => min_le_left _ _
  have htp : nilpPrefixSum p k + ∑ i ∈ Finset.Ico k n, Yp.rowLen i = n := by
    rw [nilpPrefixSum, Finset.sum_range_add_sum_Ico _ hk, sum_range_rowLen_eq_n p]
  have htq : nilpPrefixSum q k + ∑ i ∈ Finset.Ico k n, Yq.rowLen i = n := by
    rw [nilpPrefixSum, Finset.sum_range_add_sum_Ico _ hk, sum_range_rowLen_eq_n q]
  have := h k; omega

theorem nilpDominanceLE_conjugate_iff {n : ℕ} (p q : Nat.Partition n) :
    nilpDominanceLE p q ↔ nilpDominanceLE q.conjugate p.conjugate :=
  ⟨nilpDominanceLE_conjugate, fun h => by
    simpa [Nat.Partition.conjugate_conjugate] using nilpDominanceLE_conjugate h⟩

private lemma int_sum_by_parts (f g : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range m, g i * f i = g m * (∑ i ∈ Finset.range m, f i) +
      ∑ i ∈ Finset.range m, (g i - g (i + 1)) * (∑ r ∈ Finset.range (i + 1), f r) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => (g i - g (i + 1)) * _),
      Finset.sum_range_succ f k]; ring

private lemma int_karamata_sq_strict {n : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i j, i ≤ j → a j ≤ a i) (hb : ∀ i j, i ≤ j → b j ≤ b i)
    (ha0 : ∀ i, n ≤ i → a i = 0) (hb0 : ∀ i, n ≤ i → b i = 0)
    (hdom : ∀ k, ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range k, b i)
    (htot : ∑ i ∈ Finset.range n, a i = ∑ i ∈ Finset.range n, b i) (hne : ∃ i, a i ≠ b i) :
    ∑ i ∈ Finset.range n, (a i) ^ 2 < ∑ i ∈ Finset.range n, (b i) ^ 2 := by
  classical
  let A : ℕ → ℤ := fun i => (a i : ℤ); let B : ℕ → ℤ := fun i => (b i : ℤ)
  let D : ℕ → ℤ := fun k => ∑ i ∈ Finset.range k, (B i - A i)
  have hD_nn : ∀ k, 0 ≤ D k := fun k => by
    have hc : (∑ i ∈ Finset.range k, (a i : ℤ)) ≤ ∑ i ∈ Finset.range k, (b i : ℤ) := by
      exact_mod_cast hdom k
    simpa only [D, A, B, Finset.sum_sub_distrib] using sub_nonneg.mpr hc
  have hD_n : D n = 0 := by
    have hc : (∑ i ∈ Finset.range n, (a i : ℤ)) = ∑ i ∈ Finset.range n, (b i : ℤ) := by
      exact_mod_cast htot
    simpa only [D, A, B, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc.symm
  have hstep : ∀ i, 0 ≤ (B i + A i) - (B (i + 1) + A (i + 1)) := fun i => by
    have : (a (i + 1) : ℤ) ≤ a i := by exact_mod_cast ha i (i + 1) (Nat.le_succ i)
    have : (b (i + 1) : ℤ) ≤ b i := by exact_mod_cast hb i (i + 1) (Nat.le_succ i)
    dsimp only [A, B]; linarith
  have hdiff : ∑ i ∈ Finset.range n, (B i ^ 2 - A i ^ 2) =
      ∑ i ∈ Finset.range n, ((B i + A i) - (B (i + 1) + A (i + 1))) * D (i + 1) := by
    simp_rw [show ∀ i, B i ^ 2 - A i ^ 2 = (B i + A i) * (B i - A i) from fun _ => by ring,
      int_sum_by_parts (fun i => B i - A i) (fun i => B i + A i) n]
    change (B n + A n) * D n + _ = _; rw [hD_n, mul_zero, zero_add]
  let i₀ := Nat.find hne; have hi₀_ne : a i₀ ≠ b i₀ := Nat.find_spec hne
  have hi₀_lt : i₀ < n := by
    by_contra h; exact hi₀_ne ((ha0 i₀ (not_lt.mp h)).trans (hb0 i₀ (not_lt.mp h)).symm)
  have hDi₀ : D i₀ = 0 := Finset.sum_eq_zero fun r hr => by
    have hnot : ¬ a r ≠ b r := Nat.find_min hne (Finset.mem_range.mp hr)
    push Not at hnot; dsimp only [A, B]; rw [hnot, sub_self]
  have hBA_i₀ : 1 ≤ B i₀ - A i₀ := by
    have := hD_nn (i₀ + 1); have : D (i₀ + 1) = D i₀ + (B i₀ - A i₀) := Finset.sum_range_succ _ i₀
    have : A i₀ ≠ B i₀ := by dsimp only [A, B]; exact_mod_cast hi₀_ne
    omega
  have hex_step : ∃ m, i₀ ≤ m ∧ B (m + 1) + A (m + 1) < B m + A m := by
    by_contra hno; push Not at hno
    have hconst : ∀ d, B (i₀ + d) + A (i₀ + d) = B i₀ + A i₀ := fun d => by
      induction d with
      | zero => simp
      | succ k ih =>
        have := hstep (i₀ + k); have := hno (i₀ + k) (by omega); rw [← Nat.add_assoc]; omega
    have hce := hconst (n - i₀); rw [show i₀ + (n - i₀) = n by omega] at hce
    have : B n + A n = 0 := by dsimp only [A, B]; rw [ha0 n le_rfl, hb0 n le_rfl]; simp
    have : 0 ≤ A i₀ := by dsimp only [A]; exact Nat.cast_nonneg _
    omega
  let j₁ := Nat.find hex_step
  have hj₁ : i₀ ≤ j₁ ∧ B (j₁ + 1) + A (j₁ + 1) < B j₁ + A j₁ := Nat.find_spec hex_step
  have hj₁_lt : j₁ < n := by
    by_contra h; dsimp only [A, B] at hj₁
    rw [ha0 j₁ (not_lt.mp h), hb0 j₁ (not_lt.mp h), ha0 (j₁ + 1) (by omega),
      hb0 (j₁ + 1) (by omega)] at hj₁; omega
  have hstay : ∀ m, i₀ ≤ m → m ≤ j₁ → B m = B i₀ ∧ A m = A i₀ ∧ 1 ≤ D (m + 1) := fun m him => by
    induction m, him using Nat.le_induction with
    | base =>
      intro _; have : D (i₀ + 1) = D i₀ + (B i₀ - A i₀) := Finset.sum_range_succ _ i₀
      exact ⟨rfl, rfl, by omega⟩
    | succ r hir ih =>
      intro hrj; obtain ⟨hBr, hAr, hDr⟩ := ih (by omega)
      have hnot : ¬ (i₀ ≤ r ∧ B (r + 1) + A (r + 1) < B r + A r) :=
        Nat.find_min hex_step (by omega)
      have hge : B r + A r ≤ B (r + 1) + A (r + 1) := by
        by_contra hlt; exact hnot ⟨hir, not_le.mp hlt⟩
      have : A (r + 1) ≤ A r := by dsimp only [A]; exact_mod_cast ha r (r + 1) (Nat.le_succ r)
      have : B (r + 1) ≤ B r := by dsimp only [B]; exact_mod_cast hb r (r + 1) (Nat.le_succ r)
      have : D (r + 1 + 1) = D (r + 1) + (B (r + 1) - A (r + 1)) := Finset.sum_range_succ _ (r + 1)
      exact ⟨by omega, by omega, by omega⟩
  have hD_pos : 1 ≤ D (j₁ + 1) := (hstay j₁ hj₁.1 le_rfl).2.2
  have hpos : (1 : ℤ) ≤ ∑ i ∈ Finset.range n, (B i ^ 2 - A i ^ 2) := by
    rw [hdiff]
    have := Finset.single_le_sum (fun i _ => mul_nonneg (hstep i) (hD_nn (i + 1)))
      (Finset.mem_range.mpr hj₁_lt); nlinarith [hj₁.2]
  have hcast :
      ((∑ i ∈ Finset.range n, b i ^ 2 : ℕ) : ℤ) - ((∑ i ∈ Finset.range n, a i ^ 2 : ℕ) : ℤ) =
        ∑ i ∈ Finset.range n, (B i ^ 2 - A i ^ 2) := by rw [Finset.sum_sub_distrib]; push_cast; rfl
  omega

private lemma nilpCentralizerDim_mod_two {n : ℕ} (p : Nat.Partition n) :
    nilpCentralizerDim p % 2 = n % 2 := by
  have hmod : ∀ s : Multiset ℕ, (s.map fun k => k ^ 2).sum % 2 = s.sum % 2 := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have : a ^ 2 % 2 = a % 2 := by
        rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
      omega
  rw [nilpCentralizerDim_eq_conjugate_sq_sum, hmod, p.conjugate.parts_sum]

/-- Strict centralizer-dimension drop under strict dominance. -/
theorem nilpCentralizerDim_add_two_le_of_dominance_ne {n : ℕ} {p q : Nat.Partition n}
    (hdom : nilpDominanceLE p q) (hne : p ≠ q) :
    nilpCentralizerDim q + 2 ≤ nilpCentralizerDim p := by
  have hcsq : ∀ r : Nat.Partition n, nilpCentralizerDim r =
      ∑ i ∈ Finset.range n, ((YoungDiagram.ofPartition r.conjugate).rowLen i) ^ 2 := fun r => by
    rw [nilpCentralizerDim_eq_conjugate_sq_sum,
      multiset_map_sum_eq_sum_rowLen r.conjugate (· ^ 2)]
    exact Finset.sum_subset (Finset.range_mono (colLen_zero_ofPartition_le r.conjugate))
      fun _ _ hi => by
        rw [rowLen_zero_of_ge_colLen r.conjugate (not_lt.mp (by simpa using hi)),
          zero_pow two_ne_zero]
  have hex : ∃ i, (YoungDiagram.ofPartition q.conjugate).rowLen i ≠
      (YoungDiagram.ofPartition p.conjugate).rowLen i := by
    by_contra hall; push Not at hall; apply hne
    have hc := ofPartition_injective (p := q.conjugate) (q := p.conjugate) <| by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hall i]
    simpa only [Nat.Partition.conjugate_conjugate] using (congrArg Nat.Partition.conjugate hc).symm
  have hlt : nilpCentralizerDim q < nilpCentralizerDim p := by
    rw [hcsq q, hcsq p]; exact int_karamata_sq_strict
      (YoungDiagram.ofPartition q.conjugate).rowLen_anti
      (YoungDiagram.ofPartition p.conjugate).rowLen_anti
      (fun _ hi => rowLen_zero_of_ge_colLen q.conjugate ((colLen_zero_ofPartition_le _).trans hi))
      (fun _ hi => rowLen_zero_of_ge_colLen p.conjugate ((colLen_zero_ofPartition_le _).trans hi))
      (nilpDominanceLE_conjugate hdom)
      ((sum_range_rowLen_eq_n q.conjugate).trans (sum_range_rowLen_eq_n p.conjugate).symm) hex
  have := nilpCentralizerDim_mod_two p; have := nilpCentralizerDim_mod_two q; omega

theorem le_nilpCentralizerDim {n : ℕ} (p : Nat.Partition n) : n ≤ nilpCentralizerDim p := by
  by_cases h : p = nilpOrbitRegular n
  · rw [h, nilpCentralizerDim_regular]
  · have := nilpCentralizerDim_add_two_le_of_dominance_ne (nilpDominanceLE_le_regular p) h
    rw [nilpCentralizerDim_regular] at this; omega
theorem nilpCentralizerDim_le_sq {n : ℕ} (p : Nat.Partition n) : nilpCentralizerDim p ≤ n ^ 2 := by
  by_cases h : p = nilpOrbitZero n
  · rw [h, nilpCentralizerDim_zero]
  · have := nilpCentralizerDim_add_two_le_of_dominance_ne (nilpDominanceLE_zero_le p) (Ne.symm h)
    rw [nilpCentralizerDim_zero] at this; omega
/-- **Evenness of Nilpotent Coadjoint Orbit Dimensions**: $\dim \mathcal{O}_\lambda \in
2\mathbb{N}$ for every $\lambda \vdash n$. -/
theorem even_nilpOrbitDim {n : ℕ} (p : Nat.Partition n) : Even (nilpOrbitDim p) := by
  have := nilpCentralizerDim_mod_two p; have := nilpCentralizerDim_le_sq p
  have : n ^ 2 % 2 = n % 2 := by
    rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  rw [Nat.even_iff, nilpOrbitDim]; omega
theorem two_mul_nilpOrbitHalfDim {n : ℕ} (p : Nat.Partition n) :
    2 * nilpOrbitHalfDim p = nilpOrbitDim p := by
  obtain ⟨k, hk⟩ := even_nilpOrbitDim p; rw [nilpOrbitHalfDim, hk]; omega
theorem nilpOrbitDim_le_regular {n : ℕ} (p : Nat.Partition n) : nilpOrbitDim p ≤ n * (n - 1) := by
  have := le_nilpCentralizerDim p
  rw [nilpOrbitDim, show n * (n - 1) = n ^ 2 - n by rw [sq, Nat.mul_sub_left_distrib, mul_one]]
  omega
theorem two_mul_nilpOrbitCodimHalf {n : ℕ} (p : Nat.Partition n) :
    2 * nilpOrbitCodimHalf p = n * (n - 1) - nilpOrbitDim p := by
  have hev : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
  obtain ⟨a, ha⟩ := hev; obtain ⟨b, hb⟩ := even_nilpOrbitDim p
  have := nilpOrbitDim_le_regular p; rw [nilpOrbitCodimHalf, ha, hb]; omega
theorem nilpOrbitHalfDim_add_codimHalf {n : ℕ} (p : Nat.Partition n) :
    nilpOrbitHalfDim p + nilpOrbitCodimHalf p = n * (n - 1) / 2 := by
  have := two_mul_nilpOrbitHalfDim p; have := two_mul_nilpOrbitCodimHalf p
  have := nilpOrbitDim_le_regular p; omega
/-- **Strict Gerstenhaber--Hesselink Dimension Monotonicity** and **Codimension-2 Gap**. -/
theorem nilpOrbitDim_add_two_le_of_dominance_ne {n : ℕ} {p q : Nat.Partition n}
    (hdom : nilpDominanceLE p q) (hne : p ≠ q) : nilpOrbitDim p + 2 ≤ nilpOrbitDim q := by
  have := nilpCentralizerDim_add_two_le_of_dominance_ne hdom hne
  have := nilpCentralizerDim_le_sq p; have := nilpCentralizerDim_le_sq q
  rw [nilpOrbitDim, nilpOrbitDim]; omega
theorem nilpOrbitDim_mono_of_dominance {n : ℕ} {p q : Nat.Partition n}
    (hdom : nilpDominanceLE p q) : nilpOrbitDim p ≤ nilpOrbitDim q := by
  by_cases h : p = q
  · rw [h]
  · have := nilpOrbitDim_add_two_le_of_dominance_ne hdom h; omega
theorem nilpOrbitDim_add_two_le_regular_of_ne {n : ℕ} {p : Nat.Partition n}
    (hne : p ≠ nilpOrbitRegular n) : nilpOrbitDim p + 2 ≤ n * (n - 1) := by
  simpa [nilpOrbitDim_regular] using
    nilpOrbitDim_add_two_le_of_dominance_ne (nilpDominanceLE_le_regular p) hne
theorem nilpOrbitDim_lt_regular_of_ne {n : ℕ} {p : Nat.Partition n}
    (hne : p ≠ nilpOrbitRegular n) : nilpOrbitDim p < n * (n - 1) := by
  have := nilpOrbitDim_add_two_le_regular_of_ne hne; omega
theorem one_le_nilpOrbitCodimHalf_of_ne {n : ℕ} {p : Nat.Partition n}
    (hne : p ≠ nilpOrbitRegular n) : 1 ≤ nilpOrbitCodimHalf p := by
  have := nilpOrbitDim_add_two_le_regular_of_ne hne; have := two_mul_nilpOrbitCodimHalf p; omega
theorem nilpOrbitDim_eq_zero_iff {n : ℕ} (p : Nat.Partition n) :
    nilpOrbitDim p = 0 ↔ p = nilpOrbitZero n :=
  ⟨fun h => by_contra fun hne => by
    have := nilpOrbitDim_add_two_le_of_dominance_ne (nilpDominanceLE_zero_le p) (Ne.symm hne)
    rw [nilpOrbitDim_zero] at this; omega, fun h => by rw [h, nilpOrbitDim_zero]⟩
theorem nilpOrbitDim_eq_regular_iff {n : ℕ} (p : Nat.Partition n) :
    nilpOrbitDim p = n * (n - 1) ↔ p = nilpOrbitRegular n :=
  ⟨fun h => by_contra fun hne => by have := nilpOrbitDim_lt_regular_of_ne hne; omega,
    fun h => by rw [h, nilpOrbitDim_regular]⟩

end NilpotentOrbits

/-! ### Section 2: Twisted Shalika Germ Expansions and Scaling Homogeneity -/

section TwistedShalikaGerms

variable {R H ΓG : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Linear Shalika germ expansion $\sum_{\lambda \vdash n} \Gamma_\lambda \cdot \mu_\lambda$. -/
def shalikaGermExpansion {n : ℕ} (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) : H →ₗ[R] R := ∑ p : Nat.Partition n, Γ p • μ p
theorem shalikaGermExpansion_apply {n : ℕ} (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) (f : H) :
    shalikaGermExpansion Γ μ f = ∑ p : Nat.Partition n, Γ p * μ p f := by
  simp [shalikaGermExpansion, LinearMap.sum_apply]
@[simp] theorem shalikaGermExpansion_zero {n : ℕ} (μ : Nat.Partition n → (H →ₗ[R] R)) :
    shalikaGermExpansion (0 : Nat.Partition n → R) μ = 0 := by
  ext f; simp [shalikaGermExpansion_apply]
theorem shalikaGermExpansion_add {n : ℕ} (Γ₁ Γ₂ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) :
    shalikaGermExpansion (Γ₁ + Γ₂) μ = shalikaGermExpansion Γ₁ μ + shalikaGermExpansion Γ₂ μ := by
  ext f; simp only [shalikaGermExpansion_apply, LinearMap.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
theorem shalikaGermExpansion_smul {n : ℕ} (c : R) (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) :
    shalikaGermExpansion (c • Γ) μ = c • shalikaGermExpansion Γ μ := by
  ext f; simp only [shalikaGermExpansion_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
/-- Twisted Shalika germ expansion predicate: $O_\gamma^\theta = \sum_{\lambda \vdash n}
\Gamma_\lambda^\theta(\gamma)\, \mu_\lambda^\theta$. -/
def IsTwistedGermExpansion {n : ℕ} (O : ΓG → (H →ₗ[R] R))
    (Γ : ΓG → Nat.Partition n → R) (μ : Nat.Partition n → (H →ₗ[R] R)) : Prop :=
  ∀ γ : ΓG, O γ = shalikaGermExpansion (Γ γ) μ
theorem isTwistedGermExpansion_apply {n : ℕ} {O : ΓG → (H →ₗ[R] R)}
    {Γ : ΓG → Nat.Partition n → R} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hO : IsTwistedGermExpansion O Γ μ) (γ : ΓG) (f : H) :
    O γ f = ∑ p : Nat.Partition n, Γ γ p * μ p f := by rw [hO γ, shalikaGermExpansion_apply]
theorem theta_invariant_of_twistedGermExpansion {n : ℕ} {θ : H →ₗ[R] H}
    {O : ΓG → (H →ₗ[R] R)} {Γ : ΓG → Nat.Partition n → R} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hθ : ∀ (p : Nat.Partition n) (f : H), μ p (θ f) = μ p f)
    (hO : IsTwistedGermExpansion O Γ μ) (γ : ΓG) (f : H) : O γ (θ f) = O γ f := by
  rw [isTwistedGermExpansion_apply hO, isTwistedGermExpansion_apply hO]
  exact Finset.sum_congr rfl fun p _ => by rw [hθ p f]
/-- **Uniqueness of Shalika Germs** and **Twisted-Conjugacy Invariance** under linear independence
of $\{\mu_\lambda\}$. -/
theorem shalikaGerm_unique_of_linearIndependent {n : ℕ} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hli : LinearIndependent R μ) {Γ₁ Γ₂ : Nat.Partition n → R}
    (heq : shalikaGermExpansion Γ₁ μ = shalikaGermExpansion Γ₂ μ) :
    ∀ p : Nat.Partition n, Γ₁ p = Γ₂ p := by
  have hzero : ∑ p : Nat.Partition n, (Γ₁ p - Γ₂ p) • μ p = 0 := by
    ext f; simp [sub_mul, Finset.sum_sub_distrib, ← shalikaGermExpansion_apply, heq]
  exact fun p => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hzero p)
theorem twistedGermExpansion_unique_of_linearIndependent {n : ℕ} {O : ΓG → (H →ₗ[R] R)}
    {μ : Nat.Partition n → (H →ₗ[R] R)} (hli : LinearIndependent R μ)
    {Γ₁ Γ₂ : ΓG → Nat.Partition n → R}
    (h₁ : IsTwistedGermExpansion O Γ₁ μ) (h₂ : IsTwistedGermExpansion O Γ₂ μ) : Γ₁ = Γ₂ :=
  funext fun γ => funext <| shalikaGerm_unique_of_linearIndependent hli ((h₁ γ).symm.trans (h₂ γ))
theorem shalikaGerm_twistedConj_invariant {n m : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (J : GL (Fin m) E) {O : GL (Fin m) E → (H →ₗ[R] R)}
    {Γ : GL (Fin m) E → Nat.Partition n → R} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hli : LinearIndependent R μ) (hO : IsTwistedGermExpansion O Γ μ)
    (hinv : ∀ h δ : GL (Fin m) E, O (twistedConj σ J h δ) = O δ)
    (h δ : GL (Fin m) E) (p : Nat.Partition n) : Γ (twistedConj σ J h δ) p = Γ δ p :=
  shalikaGerm_unique_of_linearIndependent hli (by rw [← hO, ← hO, hinv h δ]) p
/-- **Harish-Chandra--Shalika Scaling Homogeneity**: $\mu_\lambda(f_t) =
a^{\dim \mathcal{O}_\lambda / 2} \mu_\lambda(f)$ and $O_{t^2 \gamma}(f_t) = O_\gamma(f)$ force
$\Gamma_\lambda(t^2 \gamma) = a^{-\dim \mathcal{O}_\lambda / 2} \Gamma_\lambda(\gamma)$. -/
theorem shalikaGerm_scaling_homogeneity {n : ℕ} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hli : LinearIndependent R μ) (scaleTest : H →ₗ[R] H) (a : Rˣ)
    {Γ_scaled Γ : Nat.Partition n → R}
    (hμ : ∀ (p : Nat.Partition n) (f : H),
      μ p (scaleTest f) = (a : R) ^ nilpOrbitHalfDim p * μ p f)
    (hO : ∀ f : H, shalikaGermExpansion Γ_scaled μ (scaleTest f) = shalikaGermExpansion Γ μ f)
    (p : Nat.Partition n) : Γ_scaled p = ((a⁻¹ : Rˣ) : R) ^ nilpOrbitHalfDim p * Γ p := by
  have heq : shalikaGermExpansion (fun q => Γ_scaled q * (a : R) ^ nilpOrbitHalfDim q) μ =
      shalikaGermExpansion Γ μ := by
    ext f; rw [shalikaGermExpansion_apply, ← hO f, shalikaGermExpansion_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [hμ q f, mul_assoc]
  have hmul := shalikaGerm_unique_of_linearIndependent hli heq p
  have hu : (a : R) ^ nilpOrbitHalfDim p * ((a⁻¹ : Rˣ) : R) ^ nilpOrbitHalfDim p = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [← mul_one (Γ_scaled p), ← hu, ← mul_assoc, hmul, mul_comm]
theorem shalikaGerm_scaling_zero_and_regular {n : ℕ} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hli : LinearIndependent R μ) (scaleTest : H →ₗ[R] H) (a : Rˣ)
    {Γ_scaled Γ : Nat.Partition n → R}
    (hμ : ∀ (p : Nat.Partition n) (f : H),
      μ p (scaleTest f) = (a : R) ^ nilpOrbitHalfDim p * μ p f)
    (hO : ∀ f : H, shalikaGermExpansion Γ_scaled μ (scaleTest f) = shalikaGermExpansion Γ μ f) :
    Γ_scaled (nilpOrbitZero n) = Γ (nilpOrbitZero n) ∧
      Γ_scaled (nilpOrbitRegular n) =
        ((a⁻¹ : Rˣ) : R) ^ (n * (n - 1) / 2) * Γ (nilpOrbitRegular n) :=
  ⟨by simpa using shalikaGerm_scaling_homogeneity hli scaleTest a hμ hO (nilpOrbitZero n),
   by simpa using shalikaGerm_scaling_homogeneity hli scaleTest a hμ hO (nilpOrbitRegular n)⟩
/-- Weyl-discriminant-normalized Shalika germ $\widetilde{\Gamma}_\lambda(\gamma) =
|D(\gamma)|^{1/2} \Gamma_\lambda(\gamma)$ and its scaling homogeneity. -/
def normalizedShalikaGerm {n : ℕ} (weylDiscSqrt : R) (Γ : Nat.Partition n → R) :
    Nat.Partition n → R := fun p => weylDiscSqrt * Γ p
theorem normalizedShalikaGerm_scaling_homogeneity {n : ℕ} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hli : LinearIndependent R μ) (scaleTest : H →ₗ[R] H) (a : Rˣ)
    {weylDiscSqrt : R} {Γ_scaled Γ : Nat.Partition n → R}
    (hμ : ∀ (p : Nat.Partition n) (f : H),
      μ p (scaleTest f) = (a : R) ^ nilpOrbitHalfDim p * μ p f)
    (hO : ∀ f : H, shalikaGermExpansion Γ_scaled μ (scaleTest f) = shalikaGermExpansion Γ μ f)
    (p : Nat.Partition n) :
    normalizedShalikaGerm ((a : R) ^ (n * (n - 1) / 2) * weylDiscSqrt) Γ_scaled p =
      (a : R) ^ nilpOrbitCodimHalf p * normalizedShalikaGerm weylDiscSqrt Γ p := by
  rw [normalizedShalikaGerm, normalizedShalikaGerm,
    shalikaGerm_scaling_homogeneity hli scaleTest a hμ hO p]
  have hs : (a : R) ^ (n * (n - 1) / 2) * ((a⁻¹ : Rˣ) : R) ^ nilpOrbitHalfDim p =
      (a : R) ^ nilpOrbitCodimHalf p := by
    rw [← nilpOrbitHalfDim_add_codimHalf p, pow_add, mul_comm ((a : R) ^ nilpOrbitHalfDim p),
      mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [← hs]; ring
theorem normalizedShalikaGerm_regular_scale_invariant {n : ℕ} {μ : Nat.Partition n → (H →ₗ[R] R)}
    (hli : LinearIndependent R μ) (scaleTest : H →ₗ[R] H) (a : Rˣ)
    {weylDiscSqrt : R} {Γ_scaled Γ : Nat.Partition n → R}
    (hμ : ∀ (p : Nat.Partition n) (f : H),
      μ p (scaleTest f) = (a : R) ^ nilpOrbitHalfDim p * μ p f)
    (hO : ∀ f : H, shalikaGermExpansion Γ_scaled μ (scaleTest f) = shalikaGermExpansion Γ μ f) :
    normalizedShalikaGerm ((a : R) ^ (n * (n - 1) / 2) * weylDiscSqrt) Γ_scaled
        (nilpOrbitRegular n) = normalizedShalikaGerm weylDiscSqrt Γ (nilpOrbitRegular n) ∧
      normalizedShalikaGerm ((a : R) ^ (n * (n - 1) / 2) * weylDiscSqrt) Γ_scaled
          (nilpOrbitZero n) =
        (a : R) ^ (n * (n - 1) / 2) * normalizedShalikaGerm weylDiscSqrt Γ (nilpOrbitZero n) :=
  ⟨by simpa using normalizedShalikaGerm_scaling_homogeneity hli scaleTest a hμ hO
        (weylDiscSqrt := weylDiscSqrt) (nilpOrbitRegular n),
   by simpa using normalizedShalikaGerm_scaling_homogeneity hli scaleTest a hμ hO
        (weylDiscSqrt := weylDiscSqrt) (nilpOrbitZero n)⟩
theorem shalikaGermExpansion_eq_sum_of_vanish {n : ℕ} (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) (f : H) (S : Finset (Nat.Partition n))
    (hvan : ∀ p : Nat.Partition n, p ∉ S → μ p f = 0) :
    shalikaGermExpansion Γ μ f = ∑ p ∈ S, Γ p * μ p f := by
  rw [shalikaGermExpansion_apply]
  exact (Finset.sum_subset (Finset.subset_univ S) fun p _ hp => by rw [hvan p hp, mul_zero]).symm
/-- **Regular/Zero Isolation** and **Rogawski Regular-Vanishing Criterion**. -/
theorem shalikaGermExpansion_regular_isolate {n : ℕ} (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) (f : H) (hreg : μ (nilpOrbitRegular n) f = 1)
    (hvan : ∀ p : Nat.Partition n, p ≠ nilpOrbitRegular n → μ p f = 0) :
    shalikaGermExpansion Γ μ f = Γ (nilpOrbitRegular n) := by
  rw [shalikaGermExpansion_eq_sum_of_vanish Γ μ f {nilpOrbitRegular n}
    (fun p hp => hvan p (by simpa using hp))]; simp [hreg]
theorem shalikaGermExpansion_zero_isolate {n : ℕ} (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) (f : H)
    (hvan : ∀ p : Nat.Partition n, p ≠ nilpOrbitZero n → μ p f = 0) :
    shalikaGermExpansion Γ μ f = Γ (nilpOrbitZero n) * μ (nilpOrbitZero n) f := by
  rw [shalikaGermExpansion_eq_sum_of_vanish Γ μ f {nilpOrbitZero n}
    (fun p hp => hvan p (by simpa using hp))]; simp
theorem shalikaGermExpansion_of_regular_vanish {n : ℕ} (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (H →ₗ[R] R)) (f : H) (hreg : μ (nilpOrbitRegular n) f = 0) :
    shalikaGermExpansion Γ μ f = ∑ p ∈ Finset.univ.erase (nilpOrbitRegular n), Γ p * μ p f := by
  rw [shalikaGermExpansion_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (nilpOrbitRegular n)), hreg, mul_zero,
    zero_add]
theorem shalikaGermExpansion_zero_subregular_isolate {n : ℕ} (hn : 3 ≤ n)
    (Γ : Nat.Partition n → R) (μ : Nat.Partition n → (H →ₗ[R] R)) (f : H)
    (hvan : ∀ p : Nat.Partition n, p ≠ nilpOrbitZero n →
      p ≠ nilpOrbitSubregular (by omega : 2 ≤ n) → μ p f = 0) :
    shalikaGermExpansion Γ μ f = Γ (nilpOrbitZero n) * μ (nilpOrbitZero n) f +
      Γ (nilpOrbitSubregular (by omega : 2 ≤ n)) *
        μ (nilpOrbitSubregular (by omega : 2 ≤ n)) f := by
  have hne : nilpOrbitZero n ≠ nilpOrbitSubregular (by omega : 2 ≤ n) := fun heq => by
    have := congrArg nilpOrbitDim heq
    rw [nilpOrbitDim_zero, (nilpOrbitDim_subregular (by omega : 2 ≤ n)).2] at this
    have := Nat.mul_pos (show 0 < n - 2 by omega) (show 0 < n + 1 by omega); omega
  rw [shalikaGermExpansion_eq_sum_of_vanish Γ μ f
    {nilpOrbitZero n, nilpOrbitSubregular (by omega : 2 ≤ n)} (fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp; exact hvan p hp.1 hp.2),
    Finset.sum_pair hne]

end TwistedShalikaGerms

/-! ### Section 3: Harish-Chandra--Howe Local Character Expansions and Generic Whittaker Rigidity -/

section LocalCharacterExpansions

variable {R X Pkt : Type*} [CommRing R]

/-- Harish-Chandra--Howe local character expansion
$\Theta_\pi(x) = \sum_{\lambda \vdash n} c_\lambda(\pi)\, \widehat{\mu}_\lambda(x)$. -/
def localCharExp {n : ℕ} (c : Nat.Partition n → R)
    (μHat : Nat.Partition n → X → R) (x : X) : R := ∑ p : Nat.Partition n, c p * μHat p x
/-- Predicate asserting that $\Theta$ admits local character expansion `(c, μHat)`. -/
def IsLocalCharExp {n : ℕ} (Θ : X → R) (c : Nat.Partition n → R)
    (μHat : Nat.Partition n → X → R) : Prop := ∀ x : X, Θ x = localCharExp c μHat x
/-- **Uniqueness of Local Character Expansion Coefficients**. -/
theorem localCharExp_coeff_unique_of_linearIndependent {n : ℕ}
    {μHat : Nat.Partition n → X → R} (hli : LinearIndependent R μHat)
    {c₁ c₂ : Nat.Partition n → R} (heq : localCharExp c₁ μHat = localCharExp c₂ μHat) :
    ∀ p : Nat.Partition n, c₁ p = c₂ p := by
  have hzero : ∑ p : Nat.Partition n, (c₁ p - c₂ p) • μHat p = 0 := by
    funext x; have hx := congrFun heq x; simp only [localCharExp] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hx
  exact fun p => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hzero p)
theorem isLocalCharExp_unique_of_linearIndependent {n : ℕ} {Θ : X → R}
    {μHat : Nat.Partition n → X → R} (hli : LinearIndependent R μHat)
    {c₁ c₂ : Nat.Partition n → R}
    (h₁ : IsLocalCharExp Θ c₁ μHat) (h₂ : IsLocalCharExp Θ c₂ μHat) : c₁ = c₂ :=
  funext <| localCharExp_coeff_unique_of_linearIndependent hli
    (funext fun x => (h₁ x).symm.trans (h₂ x))
/-- Signed $L$-packet linear combination $\Theta_\Pi(x) = \sum_{\pi \in S} \langle s, \pi \rangle
\Theta_\pi(x)$. -/
def localCharPacketSum (S : Finset Pkt) (sgn : Pkt → R) (Θ : Pkt → X → R) (x : X) : R :=
  ∑ π ∈ S, sgn π * Θ π x
/-- Induced local character expansion coefficients $\sum_{\pi \in S} \langle s, \pi \rangle
c_\lambda(\pi)$ of a signed $L$-packet. -/
def localCharPacketCoeff {n : ℕ} (S : Finset Pkt) (sgn : Pkt → R)
    (c : Pkt → Nat.Partition n → R) (p : Nat.Partition n) : R := ∑ π ∈ S, sgn π * c π p
/-- Normalized Whittaker genericity predicate $c_{(n)}(\pi) = 1$. -/
def IsNormalizedGeneric {n : ℕ} (c : Nat.Partition n → R) : Prop := c (nilpOrbitRegular n) = 1
/-- **Endoscopic / Stable $L$-Packet Local Character Expansion** and **Unique Genericity Sign
Extraction**. -/
theorem isLocalCharExp_packetSum {n : ℕ} (S : Finset Pkt) (sgn : Pkt → R)
    (Θ : Pkt → X → R) (c : Pkt → Nat.Partition n → R) (μHat : Nat.Partition n → X → R)
    (hΘ : ∀ π ∈ S, IsLocalCharExp (Θ π) (c π) μHat) :
    IsLocalCharExp (localCharPacketSum S sgn Θ) (localCharPacketCoeff S sgn c) μHat := by
  intro x; rw [localCharPacketSum, localCharExp]
  calc ∑ π ∈ S, sgn π * Θ π x
      = ∑ π ∈ S, ∑ p : Nat.Partition n, sgn π * (c π p * μHat p x) :=
        Finset.sum_congr rfl fun π hπ => by rw [hΘ π hπ x, localCharExp, Finset.mul_sum]
    _ = _ := Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => by
          rw [localCharPacketCoeff, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem localCharPacketCoeff_regular_of_unique_generic {n : ℕ} (S : Finset Pkt) (sgn : Pkt → R)
    (c : Pkt → Nat.Partition n → R) {π₀ : Pkt} (hmem : π₀ ∈ S)
    (hgen : IsNormalizedGeneric (c π₀))
    (hothers : ∀ π ∈ S, π ≠ π₀ → c π (nilpOrbitRegular n) = 0) :
    localCharPacketCoeff S sgn c (nilpOrbitRegular n) = sgn π₀ := by
  rw [localCharPacketCoeff, Finset.sum_eq_single π₀
    (fun π hπ hne => by rw [hothers π hπ hne, mul_zero]) (fun h => absurd hmem h), hgen, mul_one]
theorem localCharPacketCoeff_regular_of_none_generic {n : ℕ} (S : Finset Pkt) (sgn : Pkt → R)
    (c : Pkt → Nat.Partition n → R) (hnone : ∀ π ∈ S, c π (nilpOrbitRegular n) = 0) :
    localCharPacketCoeff S sgn c (nilpOrbitRegular n) = 0 :=
  Finset.sum_eq_zero fun π hπ => by rw [hnone π hπ, mul_zero]

/-- **Algebraic Scaling Normalization Identity** over any field $K$. -/
theorem localCharExp_scaled_isolation {n : ℕ} {K : Type*} [Field K]
    (c μHat : Nat.Partition n → K) {t : K} (ht : t ≠ 0) :
    t ^ nilpOrbitHalfDim (nilpOrbitRegular n) *
        (∑ p : Nat.Partition n, c p * (t ^ nilpOrbitHalfDim p)⁻¹ * μHat p) =
      c (nilpOrbitRegular n) * μHat (nilpOrbitRegular n) +
        ∑ p ∈ Finset.univ.erase (nilpOrbitRegular n),
          c p * t ^ nilpOrbitCodimHalf p * μHat p := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun p _ => show
      t ^ nilpOrbitHalfDim (nilpOrbitRegular n) * (c p * (t ^ nilpOrbitHalfDim p)⁻¹ * μHat p) =
        c p * t ^ nilpOrbitCodimHalf p * μHat p by
    have hp : t ^ nilpOrbitHalfDim (nilpOrbitRegular n) * (t ^ nilpOrbitHalfDim p)⁻¹ =
        t ^ nilpOrbitCodimHalf p := by
      rw [nilpOrbitHalfDim_regular, ← nilpOrbitHalfDim_add_codimHalf p, pow_add,
        mul_comm (t ^ nilpOrbitHalfDim p), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
    rw [← hp]; ring,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (nilpOrbitRegular n)),
    nilpOrbitCodimHalf_regular, pow_zero, mul_one]

private lemma tendsto_finset_sum_zero_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {l : Filter ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun t => ∑ i ∈ s, f i t) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]; rw [← zero_add (0 : ℂ)]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Harish-Chandra--Howe--Rodier Asymptotic Whittaker Extraction**: as $t \to 0$ ($t \neq 0$),
$t^{n(n-1)/2} \Theta_\pi(t^2 X) \to c_{(n)}(\pi)\, \widehat{\mu}_{(n)}(X)$. -/
theorem localCharExp_regular_asymptotic_tendsto {n : ℕ} (c μHat : Nat.Partition n → ℂ) :
    Filter.Tendsto
      (fun t : ℝ => (t : ℂ) ^ nilpOrbitHalfDim (nilpOrbitRegular n) *
        ∑ p : Nat.Partition n, c p * ((t : ℂ) ^ nilpOrbitHalfDim p)⁻¹ * μHat p)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (c (nilpOrbitRegular n) * μHat (nilpOrbitRegular n))) := by
  have hsum : Filter.Tendsto (fun t : ℝ => ∑ p ∈ Finset.univ.erase (nilpOrbitRegular n),
      c p * (t : ℂ) ^ nilpOrbitCodimHalf p * μHat p) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
    tendsto_finset_sum_zero_complex _ fun p hp => by
      have hc0 : nilpOrbitCodimHalf p ≠ 0 := by
        have := one_le_nilpOrbitCodimHalf_of_ne (Finset.mem_erase.mp hp).1; omega
      have hc : Continuous (fun t : ℝ => (t : ℂ) ^ nilpOrbitCodimHalf p) :=
        Complex.continuous_ofReal.pow _
      have hpow : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ nilpOrbitCodimHalf p)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        simpa [zero_pow hc0] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
  have hpoly : Filter.Tendsto (fun t : ℝ => c (nilpOrbitRegular n) * μHat (nilpOrbitRegular n) +
      ∑ p ∈ Finset.univ.erase (nilpOrbitRegular n),
        c p * (t : ℂ) ^ nilpOrbitCodimHalf p * μHat p) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (c (nilpOrbitRegular n) * μHat (nilpOrbitRegular n))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := c (nilpOrbitRegular n) * μHat (nilpOrbitRegular n))).add hsum
  refine hpoly.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (localCharExp_scaled_isolation c μHat
    (Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht))).symm

theorem localCharExp_whittaker_coeff_tendsto {n : ℕ}
    (c μHat : Nat.Partition n → ℂ) (hμ : μHat (nilpOrbitRegular n) ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ => ((t : ℂ) ^ nilpOrbitHalfDim (nilpOrbitRegular n) *
        ∑ p : Nat.Partition n, c p * ((t : ℂ) ^ nilpOrbitHalfDim p)⁻¹ * μHat p) /
          μHat (nilpOrbitRegular n))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (c (nilpOrbitRegular n))) := by
  simpa [mul_div_cancel_right₀ _ hμ] using
    (localCharExp_regular_asymptotic_tendsto c μHat).div_const (μHat (nilpOrbitRegular n))

/-- **Asymptotic Endoscopic Sign Extraction for Uniquely Generic $L$-Packets**. -/
theorem localCharPacketSum_regular_asymptotic_tendsto {n : ℕ} (S : Finset Pkt)
    (sgn : Pkt → ℂ) (c : Pkt → Nat.Partition n → ℂ) (μHat : Nat.Partition n → ℂ)
    {π₀ : Pkt} (hmem : π₀ ∈ S) (hgen : IsNormalizedGeneric (c π₀))
    (hothers : ∀ π ∈ S, π ≠ π₀ → c π (nilpOrbitRegular n) = 0)
    (hμ : μHat (nilpOrbitRegular n) ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ => ((t : ℂ) ^ nilpOrbitHalfDim (nilpOrbitRegular n) *
        ∑ π ∈ S, sgn π *
          (∑ p : Nat.Partition n, c π p * ((t : ℂ) ^ nilpOrbitHalfDim p)⁻¹ * μHat p)) /
          μHat (nilpOrbitRegular n))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (sgn π₀)) := by
  have hlim := localCharExp_whittaker_coeff_tendsto (localCharPacketCoeff S sgn c) μHat hμ
  rw [localCharPacketCoeff_regular_of_unique_generic S sgn c hmem hgen hothers] at hlim
  refine hlim.congr fun t => ?_; congr 2
  calc ∑ p : Nat.Partition n,
          localCharPacketCoeff S sgn c p * ((t : ℂ) ^ nilpOrbitHalfDim p)⁻¹ * μHat p
      = ∑ p : Nat.Partition n, ∑ π ∈ S,
          sgn π * (c π p * ((t : ℂ) ^ nilpOrbitHalfDim p)⁻¹ * μHat p) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [localCharPacketCoeff, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm)

end LocalCharacterExpansions

/-! ### Section 4: Twisted-to-Unitary Endoscopic Germ Transfer and Kottwitz Zero-Germ Rescaling -/

section EndoscopicGermTransfer

variable {R TGt TH Γt ΓH : Type*} [CommRing R]
variable [AddCommGroup TGt] [Module R TGt] [AddCommGroup TH] [Module R TH]

private lemma germTransfer_bilinear_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → R) (b : κ → R) (u : ι → R) (v : κ → R) (T : ι → κ → R) (Δ : R)
    (h1 : ∀ i, a i = ∑ j, T i j * b j) (h2 : ∀ j, Δ * v j = ∑ i, T i j * u i) :
    ∑ i, a i * u i = Δ * ∑ j, b j * v j := by
  rw [Finset.mul_sum]
  calc ∑ i, a i * u i = ∑ i, ∑ j, T i j * b j * u i :=
        Finset.sum_congr rfl fun i _ => by rw [h1 i, Finset.sum_mul]
    _ = ∑ j, b j * ∑ i, T i j * u i :=
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, Δ * (b j * v j) := Finset.sum_congr rfl fun j _ => by rw [← h2 j]; ring

/-- **Pointwise Endoscopic Germ Transfer Criterion** (Langlands--Shelstad--Kottwitz). -/
theorem twistedGermTransfer_pointwise {n m : ℕ}
    (Γt_val : Nat.Partition n → R) (ΓH_val : Nat.Partition m → R)
    (μt : Nat.Partition n → (TGt →ₗ[R] R)) (μH : Nat.Partition m → (TH →ₗ[R] R))
    (T : Nat.Partition n → Nat.Partition m → R) (Δ : R) (fTilde : TGt) (fH : TH)
    (hgerm : ∀ p : Nat.Partition n, Γt_val p = ∑ q : Nat.Partition m, T p q * ΓH_val q)
    (hnilp : ∀ q : Nat.Partition m, Δ * μH q fH = ∑ p : Nat.Partition n, T p q * μt p fTilde) :
    shalikaGermExpansion Γt_val μt fTilde = Δ * shalikaGermExpansion ΓH_val μH fH := by
  rw [shalikaGermExpansion_apply, shalikaGermExpansion_apply]
  exact germTransfer_bilinear_exchange Γt_val ΓH_val (fun p => μt p fTilde) (fun q => μH q fH)
    T Δ hgerm hnilp

/-- **Germ-Region Transfer Matching on `SmoothOrbitalTransfer.transferredOrbitalIntegral`**. -/
theorem transferredOrbitalIntegral_eq_of_germTransfer {n m : ℕ}
    {Δ : ΓH → Γt →₀ R} {TO : Γt → (TGt →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)}
    {Γt_germ : Γt → Nat.Partition n → R} {ΓH_germ : ΓH → Nat.Partition m → R}
    {μt : Nat.Partition n → (TGt →ₗ[R] R)} {μH : Nat.Partition m → (TH →ₗ[R] R)}
    (hTO : IsTwistedGermExpansion TO Γt_germ μt) (hSO : IsTwistedGermExpansion SO ΓH_germ μH)
    (M : Nat.Partition n → Nat.Partition m → R) (γH : ΓH) (fTilde : TGt) (fH : TH)
    (hgerm : ∀ p : Nat.Partition n,
      (Δ γH).sum (fun δ c => c * Γt_germ δ p) = ∑ q : Nat.Partition m, M p q * ΓH_germ γH q)
    (hnilp : ∀ q : Nat.Partition m, μH q fH = ∑ p : Nat.Partition n, M p q * μt p fTilde) :
    SO γH fH = transferredOrbitalIntegral Δ TO γH fTilde := by
  rw [transferredOrbitalIntegral_apply, isTwistedGermExpansion_apply hSO]
  have htr : (Δ γH).sum (fun δ c => c * TO δ fTilde) =
      shalikaGermExpansion (fun p => (Δ γH).sum fun δ c => c * Γt_germ δ p) μt fTilde := by
    rw [shalikaGermExpansion_apply, Finsupp.sum]
    calc ∑ δ ∈ (Δ γH).support, Δ γH δ * TO δ fTilde
        = ∑ δ ∈ (Δ γH).support, ∑ p : Nat.Partition n, Δ γH δ * (Γt_germ δ p * μt p fTilde) :=
          Finset.sum_congr rfl fun δ _ => by rw [isTwistedGermExpansion_apply hTO, Finset.mul_sum]
      _ = _ := Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => by
          rw [Finsupp.sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [htr, twistedGermTransfer_pointwise _ (ΓH_germ γH) μt μH M 1 fTilde fH hgerm
    (fun q => by rw [one_mul]; exact hnilp q), one_mul, shalikaGermExpansion_apply]
/-- Endoscopic product-group nilpotent orbit dimension for $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$
and product-group germ transfer identity. -/
def nilpOrbitProdDim {n₁ n₂ : ℕ} (p : Nat.Partition n₁ × Nat.Partition n₂) : ℕ :=
  nilpOrbitDim p.1 + nilpOrbitDim p.2
theorem endoscopicProdGermTransfer_pointwise {n n₁ n₂ : ℕ}
    (ΓG_val : Nat.Partition n → R) (ΓH_val : Nat.Partition n₁ × Nat.Partition n₂ → R)
    (μG : Nat.Partition n → (TGt →ₗ[R] R))
    (μH : Nat.Partition n₁ × Nat.Partition n₂ → (TH →ₗ[R] R))
    (T : Nat.Partition n → Nat.Partition n₁ × Nat.Partition n₂ → R) (Δ : R) (f : TGt) (fH : TH)
    (hgerm : ∀ p : Nat.Partition n,
      ΓG_val p = ∑ q : Nat.Partition n₁ × Nat.Partition n₂, T p q * ΓH_val q)
    (hnilp : ∀ q : Nat.Partition n₁ × Nat.Partition n₂,
      Δ * μH q fH = ∑ p : Nat.Partition n, T p q * μG p f) :
    shalikaGermExpansion ΓG_val μG f =
      Δ * ∑ q : Nat.Partition n₁ × Nat.Partition n₂, ΓH_val q * μH q fH := by
  rw [shalikaGermExpansion_apply]
  exact germTransfer_bilinear_exchange ΓG_val ΓH_val (fun p => μG p f) (fun q => μH q fH)
    T Δ hgerm hnilp
/-- Compatibility of Shalika germ expansions with `TwistedTransferFactor.signedBaseChangeFactor`. -/
theorem signedBaseChangeFactor_shalikaGermExpansion {n m : ℕ} {E V : Type*}
    [CommRing E] [AddCommGroup V] [Module ℂ V] (χ : Eˣ →* ℂˣ)
    (Γ : GL (Fin m) E → Nat.Partition n → ℂ) (μ : Nat.Partition n → (V →ₗ[ℂ] ℂ))
    (δ : GL (Fin m) E) (f : V) :
    shalikaGermExpansion (fun p => signedBaseChangeFactor 1 χ (fun g => Γ g p) δ) μ f =
        shalikaGermExpansion (Γ δ) μ f ∧
      shalikaGermExpansion (fun p => signedBaseChangeFactor (-1) χ (fun g => Γ g p) δ) μ f =
        (χ (Matrix.GeneralLinearGroup.det δ) : ℂ) * shalikaGermExpansion (Γ δ) μ f :=
  ⟨by rw [shalikaGermExpansion_apply, shalikaGermExpansion_apply]; exact Finset.sum_congr rfl
        fun p _ => by rw [(signedBaseChangeFactor_one_and_neg_one χ (fun g => Γ g p) δ).1],
   by rw [shalikaGermExpansion_apply, shalikaGermExpansion_apply, Finset.mul_sum]; exact
        Finset.sum_congr rfl fun p _ => by
          rw [(signedBaseChangeFactor_one_and_neg_one χ (fun g => Γ g p) δ).2, mul_assoc]⟩

/-! #### Kottwitz Sign Rescaling on Zero Germs and Inner-Form Matching -/

/-- Rescaling the zero-orbit Shalika germ $\Gamma_{(1^n)}$ by a local Kottwitz sign
$e \in \mathbb{Z}^\times$ via `KottwitzSignProduct.kottwitzRescale` (Kottwitz 1988; Rogawski 1990).
-/
def nilpZeroGermRescale {n : ℕ} (e : ℤˣ) (Γ : Nat.Partition n → R) : Nat.Partition n → R :=
  fun p => if p = nilpOrbitZero n then kottwitzRescale e (Γ p) else Γ p
@[simp] theorem nilpZeroGermRescale_zero {n : ℕ} (e : ℤˣ) (Γ : Nat.Partition n → R) :
    nilpZeroGermRescale e Γ (nilpOrbitZero n) = kottwitzRescale e (Γ (nilpOrbitZero n)) := by
  simp [nilpZeroGermRescale]
@[simp] theorem nilpZeroGermRescale_self {n : ℕ} (e : ℤˣ) (Γ : Nat.Partition n → R) :
    nilpZeroGermRescale e (nilpZeroGermRescale e Γ) = Γ := by
  funext p; by_cases hp : p = nilpOrbitZero n <;>
    simp [nilpZeroGermRescale, kottwitzRescale_self, hp]
theorem nilpZeroGermRescale_definiteUnitary_odd {n : ℕ} (hn : Odd n) (Γ : Nat.Partition n → R) :
    nilpZeroGermRescale (kottwitzSignDefinite n) Γ = Γ := by
  funext p; by_cases hp : p = nilpOrbitZero n
  · subst hp; rw [nilpZeroGermRescale_zero, kottwitzSignDefinite_of_odd hn, kottwitzRescale_one]
  · simp [nilpZeroGermRescale, hp]
theorem nilpZeroGermRescale_definiteUnitary_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2)
    (Γ : Nat.Partition n → R) :
    nilpZeroGermRescale (kottwitzSignDefinite n) Γ (nilpOrbitZero n) = -Γ (nilpOrbitZero n) := by
  rw [nilpZeroGermRescale_zero, (kottwitzSignDefinite_eq_neg_one_iff n).mpr hn,
    kottwitzRescale_neg_one]
theorem shalikaGermExpansion_zeroRescale_of_zero_supported {n : ℕ} (e : ℤˣ)
    (Γ : Nat.Partition n → R) (μ : Nat.Partition n → (TGt →ₗ[R] R)) (f : TGt)
    (hvan : ∀ p : Nat.Partition n, p ≠ nilpOrbitZero n → μ p f = 0) :
    shalikaGermExpansion (nilpZeroGermRescale e Γ) μ f =
      kottwitzRescale e (shalikaGermExpansion Γ μ f) := by
  rw [shalikaGermExpansion_zero_isolate _ μ f hvan, shalikaGermExpansion_zero_isolate Γ μ f hvan,
    nilpZeroGermRescale_zero]
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [kottwitzRescale_one, kottwitzRescale_neg_one]

/-- Uniform inner-form Kottwitz-sign rescaling of a full Shalika germ vector. -/
def shalikaGermKottwitzRescale {n : ℕ} (e : ℤˣ) (Γ : Nat.Partition n → R) :
    Nat.Partition n → R := fun p => kottwitzRescale e (Γ p)
theorem shalikaGermExpansion_kottwitzRescale {n : ℕ} (e : ℤˣ) (Γ : Nat.Partition n → R)
    (μ : Nat.Partition n → (TGt →ₗ[R] R)) (f : TGt) :
    shalikaGermExpansion (shalikaGermKottwitzRescale e Γ) μ f =
      kottwitzRescale e (shalikaGermExpansion Γ μ f) := by
  rw [shalikaGermExpansion_apply, shalikaGermExpansion_apply]
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [shalikaGermKottwitzRescale, kottwitzRescale_one, kottwitzRescale_neg_one,
      Finset.sum_neg_distrib]
theorem transferredOrbitalIntegral_germ_kottwitzRescale {n : ℕ} (e : ℤˣ)
    (Δ : ΓH → Γt →₀ R) (TO : Γt → (TGt →ₗ[R] R)) (Γ : Γt → Nat.Partition n → R)
    (μ : Nat.Partition n → (TGt →ₗ[R] R)) (hTO : IsTwistedGermExpansion TO Γ μ)
    (γH : ΓH) (f : TGt) :
    transferredOrbitalIntegral (kottwitzRescaleTransferFactor e Δ) TO γH f =
      (Δ γH).sum fun δ c => c * shalikaGermExpansion (shalikaGermKottwitzRescale e (Γ δ)) μ f := by
  rw [transferredOrbitalIntegral_kottwitzRescale, transferredOrbitalIntegral_apply]
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [kottwitzRescale_one]; exact Finsupp.sum_congr fun δ _ => by
      rw [shalikaGermExpansion_kottwitzRescale, kottwitzRescale_one, hTO δ]
  · rw [kottwitzRescale_neg_one, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun δ _ => by
      rw [shalikaGermExpansion_kottwitzRescale, kottwitzRescale_neg_one, hTO δ, mul_neg]

/-- **Rogawski Rank-3 Definite Endoscopic Zero-Germ Sign Flip** (Rogawski 1990, Ch. 4--5). -/
theorem rogawski_u3_zeroGerm_definite_flip {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (Γ : Nat.Partition 3 → ℂ)
    (O : Fin 3 → (V →ₗ[ℂ] ℂ)) (SO : Fin 3 → (W →ₗ[ℂ] ℂ)) (f : V) (fH : W) :
    nilpZeroGermRescale (endoscopicDefiniteSignRatio 2 1) Γ (nilpOrbitZero 3) =
        -Γ (nilpOrbitZero 3) ∧
      (IsSmoothOrbitalTransfer u3RogawskiTransferFactorDef O SO f (-fH) ↔
        IsSmoothOrbitalTransfer u3RogawskiTransferFactorQS O SO f fH) := by
  have hflip := u3_rogawski_definite_signRatio_flip O SO f fH
  exact ⟨by rw [nilpZeroGermRescale_zero, hflip.2.1, kottwitzRescale_neg_one], hflip.2.2⟩

/-! #### Explicit Low-Rank Nilpotent Orbit Tables and Germ Expansions ($n = 1, 2, 3$) -/

private lemma partition_sort_props {n : ℕ} (p : Nat.Partition n) :
    (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) ∧
      (∀ x ∈ p.parts.sort (· ≥ ·), 1 ≤ x) ∧ (p.parts.sort (· ≥ ·)).sum = n :=
  ⟨Multiset.pairwise_sort p.parts (· ≥ ·),
    fun _ hx => p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx),
    by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩

/-- **Rank-1 Nilpotent Orbit Table**: unique nilpotent orbit $(1)$ of dimension $0$. -/
theorem nilpOrbit_rankOne_table (p : Nat.Partition 1) :
    p = nilpOrbitZero 1 ∧ nilpOrbitZero 1 = nilpOrbitRegular 1 ∧ nilpOrbitDim p = 0 :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, by
    rw [Subsingleton.elim p (nilpOrbitZero 1), nilpOrbitDim_zero]⟩
/-- **Rank-2 Nilpotent Orbit Classification** and **2-Term Expansion** (dims $0, 2$). -/
theorem nilpOrbit_rankTwo_classification (p : Nat.Partition 2) :
    p = nilpOrbitZero 2 ∨ p = nilpOrbitRegular 2 := by
  obtain ⟨hpw, hpos, hsum⟩ := partition_sort_props p
  generalize hl : p.parts.sort (· ≥ ·) = l at hpw hpos hsum
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; right
    exact partition_eq_of_sorted_list hl (nilpOrbitRegular_parts (by norm_num))
      (List.pairwise_singleton _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, add_zero] at hpos hsum
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    left; exact partition_eq_of_sort_eq (hl.trans (nilpOrbitZero_sort 2).symm)
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at hpos hsum; omega
theorem nilpOrbit_rankTwo_table (Γ : Nat.Partition 2 → R)
    (μ : Nat.Partition 2 → (TGt →ₗ[R] R)) (f : TGt) :
    nilpOrbitZero 2 ≠ nilpOrbitRegular 2 ∧ nilpOrbitDim (nilpOrbitZero 2) = 0 ∧
      nilpOrbitDim (nilpOrbitRegular 2) = 2 ∧
      shalikaGermExpansion Γ μ f = Γ (nilpOrbitZero 2) * μ (nilpOrbitZero 2) f +
        Γ (nilpOrbitRegular 2) * μ (nilpOrbitRegular 2) f ∧
      nilpZeroGermRescale (kottwitzSignDefinite 2) Γ (nilpOrbitZero 2) = -Γ (nilpOrbitZero 2) := by
  have hne : nilpOrbitZero 2 ≠ nilpOrbitRegular 2 := fun h => by
    have := congrArg nilpOrbitDim h; simp at this
  have hu : (Finset.univ : Finset (Nat.Partition 2)) = {nilpOrbitZero 2, nilpOrbitRegular 2} := by
    ext p; simpa using nilpOrbit_rankTwo_classification p
  exact ⟨hne, nilpOrbitDim_zero 2, by simp, by rw [shalikaGermExpansion_apply, hu,
    Finset.sum_pair hne], nilpZeroGermRescale_definiteUnitary_mod_four_eq_two (by norm_num) Γ⟩
/-- **Rank-3 Rogawski Nilpotent Orbit Classification** and **3-Term Expansion** (dims $0, 4, 6$). -/
theorem nilpOrbit_rankThree_classification (p : Nat.Partition 3) :
    p = nilpOrbitZero 3 ∨ p = nilpOrbitSubregular (by norm_num : 2 ≤ 3) ∨
      p = nilpOrbitRegular 3 := by
  obtain ⟨hpw, hpos, hsum⟩ := partition_sort_props p
  generalize hl : p.parts.sort (· ≥ ·) = l at hpw hpos hsum
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; right; right
    exact partition_eq_of_sorted_list hl (nilpOrbitRegular_parts (by norm_num))
      (List.pairwise_singleton _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, add_zero, List.pairwise_cons] at hpw hpos hsum
    obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by omega
    right; left; exact partition_eq_of_sorted_list hl
      (nilpOrbitSubregular_parts (by norm_num : 2 ≤ 3)) (pairwise_pair (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, add_zero] at hpos hsum
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    left; exact partition_eq_of_sort_eq (hl.trans (nilpOrbitZero_sort 3).symm)
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at hpos hsum; omega
theorem nilpOrbit_rankThree_table (Γ : Nat.Partition 3 → R)
    (μ : Nat.Partition 3 → (TGt →ₗ[R] R)) (f : TGt) :
    let p₀ := nilpOrbitZero 3; let p₁ := nilpOrbitSubregular (by norm_num : 2 ≤ 3)
    let p₂ := nilpOrbitRegular 3
    nilpOrbitDim p₀ = 0 ∧ nilpOrbitDim p₁ = 4 ∧ nilpOrbitDim p₂ = 6 ∧
      nilpDominanceLE p₀ p₁ ∧ nilpDominanceLE p₁ p₂ ∧
      shalikaGermExpansion Γ μ f = Γ p₀ * μ p₀ f + Γ p₁ * μ p₁ f + Γ p₂ * μ p₂ f := by
  intro p₀ p₁ p₂
  have hd0 : nilpOrbitDim p₀ = 0 := nilpOrbitDim_zero 3
  have hd1 : nilpOrbitDim p₁ = 4 := (nilpOrbitDim_subregular (by norm_num : 2 ≤ 3)).2
  have hd2 : nilpOrbitDim p₂ = 6 := by simp [p₂]
  have h01 : p₀ ≠ p₁ := fun h => by have := congrArg nilpOrbitDim h; omega
  have h02 : p₀ ≠ p₂ := fun h => by have := congrArg nilpOrbitDim h; omega
  have h12 : p₁ ≠ p₂ := fun h => by have := congrArg nilpOrbitDim h; omega
  have hu : (Finset.univ : Finset (Nat.Partition 3)) = {p₀, p₁, p₂} := by
    ext p; simpa using nilpOrbit_rankThree_classification p
  refine ⟨hd0, hd1, hd2, nilpDominanceLE_zero_le p₁, nilpDominanceLE_le_regular p₁, ?_⟩
  rw [shalikaGermExpansion_apply, hu, Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_pair h12]; ring

end EndoscopicGermTransfer

/-! ### Section 5: Concrete Witnesses (`n = 1, 2, 3, 4`) and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- The $(2, 2)$ two-block nilpotent orbit partition of $4$. -/
def nilpOrbitFourTwoTwo : Nat.Partition 4 :=
  nilpOrbitTwoBlock (by norm_num : 0 < 2) (by norm_num : 0 < 2)

/-- **Rank-4 Complete Nilpotent Orbit Classification**: $(1^4), (2, 1^2), (2, 2), (3, 1), (4)$. -/
theorem nilpOrbit_rankFour_classification (p : Nat.Partition 4) :
    p = nilpOrbitZero 4 ∨ p = nilpOrbitMinimal (by norm_num : 2 ≤ 4) ∨
      p = nilpOrbitFourTwoTwo ∨ p = nilpOrbitSubregular (by norm_num : 2 ≤ 4) ∨
      p = nilpOrbitRegular 4 := by
  obtain ⟨hpw, hpos, hsum⟩ := partition_sort_props p
  generalize hl : p.parts.sort (· ≥ ·) = l at hpw hpos hsum
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _⟩⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; right; right; right
    right; exact partition_eq_of_sorted_list hl (nilpOrbitRegular_parts (by norm_num))
      (List.pairwise_singleton _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, add_zero, List.pairwise_cons] at hpw hpos hsum
    rcases (by omega : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; right; left; exact partition_eq_of_sorted_list hl
        (nilpOrbitSubregular_parts (by norm_num : 2 ≤ 4)) (pairwise_pair (by omega))
    · right; right; left; exact partition_eq_of_sorted_list hl
        (nilpOrbitTwoBlock_parts (by norm_num) (by norm_num)) (pairwise_pair (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, add_zero, List.pairwise_cons] at hpw hpos hsum
    obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 := by omega
    right; left; exact partition_eq_of_sorted_list hl
      (nilpOrbitMinimal_parts (by norm_num : 2 ≤ 4)) (pairwise_triple (by omega) (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, add_zero] at hpos hsum
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    left; exact partition_eq_of_sort_eq (hl.trans (nilpOrbitZero_sort 4).symm)
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at hpos hsum; omega

/-- **Rank-4 Complete Dimension Table** ($\{0, 6, 8, 10, 12\}$ including $(2, 2)$ of dim $8$ vs
$(3, 1)$ of dim $10$) and dominance chain. -/
theorem nilpOrbit_rankFour_table :
    let p₀ := nilpOrbitZero 4; let p₁ := nilpOrbitMinimal (by norm_num : 2 ≤ 4)
    let p₂ := nilpOrbitFourTwoTwo; let p₃ := nilpOrbitSubregular (by norm_num : 2 ≤ 4)
    let p₄ := nilpOrbitRegular 4
    nilpOrbitDim p₀ = 0 ∧ nilpOrbitDim p₁ = 6 ∧ nilpOrbitDim p₂ = 8 ∧
      nilpOrbitDim p₃ = 10 ∧ nilpOrbitDim p₄ = 12 ∧ nilpDominanceLE p₀ p₁ ∧
      nilpDominanceLE p₁ p₂ ∧ nilpDominanceLE p₂ p₃ ∧ nilpDominanceLE p₃ p₄ := by
  intro p₀ p₁ p₂ p₃ p₄
  have hd2 : nilpOrbitDim p₂ = 8 := by
    have := (nilpOrbitDim_twoBlock (by norm_num : 0 < 2) (by norm_num : 0 < 2)).2
    norm_num at this; exact this
  have hs1 : nilpOrbitSortedParts p₁ = [2, 1, 1] := by
    rw [nilpOrbitSortedParts]; dsimp only [p₁]; rw [nilpOrbitMinimal_parts]
    exact sort_ge_of_pairwise (pairwise_triple (by omega) (by omega))
  have hs2 : nilpOrbitSortedParts p₂ = [2, 2] := by
    rw [nilpOrbitSortedParts]; dsimp only [p₂]; rw [nilpOrbitFourTwoTwo, nilpOrbitTwoBlock_parts]
    exact sort_ge_of_pairwise (pairwise_pair (by omega))
  exact ⟨nilpOrbitDim_zero 4, by simpa using nilpOrbitDim_minimal (by norm_num : 2 ≤ 4), hd2,
    (nilpOrbitDim_subregular (by norm_num : 2 ≤ 4)).2, by simp [p₄], nilpDominanceLE_zero_le p₁,
    fun k => by
      rw [nilpPrefixSum_eq_take_sum, nilpPrefixSum_eq_take_sum, hs1, hs2]
      rcases k with _ | _ | _ | _ | k <;> simp,
    nilpDominanceLE_le_subregular_of_ne (by norm_num) fun h => by
      have := congrArg nilpOrbitDim h; simp at this; omega,
    nilpDominanceLE_le_regular p₃⟩

/-- **Rank-3 Generic Packet Calculation**: Whittaker sign extraction on a 2-element $L$-packet
with unique generic constituent $\pi_0$ and pairing sign $\langle s, \pi_0 \rangle = -1$. -/
theorem nilpOrbit_rankThree_generic_whittaker_sign_extraction :
    let p₁ := nilpOrbitSubregular (by norm_num : 2 ≤ 3); let p₂ := nilpOrbitRegular 3
    let c : Fin 2 → Nat.Partition 3 → ℂ := fun i p =>
      if i = 0 then (if p = p₂ then 1 else if p = p₁ then 2 else 3)
      else (if p = p₂ then 0 else if p = p₁ then 5 else 7)
    let sgn : Fin 2 → ℂ := ![-1, 1]
    let μHat : Nat.Partition 3 → ℂ := fun p => if p = p₂ then 2 else 1
    localCharPacketCoeff Finset.univ sgn c p₂ = -1 ∧
      Filter.Tendsto (fun t : ℝ => ((t : ℂ) ^ nilpOrbitHalfDim p₂ * ∑ π : Fin 2, sgn π *
        (∑ p : Nat.Partition 3, c π p * ((t : ℂ) ^ nilpOrbitHalfDim p)⁻¹ * μHat p)) / μHat p₂)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-1 : ℂ)) := by
  intro p₁ p₂ c sgn μHat
  have hgen : IsNormalizedGeneric (c 0) := by simp [IsNormalizedGeneric, c, p₂]
  have hoth : ∀ π ∈ (Finset.univ : Finset (Fin 2)), π ≠ 0 → c π p₂ = 0 := fun π _ hne => by
    simp [c, hne]
  have h1 := localCharPacketCoeff_regular_of_unique_generic Finset.univ sgn c
    (Finset.mem_univ (0 : Fin 2)) hgen hoth
  have h2 := localCharPacketSum_regular_asymptotic_tendsto Finset.univ sgn c μHat
    (Finset.mem_univ (0 : Fin 2)) hgen hoth (by simp [μHat, p₂])
  have hs0 : sgn 0 = -1 := by simp [sgn]
  exact ⟨h1.trans hs0, by rw [hs0] at h2; exact h2⟩
/-- **Rank-3 Endoscopic Germ Transfer Calculation**: non-degenerate twisted-to-unitary transfer. -/
theorem nilpOrbit_rankThree_endoscopic_germ_transfer :
    let p₁ := nilpOrbitSubregular (by norm_num : 2 ≤ 3); let p₂ := nilpOrbitRegular 3
    let Δ : Unit → Unit →₀ ℂ := fun _ => Finsupp.single () (2 : ℂ)
    let Γt : Unit → Nat.Partition 3 → ℂ := fun _ p =>
      if p = p₂ then 1 else if p = p₁ then 3 else 5
    let ΓH : Unit → Nat.Partition 3 → ℂ := fun _ p =>
      if p = p₂ then 2 else if p = p₁ then 6 else 10
    let μt : Nat.Partition 3 → ((Fin 3 → ℂ) →ₗ[ℂ] ℂ) := fun p =>
      if p = p₂ then LinearMap.proj 2 else if p = p₁ then LinearMap.proj 1 else LinearMap.proj 0
    let TO : Unit → ((Fin 3 → ℂ) →ₗ[ℂ] ℂ) := fun δ => shalikaGermExpansion (Γt δ) μt
    let SO : Unit → ((Fin 3 → ℂ) →ₗ[ℂ] ℂ) := fun γ => shalikaGermExpansion (ΓH γ) μt
    let f : Fin 3 → ℂ := ![1, 2, 3]
    SO () f = transferredOrbitalIntegral Δ TO () f ∧ SO () f = 28 := by
  intro p₁ p₂ Δ Γt ΓH μt TO SO f; set p₀ := nilpOrbitZero 3
  have h01 : p₀ ≠ p₁ := fun h => by
    have := congrArg nilpOrbitDim h; rw [nilpOrbitDim_zero,
      (nilpOrbitDim_subregular (by norm_num : 2 ≤ 3)).2] at this; omega
  have h02 : p₀ ≠ p₂ := fun h => by have := congrArg nilpOrbitDim h; simp [p₀, p₂] at this
  have h12 : p₁ ≠ p₂ := fun h => by
    have := congrArg nilpOrbitDim h; rw [(nilpOrbitDim_subregular (by norm_num : 2 ≤ 3)).2,
      nilpOrbitDim_regular] at this; omega
  refine ⟨transferredOrbitalIntegral_eq_of_germTransfer (fun _ => rfl) (fun _ => rfl)
      (fun p q => if p = q then 1 else 0) () f f (fun p => by
        rw [show Δ () = Finsupp.single () (2 : ℂ) from rfl, Finsupp.sum_single_index (by simp),
          Finset.sum_eq_single p (fun _ _ hne => by simp [hne.symm])
            (fun h => absurd (Finset.mem_univ p) h)]
        simp only [↓reduceIte, one_mul, Γt, ΓH]; split_ifs <;> norm_num)
      (fun q => by
        rw [Finset.sum_eq_single q (fun _ _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ q) h)]; simp), ?_⟩
  change shalikaGermExpansion (ΓH ()) μt f = 28
  rw [(nilpOrbit_rankThree_table (ΓH ()) μt f).2.2.2.2.2]
  simp only [ΓH, μt, p₀, p₁, p₂, h01, h02, h12, ↓reduceIte, LinearMap.proj_apply, f,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
/-- **Sharpness 1**: dropping linear independence breaks Shalika germ uniqueness at $n = 2$. -/
theorem sharpness_linearIndependent_necessary_for_germ_uniqueness :
    let μ : Nat.Partition 2 → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let Γ₁ : Nat.Partition 2 → ℂ := fun p => if p = nilpOrbitZero 2 then 1 else 0
    let Γ₂ : Nat.Partition 2 → ℂ := fun p => if p = nilpOrbitRegular 2 then 1 else 0
    shalikaGermExpansion Γ₁ μ = shalikaGermExpansion Γ₂ μ ∧ Γ₁ ≠ Γ₂ := by
  intro μ Γ₁ Γ₂
  have hne : nilpOrbitZero 2 ≠ nilpOrbitRegular 2 := (nilpOrbit_rankTwo_table Γ₁ μ 1).1
  refine ⟨LinearMap.ext fun f => by
    rw [(nilpOrbit_rankTwo_table Γ₁ μ f).2.2.2.1, (nilpOrbit_rankTwo_table Γ₂ μ f).2.2.2.1]
    simp [Γ₁, Γ₂, μ, hne, hne.symm],
    fun h => by have := congrFun h (nilpOrbitZero 2); simp [Γ₁, Γ₂, hne] at this⟩
/-- **Sharpness 2**: dropping non-regularity breaks the strict dimension gap below $n (n - 1)$. -/
theorem sharpness_nonRegular_necessary_for_strict_dim_gap {n : ℕ} (hn : 2 ≤ n) :
    ¬ (nilpOrbitDim (nilpOrbitRegular n) < n * (n - 1)) ∧
      nilpOrbitDim (nilpOrbitSubregular hn) + 2 = n * (n - 1) := by
  have : n + 2 ≤ n ^ 2 := by rw [sq]; have := Nat.mul_le_mul_right n hn; omega
  rw [nilpOrbitDim_regular, (nilpOrbitDim_subregular hn).1,
    show n * (n - 1) = n ^ 2 - n by rw [sq, Nat.mul_sub_left_distrib, mul_one]]
  exact ⟨lt_irrefl _, by omega⟩
/-- **Sharpness 3**: dropping unique genericity breaks exact $\langle s, \pi_0 \rangle$ extraction.
-/
theorem sharpness_uniqueGeneric_necessary_for_sign_extraction :
    let p₂ := nilpOrbitRegular 2
    let c : Fin 2 → Nat.Partition 2 → ℂ := fun i p =>
      if p = p₂ then 1 else (if i = 0 then 2 else 5)
    let sgn : Fin 2 → ℂ := ![1, 1]
    IsNormalizedGeneric (c 0) ∧ IsNormalizedGeneric (c 1) ∧
      localCharPacketCoeff Finset.univ sgn c p₂ ≠ sgn 0 := by
  intro p₂ c sgn
  exact ⟨by simp [IsNormalizedGeneric, c, p₂], by simp [IsNormalizedGeneric, c, p₂],
    by simp [localCharPacketCoeff, Fin.sum_univ_two, sgn, c]⟩
/-- **Sharpness 4**: dominance order `nilpDominanceLE` fails totality at $n = 6$ ($(3, 3)$ and
$(4, 1, 1)$ are incomparable). -/
theorem sharpness_dominance_not_total_rankSix :
    let p33 : Nat.Partition 6 := nilpOrbitTwoBlock (by norm_num : 0 < 3) (by norm_num : 0 < 3)
    let p411 : Nat.Partition 6 :=
      ⟨4 ::ₘ 1 ::ₘ ({1} : Multiset ℕ), fun hi => by simp at hi; omega, by simp⟩
    ¬ nilpDominanceLE p33 p411 ∧ ¬ nilpDominanceLE p411 p33 := by
  intro p33 p411
  have hs1 : nilpOrbitSortedParts p33 = [3, 3] := by
    rw [nilpOrbitSortedParts]; dsimp only [p33]; rw [nilpOrbitTwoBlock_parts]
    exact sort_ge_of_pairwise (pairwise_pair (by omega))
  have hs2 : nilpOrbitSortedParts p411 = [4, 1, 1] := by
    rw [nilpOrbitSortedParts]; dsimp only [p411]
    exact sort_ge_of_pairwise (pairwise_triple (by omega) (by omega))
  constructor
  · intro h; have h2 := h 2
    rw [nilpPrefixSum_eq_take_sum, nilpPrefixSum_eq_take_sum, hs1, hs2] at h2; simp at h2
  · intro h; have h1 := h 1
    rw [nilpPrefixSum_eq_take_sum, nilpPrefixSum_eq_take_sum, hs1, hs2] at h1; simp at h1
/-- **Sharpness 5**: dropping $e(\mathrm{U}(2)) = -1$ on a non-degenerate zero-orbit test function
breaks definite $\mathrm{U}(2)$ zero-germ matching. -/
theorem sharpness_kottwitzSign_u2_zeroGerm_necessary :
    let Γ : Nat.Partition 2 → ℂ := fun p => if p = nilpOrbitZero 2 then 3 else 7
    let μ : Nat.Partition 2 → ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) := fun p =>
      if p = nilpOrbitZero 2 then LinearMap.proj 0 else LinearMap.proj 1
    let f : Fin 2 → ℂ := ![1, 0]
    shalikaGermExpansion Γ μ f = 3 ∧
      shalikaGermExpansion (nilpZeroGermRescale (kottwitzSignDefinite 2) Γ) μ f = -3 ∧
      shalikaGermExpansion (nilpZeroGermRescale (kottwitzSignDefinite 2) Γ) μ f ≠
        shalikaGermExpansion Γ μ f := by
  intro Γ μ f
  have hvan : ∀ p : Nat.Partition 2, p ≠ nilpOrbitZero 2 → μ p f = 0 := fun p hp => by
    simp [μ, hp, f]
  have hqs : shalikaGermExpansion Γ μ f = 3 := by
    rw [shalikaGermExpansion_zero_isolate Γ μ f hvan]; simp [Γ, μ, f]
  have hdef : shalikaGermExpansion (nilpZeroGermRescale (kottwitzSignDefinite 2) Γ) μ f = -3 := by
    rw [shalikaGermExpansion_zeroRescale_of_zero_supported _ Γ μ f hvan, hqs,
      kottwitzSignDefinite_two, kottwitzRescale_neg_one]
  exact ⟨hqs, hdef, by rw [hqs, hdef]; norm_num⟩

end ConcreteWitnessesAndSharpness

end

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
