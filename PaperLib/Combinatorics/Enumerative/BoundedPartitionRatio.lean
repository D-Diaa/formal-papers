/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.SymmetricPowerRank
public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Combinatorics.Enumerative.PartitionStats
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Card

/-!
# Bounded-Part Integer Partitions, Weak Compositions, and Asymptotic Ratios

This module develops the counting functions $P(k, n)$ for integer partitions of $k$ into at most
$n$ parts and $Q(k, n)$ for ordered weak compositions of $k$ into $n$ nonnegative parts, connects
them to `symPowerRank`, `stableSymPowerRank`, and `Sym` via Young-diagram conjugation, establishes
two-sided factorial-binomial bounds and polynomial lower growth, and proves via induction and the
Stolz–Cesàro theorem (`Filter.tendsto_stolz_cesaro_atTop`) that the consecutive and shifted ratios
$P(k + S, n) / P(k, n)$ converge to $1$ as $k \to \infty$ for every fixed $n \ge 1$. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Combinatorics.boundedPartCount`: the number $P(k, n)$ of integer partitions of $k$ having at
  most $n$ parts.
* `Combinatorics.orderedPartCount`: the number $Q(k, n)$ of ordered weak compositions
  `f : Fin n → ℕ` summing to $k$.

## Main results

* `Combinatorics.boundedPartCount_def`, `Combinatorics.boundedPartCount_zero_left`,
  `Combinatorics.boundedPartCount_zero_right`, `Combinatorics.boundedPartCount_one_right`,
  `Combinatorics.boundedPartCount_two_right`, `Combinatorics.boundedPartCount_three_right`:
  definitional unfolding and exact evaluations for $k = 0$ and $n \le 3$.
* `Combinatorics.boundedPartCount_eq_symPowerRank`,
  `Combinatorics.boundedPartCount_eq_stableSymPowerRank`,
  `Combinatorics.boundedPartCount_eq_card_sym`: bridges to `symPowerRank k n k`,
  `stableSymPowerRank n k` via `Nat.Partition.conjugate`, and weight-$k$ tuples in
  `Sym (Fin (k + 1)) n`.
* `Combinatorics.boundedPartCount_mono_right`, `Combinatorics.boundedPartCount_mono_left`,
  `Combinatorics.one_le_boundedPartCount`, `Combinatorics.boundedPartCount_pos`,
  `Combinatorics.boundedPartCount_ne_zero`: monotonicity and positivity bounds for $n \ge 1$.
* `Combinatorics.orderedPartCount_def`, `Combinatorics.orderedPartCount_eq_card_antidiagonalTuple`,
  `Combinatorics.orderedPartCount_zero_left`, `Combinatorics.orderedPartCount_zero_right`,
  `Combinatorics.orderedPartCount_one_right`, `Combinatorics.orderedPartCount_eq_choose`: weak
  composition counts and the stars-and-bars formula $\binom{k + n - 1}{n - 1}$ for $n \ge 1$.
* `Combinatorics.boundedPartCount_le_orderedPartCount`, `Combinatorics.boundedPartCount_le_choose`,
  `Combinatorics.orderedPartCount_le_factorial_mul_boundedPartCount`,
  `Combinatorics.div_factorial_le_boundedPartCount`,
  `Combinatorics.pow_div_factorial_le_boundedPartCount`,
  `Combinatorics.eventually_pos_mul_pow_le_boundedPartCount`: factorial-binomial sandwich bounds
  and polynomial lower growth $c k^{n - 1} \le P(k, n)$.
* `Combinatorics.boundedPartCount_succ_right`, `Combinatorics.boundedPartCount_add_succ_right`,
  `Combinatorics.boundedPartCount_succ_eq_sum`: step recurrence and residue-class partial sums
  modulo $m + 1$.
* `Combinatorics.tendsto_boundedPartCount_div_succ`,
  `Combinatorics.tendsto_boundedPartCount_succ_div`,
  `Combinatorics.tendsto_boundedPartCount_add_nat_div`,
  `Combinatorics.tendsto_boundedPartCount_sub_nat_div`,
  `Combinatorics.tendsto_boundedPartCount_add_div`: asymptotic ratio limits $P(k, n) / P(k + 1, n)
  \to 1$ and $P((k + S)^+, n) / P(k, n) \to 1$ for $n \ge 1$ and $S \in \mathbb{Z}$.
* `Combinatorics.boundedPartitionRatio_witnesses`: concrete evaluated witnesses and $n = 0$
  sharpness checks.

## References

* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* G. E. Andrews and K. Eriksson, *Integer Partitions*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9781139167239`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
* J. D. Opdyke, *A Unified Approach to Algorithms Generating Unrestricted and Restricted Integer
  Compositions and Integer Partitions*, J. Math. Model. Algorithms **9** (2009), 53–97,
  `doi:10.1007/s10852-009-9116-2`.

## Tags

integer partitions, weak compositions, Young-diagram conjugation, Stolz–Cesàro theorem,
asymptotic ratios
-/

public section

open Filter
open scoped Finset Nat Topology

namespace Combinatorics

/-! ### 1. Bounded-Part Partition Counts and Combinatorial Identifications -/

section DefinitionsAndIdentifications

/-- The number `P(k, n)` of integer partitions of `k` having at most `n` parts. -/
@[expose] noncomputable def boundedPartCount (k n : ℕ) : ℕ :=
  #(Finset.univ.filter fun μ : Nat.Partition k ↦ μ.parts.card ≤ n)

/-- Definitional unfolding of `Combinatorics.boundedPartCount`. -/
theorem boundedPartCount_def (k n : ℕ) :
    boundedPartCount k n = #(Finset.univ.filter fun μ : Nat.Partition k ↦ μ.parts.card ≤ n) :=
  rfl

/-- At `k = 0`, the unique empty partition has `0 ≤ n` parts, so `boundedPartCount 0 n = 1`. -/
@[simp, grind =]
theorem boundedPartCount_zero_left (n : ℕ) : boundedPartCount 0 n = 1 := by
  have hfilt : (Finset.univ.filter fun μ : Nat.Partition 0 ↦ μ.parts.card ≤ n) = Finset.univ := by
    ext μ
    simp [Nat.Partition.partition_zero_parts]
  rw [boundedPartCount_def, hfilt, Finset.card_univ, Fintype.card_unique]

/-- At `n = 0`, only `k = 0` admits a partition with at most `0` parts. -/
@[simp, grind =]
theorem boundedPartCount_zero_right (k : ℕ) :
    boundedPartCount k 0 = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    exact boundedPartCount_zero_left 0
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hempty : (Finset.univ.filter fun μ : Nat.Partition k ↦ μ.parts.card ≤ 0) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
        Multiset.card_eq_zero] at hμ
      have hsum := μ.parts_sum
      rw [hμ, Multiset.sum_zero] at hsum
      omega
    rw [boundedPartCount_def, hempty, Finset.card_empty]

/-- Bridge to `symPowerRank`: `boundedPartCount k n = symPowerRank k n k`, since every part of a
partition of `k` is at most `k`. -/
theorem boundedPartCount_eq_symPowerRank (k n : ℕ) :
    boundedPartCount k n = symPowerRank k n k := by
  rw [boundedPartCount_def, symPowerRank_eq_card_partition]
  congr 1
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h, fun _ hx ↦ Nat.Partition.le_of_mem_parts hx⟩, And.left⟩

/-- Conjugation duality: `boundedPartCount k n = stableSymPowerRank n k`, identifying partitions
of `k` into at most `n` parts with partitions of `k` having all parts at most `n` via
`Nat.Partition.conjugate`. -/
theorem boundedPartCount_eq_stableSymPowerRank (k n : ℕ) :
    boundedPartCount k n = stableSymPowerRank n k := by
  rw [boundedPartCount_def, stableSymPowerRank_eq_card_restricted, Nat.Partition.restricted]
  refine Finset.card_bij (fun μ _ ↦ μ.conjugate) ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    intro x hx
    calc x ≤ μ.conjugate.largestPart := Nat.Partition.le_largestPart_of_mem hx
      _ = μ.parts.card := Nat.Partition.largestPart_conjugate μ
      _ ≤ n := hμ
  · intro μ₁ _ μ₂ _ heq
    simpa only [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate heq
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    refine ⟨ν.conjugate, ?_, Nat.Partition.conjugate_conjugate ν⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Nat.Partition.largestPart_conjugate, Nat.Partition.conjugate_conjugate]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact hν _ (Nat.Partition.largestPart_mem_parts hk ν)

/-- Unordered-tuple identification: `boundedPartCount k n` counts weight-`k` elements of
`Sym (Fin (k + 1)) n`. -/
theorem boundedPartCount_eq_card_sym (k n : ℕ) :
    boundedPartCount k n =
      #{s : Sym (Fin (k + 1)) n | ((s : Multiset (Fin (k + 1))).map Fin.val).sum = k} := by
  rw [boundedPartCount_eq_symPowerRank, symPowerRank_eq_card_sym]

/-- At `n = 1`, every `k : ℕ` has a unique partition into at most `1` part:
`boundedPartCount k 1 = 1`. -/
@[simp, grind =]
theorem boundedPartCount_one_right (k : ℕ) : boundedPartCount k 1 = 1 := by
  rw [boundedPartCount_eq_stableSymPowerRank, stableSymPowerRank_one]

/-- Closed form at `n = 2`: `boundedPartCount k 2 = k / 2 + 1`. -/
theorem boundedPartCount_two_right (k : ℕ) : boundedPartCount k 2 = k / 2 + 1 := by
  rw [boundedPartCount_eq_stableSymPowerRank, stableSymPowerRank_two]

/-- Closed form at `n = 3`:
`boundedPartCount k 3 = ∑ c ∈ Finset.range (k / 3 + 1), ((k - 3 * c) / 2 + 1)`. -/
theorem boundedPartCount_three_right (k : ℕ) :
    boundedPartCount k 3 = ∑ c ∈ Finset.range (k / 3 + 1), ((k - 3 * c) / 2 + 1) := by
  rw [boundedPartCount_eq_stableSymPowerRank, stableSymPowerRank_three]

/-- Monotonicity of `boundedPartCount` in the part-count bound `n`. -/
theorem boundedPartCount_mono_right (k : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    boundedPartCount k n ≤ boundedPartCount k m := by
  rw [boundedPartCount_def, boundedPartCount_def]
  exact Finset.card_le_card fun μ hμ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hμ).2.trans hnm⟩

private lemma boundedPartCount_le_succ_left {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    boundedPartCount k n ≤ boundedPartCount (k + 1) n := by
  rw [boundedPartCount_eq_stableSymPowerRank, boundedPartCount_eq_stableSymPowerRank,
    stableSymPowerRank_eq_card_restricted, stableSymPowerRank_eq_card_restricted,
    Nat.Partition.restricted, Nat.Partition.restricted]
  refine Finset.card_le_card_of_injOn
    (fun ν ↦ ⟨1 ::ₘ ν.parts, fun hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact Nat.one_pos
      · exact ν.parts_pos hx', by simp [ν.parts_sum, add_comm]⟩)
    (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · exact hn
    · exact hν i hi'
  · have hparts : (1 ::ₘ ν₁.parts) = (1 ::ₘ ν₂.parts) := congrArg Nat.Partition.parts heq
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hparts)

/-- Monotonicity of `boundedPartCount` in the target weight `k` whenever `1 ≤ n`. -/
theorem boundedPartCount_mono_left {n : ℕ} (hn : 1 ≤ n) {k l : ℕ} (hkl : k ≤ l) :
    boundedPartCount k n ≤ boundedPartCount l n := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (boundedPartCount_le_succ_left hn m)

/-- For `1 ≤ n`, every `k : ℕ` has at least one partition into at most `n` parts. -/
theorem one_le_boundedPartCount (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ boundedPartCount k n := by
  calc 1 = boundedPartCount k 1 := (boundedPartCount_one_right k).symm
    _ ≤ boundedPartCount k n := boundedPartCount_mono_right k hn

/-- Strict positivity of `boundedPartCount k n` for `1 ≤ n`. -/
theorem boundedPartCount_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < boundedPartCount k n :=
  one_le_boundedPartCount k hn

/-- Nonvanishing of `boundedPartCount k n` for `1 ≤ n`. -/
theorem boundedPartCount_ne_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : boundedPartCount k n ≠ 0 :=
  (boundedPartCount_pos k hn).ne'

/-- The number `Q(k, n)` of ordered weak compositions `f : Fin n → ℕ` summing to `k`. -/
@[expose] def orderedPartCount (k n : ℕ) : ℕ :=
  #((Fintype.piFinset fun _ : Fin n ↦ Finset.Iic k).filter fun f ↦ ∑ i, f i = k)

/-- Definitional unfolding of `Combinatorics.orderedPartCount`. -/
theorem orderedPartCount_def (k n : ℕ) :
    orderedPartCount k n =
      #((Fintype.piFinset fun _ : Fin n ↦ Finset.Iic k).filter fun f ↦ ∑ i, f i = k) :=
  rfl

/-- Identification of `orderedPartCount k n` with `#(Finset.Nat.antidiagonalTuple n k)`. -/
theorem orderedPartCount_eq_card_antidiagonalTuple (k n : ℕ) :
    orderedPartCount k n = #(Finset.Nat.antidiagonalTuple n k) := by
  rw [orderedPartCount_def]
  congr 1
  ext f
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    Finset.Nat.mem_antidiagonalTuple]
  refine ⟨And.right, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- At `k = 0`, the unique weak composition is identically zero: `orderedPartCount 0 n = 1`. -/
@[simp, grind =]
theorem orderedPartCount_zero_left (n : ℕ) : orderedPartCount 0 n = 1 := by
  rw [orderedPartCount_eq_card_antidiagonalTuple, Finset.Nat.antidiagonalTuple_zero_right,
    Finset.card_singleton]

/-- At `n = 0`, `orderedPartCount k 0` is `1` when `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem orderedPartCount_zero_right (k : ℕ) :
    orderedPartCount k 0 = if k = 0 then 1 else 0 := by
  rw [orderedPartCount_eq_card_antidiagonalTuple]
  cases k with
  | zero => simp
  | succ k => simp

/-- Stars-and-bars formula: for `1 ≤ n`, `orderedPartCount k n = (k + n - 1).choose (n - 1)`. -/
theorem orderedPartCount_eq_choose (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    orderedPartCount k n = (k + n - 1).choose (n - 1) := by
  rw [orderedPartCount_eq_card_antidiagonalTuple]
  have hmap := Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin n)) k
  rw [Finset.sym_univ, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple k n] at hmap
  rw [← hmap, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hle : k ≤ k + n - 1 := by omega
  rw [show n + k - 1 = k + n - 1 by omega, ← Nat.choose_symm hle,
    show k + n - 1 - k = n - 1 by omega]

/-- At `n = 1`, `orderedPartCount k 1 = 1` for every `k : ℕ`. -/
@[simp, grind =]
theorem orderedPartCount_one_right (k : ℕ) : orderedPartCount k 1 = 1 := by
  simp [orderedPartCount_eq_choose k le_rfl]

end DefinitionsAndIdentifications

/-! ### 2. Factorial–Polynomial Sandwich Bounds -/

section SandwichBounds

/-- Every partition of `k` into at most `n` parts corresponds to a monotone tuple in
`symPowerTuples k n k`, giving `boundedPartCount k n ≤ orderedPartCount k n`. -/
theorem boundedPartCount_le_orderedPartCount (k n : ℕ) :
    boundedPartCount k n ≤ orderedPartCount k n := by
  rw [boundedPartCount_eq_symPowerRank, symPowerRank_def, orderedPartCount_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  obtain ⟨_, hle, hsum⟩ := mem_symPowerTuples_iff.mp hj
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨hle, hsum⟩

/-- Binomial upper bound: for `1 ≤ n`, `boundedPartCount k n ≤ (k + n - 1).choose (n - 1)`. -/
theorem boundedPartCount_le_choose (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    boundedPartCount k n ≤ (k + n - 1).choose (n - 1) :=
  (boundedPartCount_le_orderedPartCount k n).trans_eq (orderedPartCount_eq_choose k hn)

/-- Permutation-orbit bound: sorting each weak composition `f : Fin n → ℕ` via `Tuple.sort f`
produces a tuple in `symPowerTuples k n k`, so `orderedPartCount k n ≤ n ! * boundedPartCount k n`.
-/
theorem orderedPartCount_le_factorial_mul_boundedPartCount (k n : ℕ) :
    orderedPartCount k n ≤ n.factorial * boundedPartCount k n := by
  classical
  rw [orderedPartCount_def, boundedPartCount_eq_symPowerRank, symPowerRank_def]
  set A := (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic k).filter fun f ↦ ∑ i, f i = k
  set P := (symPowerTuples k n k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))
  -- Step 1: Cover `A` by the sorting action `(j, σ) ↦ j ∘ σ` on `symPowerTuples k n k × S_n`.
  have hsub : A ⊆ P.image fun p ↦ p.1 ∘ p.2 := by
    intro f hf
    simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hf
    refine Finset.mem_image.mpr ⟨(f ∘ Tuple.sort f, (Tuple.sort f)⁻¹), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨mem_symPowerTuples_iff.mpr ?_, Finset.mem_univ _⟩
      refine ⟨Tuple.monotone_sort f, fun a ↦ hf.1 (Tuple.sort f a), ?_⟩
      simpa [hf.2] using
        Fintype.sum_equiv (Tuple.sort f) (fun a ↦ f (Tuple.sort f a)) f fun _ ↦ rfl
    · funext i
      simp
  -- Step 2: Compare cardinalities using `#(Equiv.Perm (Fin n)) = n !`.
  calc #A ≤ #(P.image fun p ↦ p.1 ∘ p.2) := Finset.card_le_card hsub
    _ ≤ #P := Finset.card_image_le
    _ = #(symPowerTuples k n k) * #(Finset.univ : Finset (Equiv.Perm (Fin n))) :=
        Finset.card_product _ _
    _ = #(symPowerTuples k n k) * n.factorial := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ = n.factorial * #(symPowerTuples k n k) := Nat.mul_comm _ _

/-- Real division form of `orderedPartCount_le_factorial_mul_boundedPartCount`:
`(orderedPartCount k n : ℝ) / (n ! : ℝ) ≤ boundedPartCount k n`. -/
theorem div_factorial_le_boundedPartCount (k n : ℕ) :
    (orderedPartCount k n : ℝ) / (n ! : ℝ) ≤ boundedPartCount k n := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n !)]
  have hnat : (orderedPartCount k n : ℝ) ≤ (n ! : ℝ) * (boundedPartCount k n : ℝ) := by
    exact_mod_cast orderedPartCount_le_factorial_mul_boundedPartCount k n
  linarith

/-- Non-asymptotic polynomial lower bound: for `1 ≤ n` and every `k : ℕ`,
`(k : ℝ) ^ (n - 1) / (((n - 1)! * n ! : ℕ) : ℝ) ≤ boundedPartCount k n`. -/
theorem pow_div_factorial_le_boundedPartCount (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (k : ℝ) ^ (n - 1) / (((n - 1)! * n ! : ℕ) : ℝ) ≤ (boundedPartCount k n : ℝ) := by
  -- Step 1: Lower-bound the descending factorial `(n - 1)! * choose (k + n - 1) (n - 1)` by
  -- `k ^ (n - 1)`.
  have hdesc : k ^ (n - 1) ≤ (n - 1)! * (k + n - 1).choose (n - 1) := by
    have hprod : k ^ (n - 1) ≤ ∏ i ∈ Finset.range (n - 1), (k + (n - 1) - i) := by
      calc k ^ (n - 1) = ∏ _i ∈ Finset.range (n - 1), k := by simp
        _ ≤ ∏ i ∈ Finset.range (n - 1), (k + (n - 1) - i) :=
            Finset.prod_le_prod fun i hi ↦ by
              have hi' : i < n - 1 := Finset.mem_range.mp hi
              omega
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      show k + (n - 1) = k + n - 1 by omega] at hprod
    exact hprod
  -- Step 2: Divide by `(n - 1)! * n !` and apply `div_factorial_le_boundedPartCount`.
  have hreal : (k : ℝ) ^ (n - 1) ≤ ((n - 1)! : ℝ) * (orderedPartCount k n : ℝ) := by
    rw [orderedPartCount_eq_choose k hn]
    exact_mod_cast hdesc
  have hdiv : (k : ℝ) ^ (n - 1) / (((n - 1)! * n ! : ℕ) : ℝ) ≤
      (orderedPartCount k n : ℝ) / (n ! : ℝ) := by
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (k : ℝ) ^ (n - 1) * (n ! : ℝ)
        ≤ ((n - 1)! : ℝ) * (orderedPartCount k n : ℝ) * (n ! : ℝ) :=
          mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (orderedPartCount k n : ℝ) * (((n - 1)! : ℝ) * (n ! : ℝ)) := by ring
  exact hdiv.trans (div_factorial_le_boundedPartCount k n)

/-- Eventual polynomial lower bound: for `1 ≤ n`, there exists `c > 0` such that
`c * (k : ℝ) ^ (n - 1) ≤ boundedPartCount k n` eventually as `k → ∞`. -/
theorem eventually_pos_mul_pow_le_boundedPartCount {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop,
      c * (k : ℝ) ^ (n - 1) ≤ (boundedPartCount k n : ℝ) := by
  refine ⟨(((n - 1)! * n ! : ℕ) : ℝ)⁻¹, by positivity, Eventually.of_forall fun k ↦ ?_⟩
  simpa [div_eq_inv_mul] using pow_div_factorial_le_boundedPartCount k hn

end SandwichBounds

/-! ### 3. Step Recurrence and Residue-Class Summation -/

section Recurrence

/-- One-step recurrence for `boundedPartCount` transferred from `stableSymPowerRank_succ`. -/
theorem boundedPartCount_succ_right (k m : ℕ) :
    boundedPartCount k (m + 1) =
      boundedPartCount k m +
        if m + 1 ≤ k then boundedPartCount (k - (m + 1)) (m + 1) else 0 := by
  rw [boundedPartCount_eq_stableSymPowerRank, boundedPartCount_eq_stableSymPowerRank,
    stableSymPowerRank_succ]
  split_ifs <;> simp [boundedPartCount_eq_stableSymPowerRank]

/-- Shifted step recurrence: `boundedPartCount (k + (m + 1)) (m + 1)` equals
`boundedPartCount (k + (m + 1)) m + boundedPartCount k (m + 1)`. -/
theorem boundedPartCount_add_succ_right (k m : ℕ) :
    boundedPartCount (k + (m + 1)) (m + 1) =
      boundedPartCount (k + (m + 1)) m + boundedPartCount k (m + 1) := by
  rw [boundedPartCount_succ_right, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- Residue-class partial-sum identity modulo `m + 1`: for `t < m + 1`,
`boundedPartCount ((m + 1) * s + t) (m + 1) =`
`∑ i ∈ Finset.range (s + 1), boundedPartCount ((m + 1) * i + t) m`. -/
theorem boundedPartCount_succ_eq_sum {m s t : ℕ} (ht : t < m + 1) :
    boundedPartCount ((m + 1) * s + t) (m + 1) =
      ∑ i ∈ Finset.range (s + 1), boundedPartCount ((m + 1) * i + t) m := by
  induction s with
  | zero =>
    rw [mul_zero, zero_add, boundedPartCount_succ_right, ite_eq_right (Nat.not_le.mpr ht),
      add_zero]
    simp
  | succ s ih =>
    have hsplit : (m + 1) * (s + 1) + t = ((m + 1) * s + t) + (m + 1) := by ring
    rw [hsplit, boundedPartCount_add_succ_right, ← hsplit, ih, add_comm,
      ← Finset.sum_range_succ (n := s + 1)]

end Recurrence

/-! ### 4. Asymptotic Ratio Limits via Stolz–Cesàro -/

section RatioLimits

private lemma tendsto_atTop_of_residue_classes {m : ℕ} {f : ℕ → ℝ} {l : ℝ}
    (hres : ∀ t < m + 1, Tendsto (fun s ↦ f ((m + 1) * s + t)) atTop (𝓝 l)) :
    Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  choose S hS using fun t : Fin (m + 1) ↦ Metric.tendsto_atTop.mp (hres t.1 t.2) ε hε
  let S₀ : ℕ := (Finset.univ : Finset (Fin (m + 1))).sup S
  refine ⟨(m + 1) * S₀, fun k hk ↦ ?_⟩
  let r : Fin (m + 1) := ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩
  have hS_le : S r ≤ S₀ := Finset.le_sup (Finset.mem_univ r)
  have hs_ge : S r ≤ k / (m + 1) :=
    hS_le.trans ((Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by simpa [mul_comm] using hk))
  simpa [r, Nat.div_add_mod] using hS r (k / (m + 1)) hs_ge

private lemma boundedPartCount_residue_add_succ (m u s : ℕ) :
    boundedPartCount ((m + 1) * (s + 1) + u) (m + 1) =
      boundedPartCount ((m + 1) * (s + 1) + u) m +
        boundedPartCount ((m + 1) * s + u) (m + 1) := by
  rw [show (m + 1) * (s + 1) + u = ((m + 1) * s + u) + (m + 1) by ring,
    boundedPartCount_add_succ_right]

private lemma boundedPartCount_residue_diff_cast (m u s : ℕ) :
    (boundedPartCount ((m + 1) * (s + 1) + u) (m + 1) : ℝ) -
        (boundedPartCount ((m + 1) * s + u) (m + 1) : ℝ) =
      (boundedPartCount ((m + 1) * (s + 1) + u) m : ℝ) := by
  have hcast :
      (boundedPartCount ((m + 1) * (s + 1) + u) (m + 1) : ℝ) =
        (boundedPartCount ((m + 1) * (s + 1) + u) m : ℝ) +
          (boundedPartCount ((m + 1) * s + u) (m + 1) : ℝ) := by
    exact_mod_cast boundedPartCount_residue_add_succ m u s
  linarith

private lemma tendsto_boundedPartCount_residue_div_succ {m t : ℕ} (hm : 1 ≤ m)
    (ih : Tendsto (fun k : ℕ ↦ (boundedPartCount k m : ℝ) / (boundedPartCount (k + 1) m : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun s : ℕ ↦
        (boundedPartCount ((m + 1) * s + t) (m + 1) : ℝ) /
          (boundedPartCount ((m + 1) * s + t + 1) (m + 1) : ℝ))
      atTop (𝓝 1) := by
  let aNat : ℕ → ℕ := fun s ↦ boundedPartCount ((m + 1) * s + t) (m + 1)
  let bNat : ℕ → ℕ := fun s ↦ boundedPartCount ((m + 1) * s + t + 1) (m + 1)
  let a : ℕ → ℝ := fun s ↦ (aNat s : ℝ)
  let b : ℕ → ℝ := fun s ↦ (bNat s : ℝ)
  -- Step 1: Express the forward differences `a(s + 1) - a(s)` and `b(s + 1) - b(s)`.
  have ha_diff : ∀ s : ℕ, a (s + 1) - a s = (boundedPartCount ((m + 1) * (s + 1) + t) m : ℝ) :=
    fun s ↦ boundedPartCount_residue_diff_cast m t s
  have hb_diff : ∀ s : ℕ,
      b (s + 1) - b s = (boundedPartCount ((m + 1) * (s + 1) + t + 1) m : ℝ) := fun s ↦ by
    dsimp only [b, bNat]
    simpa only [add_assoc] using boundedPartCount_residue_diff_cast m (t + 1) s
  -- Step 2: Verify strict monotonicity and divergence to `+∞` for the denominator `b`.
  have hbNat_mono : StrictMono bNat := strictMono_nat_of_lt_succ fun s ↦ by
    have hsucc : bNat (s + 1) = boundedPartCount ((m + 1) * (s + 1) + t + 1) m + bNat s := by
      dsimp only [bNat]
      simpa only [add_assoc] using boundedPartCount_residue_add_succ m (t + 1) s
    have hpos := one_le_boundedPartCount ((m + 1) * (s + 1) + t + 1) hm
    linarith
  have hb_mono : StrictMono b := Nat.strictMono_cast.comp hbNat_mono
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hbNat_mono.id_le tendsto_id)
  -- Step 3: Apply the inductive hypothesis on forward differences and conclude by Stolz–Cesàro.
  have hshift_top : Tendsto (fun s : ℕ ↦ (m + 1) * (s + 1) + t) atTop atTop :=
    tendsto_atTop_mono (fun s : ℕ ↦ show id s ≤ (m + 1) * (s + 1) + t by dsimp; nlinarith)
      tendsto_id
  have hquot : Tendsto (fun s : ℕ ↦ (b (s + 1) - b s)⁻¹ * (a (s + 1) - a s)) atTop (𝓝 1) := by
    refine (ih.comp hshift_top).congr fun s ↦ ?_
    simp only [Function.comp_apply, ha_diff s, hb_diff s]
    rw [div_eq_inv_mul, add_assoc]
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Filter.tendsto_stolz_cesaro_atTop (E := ℝ) hb_mono hb_top hquot

/-- **Main asymptotic ratio theorem**: for every `n ≥ 1`,
`boundedPartCount k n / boundedPartCount (k + 1) n → 1` as `k → ∞`. -/
theorem tendsto_boundedPartCount_div_succ {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ (boundedPartCount k n : ℝ) / (boundedPartCount (k + 1) n : ℝ))
      atTop (𝓝 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    exact tendsto_atTop_of_residue_classes fun t _ ↦
      tendsto_boundedPartCount_residue_div_succ hm ih

/-- Reciprocal consecutive ratio limit: for every `n ≥ 1`,
`boundedPartCount (k + 1) n / boundedPartCount k n → 1` as `k → ∞`. -/
theorem tendsto_boundedPartCount_succ_div {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ (boundedPartCount (k + 1) n : ℝ) / (boundedPartCount k n : ℝ))
      atTop (𝓝 1) := by
  have hinv := (tendsto_boundedPartCount_div_succ hn).inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun k ↦ inv_div _ _

/-- Forward-shifted ratio limit: for every `n ≥ 1` and `m : ℕ`,
`boundedPartCount (k + m) n / boundedPartCount k n → 1` as `k → ∞`. -/
theorem tendsto_boundedPartCount_add_nat_div {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (boundedPartCount (k + m) n : ℝ) / (boundedPartCount k n : ℝ))
      atTop (𝓝 1) := by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hne : (boundedPartCount k n : ℝ) ≠ 0 := by
      exact_mod_cast boundedPartCount_ne_zero k hn
    simp [div_self hne]
  | succ m ih =>
    have hstep :
        Tendsto (fun k : ℕ ↦ (boundedPartCount (k + m + 1) n : ℝ) /
          (boundedPartCount (k + m) n : ℝ)) atTop (𝓝 1) :=
      (tendsto_boundedPartCount_succ_div hn).comp (tendsto_add_atTop_nat m)
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr fun k ↦ ?_
    have hne : (boundedPartCount (k + m) n : ℝ) ≠ 0 := by
      exact_mod_cast boundedPartCount_ne_zero (k + m) hn
    rw [Nat.add_assoc, div_mul_div_cancel₀ hne]

/-- Backward-shifted ratio limit: for every `n ≥ 1` and `m : ℕ`,
`boundedPartCount (k - m) n / boundedPartCount k n → 1` as `k → ∞`. -/
theorem tendsto_boundedPartCount_sub_nat_div {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (boundedPartCount (k - m) n : ℝ) / (boundedPartCount k n : ℝ))
      atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat m]
  have hinv := (tendsto_boundedPartCount_add_nat_div hn m).inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun k ↦ by rw [inv_div, Nat.add_sub_cancel]

/-- General integer-shifted ratio limit: for every `n ≥ 1` and `S : ℤ`,
`boundedPartCount (k + S).toNat n / boundedPartCount k n → 1` as `k → ∞`. -/
theorem tendsto_boundedPartCount_add_div {n : ℕ} (hn : 1 ≤ n) (S : ℤ) :
    Tendsto (fun k : ℕ ↦ (boundedPartCount (k + S).toNat n : ℝ) / (boundedPartCount k n : ℝ))
      atTop (𝓝 1) := by
  rcases Int.eq_nat_or_neg S with ⟨m, rfl | rfl⟩
  · refine (tendsto_boundedPartCount_add_nat_div hn m).congr fun k ↦ ?_
    rw [show ((k : ℤ) + (m : ℤ)).toNat = k + m by omega]
  · refine (tendsto_boundedPartCount_sub_nat_div hn m).congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    rw [show ((k : ℤ) + -(m : ℤ)).toNat = k - m by omega]

end RatioLimits

/-! ### 5. Concrete Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Concrete partition and ordered-composition evaluations together with sharpness counterexamples
at `n = 0`:
- `P(4, 2) = 3` and `Q(4, 2) = 5` (showing `P(4, 2) < Q(4, 2) < 2! * P(4, 2)`);
- `P(5, 3) = 5` and `Q(5, 3) = 21`, `P(6, 3) = 7` and `Q(6, 3) = 28`;
- `P(1, 0) = 0` and `Q(1, 0) = 0` (sharpness of `1 ≤ n` in `one_le_boundedPartCount` and
  `orderedPartCount_eq_choose`);
- failure of the `1` ratio limit at `n = 0`, where `P(k, 0) / P(k + 1, 0) = 0 → 0 ≠ 1`. -/
theorem boundedPartitionRatio_witnesses :
    boundedPartCount 4 2 = 3 ∧
    orderedPartCount 4 2 = 5 ∧
    boundedPartCount 5 3 = 5 ∧
    orderedPartCount 5 3 = 21 ∧
    boundedPartCount 6 3 = 7 ∧
    orderedPartCount 6 3 = 28 ∧
    boundedPartCount 4 2 < orderedPartCount 4 2 ∧
    orderedPartCount 4 2 < 2 ! * boundedPartCount 4 2 ∧
    boundedPartCount 1 0 = 0 ∧
    orderedPartCount 1 0 = 0 ∧
    ¬ Tendsto (fun k : ℕ ↦ (boundedPartCount k 0 : ℝ) / (boundedPartCount (k + 1) 0 : ℝ))
        atTop (𝓝 1) := by
  have hp42 : boundedPartCount 4 2 = 3 := by
    rw [boundedPartCount_two_right]
  have hq42 : orderedPartCount 4 2 = 5 := by
    rw [orderedPartCount_eq_choose 4 (by decide)]; decide
  have hp53 : boundedPartCount 5 3 = 5 := by
    rw [boundedPartCount_three_right]; decide
  have hq53 : orderedPartCount 5 3 = 21 := by
    rw [orderedPartCount_eq_choose 5 (by decide)]; decide
  have hp63 : boundedPartCount 6 3 = 7 := by
    rw [boundedPartCount_three_right]; decide
  have hq63 : orderedPartCount 6 3 = 28 := by
    rw [orderedPartCount_eq_choose 6 (by decide)]; decide
  have hp10 : boundedPartCount 1 0 = 0 := by simp
  have hq10 : orderedPartCount 1 0 = 0 := by simp
  have hnot1 : ¬ Tendsto
      (fun k : ℕ ↦ (boundedPartCount k 0 : ℝ) / (boundedPartCount (k + 1) 0 : ℝ)) atTop (𝓝 1) := by
    intro h
    have h0 : Tendsto
        (fun k : ℕ ↦ (boundedPartCount k 0 : ℝ) / (boundedPartCount (k + 1) 0 : ℝ))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    exact zero_ne_one (tendsto_nhds_unique h0 h)
  refine ⟨hp42, hq42, hp53, hq53, hp63, hq63, ?_, ?_, hp10, hq10, hnot1⟩
  · rw [hp42, hq42]; decide
  · rw [hp42, hq42]; decide

end Witnesses

end Combinatorics
