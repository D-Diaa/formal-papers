/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Cycle-Length Counts, Longest Cycles, and the Ewens Sampling Formula

Combinatorial and probabilistic theory of cycle-length multiplicities, longest cycle lengths,
Dubins–Pitman Chinese-restaurant cycle insertion, and the Ewens sampling distribution on finite
symmetric groups `Equiv.Perm α`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cycle-length counts and Cauchy's conjugacy enumeration formula**: canonical multiplicity count
   `PaperLib.Equiv.Perm.cycleLengthCount`, partition-sum identities, and Cauchy's enumeration
   formula (`card_filter_cycleLengthCount_mul_eq` and `card_filter_cycleLengthCount_eq`).
2. **Longest cycle length**: supremum `PaperLib.Equiv.Perm.longestCycleLength` on `[Fintype α]`,
   boundary laws, order characterizations, and bridges to vanishing upper cycle-length counts.
3. **Chinese-restaurant cycle-insertion equivalence**: explicit bijection
   `PaperLib.Equiv.Perm.insertCycleOptionEquiv` from `Perm (Fin n) × Option (Fin n)` to
   `Perm (Fin (n + 1))`, cycle-length and total-cycle updates, and sharp longest-cycle bounds
   `L ≤ L' ≤ L + 1`.
4. **Rising factorial, cycle-generating polynomial, and Ewens distribution**: polymorphic rising
   factorial `PaperLib.Equiv.Perm.risingFactorial`, Gamma identity, unsigned Stirling polynomial
   identity `∑ σ, θ ^ σ.totalCycleCount = risingFactorial θ (Fintype.card α)`, Ewens weights,
   PMF, and measure (`ewensProb`, `ewensPMF`, `ewensMeasure`), uniform reduction at `θ = 1`, the
   Ewens sampling formula, longest-cycle moment monotonicity, harmonic total-cycle expectation, and
   `Fin 3` evaluations at `θ = 2`.

## Main definitions

- `PaperLib.Equiv.Perm.cycleLengthCount`: number of `j`-cycles of `σ : Perm α` (with `j = 1`
  counting fixed points).
- `PaperLib.Equiv.Perm.longestCycleLength`: maximum cycle length `sup_{x : α} σ.cycleLength x`.
- `PaperLib.Equiv.Perm.insertCycleOptionEquiv`: Chinese-restaurant cycle-insertion bijection
  `Perm (Fin n) × Option (Fin n) ≃ Perm (Fin (n + 1))`.
- `PaperLib.Equiv.Perm.risingFactorial`: ascending Pochhammer product `∏ i ∈ range n, (θ + i)`.
- `PaperLib.Equiv.Perm.ewensProb`, `PaperLib.Equiv.Perm.ewensPMF`,
  `PaperLib.Equiv.Perm.ewensMeasure`: Ewens probability weights, PMF, and measure on `Perm α`.

## Main results

- `PaperLib.Equiv.Perm.sum_cycleLengthCount_eq_totalCycleCount`,
  `PaperLib.Equiv.Perm.sum_mul_cycleLengthCount_eq_card`,
  `PaperLib.Equiv.Perm.card_filter_cycleLengthCount_mul_eq`,
  `PaperLib.Equiv.Perm.card_filter_cycleLengthCount_eq`: partition identities and Cauchy's
  cycle-count enumeration formula.
- `PaperLib.Equiv.Perm.longestCycleLength_le_iff`,
  `PaperLib.Equiv.Perm.longestCycleLength_lt_iff_of_pos`,
  `PaperLib.Equiv.Perm.longestCycleLength_lt_iff_cycleLengthCount_eq_zero`,
  `PaperLib.Equiv.Perm.longestCycleLength_le_iff_cycleLengthCount_eq_zero`: order and
  multiplicity characterizations of the longest cycle length.
- `PaperLib.Equiv.Perm.cycleLength_insertCycleOptionEquiv_some_castSucc`,
  `PaperLib.Equiv.Perm.totalCycleCount_insertCycleOptionEquiv_none`,
  `PaperLib.Equiv.Perm.totalCycleCount_insertCycleOptionEquiv_some`,
  `PaperLib.Equiv.Perm.longestCycleLength_le_insertCycleOptionEquiv`,
  `PaperLib.Equiv.Perm.longestCycleLength_insertCycleOptionEquiv_le`: Chinese-restaurant cycle
  updates and bounds.
- `PaperLib.Equiv.Perm.risingFactorial_mul_gamma`, `PaperLib.Equiv.Perm.sum_pow_totalCycleCount`,
  `PaperLib.Equiv.Perm.sum_ewensProb`, `PaperLib.Equiv.Perm.isProbabilityMeasure_ewensMeasure`,
  `PaperLib.Equiv.Perm.ewensMeasure_one_eq_uniformMeasure`,
  `PaperLib.Equiv.Perm.sum_ewensProb_filter_cycleLengthCount_eq`,
  `PaperLib.Equiv.Perm.ewensMeasure_real_cycleLengthCount_eq`,
  `PaperLib.Equiv.Perm.sum_ewensProb_longestCycleLength_mono`,
  `PaperLib.Equiv.Perm.sum_ewensProb_totalCycleCount`,
  `PaperLib.Equiv.Perm.integral_totalCycleCount_ewensMeasure`: Stirling cycle-generating identity,
  Ewens sampling formula, uniform reduction, longest-cycle monotonicity, and harmonic expectation.

## References

- W. J. Ewens, *The sampling theory of selectively neutral alleles*, Theoret. Population Biology
  **3** (1972), no. 1, 87–112, doi:10.1016/0040-5809(72)90035-4.
- R. Arratia and S. Tavaré, *The cycle structure of random permutations*, Ann. Probab. **20**
  (1992), no. 3, 1567–1591, doi:10.1214/aop/1176989707.
- L. A. Shepp and S. P. Lloyd, *Ordered cycle lengths in a random permutation*, Trans. Amer. Math.
  Soc. **121** (1966), no. 2, 340–357, doi:10.1090/s0002-9947-1966-0195117-8.
- R. Arratia, A. D. Barbour, and S. Tavaré, *Logarithmic Combinatorial Structures: A Probabilistic
  Approach*, EMS Press, 2003, doi:10.4171/000.
- M. Bóna, *Combinatorics of Permutations*, 3rd ed., Chapman and Hall/CRC, 2022,
  doi:10.1201/9780429274107.

## Tags

Ewens sampling formula, random permutation, cycle length, longest cycle, Chinese restaurant process
-/

public section

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace PaperLib.Equiv.Perm

section CycleLengthCounts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number $C_j(\sigma)$ of disjoint $j$-cycles of $\sigma \in \mathrm{Perm}(\alpha)$ ($j = 1$
counts fixed points), defined as `σ.partition.parts.count j`. -/
@[expose] def cycleLengthCount (σ : Perm α) (j : ℕ) : ℕ := σ.partition.parts.count j

/-- Definitional unfolding of `PaperLib.Equiv.Perm.cycleLengthCount`. -/
theorem cycleLengthCount_def (σ : Perm α) (j : ℕ) :
    cycleLengthCount σ j = σ.partition.parts.count j := rfl

/-- No permutation has any cycle of length `0`. -/
@[simp, grind =]
theorem cycleLengthCount_zero (σ : Perm α) : cycleLengthCount σ 0 = 0 :=
  (cycleLengthCount_def σ 0).trans <|
    Multiset.count_eq_zero.mpr fun h ↦ (σ.partition.parts_pos h).ne' rfl

/-- The $1$-cycle count $C_1(\sigma)$ equals `σ.fixedPointCount`. -/
theorem cycleLengthCount_one (σ : Perm α) : cycleLengthCount σ 1 = σ.fixedPointCount := by
  rw [cycleLengthCount_def, parts_partition, Multiset.count_add, Multiset.count_replicate_self,
    fixedPointCount_eq_card_sub_card_support,
    Multiset.count_eq_zero.mpr fun h ↦ absurd (two_le_of_mem_cycleType h) (by decide), zero_add]

/-- For $j \ge 2$, `cycleLengthCount σ j` equals `σ.cycleType.count j`. -/
theorem cycleLengthCount_of_two_le (σ : Perm α) {j : ℕ} (hj : 2 ≤ j) :
    cycleLengthCount σ j = σ.cycleType.count j := by
  rw [cycleLengthCount_def, parts_partition, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right (by omega), add_zero]

/-- No cycle of $\sigma \in \mathrm{Perm}(\alpha)$ has length strictly exceeding $|\alpha|$. -/
theorem cycleLengthCount_eq_zero_of_lt_card (σ : Perm α) {j : ℕ} (hj : Fintype.card α < j) :
    cycleLengthCount σ j = 0 := by
  rw [cycleLengthCount_def, Multiset.count_eq_zero]
  intro hmem
  have hle := Multiset.le_sum_of_mem hmem
  rw [σ.partition.parts_sum] at hle
  omega

private lemma parts_toFinset_subset_Icc (σ : Perm α) :
    σ.partition.parts.toFinset ⊆ Finset.Icc 1 (Fintype.card α) := fun j hj ↦ by
  have hmem : j ∈ σ.partition.parts := Multiset.mem_toFinset.mp hj
  exact Finset.mem_Icc.mpr ⟨σ.partition.parts_pos hmem,
    by simpa [σ.partition.parts_sum] using Multiset.le_sum_of_mem hmem⟩

private lemma support_cycleOf_eq_cycleOrbit {σ : Perm α} {x : α} (hfix : σ x ≠ x) :
    (σ.cycleOf x).support = σ.cycleOrbit x := by
  ext y
  simp [mem_support_cycleOf_iff' hfix]

/-- `0 < cycleLengthCount σ j` if and only if some $x \in \alpha$ has `σ.cycleLength x = j`. -/
theorem cycleLengthCount_pos_iff {σ : Perm α} {j : ℕ} :
    0 < cycleLengthCount σ j ↔ ∃ x : α, σ.cycleLength x = j := by
  rw [cycleLengthCount_def, Multiset.count_pos, parts_partition, Multiset.mem_add]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rcases h with hct | hrep
    · obtain ⟨c, hc_val, rfl⟩ := Multiset.mem_map.mp (cycleType_def σ ▸ hct)
      have hc : c ∈ σ.cycleFactorsFinset := hc_val
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have hx_supp : x ∈ σ.support := mem_cycleFactorsFinset_support_le hc hx
      have hc_eq : c = σ.cycleOf x := cycle_is_cycleOf hx hc
      have horb := support_cycleOf_eq_cycleOrbit (mem_support.mp hx_supp)
      exact ⟨x, by simp [Function.comp_apply, ← card_cycleOrbit, ← horb, ← hc_eq]⟩
    · have hj1 : j = 1 := Multiset.eq_of_mem_replicate hrep
      have hne : Fintype.card α - #σ.support ≠ 0 := fun h0 ↦ Multiset.notMem_zero _ (h0 ▸ hrep)
      have hfp : σ.fixedPointFinset.Nonempty := by
        rw [← Finset.card_pos, ← fixedPointCount_def, fixedPointCount_eq_card_sub_card_support]
        omega
      obtain ⟨x, hx⟩ := hfp
      exact ⟨x, hj1 ▸ (cycleLength_eq_one_iff σ x).mpr (mem_fixedPointFinset_iff.mp hx)⟩
  · subst hx
    by_cases hfix : σ x = x
    · right
      have hpos : 0 < Fintype.card α - #σ.support := by
        rw [← fixedPointCount_eq_card_sub_card_support, fixedPointCount_def, Finset.card_pos]
        exact ⟨x, mem_fixedPointFinset_iff.mpr hfix⟩
      exact Multiset.mem_replicate.mpr ⟨hpos.ne', (cycleLength_eq_one_iff σ x).mpr hfix⟩
    · left
      have horb := support_cycleOf_eq_cycleOrbit hfix
      rw [cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hfix),
        by simp [Function.comp_apply, ← card_cycleOrbit, ← horb]⟩

/-- `cycleLengthCount σ j = 0` if and only if no $x \in \alpha$ has `σ.cycleLength x = j`. -/
theorem cycleLengthCount_eq_zero_iff {σ : Perm α} {j : ℕ} :
    cycleLengthCount σ j = 0 ↔ ∀ x : α, σ.cycleLength x ≠ j := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, cycleLengthCount_pos_iff]
  push Not
  rfl

/-- Summing $C_j(\sigma)$ over $1 \le j \le |\alpha|$ recovers `σ.totalCycleCount`. -/
theorem sum_cycleLengthCount_eq_totalCycleCount (σ : Perm α) :
    ∑ j ∈ Finset.Icc 1 (Fintype.card α), cycleLengthCount σ j = σ.totalCycleCount := by
  simp_rw [cycleLengthCount_def]
  rw [← Finset.sum_subset (parts_toFinset_subset_Icc σ) (fun j _ hj ↦
    Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hj)),
    Multiset.toFinset_sum_count_eq, parts_partition, Multiset.card_add, Multiset.card_replicate,
    ← fixedPointCount_eq_card_sub_card_support,
    totalCycleCount_eq_card_cycleType_add_fixedPointCount]

/-- Partition identity $\sum_{j=1}^{|\alpha|} j\,C_j(\sigma) = |\alpha|$. -/
theorem sum_mul_cycleLengthCount_eq_card (σ : Perm α) :
    ∑ j ∈ Finset.Icc 1 (Fintype.card α), j * cycleLengthCount σ j = Fintype.card α := by
  simp_rw [cycleLengthCount_def]
  rw [← Finset.sum_subset (parts_toFinset_subset_Icc σ) (fun j _ hj ↦ by
    rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hj), mul_zero])]
  have hsum := congrArg Multiset.sum (Multiset.toFinset_sum_count_nsmul_eq σ.partition.parts)
  simp only [Multiset.sum_sum, Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul,
    mul_comm _ (_ : ℕ)] at hsum
  exact hsum.trans σ.partition.parts_sum

/-- Group inversion preserves all cycle-length counts. -/
@[simp]
theorem cycleLengthCount_inv (σ : Perm α) (j : ℕ) :
    cycleLengthCount σ⁻¹ j = cycleLengthCount σ j := by
  rw [cycleLengthCount_def, cycleLengthCount_def, parts_partition, parts_partition, cycleType_inv,
    support_inv]

/-- Conjugation preserves all cycle-length counts. -/
@[simp]
theorem cycleLengthCount_conj (τ σ : Perm α) (j : ℕ) :
    cycleLengthCount (τ * σ * τ⁻¹) j = cycleLengthCount σ j := by
  rw [cycleLengthCount_def, cycleLengthCount_def,
    partition_eq_of_isConj.mp (isConj_iff.mpr ⟨τ, rfl⟩).symm]

private lemma count_sum_Icc_replicate (c : ℕ → ℕ) (n k : ℕ) :
    (∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j).count k =
      if k ∈ Finset.Icc 2 n then c k else 0 := by
  rw [Multiset.count_sum']
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [Multiset.count_replicate, ite_eq_right hjk])
      (fun h ↦ absurd hk h), Multiset.count_replicate_self]
  · exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Multiset.count_replicate, ite_eq_right (fun h : j = k ↦ hk (h ▸ hj))]

private lemma cycleLengthCount_forall_eq_iff_cycleType_eq {c : ℕ → ℕ}
    (hc0 : c 0 = 0) (hhi : ∀ j, Fintype.card α < j → c j = 0)
    (hsub : Fintype.card α - (∑ j ∈ Finset.Icc 2 (Fintype.card α),
      Multiset.replicate (c j) j).sum = c 1)
    (σ : Perm α) :
    (∀ j, cycleLengthCount σ j = c j) ↔
      σ.cycleType = ∑ j ∈ Finset.Icc 2 (Fintype.card α), Multiset.replicate (c j) j := by
  set n := Fintype.card α
  set m : Multiset ℕ := ∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j
  refine ⟨fun h ↦ Multiset.ext.mpr fun k ↦ ?_, fun h j ↦ ?_⟩
  · rw [count_sum_Icc_replicate]
    split_ifs with hk
    · rw [← cycleLengthCount_of_two_le σ (Finset.mem_Icc.mp hk).1, h k]
    · by_cases hk2 : k < 2
      · exact Multiset.count_eq_zero.mpr fun hmem ↦
          absurd (two_le_of_mem_cycleType hmem) (by omega)
      · have hkn : n < k := by simp only [Finset.mem_Icc, not_and_or] at hk; omega
        rw [← cycleLengthCount_of_two_le σ (by omega), cycleLengthCount_eq_zero_of_lt_card σ hkn]
  · rcases j with _ | _ | j'
    · rw [cycleLengthCount_zero, hc0]
    · rw [cycleLengthCount_one, fixedPointCount_eq_card_sub_card_support, ← sum_cycleType, h, hsub]
    · by_cases hjn : j' + 2 ≤ n
      · rw [cycleLengthCount_of_two_le σ (by omega), h, count_sum_Icc_replicate,
          ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hjn⟩)]
      · rw [cycleLengthCount_eq_zero_of_lt_card σ (by omega), hhi _ (by omega)]

private lemma prod_Icc_two_mul_factorial_eq (c : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j).prod *
        ∏ j ∈ (∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j).toFinset,
          ((∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j).count j).factorial =
      ∏ j ∈ Finset.Icc 2 n, (j ^ c j * (c j).factorial) := by
  set m : Multiset ℕ := ∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j
  have hm_toFinset : m.toFinset ⊆ Finset.Icc 2 n := fun a ha ↦ by
    obtain ⟨j, hj, haj⟩ := Multiset.mem_sum.mp (Multiset.mem_toFinset.mp ha)
    rwa [Multiset.eq_of_mem_replicate haj]
  have hm_p : m.prod = ∏ j ∈ Finset.Icc 2 n, j ^ c j :=
    (Multiset.prod_sum _ _).trans (Finset.prod_congr rfl fun j _ ↦ Multiset.prod_replicate _ _)
  have hm_f : ∏ j ∈ m.toFinset, (m.count j).factorial =
      ∏ j ∈ Finset.Icc 2 n, (c j).factorial := by
    rw [Finset.prod_subset hm_toFinset (fun j _ hj ↦ by
      rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hj), Nat.factorial_zero])]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [count_sum_Icc_replicate, ite_eq_left hj]
  rw [hm_p, hm_f, ← Finset.prod_mul_distrib]

/-- Cauchy's cycle-count enumeration formula (multiplicative form): for $c(0) = 0$, $c(j) = 0$ for
$j > |\alpha|$, and $\sum_{j=1}^{|\alpha|} j\,c(j) = |\alpha|$,
`#{σ | ∀ j, cycleLengthCount σ j = c j} * ∏ j ∈ Icc 1 |α|, (j ^ c j * (c j)!) = |α|!`. -/
theorem card_filter_cycleLengthCount_mul_eq {c : ℕ → ℕ}
    [DecidablePred fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j]
    (hc0 : c 0 = 0) (hhi : ∀ j, Fintype.card α < j → c j = 0)
    (hsum : ∑ j ∈ Finset.Icc 1 (Fintype.card α), j * c j = Fintype.card α) :
    #(Finset.univ.filter (fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j)) *
      ∏ j ∈ Finset.Icc 1 (Fintype.card α), (j ^ c j * (c j).factorial) =
      (Fintype.card α).factorial := by
  set n := Fintype.card α
  let m : Multiset ℕ := ∑ j ∈ Finset.Icc 2 n, Multiset.replicate (c j) j
  -- Step 1: Verify partition admissibility of `m` (`2 ≤ a` for all `a ∈ m` and `c 1 + m.sum = n`).
  have hm_two : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ by
    obtain ⟨j, hj, haj⟩ := Multiset.mem_sum.mp ha
    exact Multiset.eq_of_mem_replicate haj ▸ (Finset.mem_Icc.mp hj).1
  have hm_sum_eq : c 1 + m.sum = n := by
    have hms : m.sum = ∑ j ∈ Finset.Icc 2 n, j * c j :=
      (Multiset.sum_sum _ _).trans
        (Finset.sum_congr rfl fun j _ ↦ by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm])
    rw [hms]
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp [hn0, hhi 1 (by omega)]
    · have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rwa [hIcc, Finset.sum_insert (by simp), one_mul] at hsum
  have hsub_c1 : n - m.sum = c 1 := by omega
  -- Step 2: Identify the cycle-count fiber with the conjugacy class `{σ | σ.cycleType = m}`.
  have hfilt : Finset.univ.filter (fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j) =
      Finset.univ.filter (fun σ : Perm α ↦ σ.cycleType = m) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cycleLengthCount_forall_eq_iff_cycleType_eq hc0 hhi hsub_c1 σ
  -- Step 3: Factor the centralizer product and apply Mathlib's `card_of_cycleType_mul_eq`.
  have hprod_all : (n - m.sum).factorial * m.prod * (∏ j ∈ m.toFinset, (m.count j).factorial) =
      ∏ j ∈ Finset.Icc 1 n, (j ^ c j * (c j).factorial) := by
    rw [mul_assoc, prod_Icc_two_mul_factorial_eq c n, hsub_c1]
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp [hn0, hhi 1 (by omega)]
    · have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), one_pow, one_mul]
  have hcauchy := card_of_cycleType_mul_eq α m
  rw [ite_eq_left ⟨by omega, hm_two⟩] at hcauchy
  rwa [hfilt, ← hprod_all]

/-- Cauchy's cycle-count enumeration formula (quotient form):
`#{σ | ∀ j, cycleLengthCount σ j = c j} = |α|! / ∏ j ∈ Icc 1 |α|, (j ^ c j * (c j)!)`. -/
theorem card_filter_cycleLengthCount_eq {c : ℕ → ℕ}
    [DecidablePred fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j]
    (hc0 : c 0 = 0) (hhi : ∀ j, Fintype.card α < j → c j = 0)
    (hsum : ∑ j ∈ Finset.Icc 1 (Fintype.card α), j * c j = Fintype.card α) :
    #(Finset.univ.filter (fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j)) =
      (Fintype.card α).factorial /
        ∏ j ∈ Finset.Icc 1 (Fintype.card α), (j ^ c j * (c j).factorial) := by
  have hpos : 0 < ∏ j ∈ Finset.Icc 1 (Fintype.card α), (j ^ c j * (c j).factorial) :=
    Finset.prod_pos fun j hj ↦
      mul_pos (Nat.pow_pos (Finset.mem_Icc.mp hj).1) (Nat.factorial_pos _)
  exact (Nat.div_eq_of_eq_mul_left hpos
    (card_filter_cycleLengthCount_mul_eq hc0 hhi hsum).symm).symm

end CycleLengthCounts

section LongestCycleLength

section WithoutDecidableEq

variable {α : Type*} [Fintype α]

/-- Length $L(\sigma) = \sup_{x \in \alpha} \ell_\sigma(x)$ of the longest cycle of $\sigma$. -/
noncomputable def longestCycleLength (σ : Perm α) : ℕ := Finset.univ.sup σ.cycleLength

/-- Definitional unfolding of `PaperLib.Equiv.Perm.longestCycleLength`. -/
theorem longestCycleLength_def (σ : Perm α) :
    longestCycleLength σ = Finset.univ.sup σ.cycleLength := by
  unfold longestCycleLength
  rfl

/-- On an empty type `α`, `longestCycleLength σ = 0`. -/
@[simp]
theorem longestCycleLength_of_isEmpty [IsEmpty α] (σ : Perm α) : longestCycleLength σ = 0 := by
  rw [longestCycleLength_def, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero]

/-- On any nonempty finite type `α`, the identity permutation has `longestCycleLength 1 = 1`. -/
@[simp]
theorem longestCycleLength_one [Nonempty α] : longestCycleLength (1 : Perm α) = 1 := by
  rw [longestCycleLength_def, (funext fun _ ↦ by simp : (1 : Perm α).cycleLength = fun _ ↦ 1),
    Finset.sup_const Finset.univ_nonempty]

/-- On any nonempty finite type $\alpha$, `1 ≤ longestCycleLength σ`. -/
theorem one_le_longestCycleLength [Nonempty α] (σ : Perm α) : 1 ≤ longestCycleLength σ :=
  let ⟨x⟩ := ‹Nonempty α›
  (σ.one_le_cycleLength x).trans (Finset.le_sup (f := σ.cycleLength) (Finset.mem_univ x))

/-- Every permutation on $\alpha$ has `longestCycleLength` at most $|\alpha|$. -/
theorem longestCycleLength_le_card (σ : Perm α) : longestCycleLength σ ≤ Fintype.card α :=
  longestCycleLength_def σ ▸ Finset.sup_le fun x _ ↦ σ.cycleLength_le_card x

/-- Every point $x \in \alpha$ has cycle length at most `longestCycleLength σ`. -/
theorem cycleLength_le_longestCycleLength (σ : Perm α) (x : α) :
    σ.cycleLength x ≤ longestCycleLength σ :=
  Finset.le_sup (f := σ.cycleLength) (Finset.mem_univ x)

/-- `longestCycleLength σ ≤ k` iff every $x \in \alpha$ has `σ.cycleLength x ≤ k`. -/
theorem longestCycleLength_le_iff {σ : Perm α} {k : ℕ} :
    longestCycleLength σ ≤ k ↔ ∀ x : α, σ.cycleLength x ≤ k := by
  rw [longestCycleLength_def, Finset.sup_le_iff]
  simp

/-- For $k > 0$, `longestCycleLength σ < k` iff every $x \in \alpha$ has `σ.cycleLength x < k`. -/
theorem longestCycleLength_lt_iff_of_pos {σ : Perm α} {k : ℕ} (hk : 0 < k) :
    longestCycleLength σ < k ↔ ∀ x : α, σ.cycleLength x < k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp_rw [Nat.lt_succ_iff]
  exact longestCycleLength_le_iff

/-- Group inversion preserves `longestCycleLength`. -/
@[simp]
theorem longestCycleLength_inv (σ : Perm α) : longestCycleLength σ⁻¹ = longestCycleLength σ := by
  rw [longestCycleLength_def, longestCycleLength_def, (funext (cycleLength_inv σ) : _ = _)]

/-- Conjugation preserves `longestCycleLength`. -/
@[simp]
theorem longestCycleLength_conj (τ σ : Perm α) :
    longestCycleLength (τ * σ * τ⁻¹) = longestCycleLength σ :=
  le_antisymm
    (longestCycleLength_le_iff.mpr fun x ↦
      cycleLength_conj τ σ x ▸ cycleLength_le_longestCycleLength σ (τ⁻¹ x))
    (longestCycleLength_le_iff.mpr fun x ↦
      cycleLength_conj_apply τ σ x ▸ cycleLength_le_longestCycleLength (τ * σ * τ⁻¹) (τ x))

end WithoutDecidableEq

section WithDecidableEq

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For $k \ge 1$, `longestCycleLength σ < k` iff $C_j(\sigma) = 0$ for all $j \ge k$. -/
theorem longestCycleLength_lt_iff_cycleLengthCount_eq_zero {σ : Perm α} {k : ℕ} (hk : 1 ≤ k) :
    longestCycleLength σ < k ↔ ∀ j ≥ k, cycleLengthCount σ j = 0 := by
  rw [longestCycleLength_lt_iff_of_pos hk]
  simp_rw [cycleLengthCount_eq_zero_iff]
  exact ⟨fun h j hj x heq ↦ absurd (heq ▸ h x) (by omega),
    fun h x ↦ not_le.mp fun hle ↦ h (σ.cycleLength x) hle x rfl⟩

/-- `longestCycleLength σ ≤ k` iff $C_j(\sigma) = 0$ for all $j > k$. -/
theorem longestCycleLength_le_iff_cycleLengthCount_eq_zero {σ : Perm α} {k : ℕ} :
    longestCycleLength σ ≤ k ↔ ∀ j > k, cycleLengthCount σ j = 0 := by
  rw [longestCycleLength_le_iff]
  simp_rw [cycleLengthCount_eq_zero_iff]
  exact ⟨fun h j hj x heq ↦ absurd (heq ▸ h x) (by omega),
    fun h x ↦ not_lt.mp fun hlt ↦ h (σ.cycleLength x) hlt x rfl⟩

end WithDecidableEq

end LongestCycleLength

section ChineseRestaurantInsertion

private lemma cycleLength_eq_of_pow_iff {α β : Type*} {τ : Perm α} {σ : Perm β}
    {y : α} {x : β} (h : ∀ m : ℕ, (τ ^ m) y = y ↔ (σ ^ m) x = x) :
    τ.cycleLength y = σ.cycleLength x := by
  have hiff (m : ℕ) : τ.cycleLength y ∣ m ↔ σ.cycleLength x ∣ m := by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd, h m]
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

/-- Chinese-restaurant cycle-insertion equivalence
$\Phi_n : \mathrm{Perm}(\mathrm{Fin}\,n) \times \mathrm{Option}(\mathrm{Fin}\,n) \simeq
\mathrm{Perm}(\mathrm{Fin}(n + 1))$, fixing `Fin.last n` on `none` and inserting `Fin.last n`
immediately after `Fin.castSucc i` on `some i`. -/
def insertCycleOptionEquiv (n : ℕ) : Perm (Fin n) × Option (Fin n) ≃ Perm (Fin (n + 1)) :=
  ((Equiv.prodComm (Perm (Fin n)) (Option (Fin n))).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.inv (Perm (Fin n))))).trans
    (Equiv.Perm.decomposeOption.symm.trans
      ((Equiv.inv (Perm (Option (Fin n)))).trans finSuccEquivLast.symm.permCongr))

section FixedPerm

variable (n : ℕ) (σ : Perm (Fin n))

/-- Starting a new cycle fixes `Fin.last n`. -/
@[simp, grind =]
theorem insertCycleOptionEquiv_none_last :
    insertCycleOptionEquiv n (σ, none) (Fin.last n) = Fin.last n := by
  simp [insertCycleOptionEquiv, Perm.inv_def]

/-- Starting a new cycle acts on `Fin.castSucc x` via `σ`. -/
@[simp, grind =]
theorem insertCycleOptionEquiv_none_castSucc (x : Fin n) :
    insertCycleOptionEquiv n (σ, none) (Fin.castSucc x) = Fin.castSucc (σ x) := by
  simp [insertCycleOptionEquiv, Perm.inv_def]

/-- Inserting `Fin.last n` after `i` sends `Fin.castSucc i` to `Fin.last n`. -/
@[simp, grind =]
theorem insertCycleOptionEquiv_some_self (i : Fin n) :
    insertCycleOptionEquiv n (σ, some i) (Fin.castSucc i) = Fin.last n := by
  simp [insertCycleOptionEquiv, Perm.inv_def, Perm.mul_def]

/-- Inserting `Fin.last n` after `i` sends `Fin.last n` to `Fin.castSucc (σ i)`. -/
@[simp, grind =]
theorem insertCycleOptionEquiv_some_last (i : Fin n) :
    insertCycleOptionEquiv n (σ, some i) (Fin.last n) = Fin.castSucc (σ i) := by
  simp [insertCycleOptionEquiv, Perm.inv_def, Perm.mul_def]

/-- Inserting `Fin.last n` after `i` acts via `σ` on `Fin.castSucc j` for `j ≠ i`. -/
@[simp]
theorem insertCycleOptionEquiv_some_of_ne {i j : Fin n} (h : j ≠ i) :
    insertCycleOptionEquiv n (σ, some i) (Fin.castSucc j) = Fin.castSucc (σ j) := by
  simp [insertCycleOptionEquiv, Perm.inv_def, Perm.mul_def,
    Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none j) ((Option.some_injective _).ne h)]

private lemma pow_insertCycleOptionEquiv_none_castSucc (x : Fin n) :
    ∀ m : ℕ, ((insertCycleOptionEquiv n (σ, none)) ^ m) (Fin.castSucc x) =
      Fin.castSucc ((σ ^ m) x)
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', mul_apply, pow_insertCycleOptionEquiv_none_castSucc x m,
      insertCycleOptionEquiv_none_castSucc, ← mul_apply, ← pow_succ']

/-- The newly inserted singleton cycle at `Fin.last n` has length `1`. -/
@[simp, grind =]
theorem cycleLength_insertCycleOptionEquiv_none_last :
    (insertCycleOptionEquiv n (σ, none)).cycleLength (Fin.last n) = 1 :=
  (cycleLength_eq_one_iff _ _).mpr (insertCycleOptionEquiv_none_last n σ)

/-- Starting a new cycle preserves the cycle length of every existing element `Fin.castSucc x`. -/
@[simp, grind =]
theorem cycleLength_insertCycleOptionEquiv_none_castSucc (x : Fin n) :
    (insertCycleOptionEquiv n (σ, none)).cycleLength (Fin.castSucc x) = σ.cycleLength x :=
  cycleLength_eq_of_pow_iff fun m ↦ by
    rw [pow_insertCycleOptionEquiv_none_castSucc, Fin.castSucc_inj]

private lemma pow_insertCycleOptionEquiv_some_last_of_lt (i : Fin n) :
    ∀ m < σ.cycleLength i,
      ((insertCycleOptionEquiv n (σ, some i)) ^ (m + 1)) (Fin.last n) =
        Fin.castSucc ((σ ^ m) (σ i)) := by
  have ⟨_, hmin⟩ := (cycleLength_eq_iff (σ.one_le_cycleLength i)).mp rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : (σ ^ m) (σ i) ≠ i := fun heq ↦
      hmin (m + 1) (by omega) hm (by simpa [pow_succ] using heq)
    rw [pow_succ' _ (m + 1), mul_apply, ih (by omega), insertCycleOptionEquiv_some_of_ne n σ hne,
      ← mul_apply, ← pow_succ']

private lemma pow_insertCycleOptionEquiv_some_of_not_sameCycle {i x : Fin n}
    (hnot : ¬ σ.SameCycle i x) :
    ∀ m : ℕ, ((insertCycleOptionEquiv n (σ, some i)) ^ m) (Fin.castSucc x) =
      Fin.castSucc ((σ ^ m) x)
  | 0 => rfl
  | m + 1 => by
    have hne : (σ ^ m) x ≠ i := fun heq ↦ hnot (SameCycle.symm ⟨(m : ℤ), by simpa using heq⟩)
    rw [pow_succ', mul_apply, pow_insertCycleOptionEquiv_some_of_not_sameCycle hnot m,
      insertCycleOptionEquiv_some_of_ne n σ hne, ← mul_apply, ← pow_succ']

/-- Inserting `Fin.last n` after `i` gives `Fin.last n` cycle length `σ.cycleLength i + 1`. -/
@[simp, grind =]
theorem cycleLength_insertCycleOptionEquiv_some_last (i : Fin n) :
    (insertCycleOptionEquiv n (σ, some i)).cycleLength (Fin.last n) = σ.cycleLength i + 1 := by
  set k := σ.cycleLength i
  have hk : 1 ≤ k := σ.one_le_cycleLength i
  rw [cycleLength_eq_iff (Nat.succ_pos k)]
  refine ⟨?_, fun m hm0 hmk ↦ ?_⟩
  · have hprev := pow_insertCycleOptionEquiv_some_last_of_lt n σ i (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at hprev
    have hi : (σ ^ (k - 1)) (σ i) = i := σ.injective <| by
      rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel hk]
      change (σ ^ σ.cycleLength i) (σ i) = σ i
      rw [← cycleLength_apply σ i]
      exact pow_cycleLength_apply σ (σ i)
    rw [pow_succ', mul_apply, hprev, hi, insertCycleOptionEquiv_some_self]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    rw [pow_insertCycleOptionEquiv_some_last_of_lt n σ i r (by omega)]
    exact Fin.castSucc_ne_last _

/-- Exact cycle-length update at `Fin.castSucc x` under `insertCycleOptionEquiv n (σ, some i)`. -/
theorem cycleLength_insertCycleOptionEquiv_some_castSucc (i x : Fin n) :
    (insertCycleOptionEquiv n (σ, some i)).cycleLength (Fin.castSucc x) =
      if σ.SameCycle i x then σ.cycleLength x + 1 else σ.cycleLength x := by
  set τ := insertCycleOptionEquiv n (σ, some i)
  split_ifs with hsc
  · have hsc' : σ.SameCycle (σ i) x := (sameCycle_apply_left.mpr (SameCycle.refl σ i)).trans hsc
    obtain ⟨r, hr, rfl⟩ := (σ.isCycleOn_cycleOrbit (σ i)).exists_pow_eq
      (self_mem_cycleOrbit σ (σ i)) (mem_cycleOrbit_iff.mpr hsc')
    rw [card_cycleOrbit, cycleLength_apply] at hr
    have hτ_sc : τ.SameCycle (Fin.last n) (Fin.castSucc ((σ ^ r) (σ i))) :=
      ⟨(r + 1 : ℕ), by
        rw [zpow_natCast]
        exact pow_insertCycleOptionEquiv_some_last_of_lt n σ i r hr⟩
    rw [← hτ_sc.cycleLength_eq, cycleLength_insertCycleOptionEquiv_some_last, hsc.cycleLength_eq]
  · exact cycleLength_eq_of_pow_iff fun m ↦ by
      rw [pow_insertCycleOptionEquiv_some_of_not_sameCycle n σ hsc, Fin.castSucc_inj]

/-- Starting a new cycle (`c = none`) increments `totalCycleCount` by $1$. -/
@[simp, grind =]
theorem totalCycleCount_insertCycleOptionEquiv_none :
    (insertCycleOptionEquiv n (σ, none)).totalCycleCount = σ.totalCycleCount + 1 := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, Nat.cast_one, ← sum_inv_cycleLength_rat_eq_totalCycleCount,
    ← sum_inv_cycleLength_rat_eq_totalCycleCount, Fin.sum_univ_castSucc]
  simp

/-- Inserting into the existing cycle of `i` (`c = some i`) preserves `totalCycleCount`. -/
@[simp, grind =]
theorem totalCycleCount_insertCycleOptionEquiv_some (i : Fin n) :
    (insertCycleOptionEquiv n (σ, some i)).totalCycleCount = σ.totalCycleCount := by
  apply Nat.cast_injective (R := ℚ)
  rw [← sum_inv_cycleLength_rat_eq_totalCycleCount, ← sum_inv_cycleLength_rat_eq_totalCycleCount,
    Fin.sum_univ_castSucc, cycleLength_insertCycleOptionEquiv_some_last]
  simp_rw [cycleLength_insertCycleOptionEquiv_some_castSucc]
  -- Step 1: Split the `Fin n` sum into `σ.SameCycle i` and its complement.
  rw [(Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := σ.SameCycle i)
        (f := fun x : Fin n ↦
          ((if σ.SameCycle i x then σ.cycleLength x + 1 else σ.cycleLength x : ℕ) : ℚ)⁻¹)).symm,
    (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := σ.SameCycle i)
        (f := fun x : Fin n ↦ (σ.cycleLength x : ℚ)⁻¹)).symm]
  -- Step 2: Evaluate the orbit sums inside `σ.cycleOrbit i` and match the complement pointwise.
  have hsame_lhs : ∑ x ∈ Finset.univ.filter (σ.SameCycle i),
      ((if σ.SameCycle i x then σ.cycleLength x + 1 else σ.cycleLength x : ℕ) : ℚ)⁻¹ =
      (σ.cycleLength i : ℚ) * ((σ.cycleLength i + 1 : ℕ) : ℚ)⁻¹ := by
    rw [← cycleOrbit_def, Finset.sum_congr rfl fun x hx ↦ by
      have hsc := mem_cycleOrbit_iff.mp hx
      rw [ite_eq_left hsc, ← hsc.cycleLength_eq]]
    rw [Finset.sum_const, card_cycleOrbit, nsmul_eq_mul]
  have hsame_rhs : ∑ x ∈ Finset.univ.filter (σ.SameCycle i), (σ.cycleLength x : ℚ)⁻¹ = 1 := by
    rw [← cycleOrbit_def, Finset.sum_congr rfl fun x hx ↦ by
      rw [← (mem_cycleOrbit_iff.mp hx).cycleLength_eq]]
    rw [Finset.sum_const, card_cycleOrbit, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (σ.cycleLength_pos i).ne')
  have hdiff : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ σ.SameCycle i x),
      ((if σ.SameCycle i x then σ.cycleLength x + 1 else σ.cycleLength x : ℕ) : ℚ)⁻¹ =
      ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ σ.SameCycle i x), (σ.cycleLength x : ℚ)⁻¹ :=
    Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_filter.mp hx).2]
  have hcomb : (σ.cycleLength i : ℚ) * ((σ.cycleLength i + 1 : ℕ) : ℚ)⁻¹ +
      ((σ.cycleLength i + 1 : ℕ) : ℚ)⁻¹ = 1 := by
    have hne : ((σ.cycleLength i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    calc
      _ = ((σ.cycleLength i + 1 : ℕ) : ℚ) * ((σ.cycleLength i + 1 : ℕ) : ℚ)⁻¹ := by
        push_cast; ring
      _ = 1 := mul_inv_cancel₀ hne
  rw [hsame_lhs, hsame_rhs, hdiff]
  linarith

/-- At `c = none`, the longest cycle length is `max (longestCycleLength σ) 1`. -/
theorem longestCycleLength_insertCycleOptionEquiv_none :
    longestCycleLength (insertCycleOptionEquiv n (σ, none)) = max (longestCycleLength σ) 1 := by
  set τ := insertCycleOptionEquiv n (σ, none)
  refine le_antisymm (longestCycleLength_le_iff.mpr <|
      Fin.lastCases (by simp [τ]) fun x ↦ by simp [τ, cycleLength_le_longestCycleLength σ x])
    (max_le (longestCycleLength_le_iff.mpr fun x ↦ by
        simpa [τ] using cycleLength_le_longestCycleLength τ x.castSucc)
      (by simpa [τ] using cycleLength_le_longestCycleLength τ (Fin.last n)))

/-- At `c = some i`, the longest cycle length is
`max (longestCycleLength σ) (σ.cycleLength i + 1)`. -/
theorem longestCycleLength_insertCycleOptionEquiv_some (i : Fin n) :
    longestCycleLength (insertCycleOptionEquiv n (σ, some i)) =
      max (longestCycleLength σ) (σ.cycleLength i + 1) := by
  set τ := insertCycleOptionEquiv n (σ, some i)
  refine le_antisymm ?_
    (max_le ?_ (by simpa [τ] using cycleLength_le_longestCycleLength τ (Fin.last n)))
  · refine longestCycleLength_le_iff.mpr <| Fin.lastCases (by simp [τ]) fun x ↦ ?_
    rw [cycleLength_insertCycleOptionEquiv_some_castSucc]
    split_ifs with hsc
    · exact hsc.cycleLength_eq ▸ le_max_right _ _
    · exact (cycleLength_le_longestCycleLength σ x).trans (le_max_left _ _)
  · refine longestCycleLength_le_iff.mpr fun x ↦ ?_
    have hle : σ.cycleLength x ≤ τ.cycleLength (Fin.castSucc x) := by
      rw [cycleLength_insertCycleOptionEquiv_some_castSucc]
      split_ifs <;> omega
    exact hle.trans (cycleLength_le_longestCycleLength τ _)

/-- Chinese-restaurant cycle insertion never decreases `longestCycleLength`. -/
theorem longestCycleLength_le_insertCycleOptionEquiv (c : Option (Fin n)) :
    longestCycleLength σ ≤ longestCycleLength (insertCycleOptionEquiv n (σ, c)) := by
  cases c with
  | none => rw [longestCycleLength_insertCycleOptionEquiv_none]; exact le_max_left _ _
  | some i => rw [longestCycleLength_insertCycleOptionEquiv_some]; exact le_max_left _ _

/-- Chinese-restaurant cycle insertion increases `longestCycleLength` by at most $1$. -/
theorem longestCycleLength_insertCycleOptionEquiv_le (c : Option (Fin n)) :
    longestCycleLength (insertCycleOptionEquiv n (σ, c)) ≤ longestCycleLength σ + 1 := by
  cases c with
  | none =>
    rw [longestCycleLength_insertCycleOptionEquiv_none]
    exact max_le (Nat.le_succ _) (Nat.le_add_left 1 _)
  | some i =>
    rw [longestCycleLength_insertCycleOptionEquiv_some]
    exact max_le (Nat.le_succ _) (Nat.add_le_add_right (cycleLength_le_longestCycleLength σ i) 1)

end FixedPerm

end ChineseRestaurantInsertion

section EwensDistribution

/-- Rising factorial $\theta^{\overline{n}} = \prod_{i=0}^{n-1} (\theta + i)$ in a commutative
semiring $R$. -/
@[expose] def risingFactorial {R : Type*} [CommSemiring R] (θ : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (θ + (i : R))

/-- Definitional unfolding of `PaperLib.Equiv.Perm.risingFactorial`. -/
theorem risingFactorial_def {R : Type*} [CommSemiring R] (θ : R) (n : ℕ) :
    risingFactorial θ n = ∏ i ∈ Finset.range n, (θ + (i : R)) := rfl

/-- The `0`-th rising factorial equals `1`. -/
@[simp, grind =]
theorem risingFactorial_zero {R : Type*} [CommSemiring R] (θ : R) : risingFactorial θ 0 = 1 := by
  simp [risingFactorial_def]

/-- Step recurrence $\theta^{\overline{n+1}} = \theta^{\overline{n}} (\theta + n)$. -/
theorem risingFactorial_succ {R : Type*} [CommSemiring R] (θ : R) (n : ℕ) :
    risingFactorial θ (n + 1) = risingFactorial θ n * (θ + (n : R)) := by
  rw [risingFactorial_def, risingFactorial_def, Finset.prod_range_succ]

/-- At `θ = 1`, `risingFactorial 1 n` equals `n!`. -/
@[simp]
theorem risingFactorial_one_eq_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    risingFactorial (1 : R) n = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [risingFactorial_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      add_comm (1 : R), mul_comm]

/-- For real $\theta > 0$ and any $n \in \mathbb{N}$, `0 < risingFactorial θ n`. -/
theorem risingFactorial_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : 0 < risingFactorial θ n :=
  risingFactorial_def θ n ▸ Finset.prod_pos fun _ _ ↦ by positivity

/-- Gamma identity $\theta^{\overline{n}}\,\Gamma(\theta) = \Gamma(\theta + n)$ for $\theta > 0$. -/
theorem risingFactorial_mul_gamma {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    risingFactorial θ n * Real.Gamma θ = Real.Gamma (θ + (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [risingFactorial_succ, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_comm]

private lemma pow_permCongr_apply {α β : Type*} (e : α ≃ β) (σ : Perm α) (x : α) :
    ∀ m : ℕ, ((e.permCongr σ) ^ m) (e x) = e ((σ ^ m) x)
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', mul_apply, pow_permCongr_apply e σ x m, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, ← mul_apply, ← pow_succ']

private lemma cycleLength_permCongr_apply {α β : Type*} (e : α ≃ β) (σ : Perm α) (x : α) :
    (e.permCongr σ).cycleLength (e x) = σ.cycleLength x :=
  cycleLength_eq_of_pow_iff fun m ↦ by
    rw [pow_permCongr_apply, e.injective.eq_iff]

private lemma totalCycleCount_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).totalCycleCount = σ.totalCycleCount := by
  apply Nat.cast_injective (R := ℚ)
  rw [← sum_inv_cycleLength_rat_eq_totalCycleCount, ← sum_inv_cycleLength_rat_eq_totalCycleCount,
    ← Equiv.sum_comp e]
  simp_rw [cycleLength_permCongr_apply]

private lemma sum_pow_totalCycleCount_fin {R : Type*} [CommSemiring R] (θ : R) :
    ∀ n : ℕ, ∑ σ : Perm (Fin n), θ ^ σ.totalCycleCount = risingFactorial θ n
  | 0 => by simp [Subsingleton.elim _ (1 : Perm (Fin 0))]
  | n + 1 => by
    rw [← Equiv.sum_comp (insertCycleOptionEquiv n), Fintype.sum_prod_type]
    have hinner (σ : Perm (Fin n)) :
        (∑ c : Option (Fin n), θ ^ (insertCycleOptionEquiv n (σ, c)).totalCycleCount) =
          θ ^ σ.totalCycleCount * (θ + (n : R)) := by
      rw [Fintype.sum_option, totalCycleCount_insertCycleOptionEquiv_none]
      simp_rw [totalCycleCount_insertCycleOptionEquiv_some]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ, nsmul_eq_mul,
        mul_comm (n : R), ← mul_add]
    simp_rw [hinner, ← Finset.sum_mul, sum_pow_totalCycleCount_fin θ n, risingFactorial_succ]

/-- Unsigned Stirling cycle-generating polynomial identity over any commutative semiring $R$:
$\sum_{\sigma \in \mathrm{Perm}(\alpha)} \theta^{C(\sigma)} = \theta^{\overline{|\alpha|}}$. -/
theorem sum_pow_totalCycleCount (α : Type*) [Fintype α] [DecidableEq α] {R : Type*}
    [CommSemiring R] (θ : R) :
    ∑ σ : Perm α, θ ^ σ.totalCycleCount = risingFactorial θ (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← sum_pow_totalCycleCount_fin θ (Fintype.card α), ← Equiv.sum_comp e.permCongr]
  simp_rw [totalCycleCount_permCongr]

section EwensWeightsAndPMF

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- Real Ewens probability weight $\theta^{C(\sigma)} / \theta^{\overline{|\alpha|}}$ on
`Perm α` (totalized across all `θ : ℝ`, returning `0` at nonpositive integer poles). -/
noncomputable def ewensProb (θ : ℝ) (σ : Perm α) : ℝ :=
  θ ^ σ.totalCycleCount / risingFactorial θ (Fintype.card α)

variable (α) in
/-- Definitional unfolding of `PaperLib.Equiv.Perm.ewensProb`. -/
theorem ewensProb_def (θ : ℝ) (σ : Perm α) :
    ewensProb α θ σ = θ ^ σ.totalCycleCount / risingFactorial θ (Fintype.card α) := by
  unfold ewensProb
  rfl

/-- For $\theta > 0$, every permutation in `Perm α` has strictly positive Ewens weight. -/
theorem ewensProb_pos {θ : ℝ} (hθ : 0 < θ) (σ : Perm α) : 0 < ewensProb α θ σ :=
  ewensProb_def α θ σ ▸ div_pos (pow_pos hθ _) (risingFactorial_pos hθ _)

/-- For $\theta \ge 0$, every permutation in `Perm α` has nonnegative Ewens weight. -/
theorem ewensProb_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (σ : Perm α) : 0 ≤ ewensProb α θ σ := by
  rw [ewensProb_def, risingFactorial_def]
  exact div_nonneg (pow_nonneg hθ _) (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For $\theta > 0$, the Ewens weights `ewensProb α θ` sum to $1$ over `Perm α`. -/
theorem sum_ewensProb {θ : ℝ} (hθ : 0 < θ) : ∑ σ : Perm α, ewensProb α θ σ = 1 := by
  simp_rw [ewensProb_def, ← Finset.sum_div, sum_pow_totalCycleCount]
  exact div_self (risingFactorial_pos hθ _).ne'

/-- At $\theta = 1$, every permutation in `Perm α` has uniform Ewens weight $(|\alpha|!)^{-1}$. -/
@[simp]
theorem ewensProb_one (σ : Perm α) : ewensProb α 1 σ = ((Fintype.card α).factorial : ℝ)⁻¹ := by
  rw [ewensProb_def, one_pow, risingFactorial_one_eq_factorial, one_div]

variable (α) in
/-- The Ewens probability mass function on `Perm α` for parameter $\theta > 0$. -/
noncomputable def ewensPMF {θ : ℝ} (hθ : 0 < θ) : PMF (Perm α) :=
  ⟨fun σ ↦ ENNReal.ofReal (ewensProb α θ σ), by
    have hsum : ∑ σ : Perm α, ENNReal.ofReal (ewensProb α θ σ) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ ewensProb_nonneg hθ.le σ),
        sum_ewensProb hθ, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluation of `ewensPMF α hθ` at `σ`. -/
@[simp, grind =]
theorem ewensPMF_apply {θ : ℝ} (hθ : 0 < θ) (σ : Perm α) :
    ewensPMF α hθ σ = ENNReal.ofReal (ewensProb α θ σ) := by
  unfold ewensPMF
  rfl

/-- Real mass of `ewensPMF α hθ` at $\sigma$ equals `ewensProb α θ σ`. -/
@[grind =]
theorem toReal_ewensPMF_apply {θ : ℝ} (hθ : 0 < θ) (σ : Perm α) :
    (ewensPMF α hθ σ).toReal = ewensProb α θ σ := by
  rw [ewensPMF_apply, ENNReal.toReal_ofReal (ewensProb_nonneg hθ.le σ)]

/-- The **Ewens sampling formula** (sum form): for $\theta > 0$, $c(0) = 0$, $c(j) = 0$ for
$j > |\alpha|$, and $\sum_{j=1}^{|\alpha|} j\,c(j) = |\alpha|$, summing `ewensProb α θ` over
`{σ | ∀ j, cycleLengthCount σ j = c j}` yields
$\frac{|\alpha|!}{\theta^{\overline{|\alpha|}}}
\prod_{j=1}^{|\alpha|} \frac{(\theta / j)^{c(j)}}{c(j)!}$. -/
theorem sum_ewensProb_filter_cycleLengthCount_eq {θ : ℝ} (hθ : 0 < θ) {c : ℕ → ℕ}
    [DecidablePred fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j]
    (hc0 : c 0 = 0) (hhi : ∀ j, Fintype.card α < j → c j = 0)
    (hsum : ∑ j ∈ Finset.Icc 1 (Fintype.card α), j * c j = Fintype.card α) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j),
      ewensProb α θ σ =
      ((Fintype.card α).factorial : ℝ) / risingFactorial θ (Fintype.card α) *
        ∏ j ∈ Finset.Icc 1 (Fintype.card α), ((θ / (j : ℝ)) ^ c j / ((c j).factorial : ℝ)) := by
  set n := Fintype.card α
  set S := Finset.univ.filter (fun σ : Perm α ↦ ∀ j, cycleLengthCount σ j = c j)
  -- Step 1: Note `ewensProb α θ σ` is constant across the cycle-count fiber `S`.
  have hconst : ∀ σ ∈ S,
      ewensProb α θ σ = (∏ j ∈ Finset.Icc 1 n, θ ^ c j) / risingFactorial θ n := fun σ hσ ↦ by
    have htot : σ.totalCycleCount = ∑ j ∈ Finset.Icc 1 n, c j :=
      (sum_cycleLengthCount_eq_totalCycleCount σ).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ (Finset.mem_filter.mp hσ).2 j)
    rw [ewensProb_def, htot, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Step 2: Substitute Cauchy's fiber cardinality `#S` and combine factors.
  have hcauchy : (#S : ℝ) * ∏ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ c j * ((c j).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    exact_mod_cast card_filter_cycleLengthCount_mul_eq (α := α) hc0 hhi hsum
  have hden_pos : 0 < ∏ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ c j * ((c j).factorial : ℝ)) :=
    Finset.prod_pos fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
      positivity
  have hcard : (#S : ℝ) =
      (n.factorial : ℝ) / ∏ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ c j * ((c j).factorial : ℝ)) :=
    eq_div_of_mul_eq hden_pos.ne' hcauchy
  have hprod : (∏ j ∈ Finset.Icc 1 n, θ ^ c j) /
      (∏ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ c j * ((c j).factorial : ℝ))) =
      ∏ j ∈ Finset.Icc 1 n, ((θ / (j : ℝ)) ^ c j / ((c j).factorial : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [div_mul_eq_div_div, div_pow]
  have hrf_ne : risingFactorial θ n ≠ 0 := (risingFactorial_pos hθ n).ne'
  rw [hcard, ← hprod]
  field_simp [hden_pos.ne', hrf_ne]

end EwensWeightsAndPMF

/-- Projective CRP marginal consistency: for $\theta > 0$, summing the $(n + 1)$-point Ewens
weights over `Option (Fin n)` above $\sigma$ recovers `ewensProb (Fin n) θ σ`. -/
theorem sum_option_ewensProb_insertCycleOptionEquiv {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    (σ : Perm (Fin n)) :
    ∑ c : Option (Fin n), ewensProb (Fin (n + 1)) θ (insertCycleOptionEquiv n (σ, c)) =
      ewensProb (Fin n) θ σ := by
  simp_rw [ewensProb_def, Fintype.card_fin]
  rw [← Finset.sum_div, Fintype.sum_option, totalCycleCount_insertCycleOptionEquiv_none]
  simp_rw [totalCycleCount_insertCycleOptionEquiv_some]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ, nsmul_eq_mul,
    mul_comm (n : ℝ), ← mul_add, risingFactorial_succ]
  exact mul_div_mul_right _ _ (by positivity)

/-- Monotonicity of longest-cycle expectations in $n$: for $\theta > 0$ and monotone
$g : \mathbb{N} \to \mathbb{R}$,
$\mathbb{E}_n^\theta[g(L_n)] \le \mathbb{E}_{n+1}^\theta[g(L_{n+1})]$. -/
theorem sum_ewensProb_longestCycleLength_mono {θ : ℝ} (hθ : 0 < θ) (n : ℕ) {g : ℕ → ℝ}
    (hg : Monotone g) :
    ∑ σ : Perm (Fin n), ewensProb (Fin n) θ σ * g (longestCycleLength σ) ≤
      ∑ τ : Perm (Fin (n + 1)), ewensProb (Fin (n + 1)) θ τ * g (longestCycleLength τ) := by
  rw [← Equiv.sum_comp (insertCycleOptionEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [← sum_option_ewensProb_insertCycleOptionEquiv hθ n σ, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left (hg (longestCycleLength_le_insertCycleOptionEquiv n σ c))
      (ewensProb_nonneg hθ.le _)

/-- Monotonicity of nonnegative integer moments $\mathbb{E}_n^\theta[L_n^k]$ ($k \in \mathbb{N}$)
of the longest cycle length under the Ewens distribution ($\theta > 0$). -/
theorem sum_ewensProb_pow_longestCycleLength_mono {θ : ℝ} (hθ : 0 < θ) (n k : ℕ) :
    ∑ σ : Perm (Fin n), ewensProb (Fin n) θ σ * (longestCycleLength σ : ℝ) ^ k ≤
      ∑ τ : Perm (Fin (n + 1)),
        ewensProb (Fin (n + 1)) θ τ * (longestCycleLength τ : ℝ) ^ k :=
  sum_ewensProb_longestCycleLength_mono hθ n (g := fun m : ℕ ↦ (m : ℝ) ^ k)
    fun _ _ h ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) k

private lemma sum_ewensProb_totalCycleCount_fin {θ : ℝ} (hθ : 0 < θ) :
    ∀ n : ℕ, ∑ σ : Perm (Fin n), ewensProb (Fin n) θ σ * (σ.totalCycleCount : ℝ) =
      ∑ i ∈ Finset.range n, θ / (θ + (i : ℝ))
  | 0 => by simp [Subsingleton.elim _ (1 : Perm (Fin 0))]
  | n + 1 => by
    rw [← Equiv.sum_comp (insertCycleOptionEquiv n), Fintype.sum_prod_type]
    have hinner (σ : Perm (Fin n)) :
        (∑ c : Option (Fin n), ewensProb (Fin (n + 1)) θ (insertCycleOptionEquiv n (σ, c)) *
          ((insertCycleOptionEquiv n (σ, c)).totalCycleCount : ℝ)) =
          ewensProb (Fin n) θ σ * (σ.totalCycleCount : ℝ) +
            ewensProb (Fin n) θ σ * (θ / (θ + (n : ℝ))) := by
      have hnone : ewensProb (Fin (n + 1)) θ (insertCycleOptionEquiv n (σ, none)) =
          ewensProb (Fin n) θ σ * (θ / (θ + (n : ℝ))) := by
        simp_rw [ewensProb_def, Fintype.card_fin, totalCycleCount_insertCycleOptionEquiv_none,
          pow_succ, risingFactorial_succ, mul_div_mul_comm]
      rw [← hnone, ← sum_option_ewensProb_insertCycleOptionEquiv hθ n σ, Finset.sum_mul,
        Fintype.sum_option, Fintype.sum_option, totalCycleCount_insertCycleOptionEquiv_none]
      simp_rw [totalCycleCount_insertCycleOptionEquiv_some]
      push_cast
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ewensProb hθ, one_mul,
      sum_ewensProb_totalCycleCount_fin hθ n, Finset.sum_range_succ]

/-- Harmonic total-cycle expectation (sum form): for $\theta > 0$ on any finite type $\alpha$,
$\sum_{\sigma \in \mathrm{Perm}(\alpha)} w_\alpha^\theta(\sigma)\,C(\sigma)
= \sum_{i=0}^{|\alpha|-1} \frac{\theta}{\theta + i}$. -/
theorem sum_ewensProb_totalCycleCount {α : Type*} [Fintype α] [DecidableEq α] {θ : ℝ}
    (hθ : 0 < θ) :
    ∑ σ : Perm α, ewensProb α θ σ * (σ.totalCycleCount : ℝ) =
      ∑ i ∈ Finset.range (Fintype.card α), θ / (θ + (i : ℝ)) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← sum_ewensProb_totalCycleCount_fin hθ (Fintype.card α), ← Equiv.sum_comp e.permCongr]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp only [ewensProb_def, Fintype.card_fin, totalCycleCount_permCongr]

section EwensMeasure

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace (Perm α)]

variable (α) in
/-- The Ewens measure $\mathbb{P}_\alpha^\theta$ on `Perm α` (`(ewensPMF α hθ).toMeasure` for
$\theta > 0$, totalized to `0` for $\theta \le 0$). -/
noncomputable def ewensMeasure (θ : ℝ) : Measure (Perm α) :=
  if hθ : 0 < θ then (ewensPMF α hθ).toMeasure else 0

variable (α) in
/-- Definitional unfolding of `PaperLib.Equiv.Perm.ewensMeasure`. -/
theorem ewensMeasure_def (θ : ℝ) :
    ewensMeasure α θ = if hθ : 0 < θ then (ewensPMF α hθ).toMeasure else 0 := by
  unfold ewensMeasure
  rfl

/-- For $\theta > 0$, `ewensMeasure α θ = (ewensPMF α hθ).toMeasure`. -/
theorem ewensMeasure_of_pos {θ : ℝ} (hθ : 0 < θ) :
    ewensMeasure α θ = (ewensPMF α hθ).toMeasure := by rw [ewensMeasure_def, dite_eq_left hθ]

/-- For $\theta \le 0$, the totalized `ewensMeasure α θ` equals `0`. -/
@[simp]
theorem ewensMeasure_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : ewensMeasure α θ = 0 := by
  rw [ewensMeasure_def, dite_eq_right (not_lt.mpr hθ)]

/-- For $\theta > 0$, `ewensMeasure α θ` is a probability measure on `Perm α`. -/
theorem isProbabilityMeasure_ewensMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (ewensMeasure α θ) := by rw [ewensMeasure_of_pos hθ]; infer_instance

section SingletonMeasurable

variable [MeasurableSingletonClass (Perm α)]

/-- Real singleton mass of `ewensMeasure α θ` at `σ` equals `ewensProb α θ σ` for `θ > 0`. -/
@[simp, grind =]
theorem ewensMeasure_real_singleton {θ : ℝ} (hθ : 0 < θ) (σ : Perm α) :
    (ewensMeasure α θ).real {σ} = ewensProb α θ σ := by
  rw [ewensMeasure_of_pos hθ, measureReal_def,
    PMF.toMeasure_apply_singleton _ σ (measurableSet_singleton σ), toReal_ewensPMF_apply]

/-- Real finset mass `(ewensMeasure α θ).real s = ∑ σ ∈ s, ewensProb α θ σ` for $\theta > 0$. -/
theorem ewensMeasure_real_finset {θ : ℝ} (hθ : 0 < θ) (s : Finset (Perm α)) :
    (ewensMeasure α θ).real s = ∑ σ ∈ s, ewensProb α θ σ := by
  rw [ewensMeasure_of_pos hθ, measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun σ _ ↦ PMF.apply_ne_top _ σ)]
  simp_rw [toReal_ewensPMF_apply]

/-- Real event mass `(ewensMeasure α θ).real {σ | P σ}` as a filtered sum of `ewensProb α θ`. -/
theorem ewensMeasure_real_setOf {θ : ℝ} (hθ : 0 < θ) (P : Perm α → Prop) [DecidablePred P] :
    (ewensMeasure α θ).real {σ : Perm α | P σ} = ∑ σ ∈ Finset.univ.filter P, ewensProb α θ σ := by
  have hcoe :
      {σ : Perm α | P σ} = ((Finset.univ.filter P : Finset (Perm α)) : Set (Perm α)) := by
    ext σ; simp
  rw [hcoe, ewensMeasure_real_finset hθ]

/-- Bochner expectation of $f : \mathrm{Perm}(\alpha) \to \mathbb{R}$ under `ewensMeasure α θ`
($\theta > 0$) equals $\sum_\sigma \mathrm{ewensProb}\,\alpha\,\theta\,\sigma \cdot f(\sigma)$. -/
theorem integral_ewensMeasure_eq_sum {θ : ℝ} (hθ : 0 < θ) (f : Perm α → ℝ) :
    ∫ σ, f σ ∂ewensMeasure α θ = ∑ σ : Perm α, ewensProb α θ σ * f σ := by
  rw [ewensMeasure_of_pos hθ, PMF.integral_eq_sum]
  simp_rw [toReal_ewensPMF_apply, smul_eq_mul]

variable (α) in
/-- At $\theta = 1$, `ewensMeasure α 1` coincides with `uniformMeasure α`. -/
@[simp]
theorem ewensMeasure_one_eq_uniformMeasure : ewensMeasure α 1 = uniformMeasure α := by
  rw [ewensMeasure_of_pos zero_lt_one, PMF.toMeasure_eq_iff_eq_toPMF]
  ext σ
  rw [ewensPMF_apply, Measure.toPMF_apply, uniformMeasure_singleton, ewensProb_one,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- The **Ewens sampling formula** (measure form): for $\theta > 0$, $c(0) = 0$, $c(j) = 0$ for
$j > |\alpha|$, and $\sum_{j=1}^{|\alpha|} j\,c(j) = |\alpha|$,
`(ewensMeasure α θ).real {σ | ∀ j, cycleLengthCount σ j = c j}` equals
$\frac{|\alpha|!}{\theta^{\overline{|\alpha|}}} \prod_{j=1}^{|\alpha|}
\frac{(\theta / j)^{c(j)}}{c(j)!}$. -/
theorem ewensMeasure_real_cycleLengthCount_eq {θ : ℝ} (hθ : 0 < θ) {c : ℕ → ℕ}
    (hc0 : c 0 = 0) (hhi : ∀ j, Fintype.card α < j → c j = 0)
    (hsum : ∑ j ∈ Finset.Icc 1 (Fintype.card α), j * c j = Fintype.card α) :
    (ewensMeasure α θ).real {σ : Perm α | ∀ j, cycleLengthCount σ j = c j} =
      ((Fintype.card α).factorial : ℝ) / risingFactorial θ (Fintype.card α) *
        ∏ j ∈ Finset.Icc 1 (Fintype.card α), ((θ / (j : ℝ)) ^ c j / ((c j).factorial : ℝ)) := by
  classical
  rw [ewensMeasure_real_setOf hθ, sum_ewensProb_filter_cycleLengthCount_eq hθ hc0 hhi hsum]

/-- Harmonic total-cycle expectation (Bochner integral form): for $\theta > 0$,
$\int C(\sigma)\,d\mathbb{P}_\alpha^\theta = \sum_{i=0}^{|\alpha|-1} \frac{\theta}{\theta + i}$. -/
theorem integral_totalCycleCount_ewensMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ σ, (σ.totalCycleCount : ℝ) ∂ewensMeasure α θ =
      ∑ i ∈ Finset.range (Fintype.card α), θ / (θ + (i : ℝ)) := by
  rw [integral_ewensMeasure_eq_sum hθ, sum_ewensProb_totalCycleCount hθ]

end SingletonMeasurable

end EwensMeasure

end EwensDistribution

section FinThreeBenchmarks

/-- On `Fin 3` at $\theta = 2$, the identity permutation carries Ewens weight $1 / 3$. -/
theorem ewensProb_two_one_fin_three : ewensProb (Fin 3) 2 1 = 1 / 3 := by
  rw [ewensProb_def, totalCycleCount_one_fin_three, Fintype.card_fin, risingFactorial_def]
  norm_num [Finset.prod_range_succ]

/-- On `Fin 3` at $\theta = 2$, the $3$-cycle `finRotate 3` carries Ewens weight $1 / 12$. -/
theorem ewensProb_two_finRotate_three : ewensProb (Fin 3) 2 (finRotate 3) = 1 / 12 := by
  rw [ewensProb_def, totalCycleCount_finRotate_three, Fintype.card_fin, risingFactorial_def]
  norm_num [Finset.prod_range_succ]

/-- Active probability-space benchmark on `Perm (Fin 3)` at $\theta = 2$ realizing non-uniform
singleton masses $1 / 3$ at `1` and $1 / 12$ at `finRotate 3` with mean cycle count $13 / 6$. -/
theorem exists_measurableSpace_ewensMeasure_fin_three :
    ∃ (m : MeasurableSpace (Perm (Fin 3))),
      @IsProbabilityMeasure (Perm (Fin 3)) m (@ewensMeasure (Fin 3) _ _ m 2) ∧
      (@ewensMeasure (Fin 3) _ _ m 2).real {1} = 1 / 3 ∧
      (@ewensMeasure (Fin 3) _ _ m 2).real {finRotate 3} = 1 / 12 ∧
      (∫ σ, (σ.totalCycleCount : ℝ) ∂@ewensMeasure (Fin 3) _ _ m 2) = 13 / 6 := by
  let instMS : MeasurableSpace (Perm (Fin 3)) := ⊤
  have instMSC : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  refine ⟨instMS, isProbabilityMeasure_ewensMeasure zero_lt_two,
    by rw [ewensMeasure_real_singleton zero_lt_two, ewensProb_two_one_fin_three],
    by rw [ewensMeasure_real_singleton zero_lt_two, ewensProb_two_finRotate_three], ?_⟩
  rw [integral_totalCycleCount_ewensMeasure zero_lt_two, Fintype.card_fin]
  norm_num [Finset.sum_range_succ]

end FinThreeBenchmarks

end PaperLib.Equiv.Perm
