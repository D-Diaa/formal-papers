module

public import PaperLib.Order.MobiusInversion.MaximalChainBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Grade

/-!
# Boolean Chain Enumeration, Ordered Bell Numbers, and Exponential-Factorial Bounds

This module develops exact maximal-chain and strict-chain enumeration on finite Boolean intervals
together with the algebraic and analytic theory of ordered Bell (Fubini) numbers:

- **Maximal chains in finite Boolean intervals**: for any finite subsets $s \subseteq t$ of an
  arbitrary index type $\iota$, the number of maximal chains in the interval $[s, t] \subseteq
  \mathrm{Finset}\,\iota$ equals $|t \setminus s|!$ (`PosetChain.card_maximalChainFinsetsIcc_finset`
  and `PosetChain.card_maximalChainFinsetsIcc_finset_univ`).
- **Ordered Bell (Fubini) numbers**: `Nat.orderedBell n` is defined by the Stirling-number expansion
  $\sum_{k=0}^n k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}$, accompanied by small-value evaluations, the
  binomial recurrences `Nat.orderedBell_succ` and `Nat.orderedBell_eq_sum_Icc`, positivity, and the
  lower bound $n! \le \mathrm{orderedBell}(n)$ (`Nat.factorial_le_orderedBell`).
- **Strict-chain enumeration in finite Boolean intervals**: the general poset first-step recursion
  `PosetChain.card_strictChainFinsetsIcc_eq_sum_Ioc` yields the exact Boolean count
  $|\mathcal{C}_{[s, t]}| = \mathrm{orderedBell}(|t \setminus s|)$
  (`PosetChain.card_strictChainFinsetsIcc_finset` and
  `PosetChain.card_strictChainFinsetsIcc_finset_univ`).
- **Analytic exponential-factorial bounds**: strong induction on the binomial recurrence together
  with the truncated exponential series of $\log 2$ establishes
  $\mathrm{orderedBell}(n) \le (\log 2)^{-n} n!$ (strict for $n \ge 1$) and the explicit numerical
  bound $\mathrm{orderedBell}(n) \le 1.443^n n!$ (strict for $n \ge 1$) via
  `Nat.one_div_log_two_lt`.

## Main declarations

- `PosetChain.card_maximalChainFinsetsIcc_finset`,
  `PosetChain.card_maximalChainFinsetsIcc_finset_univ`.
- `Nat.orderedBell`, `Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond`,
  `Nat.orderedBell_succ`, `Nat.orderedBell_eq_sum_Icc`, `Nat.orderedBell_pos`,
  `Nat.factorial_le_orderedBell`.
- `PosetChain.card_strictChainFinsetsIcc_eq_sum_Ioc`,
  `PosetChain.card_strictChainFinsetsIcc_finset`,
  `PosetChain.card_strictChainFinsetsIcc_finset_univ`.
- `Nat.orderedBell_le_div_log_two_pow_mul_factorial`,
  `Nat.orderedBell_lt_div_log_two_pow_mul_factorial`, `Nat.one_div_log_two_lt`,
  `Nat.orderedBell_lt_pow_mul_factorial`, `Nat.orderedBell_le_pow_mul_factorial`.
- `PosetChain.finset_fin3_booleanChainBound_witness`.
-/

@[expose] public section

open Finset

/-! ### 1. Maximal chains in finite Boolean intervals -/

namespace PosetChain

private lemma filter_covBy_Ioc_finset {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    [DecidablePred (s ⋖ ·)] :
    (Ioc s t).filter (s ⋖ ·) = (t \ s).image (fun a ↦ insert a s) := by
  ext x
  simp only [mem_filter, mem_Ioc, mem_image, mem_sdiff]
  constructor
  · rintro ⟨⟨_, hxt⟩, hcov⟩
    obtain ⟨a, has, rfl⟩ := Finset.covBy_iff_exists_insert.1 hcov
    exact ⟨a, ⟨hxt (mem_insert_self a s), has⟩, rfl⟩
  · rintro ⟨a, ⟨hat, has⟩, rfl⟩
    have hcov : s ⋖ insert a s := Finset.covBy_iff_exists_insert.2 ⟨a, has, rfl⟩
    exact ⟨⟨hcov.lt, insert_subset_iff.2 ⟨hat, hst⟩⟩, hcov⟩

private lemma card_maximalChainFinsetsIcc_finset_aux {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) {s t : Finset ι}, s ⊆ t → #(t \ s) = n →
      #(maximalChainFinsetsIcc s t) = n.factorial
  | 0, s, t, hst, hn => by
    have hts : t ⊆ s := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)
    obtain rfl : s = t := Subset.antisymm hst hts
    simp
  | n + 1, s, t, hst, hn => by
    classical
    have hlt : s < t := lt_of_le_of_ne hst fun heq ↦ by
      subst heq
      simp at hn
    rw [card_maximalChainFinsetsIcc_eq_sum_covBy hlt, filter_covBy_Ioc_finset hst]
    have hinj : Set.InjOn (fun a : ι ↦ insert a s) ((t \ s : Finset ι) : Set ι) := by
      intro a ha b hb heq
      dsimp only at heq
      have has : a ∉ s := (mem_sdiff.1 (mem_coe.1 ha)).2
      have ha_mem : a ∈ insert b s := heq ▸ mem_insert_self a s
      exact (mem_insert.1 ha_mem).resolve_right has
    rw [sum_image hinj]
    have hterm : ∀ a ∈ t \ s, #(maximalChainFinsetsIcc (insert a s) t) = n.factorial := by
      intro a ha
      obtain ⟨hat, has⟩ := mem_sdiff.1 ha
      have hsub : insert a s ⊆ t := insert_subset_iff.2 ⟨hat, hst⟩
      have hsdiff : t \ insert a s = (t \ s).erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      have hcard : #(t \ insert a s) = n := by
        have h1 := card_erase_add_one ha
        rw [hsdiff]
        omega
      exact card_maximalChainFinsetsIcc_finset_aux n hsub hcard
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hn, Nat.factorial_succ]

/-- **Maximal-chain count in finite Boolean intervals**: for any finite subsets $s \subseteq t$ of
an index type $\iota$, the number of maximal chains in the interval $[s, t] \subseteq
\mathrm{Finset}\,\iota$ equals $|t \setminus s|!$. -/
theorem card_maximalChainFinsetsIcc_finset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) :
    #(maximalChainFinsetsIcc s t) = (#(t \ s)).factorial :=
  card_maximalChainFinsetsIcc_finset_aux #(t \ s) hst rfl

/-- On the full finite Boolean lattice $\mathrm{Finset}\,\iota$ of a finite type $\iota$, the number
of maximal chains from $\emptyset$ to `Finset.univ` equals $|\iota|!$. -/
theorem card_maximalChainFinsetsIcc_finset_univ (ι : Type*) [Fintype ι] [DecidableEq ι] :
    #(maximalChainFinsetsIcc (∅ : Finset ι) Finset.univ) = (Fintype.card ι).factorial := by
  rw [card_maximalChainFinsetsIcc_finset (empty_subset univ), sdiff_empty, card_univ]

end PosetChain

/-! ### 2. Ordered Bell (Fubini) numbers -/

namespace Nat

/-- The $n$-th *ordered Bell number* (or *Fubini number*)
$a(n) = \sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}$, counting ordered set partitions (weak
orderings) of an $n$-element set and endpoint-inclusive strict chains in the Boolean lattice
$\mathcal{P}(\{1, \dots, n\})$. -/
def orderedBell (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), k.factorial * n.stirlingSecond k

/-- Stirling-number expansion of `Nat.orderedBell`:
$\mathrm{orderedBell}(n) = \sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem orderedBell_eq_sum_factorial_mul_stirlingSecond (n : ℕ) :
    orderedBell n = ∑ k ∈ Finset.range (n + 1), k.factorial * n.stirlingSecond k :=
  rfl

/-- Base evaluation $\mathrm{orderedBell}(0) = 1$. -/
@[simp]
theorem orderedBell_zero : orderedBell 0 = 1 := by decide

/-- Small-value evaluation $\mathrm{orderedBell}(1) = 1$. -/
@[simp]
theorem orderedBell_one : orderedBell 1 = 1 := by decide

/-- Small-value evaluation $\mathrm{orderedBell}(2) = 3$. -/
@[simp]
theorem orderedBell_two : orderedBell 2 = 3 := by decide

/-- Small-value evaluation $\mathrm{orderedBell}(3) = 13$. -/
@[simp]
theorem orderedBell_three : orderedBell 3 = 13 := by decide

/-- Small-value evaluation $\mathrm{orderedBell}(4) = 75$. -/
@[simp]
theorem orderedBell_four : orderedBell 4 = 75 := by decide

private lemma factorial_succ_mul_stirlingSecond_succ (n k : ℕ) :
    (k + 1).factorial * (n + 1).stirlingSecond (k + 1) =
      ∑ m ∈ Finset.range (n + 1), (n + 1).choose m * (k.factorial * m.stirlingSecond k) := by
  induction n generalizing k with
  | zero =>
    rw [Finset.sum_range_one, Nat.choose_zero_right, one_mul]
    cases k with
    | zero => rw [Nat.factorial_one, Nat.factorial_zero, Nat.stirlingSecond_self,
        Nat.stirlingSecond_zero]
    | succ k' =>
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k' + 2), Nat.stirlingSecond_zero_succ,
        mul_zero, mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_one_right, Nat.factorial_one, mul_one, Finset.sum_range_succ']
      have hzero :
          ∑ m ∈ Finset.range (n + 1),
              (n + 2).choose (m + 1) * (Nat.factorial 0 * (m + 1).stirlingSecond 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [Nat.stirlingSecond_succ_zero, mul_zero, mul_zero]
      rw [hzero, zero_add, Nat.choose_zero_right, Nat.factorial_zero, Nat.stirlingSecond_zero]
    | succ k' =>
      let f : ℕ → ℕ := fun m ↦ (k' + 1).factorial * m.stirlingSecond (k' + 1)
      have hf0 : f 0 = 0 := by simp [f]
      have hrhs :
          ∑ m ∈ Finset.range (n + 2), (n + 2).choose m * f m =
            (∑ m ∈ Finset.range (n + 1), (n + 1).choose m * f (m + 1)) +
              ∑ m ∈ Finset.range (n + 1), (n + 1).choose (m + 1) * f (m + 1) := by
        rw [Finset.sum_range_succ', hf0, mul_zero, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Nat.choose_succ_succ, add_mul]
      have hpiece2 :
          ∑ m ∈ Finset.range (n + 1), (n + 1).choose (m + 1) * f (m + 1) =
            (k' + 2).factorial * (n + 1).stirlingSecond (k' + 2) + f (n + 1) := by
        have hshift :
            ∑ m ∈ Finset.range (n + 1), (n + 1).choose (m + 1) * f (m + 1) =
              ∑ m ∈ Finset.range (n + 2), (n + 1).choose m * f m := by
          symm
          rw [Finset.sum_range_succ', hf0, mul_zero, add_zero]
        rw [hshift, Finset.sum_range_succ, Nat.choose_self, one_mul, ← ih (k' + 1)]
      have hpiece1 :
          ∑ m ∈ Finset.range (n + 1), (n + 1).choose m * f (m + 1) =
            (k' + 1) * ((k' + 2).factorial * (n + 1).stirlingSecond (k' + 2)) +
              (k' + 1) * f (n + 1) := by
        have hstep : ∀ m, f (m + 1) =
            (k' + 1) * f m + (k' + 1) * (k'.factorial * m.stirlingSecond k') := fun m ↦ by
          dsimp [f]
          rw [Nat.stirlingSecond_succ_succ, mul_add, Nat.factorial_succ]
          ring
        calc
          ∑ m ∈ Finset.range (n + 1), (n + 1).choose m * f (m + 1)
              = ∑ m ∈ Finset.range (n + 1),
                  ((n + 1).choose m * ((k' + 1) * f m) +
                    (n + 1).choose m * ((k' + 1) * (k'.factorial * m.stirlingSecond k'))) :=
                Finset.sum_congr rfl fun m _ ↦ by rw [hstep m, mul_add]
          _ = (k' + 1) * (∑ m ∈ Finset.range (n + 1), (n + 1).choose m * f m) +
                (k' + 1) * ∑ m ∈ Finset.range (n + 1),
                  (n + 1).choose m * (k'.factorial * m.stirlingSecond k') := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
                congr 1 <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = (k' + 1) * ((k' + 2).factorial * (n + 1).stirlingSecond (k' + 2)) +
                (k' + 1) * f (n + 1) := by
                rw [← ih (k' + 1), ← ih k']
      change (k' + 2).factorial * (n + 2).stirlingSecond (k' + 2) =
        ∑ m ∈ Finset.range (n + 2), (n + 2).choose m * f m
      rw [hrhs, hpiece1, hpiece2, Nat.stirlingSecond_succ_succ]
      dsimp [f]
      rw [Nat.factorial_succ (k' + 1)]
      ring

/-- **Binomial recurrence for ordered Bell numbers**:
$\mathrm{orderedBell}(n + 1) = \sum_{k=0}^{n} \binom{n + 1}{k}\, \mathrm{orderedBell}(k)$. -/
theorem orderedBell_succ (n : ℕ) :
    orderedBell (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (n + 1).choose k * orderedBell k := by
  rw [orderedBell_eq_sum_factorial_mul_stirlingSecond, Finset.sum_range_succ',
    Nat.stirlingSecond_succ_zero, mul_zero, add_zero]
  simp_rw [factorial_succ_mul_stirlingSecond_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.mul_sum, orderedBell_eq_sum_factorial_mul_stirlingSecond]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.1 hm; omega)) ?_
  intro k _ hkm
  have hlt : m < k := by
    simp only [Finset.mem_range, not_lt] at hkm
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]

/-- Reindexed binomial recurrence for ordered Bell numbers for $n \ge 1$:
$\mathrm{orderedBell}(n) = \sum_{j=1}^{n} \binom{n}{j}\, \mathrm{orderedBell}(n - j)$. -/
theorem orderedBell_eq_sum_Icc (n : ℕ) (hn : 1 ≤ n) :
    orderedBell n = ∑ j ∈ Finset.Icc 1 n, n.choose j * orderedBell (n - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [orderedBell_succ]
  refine Finset.sum_nbij' (fun k ↦ m + 1 - k) (fun j ↦ m + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hlt : k < m + 1 := Finset.mem_range.1 hk
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
    exact Finset.mem_range.2 (by omega)
  · intro k hk
    have hlt : k < m + 1 := Finset.mem_range.1 hk
    omega
  · intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
    omega
  · intro k hk
    have hlt : k < m + 1 := Finset.mem_range.1 hk
    rw [Nat.sub_sub_self hlt.le, Nat.choose_symm hlt.le]

/-- Lower bound $n! \le \mathrm{orderedBell}(n)$ from the top Stirling summand $k = n$. -/
theorem factorial_le_orderedBell (n : ℕ) : n.factorial ≤ orderedBell n := by
  rw [orderedBell_eq_sum_factorial_mul_stirlingSecond]
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
  calc
    n.factorial = n.factorial * n.stirlingSecond n := by rw [Nat.stirlingSecond_self, mul_one]
    _ ≤ ∑ k ∈ Finset.range (n + 1), k.factorial * n.stirlingSecond k :=
        Finset.single_le_sum (f := fun k ↦ k.factorial * n.stirlingSecond k)
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- Every ordered Bell number is strictly positive: $0 < \mathrm{orderedBell}(n)$. -/
theorem orderedBell_pos (n : ℕ) : 0 < orderedBell n :=
  (Nat.factorial_pos n).trans_le (factorial_le_orderedBell n)

end Nat

/-! ### 3. Exact strict-chain enumeration in finite Boolean intervals -/

namespace PosetChain

private lemma exists_min_of_isChain {α : Type*} [PartialOrder α] {s : Finset α} (hs : s.Nonempty)
    (hc : IsChain (· < ·) (s : Set α)) : ∃ m ∈ s, ∀ y ∈ s, m ≤ y := by
  obtain ⟨m, hm, hmin⟩ := s.exists_minimal hs
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  by_cases h : y = m
  · exact h.ge
  · rcases hc hy hm h with hlt | hgt
    · exact (hlt.not_ge (hmin hy hlt.le)).elim
    · exact hgt.le

/-- **First-step recursion for endpoint-inclusive strict chains**: in any locally finite partial
order, whenever $a < b$, the number of endpoint-inclusive strict chains in $[a, b]$ equals
$\sum_{x \in (a, b]} |\mathcal{C}_{[x, b]}|$. -/
theorem card_strictChainFinsetsIcc_eq_sum_Ioc {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {a b : α} (hab : a < b) :
    #(strictChainFinsetsIcc a b) = ∑ x ∈ Ioc a b, #(strictChainFinsetsIcc x b) := by
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ ↦ insert a p.2) ?_ ?_ ?_
  · rintro ⟨x, D⟩ hp
    rcases mem_sigma.1 hp with ⟨hx, hD⟩
    obtain ⟨hax, _⟩ := mem_Ioc.1 hx
    rcases mem_strictChainFinsetsIcc.1 hD with ⟨hDsub, hDchain, _, hbD⟩
    have hsub : insert a D ⊆ Icc a b :=
      insert_subset_iff.2 ⟨mem_Icc.2 ⟨le_rfl, hab.le⟩, hDsub.trans (Icc_subset_Icc_left hax.le)⟩
    have hchain : IsChain (· < ·) ((insert a D : Finset α) : Set α) := by
      rw [coe_insert]
      exact hDchain.insert fun y hy _ ↦ Or.inl (lt_of_lt_of_le hax (mem_Icc.1 (hDsub hy)).1)
    exact mem_strictChainFinsetsIcc.2 ⟨hsub, hchain, mem_insert_self _ _, mem_insert_of_mem hbD⟩
  · rintro ⟨x₁, D₁⟩ hp₁ ⟨x₂, D₂⟩ hp₂ heq
    rcases mem_sigma.1 hp₁ with ⟨hx₁, hD₁⟩
    rcases mem_sigma.1 hp₂ with ⟨hx₂, hD₂⟩
    have ha₁ : a ∉ D₁ := fun ha ↦ (mem_Ioc.1 hx₁).1.not_ge
      (mem_Icc.1 ((mem_strictChainFinsetsIcc.1 hD₁).1 ha)).1
    have ha₂ : a ∉ D₂ := fun ha ↦ (mem_Ioc.1 hx₂).1.not_ge
      (mem_Icc.1 ((mem_strictChainFinsetsIcc.1 hD₂).1 ha)).1
    have hD : D₁ = D₂ := by
      have h := congrArg (fun S ↦ S.erase a) heq
      rwa [erase_insert ha₁, erase_insert ha₂] at h
    have hx : x₁ = x₂ := by
      by_contra hne
      exact disjoint_left.1 (disjoint_strictChainFinsetsIcc_left hne) hD₁ (hD ▸ hD₂)
    subst hx
    subst hD
    rfl
  · intro C hC
    rcases mem_strictChainFinsetsIcc.1 hC with ⟨hCsub, hCchain, haC, hbC⟩
    have herase_chain : IsChain (· < ·) ((C.erase a : Finset α) : Set α) :=
      hCchain.mono (coe_subset.2 (erase_subset a C))
    obtain ⟨x, hx, hxmin⟩ :=
      exists_min_of_isChain ⟨b, mem_erase.2 ⟨hab.ne', hbC⟩⟩ herase_chain
    have hxIcc := mem_Icc.1 (hCsub (mem_erase.1 hx).2)
    have hax : a < x := lt_of_le_of_ne hxIcc.1 (mem_erase.1 hx).1.symm
    have hD_mem : C.erase a ∈ strictChainFinsetsIcc x b :=
      mem_strictChainFinsetsIcc.2
        ⟨fun y hy ↦ mem_Icc.2 ⟨hxmin y hy, (mem_Icc.1 (hCsub (mem_erase.1 hy).2)).2⟩,
          herase_chain, hx, mem_erase.2 ⟨hab.ne', hbC⟩⟩
    exact ⟨⟨x, C.erase a⟩, mem_sigma.2 ⟨mem_Ioc.2 ⟨hax, hxIcc.2⟩, hD_mem⟩, insert_erase haC⟩

private lemma card_strictChainFinsetsIcc_finset_aux {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (s t : Finset ι), s ⊆ t → #(t \ s) = n →
      #(strictChainFinsetsIcc s t) = Nat.orderedBell n := by
  intro n
  refine Nat.strong_induction_on n fun n ih s t hst hn ↦ ?_
  cases n with
  | zero =>
    have hts : t ⊆ s := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)
    obtain rfl : s = t := Subset.antisymm hst hts
    simp
  | succ m =>
    have hlt : s < t := lt_of_le_of_ne hst fun heq ↦ by
      subst heq
      simp at hn
    rw [card_strictChainFinsetsIcc_eq_sum_Ioc hlt]
    have hterm :
        ∑ u ∈ Ioc s t, #(strictChainFinsetsIcc u t) =
          ∑ u ∈ Ioc s t, Nat.orderedBell #(t \ u) := by
      refine sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hsu, hut⟩ := mem_Ioc.1 hu
      have hssub : t \ u ⊂ t \ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset_sdiff Subset.rfl hsu.le, fun heq ↦ ?_⟩
        obtain ⟨x, hxu, hxs⟩ := exists_of_ssubset hsu
        have hx1 : x ∈ t \ s := mem_sdiff.2 ⟨hut hxu, hxs⟩
        have hx2 : x ∈ t \ u := heq ▸ hx1
        exact (mem_sdiff.1 hx2).2 hxu
      have hlt_card : #(t \ u) < m + 1 := hn ▸ card_lt_card hssub
      exact ih #(t \ u) hlt_card u t hut rfl
    rw [hterm]
    have hbij :
        ∑ u ∈ Ioc s t, Nat.orderedBell #(t \ u) =
          ∑ w ∈ (t \ s).powerset.erase (t \ s), Nat.orderedBell #w := by
      refine sum_nbij' (fun u ↦ t \ u) (fun w ↦ t \ w) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hsu, hut⟩ := mem_Ioc.1 hu
        refine mem_erase.2 ⟨fun heq ↦ ?_, mem_powerset.2 (sdiff_subset_sdiff Subset.rfl hsu.le)⟩
        obtain ⟨x, hxu, hxs⟩ := exists_of_ssubset hsu
        exact (mem_sdiff.1 (heq ▸ mem_sdiff.2 ⟨hut hxu, hxs⟩)).2 hxu
      · intro w hw
        obtain ⟨hne, hsub⟩ := mem_erase.1 hw
        have hsub' : w ⊆ t \ s := mem_powerset.1 hsub
        have hsu : s ⊆ t \ w := fun x hxs ↦
          mem_sdiff.2 ⟨hst hxs, fun hxw ↦ (mem_sdiff.1 (hsub' hxw)).2 hxs⟩
        have hne_u : s ≠ t \ w := fun heq ↦ hne <| by
          have hwt : w ⊆ t := hsub'.trans sdiff_subset
          rw [heq, Finset.sdiff_sdiff_eq_self hwt]
        exact mem_Ioc.2 ⟨lt_of_le_of_ne hsu hne_u, sdiff_subset⟩
      · intro u hu
        exact Finset.sdiff_sdiff_eq_self (mem_Ioc.1 hu).2
      · intro w hw
        exact Finset.sdiff_sdiff_eq_self ((mem_powerset.1 (mem_erase.1 hw).2).trans sdiff_subset)
      · intro _ _
        rfl
    rw [hbij]
    have hpow := Finset.sum_powerset_apply_card (fun k ↦ Nat.orderedBell k) (x := t \ s)
    rw [← add_sum_erase _ _ (mem_powerset_self (t \ s)), hn, sum_range_succ, Nat.choose_self,
      one_smul] at hpow
    simp only [smul_eq_mul] at hpow
    rw [Nat.orderedBell_succ]
    omega

/-- **Exact strict-chain enumeration in finite Boolean intervals**: for any finite subsets
$s \subseteq t$ of an index type $\iota$, the number of endpoint-inclusive strict chains in
$[s, t] \subseteq \mathrm{Finset}\,\iota$ equals `Nat.orderedBell #(t \ s)`. -/
theorem card_strictChainFinsetsIcc_finset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) :
    #(strictChainFinsetsIcc s t) = Nat.orderedBell #(t \ s) :=
  card_strictChainFinsetsIcc_finset_aux #(t \ s) s t hst rfl

/-- On the full finite Boolean lattice $\mathrm{Finset}\,\iota$ of a finite type $\iota$, the number
of endpoint-inclusive strict chains from $\emptyset$ to `Finset.univ` equals
`Nat.orderedBell (Fintype.card ι)`. -/
theorem card_strictChainFinsetsIcc_finset_univ (ι : Type*) [Fintype ι] [DecidableEq ι] :
    #(strictChainFinsetsIcc (∅ : Finset ι) Finset.univ) = Nat.orderedBell (Fintype.card ι) := by
  rw [card_strictChainFinsetsIcc_finset (empty_subset univ), sdiff_empty, card_univ]

end PosetChain

/-! ### 4. Analytic exponential-factorial upper bounds on ordered Bell numbers -/

namespace Nat

private lemma sum_Icc_log_two_pow_div_factorial_lt_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (Real.log 2) ^ j / (j.factorial : ℝ) < 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp :
      ∑ j ∈ Finset.range (n + 2), (Real.log 2) ^ j / (j.factorial : ℝ) ≤ 2 := by
    have h := Real.sum_le_exp_of_nonneg hlog.le (n + 2)
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [Finset.sum_range_succ] at hexp
  have htail : 0 < (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hsplit, Finset.sum_insert h0_not, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
  linarith

private lemma orderedBell_lt_div_log_two_step {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ m < n, (orderedBell m : ℝ) ≤ (1 / Real.log 2) ^ m * (m.factorial : ℝ)) :
    (orderedBell n : ℝ) < (1 / Real.log 2) ^ n * (n.factorial : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := hlog.ne'
  have hle :
      (orderedBell n : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 n,
          (n.choose j : ℝ) * ((1 / Real.log 2) ^ (n - j) * ((n - j).factorial : ℝ)) := by
    rw [orderedBell_eq_sum_Icc n hn, Nat.cast_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.1 hj
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (ih (n - j) (by omega)) (Nat.cast_nonneg _)
  have hrew :
      ∑ j ∈ Finset.Icc 1 n,
          (n.choose j : ℝ) * ((1 / Real.log 2) ^ (n - j) * ((n - j).factorial : ℝ)) =
        ((1 / Real.log 2) ^ n * (n.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc 1 n, (Real.log 2) ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨_, hjn⟩ := Finset.mem_Icc.1 hj
    have hchoose :
        (n.choose j : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) / (j.factorial : ℝ) := by
      have hnat :
          ((n.choose j * j.factorial * (n - j).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
      have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      rw [eq_div_iff hfj]
      push_cast at hnat
      linarith
    have hpow : (1 / Real.log 2) ^ n * (Real.log 2) ^ j = (1 / Real.log 2) ^ (n - j) := by
      conv_lhs => rw [← Nat.sub_add_cancel hjn]
      rw [pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel hlog_ne, one_pow, mul_one]
    calc
      (n.choose j : ℝ) * ((1 / Real.log 2) ^ (n - j) * ((n - j).factorial : ℝ))
          = (1 / Real.log 2) ^ (n - j) * ((n.choose j : ℝ) * ((n - j).factorial : ℝ)) := by ring
      _ = ((1 / Real.log 2) ^ n * (Real.log 2) ^ j) *
            ((n.factorial : ℝ) / (j.factorial : ℝ)) := by rw [hpow, hchoose]
      _ = ((1 / Real.log 2) ^ n * (n.factorial : ℝ)) *
            ((Real.log 2) ^ j / (j.factorial : ℝ)) := by ring
  have hfac_pos : 0 < (1 / Real.log 2) ^ n * (n.factorial : ℝ) := by positivity
  calc
    (orderedBell n : ℝ)
        ≤ ((1 / Real.log 2) ^ n * (n.factorial : ℝ)) *
            ∑ j ∈ Finset.Icc 1 n, (Real.log 2) ^ j / (j.factorial : ℝ) := hle.trans_eq hrew
    _ < ((1 / Real.log 2) ^ n * (n.factorial : ℝ)) * 1 :=
        mul_lt_mul_of_pos_left (sum_Icc_log_two_pow_div_factorial_lt_one n) hfac_pos
    _ = (1 / Real.log 2) ^ n * (n.factorial : ℝ) := mul_one _

/-- **Exponential-factorial upper bound for ordered Bell numbers**: for every $n \in \mathbb{N}$,
$\mathrm{orderedBell}(n) \le (1 / \log 2)^n \, n!$. -/
theorem orderedBell_le_div_log_two_pow_mul_factorial (n : ℕ) :
    (orderedBell n : ℝ) ≤ (1 / Real.log 2) ^ n * (n.factorial : ℝ) := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp
  | succ m => exact (orderedBell_lt_div_log_two_step (Nat.succ_pos m) ih).le

/-- **Strict exponential-factorial upper bound for ordered Bell numbers**: for every $n \ge 1$,
$\mathrm{orderedBell}(n) < (1 / \log 2)^n \, n!$. -/
theorem orderedBell_lt_div_log_two_pow_mul_factorial {n : ℕ} (hn : 1 ≤ n) :
    (orderedBell n : ℝ) < (1 / Real.log 2) ^ n * (n.factorial : ℝ) :=
  orderedBell_lt_div_log_two_step hn fun m _ ↦ orderedBell_le_div_log_two_pow_mul_factorial m

/-- Explicit decimal upper bound $1 / \log 2 < 1.443$. -/
theorem one_div_log_two_lt : (1 : ℝ) / Real.log 2 < 1.443 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog]
  linarith [Real.log_two_gt_d9]

/-- Explicit strict numerical upper bound $\mathrm{orderedBell}(n) < 1.443^n \, n!$ for all
$n \ge 1$. -/
theorem orderedBell_lt_pow_mul_factorial {n : ℕ} (hn : 1 ≤ n) :
    (orderedBell n : ℝ) < (1.443 : ℝ) ^ n * (n.factorial : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (1 / Real.log 2) ^ n ≤ (1.443 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) one_div_log_two_lt.le n
  exact (orderedBell_lt_div_log_two_pow_mul_factorial hn).trans_le
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))

/-- Explicit numerical upper bound $\mathrm{orderedBell}(n) \le 1.443^n \, n!$ for all
$n \in \mathbb{N}$. -/
theorem orderedBell_le_pow_mul_factorial (n : ℕ) :
    (orderedBell n : ℝ) ≤ (1.443 : ℝ) ^ n * (n.factorial : ℝ) := by
  cases n with
  | zero => simp
  | succ m => exact (orderedBell_lt_pow_mul_factorial (Nat.succ_pos m)).le

end Nat

/-! ### 5. Concrete non-vacuity witness -/

namespace PosetChain

/-- Concrete witness on the nontrivial Boolean lattice `Finset (Fin 3)`: verifies that
`#(maximalChainFinsetsIcc ∅ univ) = 6`, `#(strictChainFinsetsIcc ∅ univ) = 13`, and
`(13 : ℝ) < 1.443 ^ 3 * 6`. -/
theorem finset_fin3_booleanChainBound_witness :
    Nontrivial (Finset (Fin 3)) ∧
      #(maximalChainFinsetsIcc (∅ : Finset (Fin 3)) Finset.univ) = 6 ∧
      #(strictChainFinsetsIcc (∅ : Finset (Fin 3)) Finset.univ) = 13 ∧
      (13 : ℝ) < (1.443 : ℝ) ^ 3 * 6 := by
  refine ⟨⟨∅, univ, by decide⟩, ?_, ?_, by norm_num⟩
  · rw [card_maximalChainFinsetsIcc_finset_univ, Fintype.card_fin]
    decide
  · rw [card_strictChainFinsetsIcc_finset_univ, Fintype.card_fin, Nat.orderedBell_three]

end PosetChain
