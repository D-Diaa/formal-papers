/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Computability.Priority.Records
public import TauCeti.Computability.Simple.Restrained
public import TauCeti.Computability.TuringDegree

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Data.Set.Card

/-!
# Restrained Simple Sets, Priority Attention Records, and Turing Oracle Joins

This module develops an interoperability bridge across three core components of computability
theory:

1. **Turing oracle joins and 1-equivalence algebraic laws**: characterizing the set parity join
   `Set.turingJoin` and partial-function Turing join `PFun.turingJoin` as least upper bounds for
   Turing reducibility, proving 1-reducibility and 1-equivalence laws (left/right embeddings,
   commutativity, and associativity via explicit primitive recursive bijections on `ℕ`), showing
   many-one idempotence (together with a sharpness theorem showing 1-idempotence fails on finite
   sets), and establishing Turing-equivalence algebraic laws and monotonicity.
2. **Finite-injury priority attention records and monotone stabilization moduli**: extending
   `TauCeti.Priority.{Update, run, attentionStages}` with length, prefix-preservation, finite-union,
   and cardinality-budget bounds, and proving `priorityRun_attentionStages_finiteInjury`, which
   extracts a monotone stabilization modulus `N : ℕ → ℕ` under conditional local finiteness of
   attention.
3. **Restrained simple constructions bridged with priority records and joins**: packaging the
   positive attention rule of `TauCeti.RestrainedSimple` as a `TauCeti.Priority.Update ℕ` schedule,
   establishing sharp cardinality bounds on attention stages and injury stages, proving
   `restrainedSimple_restraint_stabilizes` and
   `restrainedSimple_eventually_bounded_restraint_preserves_limit`, and connecting stage limits
   under `Set.turingJoin` to least-upper-bound and non-computability results.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.TuringDegree.restrainedSimpleSchedule`: priority-record update schedule
  induced by the positive attention rule of `TauCeti.RestrainedSimple`.
- `PaperLib.Computability.TuringDegree.restrainedSimpleAction`: priority action trace recording the
  acting positive requirement index at each stage of a restrained simple construction.

## Main results

- `PaperLib.Computability.TuringDegree.turingJoin_leastUpperBound_oracle`,
  `PaperLib.Computability.TuringDegree.pfunTuringJoin_leastUpperBound`: least-upper-bound
  characterizations of `Set.turingJoin` and `PFun.turingJoin` under Turing reducibility.
- `PaperLib.Computability.TuringDegree.oneOneReducible_turingJoin_left`,
  `PaperLib.Computability.TuringDegree.oneOneReducible_turingJoin_right`,
  `PaperLib.Computability.TuringDegree.oneOneEquiv_turingJoin_comm`,
  `PaperLib.Computability.TuringDegree.oneOneEquiv_turingJoin_assoc`,
  `PaperLib.Computability.TuringDegree.manyOneEquiv_turingJoin_self`,
  `PaperLib.Computability.TuringDegree.not_oneOneReducible_turingJoin_self_singleton`:
  1-reducibility, 1-equivalence, and many-one idempotence laws for `Set.turingJoin`, together with
  failure of 1-idempotence at `{0}`.
- `PaperLib.Computability.TuringDegree.turingEquivalent_turingJoin_comm`,
  `PaperLib.Computability.TuringDegree.turingEquivalent_turingJoin_assoc`,
  `PaperLib.Computability.TuringDegree.turingEquivalent_turingJoin_self`,
  `PaperLib.Computability.TuringDegree.turingEquivalent_turingJoin_empty_left`,
  `PaperLib.Computability.TuringDegree.turingEquivalent_turingJoin_empty_right`,
  `PaperLib.Computability.TuringDegree.turingJoin_turingReducible_mono`,
  `PaperLib.Computability.TuringDegree.turingJoin_turingEquivalent_congr`,
  `PaperLib.Computability.TuringDegree.turingDegree_oracle_turingJoin_comm`,
  `PaperLib.Computability.TuringDegree.turingDegree_oracle_turingJoin_assoc`,
  `PaperLib.Computability.TuringDegree.turingDegree_oracle_turingJoin_self`: Turing equivalence,
  monotonicity, non-computability transfer, and `TuringDegree` algebraic identities.
- `PaperLib.Computability.TuringDegree.priorityRun_attentionStages_finiteInjury`,
  `PaperLib.Computability.TuringDegree.ncard_biUnion_attentionStages_le_sum`,
  `PaperLib.Computability.TuringDegree.ncard_biUnion_attentionStages_eq_sum`: monotone-modulus
  stabilization and finite-union cardinality bounds for priority attention records.
- `PaperLib.Computability.TuringDegree.ncard_injuryStages_restrainedSimple_le`,
  `PaperLib.Computability.TuringDegree.restrainedSimple_restraint_stabilizes`,
  `PaperLib.Computability.TuringDegree.restrainedSimple_stageLimit_turingJoin_lub`, and
`PaperLib.Computability.TuringDegree.restrainedSimple_eventually_bounded_restraint_preserves_limit`
  for sharp injury-stage bounds, restraint and priority-record stabilization, limit preservation,
  and Turing-join non-computability for restrained simple sets.

## References

* [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989] (1989), Elsevier Science Publishing Co., Inc., New York, Ch. III.2 &
  Ch. III.6, ISBN 9780444872951.
* [R. I. Soare, *Recursively Enumerable Sets and Degrees*][soare1987] (1987), Springer-Verlag,
  Berlin, Ch. III.2 & Ch. VII.1--VII.3, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7,
  MR882921.

## Tags

computability, Turing join, one-one reducibility, priority argument, finite injury, simple set
-/

public section

open scoped Computability
open Filter TauCeti.Enumeration TauCeti.Priority TauCeti.RestrainedSimple

namespace PaperLib.Computability.TuringDegree

/-! ## Section 1: Turing Oracle Joins and 1-Equivalence Algebraic Laws -/

/-- The oracle of the set parity join `A.turingJoin B` is the `≤ᵀ`-least upper bound of
`A.oracle` and `B.oracle`. -/
theorem turingJoin_leastUpperBound_oracle (A B : Set ℕ) (O : ℕ →. ℕ) :
    ((A.turingJoin B).oracle ≤ᵀ O ↔ A.oracle ≤ᵀ O ∧ B.oracle ≤ᵀ O) ∧
      A.oracle ≤ᵀ (A.turingJoin B).oracle ∧ B.oracle ≤ᵀ (A.turingJoin B).oracle :=
  ⟨Set.oracle_turingJoin_turingReducible_iff,
    Set.oracle_turingReducible_turingJoin_left A B,
    Set.oracle_turingReducible_turingJoin_right A B⟩

/-- The partial-function Turing join `f.turingJoin g` is the `≤ᵀ`-least upper bound of
`f` and `g`. -/
theorem pfunTuringJoin_leastUpperBound (f g h : ℕ →. ℕ) :
    (f.turingJoin g ≤ᵀ h ↔ f ≤ᵀ h ∧ g ≤ᵀ h) ∧
      f ≤ᵀ f.turingJoin g ∧ g ≤ᵀ f.turingJoin g :=
  ⟨PFun.turingJoin_turingReducible_iff,
    TuringReducible.turingJoin_left f g,
    TuringReducible.turingJoin_right f g⟩

/-- Every set `A` is 1-reducible to `A.turingJoin B` via `n ↦ 2 * n`. -/
theorem oneOneReducible_turingJoin_left (A B : Set ℕ) :
    (· ∈ A) ≤₁ (· ∈ A.turingJoin B) :=
  ⟨(2 * ·), Primrec.nat_double.to_comp, fun _ _ h ↦ by dsimp only at h; omega,
    fun _ ↦ Set.two_mul_mem_turingJoin.symm⟩

/-- Every set `B` is 1-reducible to `A.turingJoin B` via `n ↦ 2 * n + 1`. -/
theorem oneOneReducible_turingJoin_right (A B : Set ℕ) :
    (· ∈ B) ≤₁ (· ∈ A.turingJoin B) :=
  ⟨(2 * · + 1), Primrec.nat_double_succ.to_comp, fun _ _ h ↦ by dsimp only at h; omega,
    fun _ ↦ Set.two_mul_add_one_mem_turingJoin.symm⟩

private lemma primrecPred_bodd : PrimrecPred fun n : ℕ ↦ n.bodd = true :=
  Primrec.eq.comp Primrec.nat_bodd (Primrec.const true)

private lemma primrecPred_div2_bodd : PrimrecPred fun n : ℕ ↦ n.div2.bodd = true :=
  primrecPred_bodd.comp Primrec.nat_div2

private lemma primrec_div2_div2 : Primrec fun n : ℕ ↦ n.div2.div2 :=
  Primrec.nat_div2.comp Primrec.nat_div2

/-- Swapping parity on `ℕ`: maps `2 * k ↦ 2 * k + 1` and `2 * k + 1 ↦ 2 * k`. -/
private def swapParity (n : ℕ) : ℕ :=
  if n.bodd then 2 * n.div2 else 2 * n.div2 + 1

private theorem swapParity_two_mul (k : ℕ) : swapParity (2 * k) = 2 * k + 1 := by
  simp [swapParity, Nat.div2_val, Nat.bodd_mul]

private theorem swapParity_two_mul_add_one (k : ℕ) : swapParity (2 * k + 1) = 2 * k := by
  simp [swapParity, Nat.div2_val, Nat.bodd_mul]

private theorem swapParity_involutive : Function.Involutive swapParity := by
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [swapParity_two_mul, swapParity_two_mul_add_one]
  · rw [swapParity_two_mul_add_one, swapParity_two_mul]

private theorem primrec_swapParity : Primrec swapParity :=
  (Primrec.ite primrecPred_bodd (Primrec.nat_double.comp Primrec.nat_div2)
    (Primrec.nat_double_succ.comp Primrec.nat_div2)).of_eq fun n ↦ by
      simp [swapParity]

/-- `A.turingJoin B` is 1-reducible to `B.turingJoin A` via parity swapping. -/
theorem oneOneReducible_turingJoin_comm (A B : Set ℕ) :
    (· ∈ A.turingJoin B) ≤₁ (· ∈ B.turingJoin A) := by
  refine ⟨swapParity, primrec_swapParity.to_comp, swapParity_involutive.injective, fun n ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [swapParity_two_mul]
  · simp [swapParity_two_mul_add_one]

/-- The set parity join is commutative up to 1-equivalence. -/
theorem oneOneEquiv_turingJoin_comm (A B : Set ℕ) :
    OneOneEquiv (· ∈ A.turingJoin B) (· ∈ B.turingJoin A) :=
  ⟨oneOneReducible_turingJoin_comm A B, oneOneReducible_turingJoin_comm B A⟩

/-- Explicit reassociation map from `(A.turingJoin B).turingJoin C` to
`A.turingJoin (B.turingJoin C)`: sends `4k ↦ 2k`, `4k + 2 ↦ 4k + 1`, and
`2k + 1 ↦ 4k + 3`. -/
private def joinAssocToRight (n : ℕ) : ℕ :=
  if n.bodd then 2 * (2 * n.div2 + 1) + 1
  else if n.div2.bodd then 2 * (2 * n.div2.div2) + 1
  else 2 * n.div2.div2

/-- Inverse reassociation map from `A.turingJoin (B.turingJoin C)` to
`(A.turingJoin B).turingJoin C`: sends `2k ↦ 4k`, `4k + 1 ↦ 4k + 2`, and
`4k + 3 ↦ 2k + 1`. -/
private def joinAssocToLeft (n : ℕ) : ℕ :=
  if n.bodd then
    if n.div2.bodd then 2 * n.div2.div2 + 1
    else 2 * (2 * n.div2.div2 + 1)
  else 2 * (2 * n.div2)

private theorem joinAssocToRight_four_mul (k : ℕ) :
    joinAssocToRight (2 * (2 * k)) = 2 * k := by
  simp [joinAssocToRight, Nat.div2_val, Nat.bodd_mul]

private theorem joinAssocToRight_four_mul_add_two (k : ℕ) :
    joinAssocToRight (2 * (2 * k + 1)) = 2 * (2 * k) + 1 := by
  simp [joinAssocToRight, Nat.div2_val, Nat.bodd_mul]

private theorem joinAssocToRight_two_mul_add_one (k : ℕ) :
    joinAssocToRight (2 * k + 1) = 2 * (2 * k + 1) + 1 := by
  simp [joinAssocToRight, Nat.div2_val, Nat.bodd_mul]

private theorem joinAssocToLeft_two_mul (k : ℕ) :
    joinAssocToLeft (2 * k) = 2 * (2 * k) := by
  simp [joinAssocToLeft, Nat.div2_val, Nat.bodd_mul]

private theorem joinAssocToLeft_four_mul_add_one (k : ℕ) :
    joinAssocToLeft (2 * (2 * k) + 1) = 2 * (2 * k + 1) := by
  simp [joinAssocToLeft, Nat.div2_val, Nat.bodd_mul]

private theorem joinAssocToLeft_four_mul_add_three (k : ℕ) :
    joinAssocToLeft (2 * (2 * k + 1) + 1) = 2 * k + 1 := by
  simp [joinAssocToLeft, Nat.div2_val, Nat.bodd_mul]

private theorem joinAssocToLeft_comp_toRight (n : ℕ) :
    joinAssocToLeft (joinAssocToRight n) = n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [joinAssocToRight_four_mul, joinAssocToLeft_two_mul]
    · rw [joinAssocToRight_four_mul_add_two, joinAssocToLeft_four_mul_add_one]
  · rw [joinAssocToRight_two_mul_add_one, joinAssocToLeft_four_mul_add_three]

private theorem joinAssocToRight_comp_toLeft (n : ℕ) :
    joinAssocToRight (joinAssocToLeft n) = n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [joinAssocToLeft_two_mul, joinAssocToRight_four_mul]
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [joinAssocToLeft_four_mul_add_one, joinAssocToRight_four_mul_add_two]
    · rw [joinAssocToLeft_four_mul_add_three, joinAssocToRight_two_mul_add_one]

private theorem primrec_joinAssocToRight : Primrec joinAssocToRight := by
  have hf1 : Primrec fun n : ℕ ↦ 2 * (2 * n.div2 + 1) + 1 :=
    Primrec.nat_double_succ.comp (Primrec.nat_double_succ.comp Primrec.nat_div2)
  have hf2 : Primrec fun n : ℕ ↦ 2 * (2 * n.div2.div2) + 1 :=
    Primrec.nat_double_succ.comp (Primrec.nat_double.comp primrec_div2_div2)
  have hf3 : Primrec fun n : ℕ ↦ 2 * n.div2.div2 :=
    Primrec.nat_double.comp primrec_div2_div2
  exact (Primrec.ite primrecPred_bodd hf1
    (Primrec.ite primrecPred_div2_bodd hf2 hf3)).of_eq fun n ↦ by
      simp [joinAssocToRight]

private theorem primrec_joinAssocToLeft : Primrec joinAssocToLeft := by
  have hf1 : Primrec fun n : ℕ ↦ 2 * n.div2.div2 + 1 :=
    Primrec.nat_double_succ.comp primrec_div2_div2
  have hf2 : Primrec fun n : ℕ ↦ 2 * (2 * n.div2.div2 + 1) :=
    Primrec.nat_double.comp (Primrec.nat_double_succ.comp primrec_div2_div2)
  have hf3 : Primrec fun n : ℕ ↦ 2 * (2 * n.div2) :=
    Primrec.nat_double.comp (Primrec.nat_double.comp Primrec.nat_div2)
  exact (Primrec.ite primrecPred_bodd
    (Primrec.ite primrecPred_div2_bodd hf1 hf2) hf3).of_eq fun n ↦ by
      simp [joinAssocToLeft]

/-- Left-to-right 1-reducibility for associativity of `Set.turingJoin`. -/
theorem oneOneReducible_turingJoin_assoc_left (A B C : Set ℕ) :
    (· ∈ (A.turingJoin B).turingJoin C) ≤₁ (· ∈ A.turingJoin (B.turingJoin C)) := by
  refine ⟨joinAssocToRight, primrec_joinAssocToRight.to_comp,
    Function.LeftInverse.injective joinAssocToLeft_comp_toRight, fun n ↦ ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · simp [joinAssocToRight_four_mul]
    · simp [joinAssocToRight_four_mul_add_two]
  · simp [joinAssocToRight_two_mul_add_one]

/-- Right-to-left 1-reducibility for associativity of `Set.turingJoin`. -/
theorem oneOneReducible_turingJoin_assoc_right (A B C : Set ℕ) :
    (· ∈ A.turingJoin (B.turingJoin C)) ≤₁ (· ∈ (A.turingJoin B).turingJoin C) := by
  refine ⟨joinAssocToLeft, primrec_joinAssocToLeft.to_comp,
    Function.LeftInverse.injective joinAssocToRight_comp_toLeft, fun n ↦ ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [joinAssocToLeft_two_mul]
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · simp [joinAssocToLeft_four_mul_add_one]
    · simp [joinAssocToLeft_four_mul_add_three]

/-- The set parity join is associative up to 1-equivalence. -/
theorem oneOneEquiv_turingJoin_assoc (A B C : Set ℕ) :
    OneOneEquiv (· ∈ (A.turingJoin B).turingJoin C) (· ∈ A.turingJoin (B.turingJoin C)) :=
  ⟨oneOneReducible_turingJoin_assoc_left A B C, oneOneReducible_turingJoin_assoc_right A B C⟩

/-- Every set satisfies `A.turingJoin A ≤₀ A` via halving `Nat.div2`. -/
theorem manyOneReducible_turingJoin_self (A : Set ℕ) :
    (· ∈ A.turingJoin A) ≤₀ (· ∈ A) := by
  refine ⟨Nat.div2, Primrec.nat_div2.to_comp, fun n ↦ ?_⟩
  dsimp only
  rw [Set.mem_turingJoin]
  cases n.bodd <;> rfl

/-- Every set is many-one equivalent to its self-join `A.turingJoin A`. -/
theorem manyOneEquiv_turingJoin_self (A : Set ℕ) :
    ManyOneEquiv (· ∈ A.turingJoin A) (· ∈ A) :=
  ⟨manyOneReducible_turingJoin_self A, (oneOneReducible_turingJoin_left A A).to_many_one⟩

/-- Sharpness of `manyOneReducible_turingJoin_self`: 1-idempotence `A.turingJoin A ≤₁ A` fails
in general, witnessed by `A = {0}` whose self-join `{0, 1}` has strictly larger cardinality. -/
theorem not_oneOneReducible_turingJoin_self_singleton :
    ¬ ((· ∈ ({0} : Set ℕ).turingJoin {0}) ≤₁ (· ∈ ({0} : Set ℕ))) := by
  rintro ⟨f, -, hinj, hiff⟩
  have hmem0 : (0 : ℕ) ∈ ({0} : Set ℕ).turingJoin {0} := by
    simpa using (Set.two_mul_mem_turingJoin (A := ({0} : Set ℕ)) (B := {0}) (n := 0)).2 rfl
  have hmem1 : (1 : ℕ) ∈ ({0} : Set ℕ).turingJoin {0} := by
    simpa using
      (Set.two_mul_add_one_mem_turingJoin (A := ({0} : Set ℕ)) (B := {0}) (n := 0)).2 rfl
  have h0 : f 0 = 0 := Set.mem_singleton_iff.1 ((hiff 0).1 hmem0)
  have h1 : f 1 = 0 := Set.mem_singleton_iff.1 ((hiff 1).1 hmem1)
  exact absurd (hinj (h0.trans h1.symm)) (by decide)

/-- Commutativity of `Set.turingJoin` up to Turing equivalence of oracles. -/
theorem turingEquivalent_turingJoin_comm (A B : Set ℕ) :
    (A.turingJoin B).oracle ≡ᵀ (B.turingJoin A).oracle :=
  ⟨(oneOneReducible_turingJoin_comm A B).to_many_one.turingReducible_oracle,
    (oneOneReducible_turingJoin_comm B A).to_many_one.turingReducible_oracle⟩

/-- Associativity of `Set.turingJoin` up to Turing equivalence of oracles. -/
theorem turingEquivalent_turingJoin_assoc (A B C : Set ℕ) :
    ((A.turingJoin B).turingJoin C).oracle ≡ᵀ (A.turingJoin (B.turingJoin C)).oracle :=
  ⟨(oneOneReducible_turingJoin_assoc_left A B C).to_many_one.turingReducible_oracle,
    (oneOneReducible_turingJoin_assoc_right A B C).to_many_one.turingReducible_oracle⟩

/-- Idempotence of `Set.turingJoin` up to Turing equivalence of oracles. -/
theorem turingEquivalent_turingJoin_self (A : Set ℕ) :
    (A.turingJoin A).oracle ≡ᵀ A.oracle :=
  ⟨(manyOneReducible_turingJoin_self A).turingReducible_oracle,
    Set.oracle_turingReducible_turingJoin_left A A⟩

/-- The empty set is a left identity for `Set.turingJoin` up to Turing equivalence. -/
theorem turingEquivalent_turingJoin_empty_left (A : Set ℕ) :
    ((∅ : Set ℕ).turingJoin A).oracle ≡ᵀ A.oracle :=
  ⟨Set.oracle_turingJoin_turingReducible_iff.2
      ⟨Set.empty_turingReducible _, TuringReducible.refl _⟩,
    Set.oracle_turingReducible_turingJoin_right ∅ A⟩

/-- The empty set is a right identity for `Set.turingJoin` up to Turing equivalence. -/
theorem turingEquivalent_turingJoin_empty_right (A : Set ℕ) :
    (A.turingJoin ∅).oracle ≡ᵀ A.oracle :=
  ⟨Set.oracle_turingJoin_turingReducible_iff.2
      ⟨TuringReducible.refl _, Set.empty_turingReducible _⟩,
    Set.oracle_turingReducible_turingJoin_left A ∅⟩

/-- Monotonicity of `Set.turingJoin` with respect to Turing reducibility of set oracles. -/
theorem turingJoin_turingReducible_mono {A A' B B' : Set ℕ}
    (hA : A.oracle ≤ᵀ A'.oracle) (hB : B.oracle ≤ᵀ B'.oracle) :
    (A.turingJoin B).oracle ≤ᵀ (A'.turingJoin B').oracle :=
  Set.oracle_turingJoin_turingReducible_iff.2
    ⟨hA.trans (Set.oracle_turingReducible_turingJoin_left A' B'),
      hB.trans (Set.oracle_turingReducible_turingJoin_right A' B')⟩

/-- Congruence of `Set.turingJoin` with respect to Turing equivalence of set oracles. -/
theorem turingJoin_turingEquivalent_congr {A A' B B' : Set ℕ}
    (hA : A.oracle ≡ᵀ A'.oracle) (hB : B.oracle ≡ᵀ B'.oracle) :
    (A.turingJoin B).oracle ≡ᵀ (A'.turingJoin B').oracle :=
  ⟨turingJoin_turingReducible_mono hA.1 hB.1, turingJoin_turingReducible_mono hA.2 hB.2⟩

/-- Commutativity of `PFun.turingJoin` up to Turing equivalence. -/
theorem pfunTuringJoin_comm_turingEquivalent (f g : ℕ →. ℕ) :
    f.turingJoin g ≡ᵀ g.turingJoin f :=
  ⟨PFun.turingJoin_turingReducible (TuringReducible.turingJoin_right g f)
      (TuringReducible.turingJoin_left g f),
    PFun.turingJoin_turingReducible (TuringReducible.turingJoin_right f g)
      (TuringReducible.turingJoin_left f g)⟩

/-- Associativity of `PFun.turingJoin` up to Turing equivalence. -/
theorem pfunTuringJoin_assoc_turingEquivalent (f g h : ℕ →. ℕ) :
    (f.turingJoin g).turingJoin h ≡ᵀ f.turingJoin (g.turingJoin h) :=
  ⟨PFun.turingJoin_turingReducible
      (PFun.turingJoin_turingReducible (TuringReducible.turingJoin_left f (g.turingJoin h))
        ((TuringReducible.turingJoin_left g h).trans
          (TuringReducible.turingJoin_right f (g.turingJoin h))))
      ((TuringReducible.turingJoin_right g h).trans
        (TuringReducible.turingJoin_right f (g.turingJoin h))),
    PFun.turingJoin_turingReducible
      ((TuringReducible.turingJoin_left f g).trans
        (TuringReducible.turingJoin_left (f.turingJoin g) h))
      (PFun.turingJoin_turingReducible
        ((TuringReducible.turingJoin_right f g).trans
          (TuringReducible.turingJoin_left (f.turingJoin g) h))
        (TuringReducible.turingJoin_right (f.turingJoin g) h))⟩

/-- If `A` is non-computable, then so is `A.turingJoin B`. -/
theorem not_computablePred_turingJoin_left {A B : Set ℕ}
    (hA : ¬ ComputablePred (· ∈ A)) : ¬ ComputablePred (· ∈ A.turingJoin B) :=
  fun hAB ↦ hA (hAB.computable_of_oneOneReducible (oneOneReducible_turingJoin_left A B))

/-- If `B` is non-computable, then so is `A.turingJoin B`. -/
theorem not_computablePred_turingJoin_right {A B : Set ℕ}
    (hB : ¬ ComputablePred (· ∈ B)) : ¬ ComputablePred (· ∈ A.turingJoin B) :=
  fun hAB ↦ hB (hAB.computable_of_oneOneReducible (oneOneReducible_turingJoin_right A B))

/-- Commutativity of `Set.turingJoin` at the level of `TuringDegree`. -/
theorem turingDegree_oracle_turingJoin_comm (A B : Set ℕ) :
    toAntisymmetrization TuringReducible (A.turingJoin B).oracle =
      toAntisymmetrization TuringReducible (B.turingJoin A).oracle := by
  rw [TuringDegree.toAntisymmetrization_oracle_turingJoin,
    TuringDegree.toAntisymmetrization_oracle_turingJoin, sup_comm]

/-- Associativity of `Set.turingJoin` at the level of `TuringDegree`. -/
theorem turingDegree_oracle_turingJoin_assoc (A B C : Set ℕ) :
    toAntisymmetrization TuringReducible ((A.turingJoin B).turingJoin C).oracle =
      toAntisymmetrization TuringReducible (A.turingJoin (B.turingJoin C)).oracle := by
  simp only [TuringDegree.toAntisymmetrization_oracle_turingJoin, sup_assoc]

/-- Idempotence of `Set.turingJoin` at the level of `TuringDegree`. -/
theorem turingDegree_oracle_turingJoin_self (A : Set ℕ) :
    toAntisymmetrization TuringReducible (A.turingJoin A).oracle =
      toAntisymmetrization TuringReducible A.oracle := by
  rw [TuringDegree.toAntisymmetrization_oracle_turingJoin, sup_idem]

/-! ## Section 2: Finite-Injury Priority Attention Records and Monotone Stabilization -/

section PriorityRecords

variable {α : Type*}

/-- An in-range priority update produces a record list of length `u.prio + 1`. -/
theorem length_updateApply_of_le {u : Update α} {s : List α} (h : u.prio ≤ s.length) :
    (u.apply s).length = u.prio + 1 := by
  rw [u.apply_of_le h]
  simp [Nat.min_eq_left h]

/-- An out-of-range priority update preserves the record list length. -/
theorem length_updateApply_of_lt {u : Update α} {s : List α} (h : s.length < u.prio) :
    (u.apply s).length = s.length := by
  rw [u.apply_of_lt h]

/-- Once every update from stage `N` onward has priority strictly greater than `e`, the entire
prefix of length `e + 1` of the priority run stabilizes at stage `N`. -/
theorem take_run_eq_of_forall_lt_prio {sched : ℕ → Option (Update α)} {init : List α}
    {e N : ℕ} (h : ∀ s, N ≤ s → ∀ u, sched s = some u → e < u.prio)
    {n : ℕ} (hn : N ≤ n) :
    (run sched init n).take (e + 1) = (run sched init N).take (e + 1) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rcases hu : sched n with - | u
    · rw [run_succ_of_eq_none hu, ih]
    · rw [run_succ_of_eq_some hu, u.take_apply_of_le _ (Nat.succ_le_of_lt (h n hn u hu)), ih]

/-- A finite union of finite sets of attention stages is finite. -/
theorem finite_biUnion_attentionStages {action : ℕ → Option ℕ} {S : Set ℕ}
    (hS : S.Finite) (hfin : ∀ i ∈ S, (attentionStages action i).Finite) :
    (⋃ i ∈ S, attentionStages action i).Finite :=
  hS.biUnion hfin

/-- **Finite-injury priority stabilization with a monotone modulus.** Under the conditional local
finiteness hypothesis on a schedule `sched : ℕ → Option (Update α)`, every priority receives
attention finitely often, and there exists a monotone stabilization modulus `N : ℕ → ℕ` such that
from stage `N e` onward every scheduled update has priority strictly above `e` and the first
`e + 1` records of `run sched init` never change. -/
theorem priorityRun_attentionStages_finiteInjury
    (sched : ℕ → Option (Update α)) (init : List α)
    (hlocal : ∀ e,
      (∀ i, i < e → (attentionStages (fun s ↦ (sched s).map Update.prio) i).Finite) →
      (attentionStages (fun s ↦ (sched s).map Update.prio) e).Finite) :
    (∀ e, (attentionStages (fun s ↦ (sched s).map Update.prio) e).Finite) ∧
      ∃ N : ℕ → ℕ, Monotone N ∧ ∀ e,
        (∀ s ≥ N e, ∀ u, sched s = some u → e < u.prio) ∧
        ∀ n ≥ N e, (run sched init n).take (e + 1) = (run sched init (N e)).take (e + 1) := by
  have hfin : ∀ e, (attentionStages (fun s ↦ (sched s).map Update.prio) e).Finite :=
    finite_attentionStages_of_local _ hlocal
  refine ⟨hfin, ?_⟩
  have hex : ∀ e, ∃ M, ∀ s ≥ M, ∀ u, sched s = some u → e < u.prio := by
    intro e
    obtain ⟨M, hM⟩ := exists_forall_lt_of_finite (action := fun s ↦ (sched s).map Update.prio)
      (e := e) (fun i _ ↦ hfin i)
    exact ⟨M, fun s hs u hu ↦ hM s hs u.prio (by simp [hu])⟩
  choose M hM using hex
  let N : ℕ → ℕ := Nat.rec (M 0) fun e prev ↦ max prev (M (e + 1))
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun e ↦ le_max_left _ _
  have hMN : ∀ e, M e ≤ N e := by
    intro e
    cases e with
    | zero => exact le_rfl
    | succ e => exact le_max_right _ _
  refine ⟨N, hN_mono, fun e ↦ ?_⟩
  have htail : ∀ s ≥ N e, ∀ u, sched s = some u → e < u.prio :=
    fun s hs u hu ↦ hM e s ((hMN e).trans hs) u hu
  exact ⟨htail, fun n hn ↦ take_run_eq_of_forall_lt_prio htail hn⟩

/-- If each priority `i ∈ I` receives attention finitely often and at most `b i` times, then the
union of their attention stages is finite of cardinality at most `∑ i ∈ I, b i`. -/
theorem ncard_biUnion_attentionStages_le_sum {action : ℕ → Option ℕ} (I : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ∈ I, (attentionStages action i).Finite ∧ (attentionStages action i).ncard ≤ b i) :
    (⋃ i ∈ I, attentionStages action i).Finite ∧
      (⋃ i ∈ I, attentionStages action i).ncard ≤ ∑ i ∈ I, b i :=
  Set.finite_and_ncard_le_sum_of_subset_biUnion (S := ⋃ i ∈ I, attentionStages action i)
    Set.Subset.rfl hb

/-- Exact cardinality additivity for finitely many attention-stage sets, using pairwise
disjointness across distinct priorities. -/
theorem ncard_biUnion_attentionStages_eq_sum {action : ℕ → Option ℕ} (I : Finset ℕ)
    (hfin : ∀ i ∈ I, (attentionStages action i).Finite) :
    (⋃ i ∈ I, attentionStages action i).ncard = ∑ i ∈ I, (attentionStages action i).ncard := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hfa : (attentionStages action a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, attentionStages action i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (attentionStages action a) (⋃ i ∈ s, attentionStages action i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ disjoint_attentionStages fun h ↦ has (h ▸ hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert has,
      Set.ncard_union_eq hdisj hfa hfs, ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]

/-- A concrete four-stage finite-injury schedule in which priority `0` acts at stage `0`, priority
`1` acts at stage `1`, priority `0` acts again at stage `2` (resetting priority `1`), and priority
`1` re-establishes its record at stage `3`. -/
private def resetWitnessSchedule : ℕ → Option (Update ℕ)
  | 0 => some ⟨0, 10⟩
  | 1 => some ⟨1, 20⟩
  | 2 => some ⟨0, 30⟩
  | 3 => some ⟨1, 40⟩
  | _ + 4 => none

private theorem resetWitnessSchedule_eq_none_of_ge_four {s : ℕ} (hs : 4 ≤ s) :
    resetWitnessSchedule s = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rfl

private theorem finite_attentionStages_resetWitnessSchedule (e : ℕ) :
    (attentionStages (fun s ↦ (resetWitnessSchedule s).map Update.prio) e).Finite := by
  refine (Set.finite_Iic 4).subset fun t ht ↦ ?_
  obtain ⟨s, rfl, hs⟩ := mem_attentionStages.1 ht
  by_contra hlt
  have h4 : 4 ≤ s := by
    simp only [Set.mem_Iic, not_le] at hlt
    omega
  rw [resetWitnessSchedule_eq_none_of_ge_four h4] at hs
  simp at hs

/-- There exists a finite-injury priority schedule satisfying the local finiteness hypothesis of
`priorityRun_attentionStages_finiteInjury` whose run exhibits a genuine reset of priority `1` at
stage `3` (`[10, 20]` followed by `[30]`) and stabilizes permanently at `[30, 40]` from stage `4`
onward. -/
theorem exists_priorityRun_reset_stabilizes :
    ∃ (sched : ℕ → Option (Update ℕ)) (init : List ℕ),
      (∀ e,
        (∀ i, i < e → (attentionStages (fun s ↦ (sched s).map Update.prio) i).Finite) →
        (attentionStages (fun s ↦ (sched s).map Update.prio) e).Finite) ∧
      run sched init 2 = [10, 20] ∧
      run sched init 3 = [30] ∧
      ∀ n ≥ 4, run sched init n = [30, 40] := by
  refine ⟨resetWitnessSchedule, [], fun e _ ↦ finite_attentionStages_resetWitnessSchedule e,
    ?_, ?_, ?_⟩
  · simp [run_zero, run_succ_of_eq_some, resetWitnessSchedule, Update.apply_of_le]
  · simp [run_zero, run_succ_of_eq_some, resetWitnessSchedule, Update.apply_of_le]
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [run_zero, run_succ_of_eq_some, resetWitnessSchedule, Update.apply_of_le]
    | succ k hk ih =>
      rw [run_succ_of_eq_none (resetWitnessSchedule_eq_none_of_ge_four hk), ih]

end PriorityRecords

/-! ## Section 3: Restrained Simple Sets Bridged with Priority Records and Joins -/

/-- Priority-record update schedule induced by the restrained simple construction with restraint
function `R`: when requirement `P_i` acts with witness `x` at stage `s`, install record `x` at
priority `i`. -/
def restrainedSimpleSchedule (R : Finset ℕ → ℕ → ℕ → ℕ) : ℕ → Option (Update ℕ) :=
  fun s ↦ (attention R (stage R s) s).map fun p ↦ ⟨p.1, p.2⟩

/-- Priority action trace of the restrained simple construction: records the priority index `i`
receiving attention at stage `s`, if any. -/
def restrainedSimpleAction (R : Finset ℕ → ℕ → ℕ → ℕ) : ℕ → Option ℕ :=
  fun s ↦ (attention R (stage R s) s).map Prod.fst

/-- Definitional equation for `restrainedSimpleSchedule`. -/
theorem restrainedSimpleSchedule_def (R : Finset ℕ → ℕ → ℕ → ℕ) :
    restrainedSimpleSchedule R =
      fun s ↦ (attention R (stage R s) s).map fun p ↦ ⟨p.1, p.2⟩ := by
  rfl

/-- Pointwise evaluation of `restrainedSimpleSchedule`. -/
theorem restrainedSimpleSchedule_apply (R : Finset ℕ → ℕ → ℕ → ℕ) (s : ℕ) :
    restrainedSimpleSchedule R s =
      (attention R (stage R s) s).map fun p ↦ ⟨p.1, p.2⟩ := by
  rfl

/-- Definitional equation for `restrainedSimpleAction`. -/
theorem restrainedSimpleAction_def (R : Finset ℕ → ℕ → ℕ → ℕ) :
    restrainedSimpleAction R =
      fun s ↦ (attention R (stage R s) s).map Prod.fst := by
  rfl

/-- Pointwise evaluation of `restrainedSimpleAction`. -/
theorem restrainedSimpleAction_apply (R : Finset ℕ → ℕ → ℕ → ℕ) (s : ℕ) :
    restrainedSimpleAction R s = (attention R (stage R s) s).map Prod.fst := by
  rfl

/-- Mapping `Update.prio` over `restrainedSimpleSchedule R` recovers `restrainedSimpleAction R`. -/
theorem restrainedSimpleAction_eq_map_prio (R : Finset ℕ → ℕ → ℕ → ℕ) :
    (fun s ↦ (restrainedSimpleSchedule R s).map Update.prio) = restrainedSimpleAction R := by
  funext s
  rw [restrainedSimpleSchedule_apply, restrainedSimpleAction_apply]
  cases attention R (stage R s) s <;> rfl

/-- Pointwise characterization of `restrainedSimpleSchedule R s = some u`. -/
theorem restrainedSimpleSchedule_eq_some_iff {R : Finset ℕ → ℕ → ℕ → ℕ} {s : ℕ} {u : Update ℕ} :
    restrainedSimpleSchedule R s = some u ↔
      attention R (stage R s) s = some (u.prio, u.value) := by
  rcases h : attention R (stage R s) s with _ | ⟨i, x⟩
  · simp [restrainedSimpleSchedule_apply, h]
  · cases u with
    | mk p v => simp [restrainedSimpleSchedule_apply, h]

/-- Pointwise characterization of `restrainedSimpleAction R s = some i`. -/
theorem restrainedSimpleAction_eq_some_iff {R : Finset ℕ → ℕ → ℕ → ℕ} {s i : ℕ} :
    restrainedSimpleAction R s = some i ↔ ∃ x, attention R (stage R s) s = some (i, x) := by
  rcases h : attention R (stage R s) s with _ | ⟨j, y⟩
  · simp [restrainedSimpleAction_apply, h]
  · simp [restrainedSimpleAction_apply, h]

/-- Each positive requirement `P_i` in the restrained simple construction acts at most once, so
its set of attention stages is a subsingleton. -/
theorem subsingleton_attentionStages_restrainedSimple (R : Finset ℕ → ℕ → ℕ → ℕ) (i : ℕ) :
    (attentionStages (restrainedSimpleAction R) i).Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  obtain ⟨s₁, rfl, hs₁⟩ := mem_attentionStages.1 ht₁
  obtain ⟨s₂, rfl, hs₂⟩ := mem_attentionStages.1 ht₂
  obtain ⟨x₁, hx₁⟩ := restrainedSimpleAction_eq_some_iff.1 hs₁
  obtain ⟨x₂, hx₂⟩ := restrainedSimpleAction_eq_some_iff.1 hs₂
  rw [(eq_of_attention_eq_some hx₁ hx₂).1]

/-- Each positive requirement `P_i` has finitely many attention stages. -/
theorem finite_attentionStages_restrainedSimple (R : Finset ℕ → ℕ → ℕ → ℕ) (i : ℕ) :
    (attentionStages (restrainedSimpleAction R) i).Finite :=
  (subsingleton_attentionStages_restrainedSimple R i).finite

/-- Each positive requirement `P_i` has at most one attention stage. -/
theorem ncard_attentionStages_restrainedSimple_le_one (R : Finset ℕ → ℕ → ℕ → ℕ) (i : ℕ) :
    (attentionStages (restrainedSimpleAction R) i).ncard ≤ 1 :=
  (Set.ncard_le_one (finite_attentionStages_restrainedSimple R i)).2
    (subsingleton_attentionStages_restrainedSimple R i)

private lemma ncard_biUnion_attentionStages_restrainedSimple_finset_le
    (R : Finset ℕ → ℕ → ℕ → ℕ) (I : Finset ℕ) :
    (⋃ i ∈ I, attentionStages (restrainedSimpleAction R) i).ncard ≤ I.card :=
  (ncard_biUnion_attentionStages_le_sum (action := restrainedSimpleAction R)
    I (fun _ ↦ 1) fun i _ ↦
      ⟨finite_attentionStages_restrainedSimple R i,
        ncard_attentionStages_restrainedSimple_le_one R i⟩).2.trans_eq (by simp)

/-- The positive requirements `P_0, …, P_{e-1}` together account for at most `e` attention
stages. -/
theorem ncard_biUnion_attentionStages_restrainedSimple_le (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ) :
    (⋃ i ∈ Finset.range e, attentionStages (restrainedSimpleAction R) i).ncard ≤ e :=
  (ncard_biUnion_attentionStages_restrainedSimple_finset_le R (Finset.range e)).trans_eq
    (Finset.card_range e)

/-- The positive requirements `P_0, …, P_e` together account for at most `e + 1` attention
stages. -/
theorem ncard_biUnion_attentionStages_restrainedSimple_Iic_le (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ) :
    (⋃ i ∈ Finset.Iic e, attentionStages (restrainedSimpleAction R) i).ncard ≤ e + 1 :=
  (ncard_biUnion_attentionStages_restrainedSimple_finset_le R (Finset.Iic e)).trans_eq
    (Nat.card_Iic e)

/-- Every stage at which negative requirement `N_e` is injured is an attention stage of some
higher-priority positive requirement `P_i` with `i < e`. -/
theorem injuryStages_restrainedSimple_subset_biUnion_attentionStages
    (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ) :
    injuryStages (stage R) (restraint R) e ⊆
      ⋃ i ∈ Finset.range e, attentionStages (restrainedSimpleAction R) i := by
  intro t ht
  obtain ⟨s, rfl, x, hx⟩ := mem_injuryStages.1 ht
  obtain ⟨i, hie, hi⟩ := exists_lt_of_mem_injuriesAt hx
  exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hie,
    mem_attentionStages.2 ⟨s, rfl, restrainedSimpleAction_eq_some_iff.2 ⟨x, hi⟩⟩⟩

/-- Negative requirement `N_e` experiences only finitely many injury stages. -/
theorem finite_injuryStages_restrainedSimple (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ) :
    (injuryStages (stage R) (restraint R) e).Finite :=
  ((Finset.range e).finite_toSet.biUnion fun i _ ↦
    finite_attentionStages_restrainedSimple R i).subset
    (injuryStages_restrainedSimple_subset_biUnion_attentionStages R e)

/-- Negative requirement `N_e` is injured at most `e` stages. -/
theorem ncard_injuryStages_restrainedSimple_le (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ) :
    (injuryStages (stage R) (restraint R) e).ncard ≤ e := by
  have hfin : (⋃ i ∈ Finset.range e, attentionStages (restrainedSimpleAction R) i).Finite :=
    (Finset.range e).finite_toSet.biUnion fun i _ ↦ finite_attentionStages_restrainedSimple R i
  exact (Set.ncard_le_ncard
    (injuryStages_restrainedSimple_subset_biUnion_attentionStages R e) hfin).trans
    (ncard_biUnion_attentionStages_restrainedSimple_le R e)

/-- **Restraint and priority-record stabilization for restrained simple constructions.**
For any restraint function `R` and any requirement index `e`, there exists a stage `s₀` such that
for every stage `s ≥ s₀`:
1. no positive requirement `P_i` with `i ≤ e` receives attention at stage `s`;
2. `N_e` suffers no injury at stage `s`;
3. every number `x ≤ R (stage R s) s e` has unchanged membership across `s → s + 1`; and
4. the first `e + 1` records of the induced priority run have stabilized at stage `s₀`. -/
theorem restrainedSimple_restraint_stabilizes (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      (∀ i x, attention R (stage R s) s = some (i, x) → e < i) ∧
      injuriesAt (stage R) (restraint R) e s = ∅ ∧
      (∀ x ≤ R (stage R s) s e, x ∈ stage R s ↔ x ∈ stage R (s + 1)) ∧
      (run (restrainedSimpleSchedule R) [] s).take (e + 1) =
        (run (restrainedSimpleSchedule R) [] s₀).take (e + 1) := by
  have hlocal : ∀ k,
      (∀ i, i < k →
        (attentionStages (fun s ↦ (restrainedSimpleSchedule R s).map Update.prio) i).Finite) →
      (attentionStages (fun s ↦ (restrainedSimpleSchedule R s).map Update.prio) k).Finite := by
    intro k _
    rw [restrainedSimpleAction_eq_map_prio R]
    exact finite_attentionStages_restrainedSimple R k
  obtain ⟨-, N, -, hN⟩ :=
    priorityRun_attentionStages_finiteInjury (restrainedSimpleSchedule R) [] hlocal
  obtain ⟨hprio, htake⟩ := hN e
  refine ⟨N e, fun s hs ↦ ?_⟩
  have hno : ∀ i x, attention R (stage R s) s = some (i, x) → e < i := fun i x hix ↦
    hprio s hs ⟨i, x⟩ (restrainedSimpleSchedule_eq_some_iff.2 hix)
  have hI : injuriesAt (stage R) (restraint R) e s = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨i, hie, hix⟩ := exists_lt_of_mem_injuriesAt hx
    exact (hno i x hix).not_gt hie
  have hpres : ∀ x ≤ R (stage R s) s e, x ∈ stage R s ↔ x ∈ stage R (s + 1) := fun x hx ↦
    mem_iff_mem_succ_of_injuriesAt_eq_empty (monotone_stage R (Nat.le_succ s))
      (restraint_eq e s) hI hx
  exact ⟨hno, hI, hpres, htake s hs⟩

/-- Under an eventually bounded restraint for `N_e`, there exist a bound `b` and stage `s₁` from
which onward the restraint stays at most `b`, `N_e` suffers no further injury, and every element
`x ≤ b` has already reached its final membership in `stageLimit (stage R)`. -/
theorem restrainedSimple_eventually_bounded_restraint_preserves_limit
    (R : Finset ℕ → ℕ → ℕ → ℕ) (e : ℕ)
    (hR : ∃ b, ∀ᶠ s in atTop, R (stage R s) s e ≤ b) :
    ∃ b s₁ : ℕ, ∀ s ≥ s₁,
      R (stage R s) s e ≤ b ∧
      injuriesAt (stage R) (restraint R) e s = ∅ ∧
      ∀ x ≤ b, x ∈ stage R s ↔ x ∈ stageLimit (stage R) := by
  obtain ⟨b, hb⟩ := hR
  obtain ⟨s_b, hs_b⟩ := eventually_atTop.1 hb
  obtain ⟨s₀, hs₀⟩ := restrainedSimple_restraint_stabilizes R e
  obtain ⟨s₂, hs₂⟩ := finite_prefix_stabilizes (monotone_stage R) (b + 1)
  refine ⟨b, max (max s_b s₀) s₂, fun s hs ↦ ?_⟩
  have h1 : s_b ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have h2 : s₀ ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have h3 : s₂ ≤ s := (le_max_right _ _).trans hs
  exact ⟨hs_b s h1, (hs₀ s h2).2.1, fun x hx ↦ hs₂ s h3 x (Nat.lt_succ_of_le hx)⟩

/-- If `R₁` is primitive recursive in the binary code of the stage and every restraint of `R₁` is
eventually bounded, then the parity join of `stageLimit (stage R₁)` with any set `B` is
non-computable. -/
theorem not_computablePred_stageLimit_turingJoin_left
    (R₁ : Finset ℕ → ℕ → ℕ → ℕ) (B : Set ℕ)
    (hRp : Primrec fun q : ℕ × ℕ × ℕ ↦ R₁ (Finset.equivBitIndices q.1) q.2.1 q.2.2)
    (hR : ∀ e, ∃ b, ∀ᶠ s in atTop, R₁ (stage R₁ s) s e ≤ b) :
    ¬ ComputablePred (· ∈ (stageLimit (stage R₁)).turingJoin B) :=
  not_computablePred_turingJoin_left (simple_stageLimit_stage hRp hR).not_computablePred

/-- For any two restraint functions `R₁, R₂`, the oracle of the parity join
`(stageLimit (stage R₁)).turingJoin (stageLimit (stage R₂))` is the `≤ᵀ`-least upper bound of
their oracles; moreover, whenever `R₁` satisfies the primitive-recursiveness and eventual-bound
hypotheses of `simple_stageLimit_stage`, the joined set is non-computable. -/
theorem restrainedSimple_stageLimit_turingJoin_lub
    (R₁ R₂ : Finset ℕ → ℕ → ℕ → ℕ) (O : ℕ →. ℕ) :
    ((((stageLimit (stage R₁)).turingJoin (stageLimit (stage R₂))).oracle ≤ᵀ O ↔
        (stageLimit (stage R₁)).oracle ≤ᵀ O ∧ (stageLimit (stage R₂)).oracle ≤ᵀ O) ∧
      (stageLimit (stage R₁)).oracle ≤ᵀ
        ((stageLimit (stage R₁)).turingJoin (stageLimit (stage R₂))).oracle ∧
      (stageLimit (stage R₂)).oracle ≤ᵀ
        ((stageLimit (stage R₁)).turingJoin (stageLimit (stage R₂))).oracle) ∧
    ((Primrec fun q : ℕ × ℕ × ℕ ↦ R₁ (Finset.equivBitIndices q.1) q.2.1 q.2.2) →
      (∀ e, ∃ b, ∀ᶠ s in atTop, R₁ (stage R₁ s) s e ≤ b) →
      ¬ ComputablePred
        (· ∈ (stageLimit (stage R₁)).turingJoin (stageLimit (stage R₂)))) :=
  ⟨turingJoin_leastUpperBound_oracle (stageLimit (stage R₁)) (stageLimit (stage R₂)) O,
    fun hRp hR ↦ not_computablePred_stageLimit_turingJoin_left R₁ (stageLimit (stage R₂)) hRp hR⟩

-- Concrete example with zero restraint `R₀ := fun _ _ _ ↦ 0` and linear restraint
-- `R₁ := fun _ _ e ↦ e`: both stage limits are simple, `stageLimit (stage R₀)` suffers at most
-- `e` injury stages and satisfies stabilization, and their parity join is non-computable.
example :
    let R₀ : Finset ℕ → ℕ → ℕ → ℕ := fun _ _ _ ↦ 0
    let R₁ : Finset ℕ → ℕ → ℕ → ℕ := fun _ _ e ↦ e
    (stageLimit (stage R₀)).Simple ∧
      (stageLimit (stage R₁)).Simple ∧
      (∀ e, (injuryStages (stage R₀) (restraint R₀) e).Finite ∧
        (injuryStages (stage R₀) (restraint R₀) e).ncard ≤ e) ∧
      (∀ e, ∃ s₀, ∀ s ≥ s₀,
        (∀ i x, attention R₀ (stage R₀ s) s = some (i, x) → e < i) ∧
        injuriesAt (stage R₀) (restraint R₀) e s = ∅ ∧
        (∀ x ≤ R₀ (stage R₀ s) s e, x ∈ stage R₀ s ↔ x ∈ stage R₀ (s + 1)) ∧
        (run (restrainedSimpleSchedule R₀) [] s).take (e + 1) =
          (run (restrainedSimpleSchedule R₀) [] s₀).take (e + 1)) ∧
      ¬ ComputablePred (· ∈ (stageLimit (stage R₀)).turingJoin (stageLimit (stage R₁))) := by
  intro R₀ R₁
  have hRp₀ : Primrec fun q : ℕ × ℕ × ℕ ↦ R₀ (Finset.equivBitIndices q.1) q.2.1 q.2.2 :=
    Primrec.const 0
  have hR₀ : ∀ e, ∃ b, ∀ᶠ s in atTop, R₀ (stage R₀ s) s e ≤ b :=
    fun _ ↦ ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hRp₁ : Primrec fun q : ℕ × ℕ × ℕ ↦ R₁ (Finset.equivBitIndices q.1) q.2.1 q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hR₁ : ∀ e, ∃ b, ∀ᶠ s in atTop, R₁ (stage R₁ s) s e ≤ b :=
    fun e ↦ ⟨e, Eventually.of_forall fun _ ↦ le_rfl⟩
  refine ⟨simple_stageLimit_stage hRp₀ hR₀,
    simple_stageLimit_stage hRp₁ hR₁,
    fun e ↦
      ⟨finite_injuryStages_restrainedSimple R₀ e, ncard_injuryStages_restrainedSimple_le R₀ e⟩,
    fun e ↦ restrainedSimple_restraint_stabilizes R₀ e,
    (restrainedSimple_stageLimit_turingJoin_lub R₀ R₁ (∅ : Set ℕ).oracle).2 hRp₀ hR₀⟩

end PaperLib.Computability.TuringDegree
