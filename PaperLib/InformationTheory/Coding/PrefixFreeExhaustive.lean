module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree

import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Lattice

/-!
# Prefix-Free Factorization, Exhaustive Prefix Codes, and König's Finiteness Lemma

This module extends `InformationTheory.IsPrefixFree` with unique prefix-code factorization lemmas
for concatenated codewords, defines exhaustive prefix-free codes `IsExhaustivePrefixFree` over an
arbitrary alphabet `α : Type*`, proves under standard Lean axioms via König's lemma that every
exhaustive prefix code over a finite alphabet is finite (`IsExhaustivePrefixFree.finite`), and
provides non-vacuity and separation theorems showing that finite prefix-free codes need not be
exhaustive and infinite prefix-free codes exist over any nontrivial alphabet.

## Main definitions

* `PaperLib.InformationTheory.IsExhaustivePrefixFree`: predicate stating that a set of codewords
  is prefix-free and intersects every infinite stream over `α` in a finite prefix.

## Main results

* `PaperLib.InformationTheory.IsPrefixFree.left_eq_of_append_isPrefix`: unique prefix
  identification when `x₁ ++ y₁ <+: x₂ ++ y₂` for `x₁, x₂ ∈ S`.
* `PaperLib.InformationTheory.IsPrefixFree.eq_of_append_eq`: unique splitting when
  `x₁ ++ y₁ = x₂ ++ y₂` for `x₁, x₂ ∈ S`.
* `PaperLib.InformationTheory.isPrefixFree_singleton`: every singleton `{w}` is prefix-free.
* `PaperLib.InformationTheory.IsExhaustivePrefixFree.finite`: König's lemma finiteness theorem
  for exhaustive prefix codes over `[Finite α]`.
* `PaperLib.InformationTheory.IsExhaustivePrefixFree.nonempty`,
  `PaperLib.InformationTheory.not_isExhaustivePrefixFree_empty`,
  `PaperLib.InformationTheory.isExhaustivePrefixFree_singleton_nil`,
  `PaperLib.InformationTheory.exists_finite_isPrefixFree_not_isExhaustivePrefixFree`,
  `PaperLib.InformationTheory.exists_infinite_isPrefixFree`: non-emptiness, non-vacuity, and
  separation theorems.

## References

* J. Berstel, D. Perrin, C. Reutenauer, *Codes and Automata*, Encyclopedia of Mathematics and its
  Applications, Cambridge University Press, 2010, ISBN 978-0-521-88831-8.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., John Wiley & Sons, 2006,
  doi:10.1002/047174882x.
-/

public section

open InformationTheory (IsPrefixFree)

namespace PaperLib.InformationTheory

section PrefixFreeSplitting

variable {α : Type*}

/-- Every singleton set of words `{w}` is prefix-free. -/
theorem isPrefixFree_singleton (w : List α) : IsPrefixFree ({w} : Set (List α)) := by
  intro x hx y hy _
  rw [Set.mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

/-- If `S` is prefix-free and `x₁ ++ y₁` is a prefix of `x₂ ++ y₂` with `x₁, x₂ ∈ S`, then
`x₁ = x₂` and `y₁ <+: y₂`. -/
theorem IsPrefixFree.left_eq_of_append_isPrefix {S : Set (List α)} (hS : IsPrefixFree S)
    {x₁ x₂ y₁ y₂ : List α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (h : x₁ ++ y₁ <+: x₂ ++ y₂) :
    x₁ = x₂ ∧ y₁ <+: y₂ := by
  have hx₁_pref : x₁ <+: x₂ ++ y₂ := (List.prefix_append x₁ y₁).trans h
  have hx₂_pref : x₂ <+: x₂ ++ y₂ := List.prefix_append x₂ y₂
  have h_eq : x₁ = x₂ := by
    rcases List.prefix_or_prefix_of_prefix hx₁_pref hx₂_pref with h12 | h21
    · exact hS _ hx₁ _ hx₂ h12
    · exact (hS _ hx₂ _ hx₁ h21).symm
  subst h_eq
  exact ⟨rfl, (List.prefix_append_right_inj x₁).mp h⟩

/-- Unique factorization of concatenated words starting with codewords of a prefix-free set `S`:
if `x₁, x₂ ∈ S` and `x₁ ++ y₁ = x₂ ++ y₂`, then `x₁ = x₂` and `y₁ = y₂`. -/
theorem IsPrefixFree.eq_of_append_eq {S : Set (List α)} (hS : IsPrefixFree S)
    {x₁ x₂ y₁ y₂ : List α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (h : x₁ ++ y₁ = x₂ ++ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h_pref : x₁ ++ y₁ <+: x₂ ++ y₂ := h ▸ List.prefix_refl _
  have h₁ := (IsPrefixFree.left_eq_of_append_isPrefix hS hx₁ hx₂ h_pref).1
  subst h₁
  exact ⟨rfl, List.append_cancel_left h⟩

end PrefixFreeSplitting

section ExhaustivePrefixFree

variable {α : Type*}

/-- A set `S` of finite words over an alphabet `α` is an exhaustive prefix code if `S` is
prefix-free and every infinite stream `σ : ℕ → α` has a finite prefix
`List.ofFn (fun i : Fin n ↦ σ i)` belonging to `S`. -/
@[expose]
def IsExhaustivePrefixFree (S : Set (List α)) : Prop :=
  IsPrefixFree S ∧ ∀ σ : ℕ → α, ∃ n : ℕ, List.ofFn (fun i : Fin n ↦ σ i) ∈ S

/-- Equivalence characterization of `IsExhaustivePrefixFree`. -/
theorem isExhaustivePrefixFree_iff {S : Set (List α)} :
    IsExhaustivePrefixFree S ↔
      IsPrefixFree S ∧ ∀ σ : ℕ → α, ∃ n : ℕ, List.ofFn (fun i : Fin n ↦ σ i) ∈ S :=
  Iff.rfl

/-- An exhaustive prefix code is prefix-free. -/
theorem IsExhaustivePrefixFree.isPrefixFree {S : Set (List α)} (hS : IsExhaustivePrefixFree S) :
    IsPrefixFree S :=
  hS.1

/-- Every infinite stream over `α` admits a finite prefix in an exhaustive prefix code. -/
theorem IsExhaustivePrefixFree.exists_prefix_mem {S : Set (List α)}
    (hS : IsExhaustivePrefixFree S) (σ : ℕ → α) :
    ∃ n : ℕ, List.ofFn (fun i : Fin n ↦ σ i) ∈ S :=
  hS.2 σ

/-- Every exhaustive prefix code over a nonempty alphabet is nonempty. -/
theorem IsExhaustivePrefixFree.nonempty [Nonempty α] {S : Set (List α)}
    (hS : IsExhaustivePrefixFree S) : S.Nonempty := by
  obtain ⟨n, hn⟩ := hS.2 (fun _ ↦ Classical.arbitrary α)
  exact ⟨_, hn⟩

/-- Over a nonempty alphabet, the empty set is not an exhaustive prefix code. -/
@[simp]
theorem not_isExhaustivePrefixFree_empty [Nonempty α] :
    ¬ IsExhaustivePrefixFree (∅ : Set (List α)) :=
  fun h ↦ by obtain ⟨_, hw⟩ := h.nonempty; exact hw

private def extSet {α : Type*} (S : Set (List α)) (u : List α) : Set (List α) :=
  {w ∈ S | u <+: w}

private lemma extSet_nil {α : Type*} (S : Set (List α)) : extSet S [] = S := by
  ext w
  simp [extSet]

private lemma not_mem_of_extSet_infinite {α : Type*} {S : Set (List α)} (hS : IsPrefixFree S)
    {u : List α} (h_inf : (extSet S u).Infinite) : u ∉ S := by
  intro hu
  have hsub : extSet S u ⊆ {u} := fun w hw ↦
    Set.mem_singleton_iff.mpr (hS _ hu _ hw.1 hw.2).symm
  exact h_inf ((Set.finite_singleton u).subset hsub)

private lemma extSet_subset_iUnion_append {α : Type*} {S : Set (List α)} (hS : IsPrefixFree S)
    {u : List α} (h_inf : (extSet S u).Infinite) :
    extSet S u ⊆ ⋃ a : α, extSet S (u ++ [a]) := by
  have hu : u ∉ S := not_mem_of_extSet_infinite hS h_inf
  intro w hw
  rcases hw.2 with ⟨v, rfl⟩
  cases v with
  | nil =>
    rw [List.append_nil] at hw
    exact False.elim (hu hw.1)
  | cons a t =>
    rw [Set.mem_iUnion]
    exact ⟨a, hw.1, t, by rw [List.append_assoc, List.singleton_append]⟩

private lemma exists_infinite_extSet_append {α : Type*} [Finite α] {S : Set (List α)}
    (hS : IsPrefixFree S) {u : List α} (h_inf : (extSet S u).Infinite) :
    ∃ a : α, (extSet S (u ++ [a])).Infinite := by
  by_contra! h_fin
  exact h_inf ((Set.finite_iUnion h_fin).subset (extSet_subset_iUnion_append hS h_inf))

private noncomputable def konigState {α : Type*} [Finite α] {S : Set (List α)}
    (hS : IsPrefixFree S) (h_inf : S.Infinite) : ℕ → {u : List α // (extSet S u).Infinite}
  | 0 => ⟨[], by rwa [extSet_nil]⟩
  | n + 1 =>
    let s := konigState hS h_inf n
    let a := Classical.choose (exists_infinite_extSet_append hS s.2)
    ⟨s.1 ++ [a], Classical.choose_spec (exists_infinite_extSet_append hS s.2)⟩

private noncomputable def konigStream {α : Type*} [Finite α] {S : Set (List α)}
    (hS : IsPrefixFree S) (h_inf : S.Infinite) (n : ℕ) : α :=
  Classical.choose (exists_infinite_extSet_append hS (konigState hS h_inf n).2)

private lemma konigState_val_eq_ofFn {α : Type*} [Finite α] {S : Set (List α)}
    (hS : IsPrefixFree S) (h_inf : S.Infinite) (n : ℕ) :
    (konigState hS h_inf n).1 = List.ofFn (fun i : Fin n ↦ konigStream hS h_inf i) := by
  induction n with
  | zero => simp [konigState]
  | succ n ih =>
    change (konigState hS h_inf n).1 ++ [konigStream hS h_inf n] =
      List.ofFn (fun i : Fin (n + 1) ↦ konigStream hS h_inf i)
    rw [ih, List.ofFn_succ', List.concat_eq_append]
    rfl

/-- As a consequence of König's lemma, every exhaustive prefix code over a finite alphabet `α`
is finite. -/
theorem IsExhaustivePrefixFree.finite [Finite α] {S : Set (List α)}
    (hS : IsExhaustivePrefixFree S) : S.Finite := by
  by_contra h_inf
  have h_inf' : S.Infinite := h_inf
  rcases hS.2 (konigStream hS.1 h_inf') with ⟨n, hn⟩
  rw [← konigState_val_eq_ofFn hS.1 h_inf' n] at hn
  exact not_mem_of_extSet_infinite hS.1 (konigState hS.1 h_inf' n).2 hn

/-- Non-vacuity witness: the singleton code `{[]}` consisting of the empty word is an exhaustive
prefix code over any alphabet `α`. -/
theorem isExhaustivePrefixFree_singleton_nil :
    IsExhaustivePrefixFree ({([] : List α)} : Set (List α)) :=
  ⟨isPrefixFree_singleton [], fun _ ↦ ⟨0, by simp⟩⟩

/-- Separation witness: over any nontrivial alphabet `α`, there exists a finite prefix-free code
that is not exhaustive. -/
theorem exists_finite_isPrefixFree_not_isExhaustivePrefixFree [Nontrivial α] :
    ∃ S : Set (List α), S.Finite ∧ IsPrefixFree S ∧ ¬ IsExhaustivePrefixFree S := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨{[a]}, Set.finite_singleton [a], isPrefixFree_singleton [a], ?_⟩
  intro h_exh
  rcases h_exh.2 (fun _ ↦ b) with ⟨n, hn⟩
  rw [Set.mem_singleton_iff] at hn
  have hlen : (List.ofFn (fun _ : Fin n ↦ b)).length = [a].length := congrArg List.length hn
  simp only [List.length_ofFn, List.length_singleton] at hlen
  subst hlen
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at hn
  exact hab.symm hn

/-- Separation witness: over any nontrivial alphabet `α`, there exists an infinite prefix-free
code (necessarily non-exhaustive when `α` is finite). -/
theorem exists_infinite_isPrefixFree [Nontrivial α] :
    ∃ S : Set (List α), S.Infinite ∧ IsPrefixFree S := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let f : ℕ → List α := fun n ↦ List.replicate n a ++ [b]
  have hf_inj : Function.Injective f := by
    intro m n h
    simpa [f] using congrArg List.length h
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨t, ht⟩
  have hle : m ≤ n := by
    have hlen := congrArg List.length ht
    simp only [f, List.length_append, List.length_replicate, List.length_singleton] at hlen
    omega
  rcases Nat.exists_eq_add_of_le hle with ⟨k, rfl⟩
  cases k with
  | zero => simp
  | succ k =>
    have hget := congrArg (fun l : List α ↦ l[m]?) ht
    have h1 : (f m ++ t)[m]? = some b := by
      rw [List.getElem?_append_left (by simp [f]),
        show f m = List.replicate m a ++ [b] from rfl,
        List.getElem?_append_right (by simp)]
      simp
    have h2 : (f (m + (k + 1)))[m]? = some a := by
      have hm_lt : m < (List.replicate (m + (k + 1)) a).length := by simp
      rw [show f (m + (k + 1)) = List.replicate (m + (k + 1)) a ++ [b] from rfl,
        List.getElem?_append_left hm_lt, List.getElem?_eq_getElem hm_lt, List.getElem_replicate]
    rw [h1, h2] at hget
    exact False.elim (hab (Option.some.inj hget).symm)

end ExhaustivePrefixFree

end PaperLib.InformationTheory
