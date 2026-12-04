/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Wicks Commutator Forms and Schützenberger's Commutator-Power Theorem

This module develops six-block Wicks commutator forms
`wicksWord u v w = u ++ v ++ w ++ invRev u ++ invRev v ++ invRev w`, Wicks' cyclic-reduction
characterization of commutators in free groups, and Schützenberger's theorem that no nontrivial
proper power `z ^ p` (`2 ≤ |p|`) in a free group is a single commutator `⁅x, y⁆`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FreeGroup.wicksWord`: the six-block Wicks signed word `u v w u⁻¹ v⁻¹ w⁻¹`.
* `PaperLib.FreeGroup.IsCyclicallyReducedWicksForm`: predicate asserting that a signed word is
  cyclically reduced and equal to `wicksWord u v w` for some signed words `u, v, w`.

## Main results

* `PaperLib.FreeGroup.wicksWord_def`, `PaperLib.FreeGroup.wicksWord_nil`,
  `PaperLib.FreeGroup.length_wicksWord`, `PaperLib.FreeGroup.isRotated_wicksWord_perm`,
  `PaperLib.FreeGroup.mk_wicksWord`, `PaperLib.FreeGroup.isCyclicallyReducedWicksForm_def`,
  `PaperLib.FreeGroup.isCyclicallyReducedWicksForm_iff`,
  `PaperLib.FreeGroup.IsCyclicallyReducedWicksForm.isCyclicallyReduced`,
  `PaperLib.FreeGroup.IsCyclicallyReducedWicksForm.exists_two_mul_length`,
  `PaperLib.FreeGroup.isCyclicallyReducedWicksForm_nil`,
  `PaperLib.FreeGroup.isCyclicallyReducedWicksForm_commutator_of_ne`,
  `PaperLib.FreeGroup.not_isCyclicallyReducedWicksForm_singleton`,
  `PaperLib.FreeGroup.exists_isCyclicallyReducedWicksForm_and_not`: basic length, rotation,
  commutator evaluation, and characterization properties of Wicks forms.
* `PaperLib.FreeGroup.exists_commutatorElement_eq_iff_isConj`,
  `PaperLib.FreeGroup.isConj_commutatorElement_iff_wicks`,
  `PaperLib.FreeGroup.exists_commutatorElement_eq_iff_wicks`,
  `PaperLib.FreeGroup.commutator_tfae`: Wicks' cyclic-reduction characterization of commutators
  in `FreeGroup α`.
* `PaperLib.FreeGroup.eq_one_of_commutatorElement_eq_pow`,
  `PaperLib.FreeGroup.eq_one_of_commutatorElement_eq_zpow`,
  `PaperLib.IsFreeGroup.eq_one_of_commutatorElement_eq_pow`,
  `PaperLib.IsFreeGroup.eq_one_of_commutatorElement_eq_zpow`,
  `PaperLib.IsFreeGroup.commute_of_commutatorElement_eq_zpow`: Schützenberger's
  commutator-power theorem for `FreeGroup α` and arbitrary `[IsFreeGroup F]` groups.

## References

* M. J. Wicks, *Commutators in free products*, J. London Math. Soc. **s1-37** (1962), 433–444.
* M.-P. Schützenberger, *Sur l'équation `a^{2+n} = b^{2+m} c^{2+p}` dans un groupe libre*,
  C. R. Acad. Sci. Paris **248** (1959), 2435–2436.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, 1977, Chapter I,
  ISBN 3-540-07642-5.

## Tags

free group, commutator, Wicks form, Schützenberger theorem, cyclically reduced
-/

public section

open _root_.FreeGroup
open scoped commutatorElement

namespace PaperLib

namespace FreeGroup

section WicksDefs

variable {α : Type*}

/-- The six-block Wicks signed word `u ++ v ++ w ++ invRev u ++ invRev v ++ invRev w`
associated to three signed words `u, v, w : List (α × Bool)`. -/
@[expose] def wicksWord (u v w : List (α × Bool)) : List (α × Bool) :=
  u ++ v ++ w ++ invRev u ++ invRev v ++ invRev w

/-- Definitional unfolding of `PaperLib.FreeGroup.wicksWord`. -/
theorem wicksWord_def (u v w : List (α × Bool)) :
    wicksWord u v w = u ++ v ++ w ++ invRev u ++ invRev v ++ invRev w := rfl

/-- The Wicks word of three empty words is empty. -/
@[simp, grind =]
theorem wicksWord_nil : wicksWord ([] : List (α × Bool)) [] [] = [] := rfl

/-- The length of `wicksWord u v w` is `2 * (u.length + v.length + w.length)`. -/
@[simp, grind =]
theorem length_wicksWord (u v w : List (α × Bool)) :
    (wicksWord u v w).length = 2 * (u.length + v.length + w.length) := by
  simp only [wicksWord, List.length_append, invRev_length]
  omega

/-- Cyclically rotating `wicksWord u v w` past `u` yields `wicksWord v w (invRev u)`. -/
theorem isRotated_wicksWord_perm (u v w : List (α × Bool)) :
    (wicksWord u v w).IsRotated (wicksWord v w (invRev u)) := by
  rw [show wicksWord u v w = u ++ (v ++ w ++ invRev u ++ invRev v ++ invRev w) by
      simp [wicksWord, List.append_assoc],
    show wicksWord v w (invRev u) = (v ++ w ++ invRev u ++ invRev v ++ invRev w) ++ u by
      simp [wicksWord, List.append_assoc]]
  exact List.isRotated_append

/-- Every Wicks word `wicksWord u v w` evaluates in `FreeGroup α` to the commutator
`⁅mk (u ++ v), mk (w ++ invRev u)⁆`. -/
@[simp, grind =]
theorem mk_wicksWord (u v w : List (α × Bool)) :
    mk (wicksWord u v w) = ⁅mk (u ++ v), mk (w ++ invRev u)⁆ := by
  simp only [wicksWord, commutatorElement_def, ← mul_mk, ← inv_mk]
  group

/-- A signed word `ω` is a cyclically reduced Wicks form if `ω` is cyclically reduced and
equals `wicksWord u v w` for some signed words `u, v, w`. -/
@[expose] def IsCyclicallyReducedWicksForm (ω : List (α × Bool)) : Prop :=
  IsCyclicallyReduced ω ∧ ∃ u v w : List (α × Bool), ω = wicksWord u v w

/-- Definitional unfolding of `PaperLib.FreeGroup.IsCyclicallyReducedWicksForm`. -/
theorem isCyclicallyReducedWicksForm_def (ω : List (α × Bool)) :
    IsCyclicallyReducedWicksForm ω =
      (IsCyclicallyReduced ω ∧ ∃ u v w : List (α × Bool), ω = wicksWord u v w) := rfl

/-- Equivalence unfolding `PaperLib.FreeGroup.IsCyclicallyReducedWicksForm`. -/
@[grind =]
theorem isCyclicallyReducedWicksForm_iff {ω : List (α × Bool)} :
    IsCyclicallyReducedWicksForm ω ↔
      IsCyclicallyReduced ω ∧ ∃ u v w : List (α × Bool), ω = wicksWord u v w := Iff.rfl

/-- Every cyclically reduced Wicks form is cyclically reduced. -/
theorem IsCyclicallyReducedWicksForm.isCyclicallyReduced {ω : List (α × Bool)}
    (h : IsCyclicallyReducedWicksForm ω) : IsCyclicallyReduced ω := h.1

/-- Every cyclically reduced Wicks form has even length. -/
theorem IsCyclicallyReducedWicksForm.exists_two_mul_length {ω : List (α × Bool)}
    (h : IsCyclicallyReducedWicksForm ω) : ∃ k : ℕ, ω.length = 2 * k :=
  let ⟨_, u, v, w, hω⟩ := h
  ⟨u.length + v.length + w.length, hω ▸ length_wicksWord u v w⟩

/-- The empty signed word `[]` is a cyclically reduced Wicks form. -/
theorem isCyclicallyReducedWicksForm_nil : IsCyclicallyReducedWicksForm ([] : List (α × Bool)) :=
  ⟨IsCyclicallyReduced.nil, [], [], [], rfl⟩

/-- For distinct generators `a ≠ b`, the commutator word `wicksWord [(a, true)] [] [(b, true)]`
is a cyclically reduced Wicks form. -/
theorem isCyclicallyReducedWicksForm_commutator_of_ne {a b : α} (hab : a ≠ b) :
    IsCyclicallyReducedWicksForm (wicksWord [(a, true)] [] [(b, true)]) :=
  ⟨by simp [IsCyclicallyReduced, wicksWord, invRev, hab, hab.symm], [(a, true)], [], [(b, true)],
    rfl⟩

/-- No single signed letter is a cyclically reduced Wicks form. -/
theorem not_isCyclicallyReducedWicksForm_singleton (x : α × Bool) :
    ¬ IsCyclicallyReducedWicksForm [x] := fun h ↦ by
  obtain ⟨k, hk⟩ := h.exists_two_mul_length
  rw [List.length_singleton] at hk
  omega

/-- Over the two-letter alphabet `Fin 2`, there exist both a nonempty cyclically reduced Wicks
form and a nonempty word that is not a cyclically reduced Wicks form. -/
theorem exists_isCyclicallyReducedWicksForm_and_not :
    (∃ ω : List (Fin 2 × Bool), ω ≠ [] ∧ IsCyclicallyReducedWicksForm ω) ∧
      (∃ ω : List (Fin 2 × Bool), ω ≠ [] ∧ ¬ IsCyclicallyReducedWicksForm ω) :=
  ⟨⟨wicksWord [(0, true)] [] [(1, true)], by simp [wicksWord],
      isCyclicallyReducedWicksForm_commutator_of_ne (by decide)⟩,
    ⟨[(0, true)], by simp, not_isCyclicallyReducedWicksForm_singleton (0, true)⟩⟩

end WicksDefs

section WicksTheorem

variable {α : Type*}

private lemma commonPrefixLength_invRev_eq_zero_iff [DecidableEq α] {u v : List (α × Bool)} :
    List.commonPrefixLength (invRev u) v = 0 ↔
      ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a.1 = b.1 → a.2 = b.2 := by
  cases u using List.reverseRecOn with
  | nil => simp
  | append_singleton u₀ x =>
    cases v with
    | nil => simp
    | cons y v₀ =>
      simp only [invRev_append, List.getLast?_concat, Option.mem_def, Option.some.injEq,
        List.head?_cons, forall_eq']
      rw [show invRev [x] = [(x.1, !x.2)] by simp [invRev], List.singleton_append,
        List.commonPrefixLength_cons_cons]
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      by_cases hxy : x₁ = y₁
      · subst hxy
        cases x₂ <;> cases y₂ <;> simp
      · simp [hxy]

private lemma commonPrefixLength_append_left [DecidableEq α] (p l₁ l₂ : List (α × Bool)) :
    List.commonPrefixLength (p ++ l₁) (p ++ l₂) = p.length + List.commonPrefixLength l₁ l₂ := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih, Nat.add_right_comm]

private lemma commonPrefixLength_drop_eq_zero [DecidableEq α] (l₁ l₂ : List (α × Bool)) :
    List.commonPrefixLength (l₁.drop (List.commonPrefixLength l₁ l₂))
      (l₂.drop (List.commonPrefixLength l₁ l₂)) = 0 := by
  set p := List.commonPrefixLength l₁ l₂
  have hp1 : p ≤ l₁.length := List.commonPrefixLength_le_length_left l₁ l₂
  have hl1 : l₁ = l₁.take p ++ l₁.drop p := (List.take_append_drop p l₁).symm
  have hl2 : l₂ = l₁.take p ++ l₂.drop p := by
    rw [List.take_commonPrefixLength_eq l₁ l₂]
    exact (List.take_append_drop p l₂).symm
  have hsum : p = (l₁.take p).length + List.commonPrefixLength (l₁.drop p) (l₂.drop p) := by
    conv_lhs => rw [show p = List.commonPrefixLength l₁ l₂ from rfl, hl1, hl2]
    exact commonPrefixLength_append_left (l₁.take p) (l₁.drop p) (l₂.drop p)
  have hlen : (l₁.take p).length = p := List.length_take_of_le hp1
  omega

private lemma isCyclicallyReduced_four_blocks {u₁ u₂ u₃ u₄ : List (α × Bool)}
    (hu₁ : IsReduced u₁) (hu₂ : IsReduced u₂) (hu₃ : IsReduced u₃) (hu₄ : IsReduced u₄)
    (hne₁ : u₁ ≠ []) (hne₂ : u₂ ≠ []) (hne₃ : u₃ ≠ []) (hne₄ : u₄ ≠ [])
    (hj₁₂ : ∀ a ∈ u₁.getLast?, ∀ b ∈ u₂.head?, a.1 = b.1 → a.2 = b.2)
    (hj₂₃ : ∀ a ∈ u₂.getLast?, ∀ b ∈ u₃.head?, a.1 = b.1 → a.2 = b.2)
    (hj₃₄ : ∀ a ∈ u₃.getLast?, ∀ b ∈ u₄.head?, a.1 = b.1 → a.2 = b.2)
    (hj₄₁ : ∀ a ∈ u₄.getLast?, ∀ b ∈ u₁.head?, a.1 = b.1 → a.2 = b.2) :
    IsCyclicallyReduced (u₁ ++ u₂ ++ u₃ ++ u₄) := by
  have h123 : IsReduced (u₁ ++ u₂ ++ u₃) := List.isChain_append.mpr
    ⟨List.isChain_append.mpr ⟨hu₁, hu₂, hj₁₂⟩, hu₃,
      by rw [List.getLast?_append_of_ne_nil _ hne₂]; exact hj₂₃⟩
  refine ⟨List.isChain_append.mpr ⟨h123, hu₄,
    by rw [List.getLast?_append_of_ne_nil _ hne₃]; exact hj₃₄⟩, ?_⟩
  rw [List.getLast?_append_of_ne_nil _ hne₄, show (u₁ ++ u₂ ++ u₃ ++ u₄).head? = u₁.head? by
    simp [List.append_assoc, List.head?_append_of_ne_nil _ hne₁]]
  exact hj₄₁

private lemma singleton_prefix_of_commonPrefixLength_pos [DecidableEq α]
    {u v : List (α × Bool)} (h : 0 < List.commonPrefixLength u v) :
    ∃ ℓ : α × Bool, [ℓ] <+: u ∧ [ℓ] <+: v := by
  rcases u with _ | ⟨a, u⟩
  · simp at h
  rcases v with _ | ⟨b, v⟩
  · simp at h
  simp only [List.commonPrefixLength_cons_cons] at h
  split_ifs at h with hab
  · subst hab
    exact ⟨a, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
  · omega

private lemma norm_conj_inv_singleton_lt [DecidableEq α] {x : _root_.FreeGroup α} {ℓ : α × Bool}
    (h1 : [ℓ] <+: x.toWord) (h2 : [ℓ] <+: invRev x.toWord) :
    norm ((mk [ℓ])⁻¹ * x * mk [ℓ]) + 2 = norm x := by
  obtain ⟨t, ht⟩ := h1
  have ht_ne : t ≠ [] := by
    rintro rfl
    rw [← ht] at h2
    obtain ⟨s, hs⟩ := h2
    rw [show invRev ([ℓ] ++ []) = [(ℓ.1, !ℓ.2)] by simp [invRev]] at hs
    injection hs with hℓ
    rcases ℓ with ⟨a, b⟩
    cases b <;> simp at hℓ
  rcases List.eq_nil_or_concat' t with rfl | ⟨m, last, rfl⟩
  · exact absurd rfl ht_ne
  rw [show invRev x.toWord = (last.1, !last.2) :: invRev m ++ [(ℓ.1, !ℓ.2)] by
    rw [← ht]; simp [invRev]] at h2
  obtain ⟨s, hs⟩ := h2
  injection hs with hlast
  have hred_m : IsReduced m :=
    isReduced_toWord (x := x) |>.infix ⟨[ℓ], [last], by rw [← ht]; simp⟩
  have hlast_eq : [last] = invRev [ℓ] := by
    rcases ℓ with ⟨a, b⟩
    rcases last with ⟨c, d⟩
    rcases Prod.mk.inj hlast with ⟨rfl, hd⟩
    subst hd
    simp [invRev]
  have hx_eq : x = mk [ℓ] * mk m * (mk [ℓ])⁻¹ := by
    rw [← mk_toWord (x := x), ← ht, show [ℓ] ++ (m ++ [last]) = [ℓ] ++ m ++ invRev [ℓ] by
      simp [hlast_eq], inv_mk, mul_mk, mul_mk]
  rw [show (mk [ℓ])⁻¹ * x * mk [ℓ] = mk m by rw [hx_eq]; group, norm, toWord_mk,
    hred_m.reduce_eq, norm, ← ht]
  simp

private lemma norm_conj_inv_singleton_le [DecidableEq α] {y : _root_.FreeGroup α} {ℓ : α × Bool}
    (h1 : [ℓ] <+: y.toWord) : norm ((mk [ℓ])⁻¹ * y * mk [ℓ]) ≤ norm y := by
  obtain ⟨u, hu⟩ := h1
  have hy_eq : y = mk [ℓ] * mk u := by rw [← mk_toWord (x := y), ← hu, mul_mk]
  rw [show (mk [ℓ])⁻¹ * y * mk [ℓ] = mk (u ++ [ℓ]) by rw [hy_eq, ← mul_mk]; group,
    norm, toWord_mk, norm, ← hu]
  simpa using (reduce.red (L := u ++ [ℓ])).length_le

private def IsMinNormConjComm [DecidableEq α] (g x y : _root_.FreeGroup α) : Prop :=
  IsConj g ⁅x, y⁆ ∧
    ∀ x' y' : _root_.FreeGroup α, IsConj g ⁅x', y'⁆ → norm x + norm y ≤ norm x' + norm y'

private lemma IsMinNormConjComm.tau [DecidableEq α] {g x y : _root_.FreeGroup α}
    (h : IsMinNormConjComm g x y) : IsMinNormConjComm g y⁻¹ x :=
  ⟨h.1.trans (isConj_iff.mpr ⟨y⁻¹, by simp only [commutatorElement_def]; group⟩),
    fun x' y' h' ↦ by simpa [norm_inv_eq, Nat.add_comm] using h.2 x' y' h'⟩

private lemma IsMinNormConjComm.two_mul_p1_le [DecidableEq α] {g x y : _root_.FreeGroup α}
    (h : IsMinNormConjComm g x y) :
    2 * List.commonPrefixLength (invRev x.toWord) y.toWord ≤ x.toWord.length := by
  have hmin := h.2 x (x * y) (h.1.trans <| isConj_iff.mpr ⟨x, by
    simp only [commutatorElement_def]; group⟩)
  have hlen := norm_inv_mul_add_two_mul_commonPrefixLength x⁻¹ y
  simp only [inv_inv, toWord_inv, norm_inv_eq] at hlen
  change 2 * List.commonPrefixLength (invRev x.toWord) y.toWord ≤ norm x
  omega

private lemma IsMinNormConjComm.two_mul_p3_le [DecidableEq α] {g x y : _root_.FreeGroup α}
    (h : IsMinNormConjComm g x y) :
    2 * List.commonPrefixLength x.toWord (invRev y.toWord) ≤ y.toWord.length := by
  have hmin := h.2 (y * x) y (h.1.trans <| isConj_iff.mpr ⟨y, by
    simp only [commutatorElement_def]; group⟩)
  have hlen := norm_inv_mul_add_two_mul_commonPrefixLength y⁻¹ x
  simp only [inv_inv, toWord_inv, norm_inv_eq] at hlen
  rw [List.commonPrefixLength_comm]
  change 2 * List.commonPrefixLength (invRev y.toWord) x.toWord ≤ norm y
  omega

private lemma IsMinNormConjComm.not_p4_pos_and_p1_pos [DecidableEq α] {g x y : _root_.FreeGroup α}
    (h : IsMinNormConjComm g x y) (hp4 : 0 < List.commonPrefixLength y.toWord x.toWord)
    (hp1 : 0 < List.commonPrefixLength (invRev x.toWord) y.toWord) : False := by
  obtain ⟨ℓ, hℓy, hℓx⟩ := singleton_prefix_of_commonPrefixLength_pos hp4
  obtain ⟨ℓ', hℓ'x, hℓ'y⟩ := singleton_prefix_of_commonPrefixLength_pos hp1
  have hℓ_eq : ℓ = ℓ' := by
    obtain ⟨u, hu⟩ := hℓy
    obtain ⟨v, hv⟩ := hℓ'y
    rw [← hu] at hv
    injection hv with heq
    exact heq.symm
  subst hℓ_eq
  have hx_lt := norm_conj_inv_singleton_lt hℓx hℓ'x
  have hy_le := norm_conj_inv_singleton_le hℓy
  have hmin := h.2 ((mk [ℓ])⁻¹ * x * mk [ℓ]) ((mk [ℓ])⁻¹ * y * mk [ℓ])
    (h.1.trans <| isConj_iff.mpr ⟨(mk [ℓ])⁻¹, by simp only [commutatorElement_def]; group⟩)
  omega

private lemma exists_wicks_of_p1_p3_zero [DecidableEq α] {x y : _root_.FreeGroup α}
    (hcomm : ⁅x, y⁆ ≠ 1)
    (hp1 : List.commonPrefixLength (invRev x.toWord) y.toWord = 0)
    (hp3 : List.commonPrefixLength x.toWord (invRev y.toWord) = 0)
    (hp2_x : 2 * List.commonPrefixLength (invRev y.toWord) (invRev x.toWord) ≤ x.toWord.length)
    (hp2_y : 2 * List.commonPrefixLength (invRev y.toWord) (invRev x.toWord) ≤ y.toWord.length)
    (hp4_x : 2 * List.commonPrefixLength y.toWord x.toWord ≤ x.toWord.length)
    (hp4_y : 2 * List.commonPrefixLength y.toWord x.toWord ≤ y.toWord.length) :
    ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧ IsConj ⁅x, y⁆ (mk ω) := by
  -- Step 1: Decompose `x.toWord = D ++ A ++ E` and `y.toWord = D ++ B ++ E` around shared ends.
  have hX_pos : 0 < x.toWord.length := List.length_pos_iff.mpr fun h0 ↦
    hcomm (by rw [toWord_eq_nil_iff.mp h0, commutatorElement_one_left])
  have hY_pos : 0 < y.toWord.length := List.length_pos_iff.mpr fun h0 ↦
    hcomm (by rw [toWord_eq_nil_iff.mp h0, commutatorElement_one_right])
  let p2 := List.commonPrefixLength (invRev y.toWord) (invRev x.toWord)
  let p4 := List.commonPrefixLength y.toWord x.toWord
  have hp2_x' : 2 * p2 ≤ x.toWord.length := hp2_x
  have hp2_y' : 2 * p2 ≤ y.toWord.length := hp2_y
  have hp4_x' : 2 * p4 ≤ x.toWord.length := hp4_x
  have hp4_y' : 2 * p4 ≤ y.toWord.length := hp4_y
  let D := x.toWord.take p4
  let E := invRev ((invRev x.toWord).take p2)
  let A := (x.toWord.drop p4).take (x.toWord.length - p4 - p2)
  let B := (y.toWord.drop p4).take (y.toWord.length - p4 - p2)
  have hD_len : D.length = p4 := List.length_take_of_le (by omega)
  have hE_len : E.length = p2 := by
    simp only [E, invRev_length]
    exact List.length_take_of_le (by rw [invRev_length]; omega : p2 ≤ (invRev x.toWord).length)
  have hA_len : A.length = x.toWord.length - p4 - p2 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hB_len : B.length = y.toWord.length - p4 - p2 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have drop_invRev : ∀ L : List (α × Bool), L.drop (L.length - p2) = invRev ((invRev L).take p2) :=
    fun L ↦ by
      rw [← invRev_invRev (L₁ := L.drop (L.length - p2))]
      congr 1
      simp [invRev, List.take_reverse, List.map_drop]
  have hE_Y : invRev ((invRev y.toWord).take p2) = E :=
    congrArg invRev (List.take_commonPrefixLength_eq (invRev y.toWord) (invRev x.toWord))
  have hAE : A ++ E = x.toWord.drop p4 := by
    rw [show E = (x.toWord.drop p4).drop (x.toWord.length - p4 - p2) by
      rw [List.drop_drop, show p4 + (x.toWord.length - p4 - p2) = x.toWord.length - p2 by omega,
        drop_invRev]]
    exact List.take_append_drop _ _
  have hBE : B ++ E = y.toWord.drop p4 := by
    rw [← hE_Y, show invRev ((invRev y.toWord).take p2) =
        (y.toWord.drop p4).drop (y.toWord.length - p4 - p2) by
      rw [List.drop_drop, show p4 + (y.toWord.length - p4 - p2) = y.toWord.length - p2 by omega,
        drop_invRev]]
    exact List.take_append_drop _ _
  have hD_Y : y.toWord.take p4 = D := List.take_commonPrefixLength_eq y.toWord x.toWord
  have hX_decomp : x.toWord = D ++ A ++ E := by
    rw [List.append_assoc, hAE]
    exact (List.take_append_drop p4 x.toWord).symm
  have hY_decomp : y.toWord = D ++ B ++ E := by
    rw [List.append_assoc, hBE, ← hD_Y]
    exact (List.take_append_drop p4 y.toWord).symm
  -- Step 2: Partition `wicksWord A (E ++ D) B` into four nonempty reduced blocks `U₁ U₂ U₃ U₄`.
  have hX_red : IsReduced x.toWord := isReduced_toWord
  have hY_red : IsReduced y.toWord := isReduced_toWord
  let U₁ := A ++ E
  let U₂ := D ++ B
  let U₃ := invRev A ++ invRev D
  let U₄ := invRev E ++ invRev B
  have hU₁_red : IsReduced U₁ := hX_red.infix ⟨D, [], by simp [U₁, hX_decomp, List.append_assoc]⟩
  have hU₂_red : IsReduced U₂ := hY_red.infix ⟨[], E, by simp [U₂, hY_decomp]⟩
  have hU₃_red : IsReduced U₃ := by
    rw [show U₃ = invRev (D ++ A) by simp [U₃], isReduced_invRev]
    exact hX_red.infix ⟨[], E, by simp [hX_decomp]⟩
  have hU₄_red : IsReduced U₄ := by
    rw [show U₄ = invRev (B ++ E) by simp [U₄], isReduced_invRev]
    exact hY_red.infix ⟨D, [], by simp [hY_decomp, List.append_assoc]⟩
  have hU₁_ne : U₁ ≠ [] := by
    rw [← List.length_pos_iff, show U₁.length = A.length + E.length from List.length_append]
    omega
  have hU₂_ne : U₂ ≠ [] := by
    rw [← List.length_pos_iff, show U₂.length = D.length + B.length from List.length_append]
    omega
  have hU₃_ne : U₃ ≠ [] := by
    rw [← List.length_pos_iff, show U₃.length = A.length + D.length by simp [U₃]]
    omega
  have hU₄_ne : U₄ ≠ [] := by
    rw [← List.length_pos_iff, show U₄.length = E.length + B.length by simp [U₄]]
    omega
  -- Step 3: Verify no cancellation occurs across any of the four cyclic block boundaries.
  have hj12 : ∀ a ∈ U₁.getLast?, ∀ b ∈ U₂.head?, a.1 = b.1 → a.2 = b.2 :=
    (List.isChain_append.mp ((List.isChain_append.mpr ⟨hX_red, hY_red,
      commonPrefixLength_invRev_eq_zero_iff.mp hp1⟩).infix ⟨D, E, by
        simp [U₁, U₂, hX_decomp, hY_decomp, List.append_assoc]⟩)).2.2
  have hj23 : ∀ a ∈ U₂.getLast?, ∀ b ∈ U₃.head?, a.1 = b.1 → a.2 = b.2 := by
    apply commonPrefixLength_invRev_eq_zero_iff.mp
    rw [show invRev U₂ = (invRev y.toWord).drop p2 by
        rw [show invRev y.toWord = invRev E ++ (invRev B ++ invRev D) by
          simp [hY_decomp, List.append_assoc], List.drop_left' (by simp [hE_len]),
          show invRev U₂ = invRev B ++ invRev D by simp [U₂]],
      show U₃ = (invRev x.toWord).drop p2 by
        rw [show invRev x.toWord = invRev E ++ U₃ by simp [U₃, hX_decomp, List.append_assoc],
          List.drop_left' (by simp [hE_len])]]
    exact commonPrefixLength_drop_eq_zero (invRev y.toWord) (invRev x.toWord)
  have hj34 : ∀ a ∈ U₃.getLast?, ∀ b ∈ U₄.head?, a.1 = b.1 → a.2 = b.2 :=
    (List.isChain_append.mp ((List.isChain_append.mpr ⟨hX_red.invRev, hY_red.invRev,
      commonPrefixLength_invRev_eq_zero_iff.mp (by simpa using hp3)⟩).infix
        ⟨invRev E, invRev D, by simp [U₃, U₄, hX_decomp, hY_decomp, List.append_assoc]⟩)).2.2
  have hj41 : ∀ a ∈ U₄.getLast?, ∀ b ∈ U₁.head?, a.1 = b.1 → a.2 = b.2 := by
    apply commonPrefixLength_invRev_eq_zero_iff.mp
    rw [show invRev U₄ = B ++ E by simp [U₄], hBE, show U₁ = x.toWord.drop p4 from hAE]
    exact commonPrefixLength_drop_eq_zero y.toWord x.toWord
  -- Step 4: Conclude cyclic reducedness and conjugacy to `⁅x, y⁆`.
  have hω_cyc : IsCyclicallyReduced (wicksWord A (E ++ D) B) := by
    rw [show wicksWord A (E ++ D) B = U₁ ++ U₂ ++ U₃ ++ U₄ by
      simp [wicksWord, U₁, U₂, U₃, U₄, List.append_assoc]]
    exact isCyclicallyReduced_four_blocks hU₁_red hU₂_red hU₃_red hU₄_red
      hU₁_ne hU₂_ne hU₃_ne hU₄_ne hj12 hj23 hj34 hj41
  refine ⟨wicksWord A (E ++ D) B, ⟨hω_cyc, A, E ++ D, B, rfl⟩, IsConj.symm <|
    isConj_iff.mpr ⟨mk D, ?_⟩⟩
  rw [show x = mk (D ++ A ++ E) by rw [← hX_decomp, mk_toWord],
    show y = mk (D ++ B ++ E) by rw [← hY_decomp, mk_toWord]]
  simp only [wicksWord, commutatorElement_def, ← mul_mk, ← inv_mk]
  group

private lemma exists_wicks_of_isMinNormConjComm [DecidableEq α] {g x y : _root_.FreeGroup α}
    (hg : g ≠ 1) (h : IsMinNormConjComm g x y) :
    ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧
      (reduceCyclically g.toWord).IsRotated ω := by
  have hfor_pair : ∀ u v : _root_.FreeGroup α, IsMinNormConjComm g u v →
      List.commonPrefixLength (invRev u.toWord) v.toWord = 0 →
      List.commonPrefixLength u.toWord (invRev v.toWord) = 0 →
      ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧
        (reduceCyclically g.toWord).IsRotated ω := fun u v huv hp1 hp3 ↦ by
    have hcomm_ne : ⁅u, v⁆ ≠ 1 := fun h1 ↦ by
      obtain ⟨c, hc⟩ := isConj_iff.mp huv.1.symm
      rw [h1, mul_one, mul_inv_cancel] at hc
      exact hg hc.symm
    obtain ⟨ω, hω, hconj⟩ := exists_wicks_of_p1_p3_zero hcomm_ne hp1 hp3
      (by have h1 := huv.tau.two_mul_p3_le; rwa [toWord_inv] at h1)
      (by have h1 := huv.tau.tau.tau.two_mul_p1_le; rwa [inv_inv, toWord_inv] at h1)
      (by have h1 := huv.tau.tau.tau.two_mul_p3_le
          rwa [inv_inv, toWord_inv, invRev_invRev, invRev_length] at h1)
      (by have h1 := huv.tau.two_mul_p1_le; rwa [toWord_inv, invRev_invRev, invRev_length] at h1)
    have hg_ω : IsConj (mk (reduceCyclically g.toWord)) (mk ω) :=
      (mk_toWord (x := g) ▸ isConj_mk_reduceCyclically g.toWord).symm.trans (huv.1.trans hconj)
    exact ⟨ω, hω, (isConj_mk_iff_isRotated (reduceCyclically.isCyclicallyReduced isReduced_toWord)
      hω.isCyclicallyReduced).mp hg_ω⟩
  by_cases hp1 : List.commonPrefixLength (invRev x.toWord) y.toWord = 0
  · by_cases hp3 : List.commonPrefixLength x.toWord (invRev y.toWord) = 0
    · exact hfor_pair x y h hp1 hp3
    · have hp3_pos := Nat.pos_of_ne_zero hp3
      have hp4_zero : List.commonPrefixLength y.toWord x.toWord = 0 := by
        by_contra hp4
        exact h.tau.not_p4_pos_and_p1_pos (by rw [toWord_inv]; exact hp3_pos)
          (by rw [toWord_inv, invRev_invRev]; exact Nat.pos_of_ne_zero hp4)
      have hp2_zero : List.commonPrefixLength (invRev y.toWord) (invRev x.toWord) = 0 := by
        by_contra hp2
        exact h.tau.tau.not_p4_pos_and_p1_pos
          (by rw [toWord_inv, toWord_inv]; exact Nat.pos_of_ne_zero hp2)
          (by rw [toWord_inv, toWord_inv, invRev_invRev]; exact hp3_pos)
      exact hfor_pair y⁻¹ x h.tau (by rw [toWord_inv, invRev_invRev]; exact hp4_zero)
        (by rw [toWord_inv]; exact hp2_zero)
  · have hp1_pos := Nat.pos_of_ne_zero hp1
    have hp4_zero : List.commonPrefixLength y.toWord x.toWord = 0 := by
      by_contra hp4
      exact h.not_p4_pos_and_p1_pos (Nat.pos_of_ne_zero hp4) hp1_pos
    have hp2_zero : List.commonPrefixLength (invRev y.toWord) (invRev x.toWord) = 0 := by
      by_contra hp2
      exact h.tau.tau.tau.not_p4_pos_and_p1_pos (by rw [inv_inv, toWord_inv]; exact hp1_pos)
        (by rw [inv_inv, toWord_inv]; exact Nat.pos_of_ne_zero hp2)
    exact hfor_pair y⁻¹ x h.tau (by rw [toWord_inv, invRev_invRev]; exact hp4_zero)
      (by rw [toWord_inv]; exact hp2_zero)

private lemma exists_wicks_of_isConj_commutator [DecidableEq α] {g : _root_.FreeGroup α}
    (hconj : ∃ x y : _root_.FreeGroup α, IsConj g ⁅x, y⁆) :
    ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧
      (reduceCyclically g.toWord).IsRotated ω := by
  obtain ⟨x₀, y₀, hconj₀⟩ := hconj
  by_cases hg : g = 1
  · subst hg
    exact ⟨[], isCyclicallyReducedWicksForm_nil, by simp [toWord_one]⟩
  · let S : Set (_root_.FreeGroup α × _root_.FreeGroup α) := { p | IsConj g ⁅p.1, p.2⁆ }
    have hS : S.Nonempty := ⟨(x₀, y₀), hconj₀⟩
    let wf := (measure fun q : _root_.FreeGroup α × _root_.FreeGroup α ↦ norm q.1 + norm q.2).wf
    exact exists_wicks_of_isMinNormConjComm hg
      ⟨wf.min_mem S hS, fun x' y' h' ↦ Nat.not_lt.mp (wf.not_lt_min S (x := (x', y')) h')⟩

/-- An element of `FreeGroup α` is a commutator if and only if it is conjugate to a commutator. -/
theorem exists_commutatorElement_eq_iff_isConj {g : _root_.FreeGroup α} :
    (∃ x y : _root_.FreeGroup α, ⁅x, y⁆ = g) ↔ ∃ x y : _root_.FreeGroup α, IsConj g ⁅x, y⁆ :=
  ⟨fun ⟨x, y, hxy⟩ ↦ ⟨x, y, hxy ▸ IsConj.refl _⟩, fun ⟨x, y, hconj⟩ ↦
    let ⟨c, hc⟩ := isConj_iff.mp hconj.symm
    ⟨c * x * c⁻¹, c * y * c⁻¹, (conjugate_commutatorElement x y c).symm.trans hc⟩⟩

/-- Conjugacy to a commutator in `FreeGroup α` is equivalent to the cyclically reduced word being a
cyclic rotation of a cyclically reduced Wicks form. -/
theorem isConj_commutatorElement_iff_wicks [DecidableEq α] {g : _root_.FreeGroup α} :
    (∃ x y : _root_.FreeGroup α, IsConj g ⁅x, y⁆) ↔
      ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧
        (reduceCyclically g.toWord).IsRotated ω :=
  ⟨exists_wicks_of_isConj_commutator, fun ⟨_, ⟨_, u, v, w, hω⟩, hrot⟩ ↦
    ⟨mk (u ++ v), mk (w ++ invRev u), mk_wicksWord u v w ▸ hω ▸
      (mk_toWord (x := g) ▸ isConj_mk_reduceCyclically g.toWord).trans
        (isConj_mk_of_isRotated hrot)⟩⟩

/-- **Wicks' Commutator Criterion**: `g : FreeGroup α` is a commutator if and only if its
cyclically reduced word is a cyclic rotation of a cyclically reduced Wicks form. -/
theorem exists_commutatorElement_eq_iff_wicks [DecidableEq α] {g : _root_.FreeGroup α} :
    (∃ x y : _root_.FreeGroup α, ⁅x, y⁆ = g) ↔
      ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧
        (reduceCyclically g.toWord).IsRotated ω :=
  exists_commutatorElement_eq_iff_isConj.trans isConj_commutatorElement_iff_wicks

/-- **Wicks' Commutator Theorem in Free Groups.** For any `g : FreeGroup α`, (1) `g = ⁅x, y⁆`,
(2) `g` is conjugate to `⁅x, y⁆`, and (3) `reduceCyclically g.toWord` rotates a cyclically
reduced Wicks form are equivalent. -/
theorem commutator_tfae [DecidableEq α] (g : _root_.FreeGroup α) :
    List.TFAE
      [∃ x y : _root_.FreeGroup α, ⁅x, y⁆ = g,
       ∃ x y : _root_.FreeGroup α, IsConj g ⁅x, y⁆,
       ∃ ω : List (α × Bool), IsCyclicallyReducedWicksForm ω ∧
         (reduceCyclically g.toWord).IsRotated ω] := by
  tfae_have 1 ↔ 2 := exists_commutatorElement_eq_iff_isConj
  tfae_have 2 ↔ 3 := isConj_commutatorElement_iff_wicks
  tfae_finish

end WicksTheorem

section Schutzenberger

variable {α : Type*}

private lemma getElem?_flatten_replicate {β : Type*} (V : List β) (p k : ℕ)
    (hk : k < p * V.length) : (List.replicate p V).flatten[k]? = V[k % V.length]? := by
  induction p generalizing k with
  | zero => simp at hk
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hkV : k < V.length
    · rw [List.getElem?_append_left hkV, Nat.mod_eq_of_lt hkV]
    · push Not at hkV
      rw [List.getElem?_append_right hkV,
        ih (k - V.length) (by rw [Nat.add_mul, one_mul] at hk; omega), Nat.mod_eq_sub_mod hkV]

private lemma replicate_flatten_rotate {β : Type*} (U : List β) (p n : ℕ) :
    ((List.replicate p U).flatten).rotate n = (List.replicate p (U.rotate n)).flatten := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  by_cases hU : U = []
  · subst hU
    simp
  have hL : 0 < U.length := List.length_pos_iff.mpr hU
  apply List.ext_getElem?
  intro i
  have hlen : ((List.replicate p U).flatten).length = p * U.length := by
    simp [List.length_flatten, List.map_replicate]
  have hlen' : ((List.replicate p (U.rotate n)).flatten).length = p * U.length := by
    simp [List.length_flatten, List.map_replicate]
  by_cases hi : i < p * U.length
  · have hrot_len : (U.rotate n).length = U.length := List.length_rotate U n
    rw [List.getElem?_rotate (by simpa [hlen] using hi), hlen,
      getElem?_flatten_replicate U p ((i + n) % (p * U.length))
        (Nat.mod_lt _ (Nat.mul_pos hp hL)),
      getElem?_flatten_replicate (U.rotate n) p i (by simpa [hrot_len] using hi),
      List.getElem?_rotate (by rw [hrot_len]; exact Nat.mod_lt _ hL)]
    congr 1
    rw [Nat.mod_mul_left_mod, hrot_len, Nat.mod_add_mod]
  · push Not at hi
    rw [List.getElem?_eq_none (by simpa [hlen] using hi),
      List.getElem?_eq_none (by simpa [hlen'] using hi)]

private lemma not_inv_step_of_isCyclicallyReduced
    {U : List (α × Bool)} (hU : IsCyclicallyReduced U) (hL : 0 < U.length)
    (i j : ℕ) (hi : i < U.length) (hj : j < U.length) (hstep : (i + 1) % U.length = j)
    (x y : α × Bool) (hx : U[i]? = some x) (hy : U[j]? = some y) : x ≠ (y.1, !y.2) := by
  rintro rfl
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hy
  by_cases hi1 : i + 1 < U.length
  · rw [Nat.mod_eq_of_lt hi1] at hstep
    subst hstep
    have hchain := List.isChain_iff_getElem.mp hU.1 i hi1
    rw [hx, hy] at hchain
    have hb := hchain rfl
    rcases y with ⟨a, b⟩
    cases b <;> simp at hb
  · rw [show i + 1 = U.length by omega, Nat.mod_self] at hstep
    subst hstep
    have hcyc := hU.2 (y.1, !y.2)
      (Option.mem_def.mpr <| by rw [List.getLast?_eq_getElem?, show U.length - 1 = i by omega,
        List.getElem?_eq_getElem hi, hx])
      y (Option.mem_def.mpr <| by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL, hy]) rfl
    rcases y with ⟨a, b⟩
    cases b <;> simp at hcyc

private lemma not_inv_adjacent_mod_of_isCyclicallyReduced
    {U : List (α × Bool)} (hU : IsCyclicallyReduced U) (hL : 0 < U.length) (p q : ℕ)
    (hadj : p % U.length = q % U.length ∨ (p + 1) % U.length = q % U.length ∨
      (q + 1) % U.length = p % U.length)
    (x y : α × Bool) (hx : U[p % U.length]? = some x) (hy : U[q % U.length]? = some y) :
    x ≠ (y.1, !y.2) := by
  rcases hadj with h0 | h1 | h2
  · rw [h0, hy] at hx
    injection hx with hxy
    subst hxy
    rcases y with ⟨a, b⟩
    cases b <;> simp
  · exact not_inv_step_of_isCyclicallyReduced hU hL (p % U.length) (q % U.length)
      (Nat.mod_lt _ hL) (Nat.mod_lt _ hL)
      (by rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) x y hx hy
  · exact fun hxy ↦ not_inv_step_of_isCyclicallyReduced hU hL (q % U.length) (p % U.length)
      (Nat.mod_lt _ hL) (Nat.mod_lt _ hL)
      (by rw [← h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) y x hy hx
      (by subst hxy; rcases y with ⟨a, b⟩; simp)

private lemma wicksWord_ne_replicate_flatten
    {U A B C : List (α × Bool)} {p : ℕ} (hp : 2 ≤ p)
    (hU : IsCyclicallyReduced U) (hL : 0 < U.length)
    (hmax : B.length ≤ A.length ∧ C.length ≤ A.length)
    (heq : (List.replicate p U).flatten = wicksWord A B C) : False := by
  -- Step 1: Relate half-length `h = a + b + c` to `p * U.length` and match `A` with `invRev A`.
  let a := A.length
  let b := B.length
  let c := C.length
  let h := a + b + c
  have hlen : p * U.length = 2 * h := by
    simpa [List.length_flatten, List.map_replicate, length_wicksWord, a, b, c, h] using
      congrArg List.length heq
  have hh_pos : 0 < h := by
    have : 0 < p * U.length := Nat.mul_pos (by omega) hL
    omega
  have ha3 : h ≤ 3 * a := by omega
  have hletter : ∀ i : ℕ, i < a → ∃ x y : α × Bool, U[i % U.length]? = some x ∧
      U[(h + a - 1 - i) % U.length]? = some y ∧ x = (y.1, !y.2) := fun i hi ↦ by
    have h_lhs1 := getElem?_flatten_replicate U p i (by omega)
    have h_lhs2 := getElem?_flatten_replicate U p (h + a - 1 - i) (by omega)
    have h_rhs1 : (wicksWord A B C)[i]? = A[i]? := by
      simp only [wicksWord, List.append_assoc]
      exact List.getElem?_append_left hi
    have h_rhs2 : (wicksWord A B C)[h + a - 1 - i]? = (invRev A)[a - 1 - i]? := by
      rw [show wicksWord A B C = (A ++ B ++ C) ++ (invRev A ++ invRev B ++ invRev C) by
          simp [wicksWord, List.append_assoc],
        List.getElem?_append_right (by
          simp only [List.length_append, a, b, c, h, Nat.add_assoc]
          omega),
        show (A ++ B ++ C).length = h by simp [a, b, c, h, Nat.add_assoc],
        show h + a - 1 - i - h = a - 1 - i by omega, List.append_assoc,
        List.getElem?_append_left
          (by rw [invRev_length]; dsimp only [a]; omega)]
    have h_invA : (invRev A)[a - 1 - i]? = (A[i]?).map (fun z ↦ (z.1, !z.2)) := by
      simp only [invRev]
      rw [List.getElem?_reverse (by rw [List.length_map]; dsimp only [a]; omega)]
      simp [show A.length - 1 - (a - 1 - i) = i by omega]
    obtain ⟨y, hy⟩ : ∃ y, U[(h + a - 1 - i) % U.length]? = some y :=
      ⟨U[(h + a - 1 - i) % U.length]'(Nat.mod_lt _ hL), List.getElem?_eq_getElem _⟩
    obtain ⟨x, hx⟩ : ∃ x, A[i]? = some x := ⟨A[i]'hi, List.getElem?_eq_getElem hi⟩
    have hyA : some y = some (x.1, !x.2) := by
      rw [← hy, ← h_lhs2, heq, h_rhs2, h_invA, hx, Option.map_some]
    injection hyA with hy_eq
    exact ⟨x, y, by rw [← h_lhs1, heq, h_rhs1, hx], hy,
      by rw [hy_eq]; rcases x with ⟨_, _⟩; simp⟩
  -- Step 2: Case-split on the parity of `p` to exhibit cyclically adjacent cancelling positions.
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have hh_eq : h = k * U.length := by
      have hmul : 2 * (k * U.length) = 2 * h := by
        rw [← Nat.mul_assoc]
        exact hlen
      omega
    let i := (a - 1) / 2
    obtain ⟨x, y, hx, hy, hxy⟩ := hletter i (by omega)
    have hadj : i % U.length = (h + a - 1 - i) % U.length ∨
        (i + 1) % U.length = (h + a - 1 - i) % U.length ∨
        (h + a - 1 - i + 1) % U.length = i % U.length := by
      rcases Nat.even_or_odd' (a - 1) with ⟨m, hm | hm⟩
      · left
        rw [show h + a - 1 - i = U.length * k + m by rw [Nat.mul_comm U.length k]; omega,
          show i = m by omega, Nat.mul_add_mod]
      · right; left
        rw [show h + a - 1 - i = U.length * k + (m + 1) by
          rw [Nat.mul_comm U.length k]; omega, show i = m by omega, Nat.mul_add_mod]
    exact not_inv_adjacent_mod_of_isCyclicallyReduced hU hL i (h + a - 1 - i) hadj x y hx hy hxy
  · obtain ⟨M, hM⟩ : ∃ M, U.length = 2 * M := by
      rcases Nat.even_or_odd' U.length with ⟨M, hM | hM⟩
      · exact ⟨M, hM⟩
      · exfalso
        have hodd : ((2 * k + 1) * (2 * M + 1)) % 2 = 1 := by
          have : (2 * k + 1) * (2 * M + 1) = 2 * (2 * k * M + k + M) + 1 := by ring
          omega
        rw [← hM, hlen] at hodd
        omega
    have hh_eq : h = (2 * k + 1) * M := by
      have hmul : 2 * ((2 * k + 1) * M) = 2 * h := by
        rw [← hlen, hM]
        ring
      omega
    have ha_ge_M : M ≤ a := by
      have h3M : 3 * M ≤ (2 * k + 1) * M := Nat.mul_le_mul_right M (by omega)
      omega
    let r := a - M
    let i := r / 2
    obtain ⟨x, y, hx, hy, hxy⟩ := hletter i (by omega)
    have hsum_eq : h + a = U.length * (k + 1) + r := by
      rw [hh_eq, hM, show a = M + r by omega]
      ring
    have hadj : i % U.length = (h + a - 1 - i) % U.length ∨
        (i + 1) % U.length = (h + a - 1 - i) % U.length ∨
        (h + a - 1 - i + 1) % U.length = i % U.length := by
      rcases Nat.even_or_odd' r with ⟨m, hm | hm⟩
      · right; right
        have hpos_kl : 1 ≤ U.length * (k + 1) := Nat.mul_pos hL (by omega)
        rw [show h + a - 1 - i + 1 = U.length * (k + 1) + m by omega,
          show i = m by omega, Nat.mul_add_mod]
      · left
        rw [show h + a - 1 - i = U.length * (k + 1) + m by omega,
          show i = m by omega, Nat.mul_add_mod]
    exact not_inv_adjacent_mod_of_isCyclicallyReduced hU hL i (h + a - 1 - i) hadj x y hx hy hxy

private lemma exists_max_first_wicks_rot (A B C : List (α × Bool)) :
    ∃ A' B' C' : List (α × Bool), (wicksWord A B C).IsRotated (wicksWord A' B' C') ∧
      B'.length ≤ A'.length ∧ C'.length ≤ A'.length := by
  have hrot2 := (isRotated_wicksWord_perm A B C).trans (isRotated_wicksWord_perm B C (invRev A))
  by_cases hAB : B.length ≤ A.length
  · by_cases hAC : C.length ≤ A.length
    · exact ⟨A, B, C, List.IsRotated.refl _, hAB, hAC⟩
    · exact ⟨C, invRev A, invRev B, hrot2,
        by rw [invRev_length]; omega, by rw [invRev_length]; omega⟩
  · by_cases hBC : C.length ≤ B.length
    · exact ⟨B, C, invRev A, isRotated_wicksWord_perm A B C, hBC,
        by rw [invRev_length]; omega⟩
    · exact ⟨C, invRev A, invRev B, hrot2,
        by rw [invRev_length]; omega, by rw [invRev_length]; omega⟩

private lemma reduceCyclically_eq_of_isCyclicallyReduced [DecidableEq α]
    {L : List (α × Bool)} (hL : IsCyclicallyReduced L) :
    reduceCyclically L = L := by
  rcases L with _ | ⟨a, t⟩
  · simp
  rcases List.eq_nil_or_concat' t with rfl | ⟨m, b, rfl⟩
  · simp
  rw [reduceCyclically.cons_append]
  rw [← List.cons_append, isCyclicallyReduced_cons_append_iff] at hL
  have hcond : ¬(b.1 = a.1 ∧ (!b.2) = a.2) := fun ⟨h1, h2⟩ ↦ by
    have hb := hL.2 h1
    rw [← h2] at hb
    cases b.2 <;> simp at hb
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]
  exact List.cons_append

/-- **Schützenberger's Commutator-Power Theorem (`ℕ` exponent).** In `FreeGroup α`, if
`⁅x, y⁆ = z ^ p` with `2 ≤ p`, then `z = 1`. -/
theorem eq_one_of_commutatorElement_eq_pow {x y z : _root_.FreeGroup α} {p : ℕ}
    (hp : 2 ≤ p) (h : ⁅x, y⁆ = z ^ p) : z = 1 := by
  classical
  by_contra hz
  let U := reduceCyclically z.toWord
  have hU_cyc : IsCyclicallyReduced U := reduceCyclically.isCyclicallyReduced isReduced_toWord
  have hU_pos : 0 < U.length := length_reduceCyclically_toWord_pos_iff.mpr hz
  have hpow_conj : IsConj (mk (List.replicate p U).flatten) ⁅x, y⁆ := by
    rw [← pow_mk (L := U) p, h]
    exact (mk_toWord (x := z) ▸ isConj_mk_reduceCyclically z.toWord).symm.pow p
  obtain ⟨ω, ⟨-, A, B, C, rfl⟩, hrot1⟩ :=
    isConj_commutatorElement_iff_wicks.mp ⟨x, y, hpow_conj⟩
  have hrep_cyc : IsCyclicallyReduced (List.replicate p U).flatten := hU_cyc.flatten_replicate p
  have hred_eq : reduceCyclically (mk (List.replicate p U).flatten).toWord =
      (List.replicate p U).flatten := by
    rw [toWord_mk, hrep_cyc.isReduced.reduce_eq,
      reduceCyclically_eq_of_isCyclicallyReduced hrep_cyc]
  rw [hred_eq] at hrot1
  obtain ⟨A', B', C', hrot2, hBA', hCA'⟩ := exists_max_first_wicks_rot A B C
  obtain ⟨n, hn⟩ := hrot1.trans hrot2
  rw [replicate_flatten_rotate] at hn
  exact wicksWord_ne_replicate_flatten hp (hU_cyc.rotate n)
    (by simpa using hU_pos) ⟨hBA', hCA'⟩ hn

/-- **Schützenberger's Commutator-Power Theorem (`ℤ` exponent in `FreeGroup α`).** If
`⁅x, y⁆ = z ^ p` in `FreeGroup α` with `2 ≤ p.natAbs`, then `z = 1`. -/
theorem eq_one_of_commutatorElement_eq_zpow {x y z : _root_.FreeGroup α} {p : ℤ}
    (hp : 2 ≤ p.natAbs) (h : ⁅x, y⁆ = z ^ p) : z = 1 := by
  rcases Int.natAbs_eq p with hp_eq | hp_eq
  · rw [hp_eq, zpow_natCast] at h
    exact eq_one_of_commutatorElement_eq_pow hp h
  · rw [hp_eq, zpow_neg, zpow_natCast, ← inv_pow] at h
    exact inv_eq_one.mp (eq_one_of_commutatorElement_eq_pow hp h)

end Schutzenberger

-- Sharpness check: `2 ≤ p` is necessary since `⁅of 0, of 1⁆ = z ^ 1` has `z ≠ 1` in
-- `FreeGroup (Fin 2)`.
example : ∃ x y z : _root_.FreeGroup (Fin 2), z ≠ 1 ∧ ⁅x, y⁆ = z ^ (1 : ℕ) := by
  refine ⟨of 0, of 1, ⁅of 0, of 1⁆, fun h ↦ ?_, (pow_one _).symm⟩
  have hw := isCyclicallyReducedWicksForm_commutator_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have hmk : mk (wicksWord [((0 : Fin 2), true)] [] [((1 : Fin 2), true)]) =
      ⁅of (0 : Fin 2), of (1 : Fin 2)⁆ := by
    simp only [mk_wicksWord, List.append_nil, commutatorElement_def, ← mul_mk, ← inv_mk, of]
    group
  have hnil := congrArg toWord (hmk.trans h)
  rw [toWord_mk, hw.isCyclicallyReduced.isReduced.reduce_eq, toWord_one] at hnil
  simp [wicksWord] at hnil

end FreeGroup

namespace IsFreeGroup

section Schutzenberger

variable {F : Type*} [Group F] [IsFreeGroup F]

/-- **Schützenberger's Commutator-Power Theorem (`ℕ` exponent in any free group).** If
`⁅x, y⁆ = z ^ p` with `2 ≤ p`, then `z = 1`. -/
theorem eq_one_of_commutatorElement_eq_pow {x y z : F} {p : ℕ}
    (hp : 2 ≤ p) (h : ⁅x, y⁆ = z ^ p) : z = 1 := by
  let e := (_root_.IsFreeGroup.basis F).repr
  have he : ⁅e x, e y⁆ = e z ^ p := by rw [← map_commutatorElement, h, map_pow]
  exact e.injective
    ((PaperLib.FreeGroup.eq_one_of_commutatorElement_eq_pow hp he).trans e.map_one.symm)

/-- **Schützenberger's Commutator-Power Theorem (`ℤ` exponent in any free group).** If
`⁅x, y⁆ = z ^ p` in a free group `F` with `2 ≤ p.natAbs`, then `z = 1`. -/
theorem eq_one_of_commutatorElement_eq_zpow {x y z : F} {p : ℤ}
    (hp : 2 ≤ p.natAbs) (h : ⁅x, y⁆ = z ^ p) : z = 1 := by
  let e := (_root_.IsFreeGroup.basis F).repr
  have he : ⁅e x, e y⁆ = e z ^ p := by rw [← map_commutatorElement, h, map_zpow]
  exact e.injective
    ((PaperLib.FreeGroup.eq_one_of_commutatorElement_eq_zpow hp he).trans e.map_one.symm)

/-- In any free group `F`, if `⁅x, y⁆ = z ^ p` with `2 ≤ p.natAbs`, then `x` and `y` commute. -/
theorem commute_of_commutatorElement_eq_zpow {x y z : F} {p : ℤ}
    (hp : 2 ≤ p.natAbs) (h : ⁅x, y⁆ = z ^ p) : Commute x y := by
  rw [eq_one_of_commutatorElement_eq_zpow hp h, one_zpow] at h
  exact commutatorElement_eq_one_iff_commute.mp h

end Schutzenberger

end IsFreeGroup

end PaperLib

end
