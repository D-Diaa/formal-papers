/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric-Group Index Permutations Induced by List Permutations

This module establishes the canonical bridge between the inductive list-permutation relation
`List.Perm` and finite symmetric groups `Equiv.Perm (Fin n)` for an arbitrary universe-polymorphic
type `α : Type u`, without requiring decidable equality. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Combinatorics.Permutation.equivPerm_of_list_perm`: any permutation `l₁.Perm l₂`
  induces a length equality `l₁.length = l₂.length` and a permutation
  `π : Equiv.Perm (Fin l₁.length)` satisfying `l₁[(π.symm q).val] = l₂[q.val]` for all
  `q : Fin l₁.length`.
* `PaperLib.Combinatorics.Permutation.equivPerm_of_list_perm_ofFn`: specialization to
  `(List.ofFn f).Perm L` yielding `π : Equiv.Perm (Fin M)` with `f (π.symm q) = L[q.val]`.
* `PaperLib.Combinatorics.Permutation.equivPerm_of_list_perm_getD`: corresponding
  default-padded lookup form `f (π.symm q) = L.getD q.val d`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press (2012), Chapter 1, ISBN 978-1-107-60262-5.

## Tags

list permutation, symmetric group, finite index permutation
-/

namespace PaperLib.Combinatorics.Permutation

universe u

/-- Any list permutation `l₁.Perm l₂` over an arbitrary type `α : Type u` yields an equality of
lengths `hl : l₁.length = l₂.length` and a symmetric-group permutation
`π : Equiv.Perm (Fin l₁.length)` such that
`l₁[(π.symm q).val]'(π.symm q).isLt = l₂[q.val]'(hl ▸ q.isLt)` for every `q : Fin l₁.length`. -/
public theorem equivPerm_of_list_perm {α : Type u} {l₁ l₂ : List α} (hperm : l₁.Perm l₂) :
    ∃ (hl : l₁.length = l₂.length) (π : Equiv.Perm (Fin l₁.length)),
      ∀ q : Fin l₁.length, l₁[(π.symm q).val]'(π.symm q).isLt = l₂[q.val]'(hl ▸ q.isLt) := by
  induction hperm with
  | nil =>
    exact ⟨rfl, 1, fun q ↦ q.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨hl, π', hπ'⟩
    refine ⟨congrArg Nat.succ hl, (Equiv.Perm.decomposeFin.symm (0, π'.symm)).symm, fun q ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) q
    · simp only [Equiv.symm_symm, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.val_zero,
        List.getElem_cons_zero]
    · simp only [Equiv.symm_symm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
        Equiv.coe_refl, id_eq, Fin.val_succ, List.getElem_cons_succ]
      exact hπ' i
  | @swap x y l =>
    refine ⟨rfl, Equiv.swap (0 : Fin (l.length + 2)) 1, fun q ↦ ?_⟩
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) q
    · simp only [Equiv.symm_swap, Equiv.swap_apply_left, Fin.val_one, Fin.val_zero,
        List.getElem_cons_succ, List.getElem_cons_zero]
    · rw [Fin.succ_zero_eq_one]
      simp only [Equiv.symm_swap, Equiv.swap_apply_right, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ]
    · have h0 : i.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
      have h1 : i.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦
        Fin.succ_ne_zero i (Fin.succ_inj.mp h)
      simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.val_succ,
        List.getElem_cons_succ]
  | @trans l₁ l₂ l₃ _ _ ih₁₂ ih₂₃ =>
    rcases ih₁₂ with ⟨hl₁₂, π₁, hπ₁⟩
    rcases ih₂₃ with ⟨hl₂₃, π₂, hπ₂⟩
    let c : Fin l₁.length ≃ Fin l₂.length :=
      { toFun := Fin.cast hl₁₂
        invFun := Fin.cast hl₁₂.symm
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨hl₁₂.trans hl₂₃, π₁.trans (c.trans (π₂.trans c.symm)), fun q ↦ ?_⟩
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
    exact (hπ₁ (c.symm (π₂.symm (c q)))).trans (hπ₂ (c q))

/-- Any list permutation `(List.ofFn f).Perm L` for `f : Fin M → α` is realized by a permutation
`π : Equiv.Perm (Fin M)` satisfying `f (π.symm q) = L[q.val]'_` for all `q : Fin M`. -/
public theorem equivPerm_of_list_perm_ofFn {α : Type u} {M : ℕ} {f : Fin M → α} {L : List α}
    (hperm : (List.ofFn f).Perm L) :
    ∃ π : Equiv.Perm (Fin M), ∀ q : Fin M, f (π.symm q) =
      L[q.val]'(by have := hperm.length_eq; rw [List.length_ofFn] at this; omega) := by
  obtain ⟨_, π₀, hπ₀⟩ := equivPerm_of_list_perm hperm
  let c : Fin M ≃ Fin (List.ofFn f).length :=
    { toFun := Fin.cast List.length_ofFn.symm
      invFun := Fin.cast List.length_ofFn
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨c.trans (π₀.trans c.symm), fun q ↦ ?_⟩
  have h := hπ₀ (c q)
  simp only [List.getElem_ofFn, Equiv.symm_trans_apply, Equiv.symm_symm] at h ⊢
  exact h

/-- Any list permutation `(List.ofFn f).Perm L` for `f : Fin M → α` is realized in default-padded
indexing by a permutation `π : Equiv.Perm (Fin M)` satisfying `f (π.symm q) = L.getD q.val d` for
all `q : Fin M` and any fallback element `d : α`. -/
public theorem equivPerm_of_list_perm_getD {α : Type u} {M : ℕ} {f : Fin M → α} {L : List α}
    (d : α) (hperm : (List.ofFn f).Perm L) :
    ∃ π : Equiv.Perm (Fin M), ∀ q : Fin M, f (π.symm q) = L.getD q.val d := by
  obtain ⟨π, hπ⟩ := equivPerm_of_list_perm_ofFn hperm
  refine ⟨π, fun q ↦ ?_⟩
  have hq : q.val < L.length := by have := hperm.length_eq; rw [List.length_ofFn] at this; omega
  rw [hπ q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]

end PaperLib.Combinatorics.Permutation
