/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Complement Submodularity and Marginal-Return Decomposition Bounds

This module extends `PaperLib.Optimization.Combinatorial.Submodular` with complement closure
and general two-set marginal-return upper bounds for submodular functions, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Complement closure**: for any submodular function `f : L → K` on a Boolean algebra `L`, the
  complement function `a ↦ f aᶜ` is submodular (`PaperLib.IsSubmodular.compl`), with the
  finite-set specialization `S ↦ f (Finset.univ \ S)` (`PaperLib.IsSubmodular.sdiff_univ`).
* **Marginal-return subset and two-set bounds**: for any submodular function `f : Finset E → K`
  into a preordered abelian group,
  `f B ≤ f A + ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) -`
  `∑ j ∈ A \ B, marginalReturn f j (A.erase j)`
  (`PaperLib.IsSubmodular.le_add_sum_marginalReturn_sub`), along with subset, empty-context, and
  singleton-context specializations.
* **Concrete examples on `Fin 2`**: complement submodularity of `cutFnFinTwo` and violation of
  the empty-context marginal bound for the non-submodular function `cardSqFinTwo`.

## Main results

* `PaperLib.IsSubmodular.compl`, `PaperLib.IsSubmodular.sdiff_univ`: complement closure of
  submodularity.
* `PaperLib.IsSubmodular.le_add_sum_marginalReturn_of_subset`,
  `PaperLib.IsSubmodular.sum_marginalReturn_erase_le_sub`: subset telescoping bounds.
* `PaperLib.IsSubmodular.le_add_sum_marginalReturn_sub`,
  `PaperLib.IsSubmodular.le_add_sum_marginalReturn_sub_union`: two-set marginal-return
  decompositions (intersection-context and union-context forms).
* `PaperLib.IsSubmodular.le_empty_add_sum_marginalReturn`,
  `PaperLib.IsSubmodular.le_singleton_add_sum_marginalReturn_of_mem`,
  `PaperLib.IsSubmodular.le_singleton_add_sum_marginalReturn_of_notMem`: empty-set and singleton
  specializations.
* `PaperLib.Optimization.isSubmodular_sdiff_univ_cutFnFinTwo`,
  `PaperLib.Optimization.not_le_empty_add_sum_marginalReturn_cardSqFinTwo`: concrete `Fin 2`
  examples.

## References

* G. L. Nemhauser, L. A. Wolsey, and M. L. Fisher, *An analysis of approximations for maximizing
  submodular set functions—I*, Mathematical Programming **14** (1978), 265–294,
  `doi:10.1007/bf01588971`.
* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics
  **58**, Elsevier, Amsterdam, 2005, `doi:10.1016/s0167-5060(05)x8001-3`.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics **24**, Springer-Verlag, Berlin, 2003.

## Tags

submodular function, complement, marginal return, diminishing returns, decomposition
-/

public section

namespace PaperLib

namespace IsSubmodular

section Complement

/-- Composing a submodular function on a Boolean algebra with complementation yields a submodular
function. -/
theorem compl {K L : Type*} [AddCommMagma K] [LE K] [BooleanAlgebra L] {f : L → K}
    (hf : TauCeti.IsSubmodular f) : TauCeti.IsSubmodular (fun a ↦ f aᶜ) := by
  rw [TauCeti.isSubmodular_def]
  intro a b
  rw [compl_sup, compl_inf, add_comm (f (aᶜ ⊓ bᶜ))]
  exact hf.apply aᶜ bᶜ

/-- For a submodular function `f : Finset E → K` on a finite ground type `E`, its complement set
function `S ↦ f (Finset.univ \ S)` is submodular. -/
theorem sdiff_univ {K E : Type*} [Fintype E] [DecidableEq E] [AddCommMagma K] [LE K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSubmodular (fun S : Finset E ↦ f (Finset.univ \ S)) := by
  simpa only [Finset.compl_eq_univ_sdiff] using compl hf

end Complement

section MarginalBounds
variable {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]

private lemma le_add_sum_marginalReturn_disjoint {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {S D : Finset E} (hSD : Disjoint S D) :
    f (S ∪ D) ≤ f S + ∑ j ∈ D, marginalReturn f j S := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' heD ih =>
    rw [Finset.disjoint_insert_right] at hSD
    have heSD' : e ∉ S ∪ D' := Finset.notMem_union.mpr ⟨hSD.1, heD⟩
    have hstep := hf.marginalReturn_le_of_subset Finset.subset_union_left heSD'
    rw [Finset.union_insert, ← add_marginalReturn f e (S ∪ D'), Finset.sum_insert heD]
    calc
      f (S ∪ D') + marginalReturn f e (S ∪ D')
          ≤ (f S + ∑ j ∈ D', marginalReturn f j S) + marginalReturn f e S :=
        add_le_add (ih hSD.2) hstep
      _ = f S + (marginalReturn f e S + ∑ j ∈ D', marginalReturn f j S) := by abel

/-- For a submodular function `f : Finset E → K` into a preordered abelian group and `S ⊆ T`,
`f T` is bounded above by `f S` plus the sum of marginal returns over `T \ S` relative to `S`. -/
theorem le_add_sum_marginalReturn_of_subset {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {S T : Finset E} (hST : S ⊆ T) :
    f T ≤ f S + ∑ j ∈ T \ S, marginalReturn f j S := by
  simpa only [Finset.union_sdiff_of_subset hST] using
    le_add_sum_marginalReturn_disjoint hf (S := S) (D := T \ S) Finset.disjoint_sdiff

private lemma sum_marginalReturn_erase_le_sub_of_subset {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) {T D : Finset E} (hDT : D ⊆ T) :
    ∑ j ∈ D, marginalReturn f j (T.erase j) ≤ f T - f (T \ D) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' heD ih =>
    have hD'T : D' ⊆ T := (Finset.subset_insert e D').trans hDT
    have heT : e ∈ T := hDT (Finset.mem_insert_self e D')
    have hsub : T \ insert e D' ⊆ T.erase e := by
      rw [Finset.sdiff_insert]
      exact Finset.erase_subset_erase e Finset.sdiff_subset
    have hstep := hf.marginalReturn_le_of_subset hsub (Finset.notMem_erase e T)
    have hins : insert e (T \ insert e D') = T \ D' := by
      rw [Finset.sdiff_insert, Finset.insert_erase (Finset.mem_sdiff.mpr ⟨heT, heD⟩)]
    have hm : marginalReturn f e (T \ insert e D') = f (T \ D') - f (T \ insert e D') := by
      rw [marginalReturn_def, hins]
    rw [Finset.sum_insert heD]
    calc
      marginalReturn f e (T.erase e) + ∑ j ∈ D', marginalReturn f j (T.erase j)
          ≤ (f (T \ D') - f (T \ insert e D')) + (f T - f (T \ D')) :=
        add_le_add (hstep.trans_eq hm) (ih hD'T)
      _ = f T - f (T \ insert e D') := by abel

/-- For a submodular function `f : Finset E → K` into a preordered abelian group and `S ⊆ T`, the
sum of marginal returns `marginalReturn f j (T.erase j)` over `j ∈ T \ S` is at most
`f T - f S`. -/
theorem sum_marginalReturn_erase_le_sub {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {S T : Finset E} (hST : S ⊆ T) :
    ∑ j ∈ T \ S, marginalReturn f j (T.erase j) ≤ f T - f S := by
  simpa only [Finset.sdiff_sdiff_eq_self hST] using
    sum_marginalReturn_erase_le_sub_of_subset hf (T := T) (D := T \ S) Finset.sdiff_subset

/-- **Two-set marginal-return decomposition**: for any submodular function `f : Finset E → K` into
a preordered abelian group and any `A, B : Finset E`,
`f B ≤ f A + ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) - ∑ j ∈ A \ B, marginalReturn f j (A.erase j)`.
-/
theorem le_add_sum_marginalReturn_sub {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (A B : Finset E) :
    f B ≤ f A + ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) -
      ∑ j ∈ A \ B, marginalReturn f j (A.erase j) := by
  have h1 := le_add_sum_marginalReturn_of_subset hf Finset.inter_subset_right (S := A ∩ B) (T := B)
  have h2 := sum_marginalReturn_erase_le_sub hf Finset.inter_subset_left (S := A ∩ B) (T := A)
  rw [Finset.sdiff_inter_self_right] at h1
  rw [Finset.sdiff_inter_self_left] at h2
  calc
    f B ≤ f (A ∩ B) + ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) := h1
    _ = f A - (f A - f (A ∩ B)) + ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) := by abel
    _ ≤ (f A - ∑ j ∈ A \ B, marginalReturn f j (A.erase j)) +
        ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) :=
      add_le_add (sub_le_sub_left h2 (f A)) le_rfl
    _ = f A + ∑ j ∈ B \ A, marginalReturn f j (A ∩ B) -
        ∑ j ∈ A \ B, marginalReturn f j (A.erase j) := by abel

/-- **Two-set marginal-return decomposition (union-context form)**: for any submodular function
`f : Finset E → K` into a preordered abelian group and any `A, B : Finset E`,
`f B ≤ f A + ∑ j ∈ B \ A, marginalReturn f j A -`
`∑ j ∈ A \ B, marginalReturn f j ((A ∪ B).erase j)`. -/
theorem le_add_sum_marginalReturn_sub_union {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (A B : Finset E) :
    f B ≤ f A + ∑ j ∈ B \ A, marginalReturn f j A -
      ∑ j ∈ A \ B, marginalReturn f j ((A ∪ B).erase j) := by
  have h1 := le_add_sum_marginalReturn_of_subset hf (Finset.subset_union_left : A ⊆ A ∪ B)
  have h2 := sum_marginalReturn_erase_le_sub hf (Finset.subset_union_right : B ⊆ A ∪ B)
  have hBA : (A ∪ B) \ A = B \ A := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hAB : (A ∪ B) \ B = A \ B := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [hBA] at h1
  rw [hAB] at h2
  calc
    f B = f (A ∪ B) - (f (A ∪ B) - f B) := by abel
    _ ≤ f (A ∪ B) - ∑ j ∈ A \ B, marginalReturn f j ((A ∪ B).erase j) :=
      sub_le_sub_left h2 (f (A ∪ B))
    _ ≤ f A + ∑ j ∈ B \ A, marginalReturn f j A -
        ∑ j ∈ A \ B, marginalReturn f j ((A ∪ B).erase j) :=
      sub_le_sub_right h1 (∑ j ∈ A \ B, marginalReturn f j ((A ∪ B).erase j))

/-- Empty-context marginal-return upper bound: for a submodular function `f : Finset E → K` into a
preordered abelian group, `f B ≤ f ∅ + ∑ j ∈ B, marginalReturn f j ∅`. -/
theorem le_empty_add_sum_marginalReturn {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (B : Finset E) :
    f B ≤ f ∅ + ∑ j ∈ B, marginalReturn f j ∅ := by
  simpa only [Finset.sdiff_empty] using
    le_add_sum_marginalReturn_of_subset hf (Finset.empty_subset B)

/-- Singleton-context marginal-return bound when `a ∈ B`. -/
theorem le_singleton_add_sum_marginalReturn_of_mem {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {a : E} {B : Finset E} (ha : a ∈ B) :
    f B ≤ f {a} + ∑ j ∈ B.erase a, marginalReturn f j {a} := by
  simpa only [Finset.sdiff_singleton_eq_erase] using
    le_add_sum_marginalReturn_of_subset hf (Finset.singleton_subset_iff.mpr ha)

/-- Singleton-context marginal-return bound obtained by specializing
`le_add_sum_marginalReturn_sub` to `A = {a}` when `a ∉ B` (algebraically equivalent to
`le_empty_add_sum_marginalReturn`, since `f {a} - marginalReturn f a ∅ = f ∅`). -/
theorem le_singleton_add_sum_marginalReturn_of_notMem {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) {a : E} {B : Finset E} (ha : a ∉ B) :
    f B ≤ f {a} + ∑ j ∈ B, marginalReturn f j ∅ - marginalReturn f a ∅ := by
  have h := le_add_sum_marginalReturn_sub hf {a} B
  have hinter : ({a} : Finset E) ∩ B = ∅ := Finset.singleton_inter_of_notMem ha
  have hsdiff1 : B \ {a} = B := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ha]
  have hsdiff2 : ({a} : Finset E) \ B = {a} :=
    Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_singleton_left.mpr ha)
  simpa only [hinter, hsdiff1, hsdiff2, Finset.sum_singleton, Finset.erase_singleton] using h

end MarginalBounds

end IsSubmodular

/-! ### Concrete `Fin 2` examples -/

namespace Optimization

/-- The complement of `cutFnFinTwo` is submodular on `Finset (Fin 2)`. -/
theorem isSubmodular_sdiff_univ_cutFnFinTwo :
    TauCeti.IsSubmodular (fun S : Finset (Fin 2) ↦ cutFnFinTwo (Finset.univ \ S)) :=
  IsSubmodular.sdiff_univ isSubmodular_cutFnFinTwo

/-- Separation example: the non-submodular function `cardSqFinTwo` violates the empty-context
marginal-return upper bound on `Finset.univ : Finset (Fin 2)` (`4 > 0 + (1 + 1) = 2`). -/
theorem not_le_empty_add_sum_marginalReturn_cardSqFinTwo :
    ¬ (cardSqFinTwo Finset.univ ≤
      cardSqFinTwo ∅ + ∑ j ∈ Finset.univ, marginalReturn cardSqFinTwo j ∅) := by
  decide

end Optimization

end PaperLib
