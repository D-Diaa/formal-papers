/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Route Rewiring Operators and Layered Operator Scheduling

Reusable combinatorial infrastructure for vehicle-routing neighborhood operators and layered
variable-neighborhood / large-neighborhood search, proved unconditionally under standard Lean
axioms:

1. **Intra-route list rewiring operators (`PaperLib.Optimization.twoOptMove`,
   `PaperLib.Optimization.swapMove`, `PaperLib.Optimization.relocateMove`)**:
   slice-reversal 2-opt, index swap, and element relocation on arbitrary finite facility routes
   `List α`, proved to preserve the multiset of visited facilities (`List.Perm`) and
   duplicate-freeness (`List.Nodup`).
2. **Inter-route list rewiring operators (`PaperLib.Optimization.onePointMove`,
   `PaperLib.Optimization.twoPointMove`, `PaperLib.Optimization.twoOptStar`,
   `PaperLib.Optimization.crossStringReconnect`)**: single-node transfer, pairwise exchange,
   two-route tail split/swap (direct and reversed), and all four `CrossString` boundary
   reconnection orientations, proved to preserve the combined multiset of visited facilities
   (`(r₁'.1 ++ r₂'.1).Perm (r₁ ++ r₂)`) and joint disjointness/duplicate-freeness.
3. **Layered operator strategy state machine (`PaperLib.Optimization.IterateMode`,
   `PaperLib.Optimization.LNSState`, `PaperLib.Optimization.LNSState.init`,
   `PaperLib.Optimization.LNSState.IsCyclicReady`, `PaperLib.Optimization.lnsStep`,
   `PaperLib.Optimization.lnsRun`)**: an abstract layered local-search / variable neighborhood
   descent (VND) scheduler (specializing to layered large-neighborhood search when instantiated
   with destroy-and-repair operators) with `once`/`repeated` iteration modes, resetting optimality
   flags upon strict improvement and advancing cyclically within the minimal non-optimal layer,
   together with finite-state lexicographic termination when the feasible objective image is
   finite (`PaperLib.Optimization.exists_lnsRun_allOpt_of_finite`,
   `PaperLib.Optimization.exists_lnsRun_allOpt_of_init_of_finite`).

## Main definitions

- `PaperLib.Optimization.twoOptMove`, `PaperLib.Optimization.swapMove`,
  `PaperLib.Optimization.relocateMove`.
- `PaperLib.Optimization.onePointMove`, `PaperLib.Optimization.twoPointMove`,
  `PaperLib.Optimization.twoOptStar`, `PaperLib.Optimization.CrossStringOrientation`,
  `PaperLib.Optimization.crossStringReconnect`.
- `PaperLib.Optimization.IterateMode`, `PaperLib.Optimization.LNSState`,
  `PaperLib.Optimization.LNSState.layerAllOpt`, `PaperLib.Optimization.LNSState.allOpt`,
  `PaperLib.Optimization.nextOpIdx`, `PaperLib.Optimization.LNSState.unverifiedCount`,
  `PaperLib.Optimization.LNSState.nonOptLayers`, `PaperLib.Optimization.lnsStep`,
  `PaperLib.Optimization.lnsRun`, `PaperLib.Optimization.IsSoundLNSOperator`,
  `PaperLib.Optimization.LNSState.IsHonest`, `PaperLib.Optimization.LNSState.init`,
  `PaperLib.Optimization.LNSState.IsCyclicReady`.

## Main results

- `PaperLib.Optimization.twoOptMove_perm`, `PaperLib.Optimization.twoOptMove_nodup`,
  `PaperLib.Optimization.length_twoOptMove`, `PaperLib.Optimization.swapMove_perm`,
  `PaperLib.Optimization.swapMove_nodup`, `PaperLib.Optimization.length_swapMove`,
  `PaperLib.Optimization.relocateMove_perm`, `PaperLib.Optimization.relocateMove_nodup`,
  `PaperLib.Optimization.length_relocateMove`.
- `PaperLib.Optimization.onePointMove_perm`, `PaperLib.Optimization.twoPointMove_perm`,
  `PaperLib.Optimization.twoOptStar_perm`, `PaperLib.Optimization.crossStringReconnect_perm`,
  `PaperLib.Optimization.interRoute_nodup_of_perm`.
- `PaperLib.Optimization.lnsRun_preserves`, `PaperLib.Optimization.lnsStep_eq_self_of_allOpt`,
  `PaperLib.Optimization.exists_lnsRun_allOpt_of_finite`,
  `PaperLib.Optimization.exists_lnsRun_allOpt_of_init_of_finite`.

## References

- G. A. Croes, *A method for solving traveling-salesman problems*, Operations Research **6**
  (1958), no. 6, 791–812, `doi:10.1287/opre.6.6.791`, `Zbl 1414.90303`.
- P. Hansen and N. Mladenović, *Variable neighborhood search: Principles and applications*,
  European Journal of Operational Research **130** (2001), no. 3, 449–467,
  `doi:10.1016/s0377-2217(00)00100-4`, `Zbl 0981.90063`.
- P. Siarry and Z. Michalewicz (eds.), *Advances in Metaheuristics for Hard Optimization*,
  Springer, Berlin, 2007, `doi:10.1007/978-3-540-72960-0`.
- D. L. Applegate, R. E. Bixby, V. Chvátal, and W. J. Cook, *The Traveling Salesman Problem:
  A Computational Study*, Princeton Series in Applied Mathematics, Princeton University Press,
  Princeton, NJ, 2006, `ISBN 978-0-691-12993-8`, `Zbl 1130.90036`.

## Tags

vehicle routing, 2-opt, neighborhood search, layered LNS, termination
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Intra-route list rewiring operators -/

section IntraRoute

/-- Intra-route 2-opt move: reverses the middle slice `[i, j]` of `r` while keeping the prefix
`r.take i` and suffix `r.drop (j + 1)` intact. Returns `r` unchanged unless `i < j < r.length`. -/
@[expose] def twoOptMove {α : Type*} (r : List α) (i j : ℕ) : List α :=
  if i < j ∧ j < r.length then
    r.take i ++ ((r.drop i).take (j + 1 - i)).reverse ++ r.drop (j + 1)
  else r

/-- Definitional formula for `twoOptMove`. -/
theorem twoOptMove_def {α : Type*} (r : List α) (i j : ℕ) :
    twoOptMove r i j =
      if i < j ∧ j < r.length then
        r.take i ++ ((r.drop i).take (j + 1 - i)).reverse ++ r.drop (j + 1)
      else r := rfl

/-- When the index bounds `i < j < r.length` fail, `twoOptMove` leaves `r` unchanged. -/
@[simp] theorem twoOptMove_of_not {α : Type*} (r : List α) {i j : ℕ}
    (h : ¬ (i < j ∧ j < r.length)) : twoOptMove r i j = r := by
  simp [twoOptMove_def, h]

private lemma take_drop_append_drop_of_le {α : Type*} (r : List α) {i j : ℕ} (hij : i ≤ j + 1) :
    r.take i ++ (r.drop i).take (j + 1 - i) ++ r.drop (j + 1) = r := by
  have hdrop : r.drop (j + 1) = (r.drop i).drop (j + 1 - i) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hij]
  rw [List.append_assoc, hdrop, List.take_append_drop, List.take_append_drop]

/-- Intra-route 2-opt preserves the multiset of facilities along the route. -/
theorem twoOptMove_perm {α : Type*} (r : List α) (i j : ℕ) :
    (twoOptMove r i j).Perm r := by
  rw [twoOptMove_def]
  split_ifs with h
  · have hij : i ≤ j + 1 := by omega
    have hperm_rev : ((r.drop i).take (j + 1 - i)).reverse.Perm ((r.drop i).take (j + 1 - i)) :=
      List.reverse_perm _
    have h1 : (r.take i ++ ((r.drop i).take (j + 1 - i)).reverse ++ r.drop (j + 1)).Perm
        (r.take i ++ (r.drop i).take (j + 1 - i) ++ r.drop (j + 1)) :=
      ((List.Perm.refl _).append hperm_rev).append (List.Perm.refl _)
    rwa [take_drop_append_drop_of_le r hij] at h1
  · exact List.Perm.refl r

/-- Intra-route 2-opt preserves duplicate-freeness. -/
theorem twoOptMove_nodup {α : Type*} {r : List α} (hnd : r.Nodup) (i j : ℕ) :
    (twoOptMove r i j).Nodup :=
  (twoOptMove_perm r i j).nodup_iff.mpr hnd

/-- Intra-route 2-opt preserves route length. -/
@[simp] theorem length_twoOptMove {α : Type*} (r : List α) (i j : ℕ) :
    (twoOptMove r i j).length = r.length :=
  (twoOptMove_perm r i j).length_eq

/-- Intra-route swap move: exchanges elements at indices `i` and `j` (for `i, j < r.length`),
using `(r.set i r[j]).set j r[i]` and returning `r` if either index is out of range. -/
@[expose] def swapMove {α : Type*} (r : List α) (i j : ℕ) : List α :=
  if hi : i < r.length then
    if hj : j < r.length then
      (r.set i r[j]).set j r[i]
    else r
  else r

/-- Definitional formula for `swapMove`. -/
theorem swapMove_def {α : Type*} (r : List α) (i j : ℕ) :
    swapMove r i j =
      if hi : i < r.length then
        if hj : j < r.length then
          (r.set i r[j]).set j r[i]
        else r
      else r := rfl

/-- Swapping an index with itself leaves the route unchanged. -/
@[simp] theorem swapMove_self {α : Type*} (r : List α) (i : ℕ) : swapMove r i i = r := by
  rw [swapMove_def]
  split_ifs with hi
  · simp
  · rfl

private lemma list_set_swap_perm {α : Type*} (r : List α) {i j : ℕ}
    (hi : i < r.length) (hj : j < r.length) :
    ((r.set i r[j]).set j r[i]).Perm r := by
  classical
  have h1 : ∀ a : α, ((r.set i r[j]).set j r[i]).count a = r.count a := by
    intro a
    rw [List.count_set (by simpa [List.length_set] using hj), List.count_set hi]
    by_cases hij : i = j
    · subst hij
      simp only [List.getElem_set_self]
      by_cases ha : a = r[i]
      · subst ha
        have hpos : 0 < r.count r[i] := List.count_pos_iff.mpr (List.getElem_mem hi)
        simp only [beq_self_eq_true, ↓reduceIte]; omega
      · have hne : (r[i] == a) = false := beq_false_of_ne (fun h ↦ ha h.symm)
        simp [hne]
    · have hget : (r.set i r[j])[j]'(by simp [hj]) = r[j] :=
        List.getElem_set_ne (by omega) (by simp [hj])
      rw [hget]
      by_cases hai : a = r[i] <;> by_cases haj : a = r[j]
      · subst hai; rw [← haj]; simp
      · subst hai
        have hne : (r[j] == r[i]) = false := beq_false_of_ne (fun h ↦ haj h.symm)
        simp [hne]
      · subst haj
        have hne : (r[i] == r[j]) = false := beq_false_of_ne (fun h ↦ hai h.symm)
        have hpos : 0 < r.count r[j] := List.count_pos_iff.mpr (List.getElem_mem hj)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        omega
      · have hne1 : (r[i] == a) = false := beq_false_of_ne (fun h ↦ hai h.symm)
        have hne2 : (r[j] == a) = false := beq_false_of_ne (fun h ↦ haj h.symm)
        simp [hne1, hne2]
  exact List.perm_iff_count.mpr h1

/-- Intra-route swap preserves the multiset of facilities along the route. -/
theorem swapMove_perm {α : Type*} (r : List α) (i j : ℕ) : (swapMove r i j).Perm r := by
  rw [swapMove_def]
  split_ifs with hi hj
  · exact list_set_swap_perm r hi hj
  · exact List.Perm.refl r
  · exact List.Perm.refl r

/-- Intra-route swap preserves duplicate-freeness. -/
theorem swapMove_nodup {α : Type*} {r : List α} (hnd : r.Nodup) (i j : ℕ) :
    (swapMove r i j).Nodup :=
  (swapMove_perm r i j).nodup_iff.mpr hnd

/-- Intra-route swap preserves route length. -/
@[simp] theorem length_swapMove {α : Type*} (r : List α) (i j : ℕ) :
    (swapMove r i j).length = r.length :=
  (swapMove_perm r i j).length_eq

/-- Intra-route relocate move: removes the element at index `i` and inserts it at index `j`
inside the remaining list (returning `r` unchanged when `r.length ≤ i` or `r.length ≤ j`). -/
@[expose] def relocateMove {α : Type*} (r : List α) (i j : ℕ) : List α :=
  if hi : i < r.length then
    if j < r.length then
      let r' := r.eraseIdx i
      r'.take j ++ [r[i]] ++ r'.drop j
    else r
  else r

/-- Definitional formula for `relocateMove`. -/
theorem relocateMove_def {α : Type*} (r : List α) (i j : ℕ) :
    relocateMove r i j =
      if hi : i < r.length then
        if j < r.length then
          let r' := r.eraseIdx i
          r'.take j ++ [r[i]] ++ r'.drop j
        else r
      else r := rfl

private lemma eraseIdx_cons_perm {α : Type*} (r : List α) {i : ℕ} (hi : i < r.length) :
    (r[i] :: r.eraseIdx i).Perm r := by
  induction r generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      have h1 : (t[k] :: a :: t.eraseIdx k).Perm (a :: t[k] :: t.eraseIdx k) :=
        List.Perm.swap a t[k] (t.eraseIdx k)
      exact h1.trans ((ih (by omega)).cons a)

/-- Intra-route relocate preserves the multiset of facilities along the route. -/
theorem relocateMove_perm {α : Type*} (r : List α) (i j : ℕ) :
    (relocateMove r i j).Perm r := by
  rw [relocateMove_def]
  split_ifs with hi hj
  · have hmid : ((r.eraseIdx i).take j ++ [r[i]] ++ (r.eraseIdx i).drop j).Perm
        (r[i] :: ((r.eraseIdx i).take j ++ (r.eraseIdx i).drop j)) := by
      rw [List.append_assoc]
      exact List.perm_middle
    rw [List.take_append_drop] at hmid
    exact hmid.trans (eraseIdx_cons_perm r hi)
  · exact List.Perm.refl r
  · exact List.Perm.refl r

/-- Intra-route relocate preserves duplicate-freeness. -/
theorem relocateMove_nodup {α : Type*} {r : List α} (hnd : r.Nodup) (i j : ℕ) :
    (relocateMove r i j).Nodup :=
  (relocateMove_perm r i j).nodup_iff.mpr hnd

/-- Intra-route relocate preserves route length. -/
@[simp] theorem length_relocateMove {α : Type*} (r : List α) (i j : ℕ) :
    (relocateMove r i j).length = r.length :=
  (relocateMove_perm r i j).length_eq

end IntraRoute

/-! ### 2. Inter-route list rewiring operators -/

section InterRoute

/-- Inter-route 1-point move: removes the facility at index `i` from `r₁` and inserts it at index
`j` in `r₂` (requiring `i < r₁.length` and `j ≤ r₂.length`, else leaving `(r₁, r₂)` unchanged). -/
@[expose] def onePointMove {α : Type*} (r₁ r₂ : List α) (i j : ℕ) : List α × List α :=
  if hi : i < r₁.length then
    if j ≤ r₂.length then
      (r₁.eraseIdx i, r₂.take j ++ [r₁[i]] ++ r₂.drop j)
    else (r₁, r₂)
  else (r₁, r₂)

/-- Definitional formula for `onePointMove`. -/
theorem onePointMove_def {α : Type*} (r₁ r₂ : List α) (i j : ℕ) :
    onePointMove r₁ r₂ i j =
      if hi : i < r₁.length then
        if j ≤ r₂.length then
          (r₁.eraseIdx i, r₂.take j ++ [r₁[i]] ++ r₂.drop j)
        else (r₁, r₂)
      else (r₁, r₂) := rfl

/-- Inter-route 1-point preserves the combined multiset of facilities across `(r₁, r₂)`. -/
theorem onePointMove_perm {α : Type*} (r₁ r₂ : List α) (i j : ℕ) :
    let res := onePointMove r₁ r₂ i j
    (res.1 ++ res.2).Perm (r₁ ++ r₂) := by
  dsimp only
  rw [onePointMove_def]
  split_ifs with hi hj
  · dsimp only
    have h2 : (r₂.take j ++ [r₁[i]] ++ r₂.drop j).Perm (r₁[i] :: r₂) := by
      rw [List.append_assoc]
      have hmid : (r₂.take j ++ r₁[i] :: r₂.drop j).Perm (r₁[i] :: (r₂.take j ++ r₂.drop j)) :=
        List.perm_middle
      rwa [List.take_append_drop] at hmid
    have happ : (r₁.eraseIdx i ++ (r₂.take j ++ [r₁[i]] ++ r₂.drop j)).Perm
        (r₁.eraseIdx i ++ (r₁[i] :: r₂)) := (List.Perm.refl _).append h2
    have hmid2 : (r₁.eraseIdx i ++ r₁[i] :: r₂).Perm (r₁[i] :: (r₁.eraseIdx i ++ r₂)) :=
      List.perm_middle
    have hleft : (r₁[i] :: (r₁.eraseIdx i ++ r₂)).Perm (r₁ ++ r₂) := by
      rw [← List.cons_append]
      exact (eraseIdx_cons_perm r₁ hi).append (List.Perm.refl r₂)
    exact (happ.trans hmid2).trans hleft
  · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- Inter-route 2-point move: exchanges `r₁[i]` and `r₂[j]` between routes `r₁` and `r₂`
(returning `(r₁, r₂)` unchanged when out of bounds). -/
@[expose] def twoPointMove {α : Type*} (r₁ r₂ : List α) (i j : ℕ) : List α × List α :=
  if hi : i < r₁.length then
    if hj : j < r₂.length then
      (r₁.set i r₂[j], r₂.set j r₁[i])
    else (r₁, r₂)
  else (r₁, r₂)

/-- Definitional formula for `twoPointMove`. -/
theorem twoPointMove_def {α : Type*} (r₁ r₂ : List α) (i j : ℕ) :
    twoPointMove r₁ r₂ i j =
      if hi : i < r₁.length then
        if hj : j < r₂.length then
          (r₁.set i r₂[j], r₂.set j r₁[i])
        else (r₁, r₂)
      else (r₁, r₂) := rfl

private lemma list_set_perm_cons_erase {α : Type*} (r : List α) {i : ℕ} (hi : i < r.length)
    (y : α) : (r.set i y).Perm (y :: r.eraseIdx i) := by
  induction r generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.set_cons_succ, List.eraseIdx_cons_succ]
      exact ((ih (by omega)).cons a).trans (List.Perm.swap y a (t.eraseIdx k))

/-- Inter-route 2-point preserves the combined multiset of facilities across `(r₁, r₂)`. -/
theorem twoPointMove_perm {α : Type*} (r₁ r₂ : List α) (i j : ℕ) :
    let res := twoPointMove r₁ r₂ i j
    (res.1 ++ res.2).Perm (r₁ ++ r₂) := by
  dsimp only
  rw [twoPointMove_def]
  split_ifs with hi hj
  · dsimp only
    have h1 : (r₁.set i r₂[j]).Perm (r₂[j] :: r₁.eraseIdx i) :=
      list_set_perm_cons_erase r₁ hi r₂[j]
    have h2 : (r₂.set j r₁[i]).Perm (r₁[i] :: r₂.eraseIdx j) :=
      list_set_perm_cons_erase r₂ hj r₁[i]
    have hcomb := h1.append h2
    have hswap : ((r₂[j] :: r₁.eraseIdx i) ++ (r₁[i] :: r₂.eraseIdx j)).Perm
        ((r₁[i] :: r₁.eraseIdx i) ++ (r₂[j] :: r₂.eraseIdx j)) := by
      have hA : ((r₂[j] :: r₁.eraseIdx i) ++ (r₁[i] :: r₂.eraseIdx j)).Perm
          (r₂[j] :: r₁[i] :: (r₁.eraseIdx i ++ r₂.eraseIdx j)) := by
        rw [List.cons_append]
        exact (List.perm_middle (a := r₁[i])).cons r₂[j]
      have hB : (r₂[j] :: r₁[i] :: (r₁.eraseIdx i ++ r₂.eraseIdx j)).Perm
          (r₁[i] :: r₂[j] :: (r₁.eraseIdx i ++ r₂.eraseIdx j)) :=
        List.Perm.swap _ _ _
      have hC : (r₁[i] :: r₂[j] :: (r₁.eraseIdx i ++ r₂.eraseIdx j)).Perm
          ((r₁[i] :: r₁.eraseIdx i) ++ (r₂[j] :: r₂.eraseIdx j)) := by
        rw [List.cons_append]
        exact ((List.perm_middle (a := r₂[j])).symm).cons r₁[i]
      exact (hA.trans hB).trans hC
    exact (hcomb.trans hswap).trans
      ((eraseIdx_cons_perm r₁ hi).append (eraseIdx_cons_perm r₂ hj))
  · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- Inter-route `2opt*` move: cuts `r₁` at `p` and `r₂` at `q`, either swapping tails directly
(`rev = false`: `(r₁.take p ++ r₂.drop q, r₂.take q ++ r₁.drop p)`) or reversing the suffix/prefix
reconnection (`rev = true`:
`(r₁.take p ++ (r₂.take q).reverse, (r₁.drop p).reverse ++ r₂.drop q)`). -/
@[expose] def twoOptStar {α : Type*} (r₁ r₂ : List α) (p q : ℕ) (rev : Bool) : List α × List α :=
  if rev then
    (r₁.take p ++ (r₂.take q).reverse, (r₁.drop p).reverse ++ r₂.drop q)
  else
    (r₁.take p ++ r₂.drop q, r₂.take q ++ r₁.drop p)

/-- Definitional formula for `twoOptStar`. -/
theorem twoOptStar_def {α : Type*} (r₁ r₂ : List α) (p q : ℕ) (rev : Bool) :
    twoOptStar r₁ r₂ p q rev =
      if rev then
        (r₁.take p ++ (r₂.take q).reverse, (r₁.drop p).reverse ++ r₂.drop q)
      else
        (r₁.take p ++ r₂.drop q, r₂.take q ++ r₁.drop p) := rfl

/-- Inter-route `2opt*` preserves the combined multiset of facilities across `(r₁, r₂)` in both
reconnection orientations. -/
theorem twoOptStar_perm {α : Type*} (r₁ r₂ : List α) (p q : ℕ) (rev : Bool) :
    let res := twoOptStar r₁ r₂ p q rev
    (res.1 ++ res.2).Perm (r₁ ++ r₂) := by
  classical
  dsimp only
  rw [twoOptStar_def]
  refine List.perm_iff_count.mpr fun a ↦ ?_
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    conv_rhs => rw [← List.take_append_drop p r₁, ← List.take_append_drop q r₂]
    simp only [List.count_append]
    ring
  · simp only [↓reduceIte]
    conv_rhs => rw [← List.take_append_drop p r₁, ← List.take_append_drop q r₂]
    simp only [List.count_append, List.count_reverse]
    ring

/-- The four boundary reconnection orientations of `CrossString` between two substrings `s₁` and
`s₂` cut out of routes `r₁ = p₁ ++ s₁ ++ q₁` and `r₂ = p₂ ++ s₂ ++ q₂`:
- `fwdFwd`: `(p₁ ++ s₂ ++ q₁, p₂ ++ s₁ ++ q₂)` — both substrings forward;
- `revFwd`: `(p₁ ++ s₂ ++ q₁, p₂ ++ s₁.reverse ++ q₂)` — `s₁` reversed, `s₂` forward;
- `fwdRev`: `(p₁ ++ s₂.reverse ++ q₁, p₂ ++ s₁ ++ q₂)` — `s₁` forward, `s₂` reversed;
- `revRev`: `(p₁ ++ s₂.reverse ++ q₁, p₂ ++ s₁.reverse ++ q₂)` — both substrings reversed. -/
inductive CrossStringOrientation : Type
  /-- Both `s₁` and `s₂` keep their forward orientation. -/
  | fwdFwd
  /-- `s₁` is reversed when moved into route 2; `s₂` stays forward. -/
  | revFwd
  /-- `s₁` stays forward; `s₂` is reversed when moved into route 1. -/
  | fwdRev
  /-- Both `s₁` and `s₂` are reversed. -/
  | revRev
  deriving DecidableEq, Repr

/-- `CrossString` reconnection on decomposed routes `(p₁, s₁, q₁)` and `(p₂, s₂, q₂)`. -/
@[expose] def crossStringReconnect {α : Type*} (p₁ s₁ q₁ p₂ s₂ q₂ : List α)
    (o : CrossStringOrientation) : List α × List α :=
  let s₁' := match o with
    | .fwdFwd | .fwdRev => s₁
    | .revFwd | .revRev => s₁.reverse
  let s₂' := match o with
    | .fwdFwd | .revFwd => s₂
    | .fwdRev | .revRev => s₂.reverse
  (p₁ ++ s₂' ++ q₁, p₂ ++ s₁' ++ q₂)

/-- Definitional formula for `crossStringReconnect`. -/
theorem crossStringReconnect_def {α : Type*} (p₁ s₁ q₁ p₂ s₂ q₂ : List α)
    (o : CrossStringOrientation) :
    crossStringReconnect p₁ s₁ q₁ p₂ s₂ q₂ o =
      let s₁' := match o with
        | .fwdFwd | .fwdRev => s₁
        | .revFwd | .revRev => s₁.reverse
      let s₂' := match o with
        | .fwdFwd | .revFwd => s₂
        | .fwdRev | .revRev => s₂.reverse
      (p₁ ++ s₂' ++ q₁, p₂ ++ s₁' ++ q₂) := rfl

/-- Every `CrossString` orientation preserves the combined multiset of visited facilities. -/
theorem crossStringReconnect_perm {α : Type*} (p₁ s₁ q₁ p₂ s₂ q₂ : List α)
    (o : CrossStringOrientation) :
    let res := crossStringReconnect p₁ s₁ q₁ p₂ s₂ q₂ o
    (res.1 ++ res.2).Perm ((p₁ ++ s₁ ++ q₁) ++ (p₂ ++ s₂ ++ q₂)) := by
  classical
  dsimp only
  rw [crossStringReconnect_def]
  refine List.perm_iff_count.mpr fun a ↦ ?_
  cases o <;> simp only [List.count_append, List.count_reverse] <;> ring

/-- Joint duplicate-freeness propagation for any inter-route rewiring preserving
`(r₁' ++ r₂').Perm (r₁ ++ r₂)`. -/
theorem interRoute_nodup_of_perm {α : Type*} {r₁ r₂ r₁' r₂' : List α}
    (hperm : (r₁' ++ r₂').Perm (r₁ ++ r₂)) (h1 : r₁.Nodup) (h2 : r₂.Nodup)
    (hdisj : List.Disjoint r₁ r₂) :
    r₁'.Nodup ∧ r₂'.Nodup ∧ List.Disjoint r₁' r₂' := by
  have hnodup : (r₁' ++ r₂').Nodup :=
    hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨h1, h2, fun a ha b hb ↦ by
      rintro rfl; exact hdisj ha hb⟩)
  obtain ⟨hr1, hr2, hpw⟩ := List.nodup_append.mp hnodup
  exact ⟨hr1, hr2, fun a ha1 ha2 ↦ hpw a ha1 a ha2 rfl⟩

end InterRoute

/-! ### 3. Layered operator scheduling and finite-state descent termination -/

section LayeredLNS

/-- Iteration mode for layered local search, controlling whether an improving active operator is
advanced cyclically to the next operator in its layer (`once`) or kept active (`repeated`). -/
inductive IterateMode : Type
  /-- Advance the active operator cyclically after an improving step. -/
  | once
  /-- Keep the active operator selected after an improving step. -/
  | repeated
  deriving DecidableEq, Repr

/-- State of the layered local-search / variable neighborhood descent scheduler: current solution
`sol : X`, active operator index `activeOp k` for each layer `k : Fin m`, and per-operator
local-optimality flags `isOpt k j`. -/
@[ext]
structure LNSState (X : Type*) (m : ℕ) (layerLen : Fin m → ℕ) where
  /-- Current incumbent feasible solution. -/
  sol : X
  /-- Active operator index within layer `k`. -/
  activeOp : ∀ k : Fin m, Fin (layerLen k)
  /-- Whether operator `j` in layer `k` has already been verified locally optimal at `sol`. -/
  isOpt : ∀ k : Fin m, Fin (layerLen k) → Bool

/-- Whether all operators in layer `k` are currently marked locally optimal. -/
@[expose] def LNSState.layerAllOpt {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) (k : Fin m) : Bool :=
  (List.finRange (layerLen k)).all (fun j ↦ st.isOpt k j)

/-- Whether all operators across all layers are currently marked locally optimal. -/
@[expose] def LNSState.allOpt {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) : Bool :=
  (List.finRange m).all (fun k ↦ st.layerAllOpt k)

/-- Layer `k` is marked all-optimal iff every operator `j` in layer `k` has
`st.isOpt k j = true`. -/
theorem LNSState.layerAllOpt_eq_true_iff {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) (k : Fin m) :
    st.layerAllOpt k = true ↔ ∀ j : Fin (layerLen k), st.isOpt k j = true := by
  simp [LNSState.layerAllOpt, List.all_eq_true]

/-- The whole state is marked all-optimal iff every operator in every layer has `isOpt = true`. -/
theorem LNSState.allOpt_eq_true_iff {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) :
    st.allOpt = true ↔ ∀ (k : Fin m) (j : Fin (layerLen k)), st.isOpt k j = true := by
  simp [LNSState.allOpt, List.all_eq_true, LNSState.layerAllOpt_eq_true_iff]

/-- Cyclic successor on `Fin n`. -/
@[expose] def nextOpIdx {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.1 + 1) % n, Nat.mod_lt _ (Fin.pos j)⟩

/-- Number of operators across all layers not yet marked locally optimal at the current state. -/
@[expose] def LNSState.unverifiedCount {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) : ℕ :=
  ∑ k : Fin m, (Finset.univ.filter (fun j : Fin (layerLen k) ↦ st.isOpt k j = false)).card

/-- The unverified-operator count vanishes iff `st.allOpt = true`. -/
theorem LNSState.unverifiedCount_eq_zero_iff {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) :
    st.unverifiedCount = 0 ↔ st.allOpt = true := by
  rw [LNSState.unverifiedCount, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Bool.not_eq_false, LNSState.allOpt_eq_true_iff]

/-- Finite set of layers having at least one operator not marked locally optimal. -/
@[expose] def LNSState.nonOptLayers {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) : Finset (Fin m) :=
  Finset.univ.filter (fun k ↦ st.layerAllOpt k = false)

/-- Membership in `st.nonOptLayers` holds iff `st.layerAllOpt k = false`. -/
@[simp] theorem LNSState.mem_nonOptLayers_iff {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    {st : LNSState X m layerLen} {k : Fin m} :
    k ∈ st.nonOptLayers ↔ st.layerAllOpt k = false := by
  simp [LNSState.nonOptLayers]

/-- One step of the layered local-search / variable neighborhood descent scheduler:
- if all operators are locally optimal, returns `st` unchanged;
- otherwise selects the minimal layer `l` with `st.layerAllOpt l = false`, evaluates the active
  operator `ops l (st.activeOp l) st.sol`:
  - if strictly improved (`localOpt = false`), updates `sol := newSol`, resets all `isOpt` flags
    to `false`, and keeps/advances `activeOp l` according to `mode`;
  - if locally optimal (`localOpt = true`), keeps `sol`, marks `isOpt l (st.activeOp l) := true`,
    and advances `activeOp l` cyclically. -/
@[expose] def lnsStep {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) (st : LNSState X m layerLen) : LNSState X m layerLen :=
  if hne : st.nonOptLayers.Nonempty then
    let l : Fin m := Finset.min' st.nonOptLayers hne
    let j : Fin (layerLen l) := st.activeOp l
    let res := ops l j st.sol
    let nextActive : ∀ k : Fin m, Fin (layerLen k) := fun k ↦
      if hk : k = l then
        hk ▸ (if res.1 || mode == .once then nextOpIdx j else j)
      else st.activeOp k
    if res.1 then
      { sol := st.sol
        activeOp := nextActive
        isOpt := fun k j' ↦
          if hk : k = l then
            if j' = hk ▸ j then true else st.isOpt k j'
          else st.isOpt k j' }
    else
      { sol := res.2
        activeOp := nextActive
        isOpt := fun _ _ ↦ false }
  else st

/-- Run `t` iterations of `lnsStep`. -/
@[expose] def lnsRun {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) (t : ℕ) (st : LNSState X m layerLen) : LNSState X m layerLen :=
  (lnsStep ops mode)^[t] st

/-- A layered operator `o : X → Bool × X` is *sound* for objective `f` and feasibility `Feas` if
whenever it reports improvement (`(o x).1 = false`), the new state is feasible and strictly
improves `f x`. -/
@[expose] def IsSoundLNSOperator {X α : Type*} [LT α] (Feas : X → Prop) (f : X → α)
    (o : X → Bool × X) : Prop :=
  ∀ x, Feas x → (o x).1 = false → Feas (o x).2 ∧ f (o x).2 < f x

/-- An `LNSState` is *honestly verified* at `ops` when every operator marked `isOpt k j = true`
actually reports local optimality `(ops k j st.sol).1 = true`. -/
@[expose] def LNSState.IsHonest {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (st : LNSState X m layerLen) : Prop :=
  ∀ (k : Fin m) (j : Fin (layerLen k)), st.isOpt k j = true → (ops k j st.sol).1 = true

private lemma lnsStep_of_empty {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) {st : LNSState X m layerLen} (hnot : ¬ st.nonOptLayers.Nonempty) :
    lnsStep ops mode st = st := by
  dsimp only [lnsStep]
  simp only [hnot, ↓reduceDIte]

private lemma lnsStep_of_nonempty_true {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) {st : LNSState X m layerLen} (hne : st.nonOptLayers.Nonempty)
    (hres : (ops (Finset.min' st.nonOptLayers hne)
      (st.activeOp (Finset.min' st.nonOptLayers hne)) st.sol).1 = true) :
    lnsStep ops mode st =
      { sol := st.sol
        activeOp := fun k ↦
          if hk : k = Finset.min' st.nonOptLayers hne then
            hk ▸ nextOpIdx (st.activeOp (Finset.min' st.nonOptLayers hne))
          else st.activeOp k
        isOpt := fun k j' ↦
          if hk : k = Finset.min' st.nonOptLayers hne then
            if j' = hk ▸ st.activeOp (Finset.min' st.nonOptLayers hne) then true else st.isOpt k j'
          else st.isOpt k j' } := by
  dsimp only [lnsStep]
  simp only [hne, ↓reduceDIte, hres, Bool.true_or, ↓reduceIte]

private lemma lnsStep_of_nonempty_false {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) {st : LNSState X m layerLen} (hne : st.nonOptLayers.Nonempty)
    (hres : (ops (Finset.min' st.nonOptLayers hne)
      (st.activeOp (Finset.min' st.nonOptLayers hne)) st.sol).1 = false) :
    lnsStep ops mode st =
      { sol := (ops (Finset.min' st.nonOptLayers hne)
          (st.activeOp (Finset.min' st.nonOptLayers hne)) st.sol).2
        activeOp := fun k ↦
          if hk : k = Finset.min' st.nonOptLayers hne then
            hk ▸ (if mode == .once then
              nextOpIdx (st.activeOp (Finset.min' st.nonOptLayers hne))
            else st.activeOp (Finset.min' st.nonOptLayers hne))
          else st.activeOp k
        isOpt := fun _ _ ↦ false } := by
  dsimp only [lnsStep]
  simp only [hne, ↓reduceDIte, hres, Bool.false_eq_true, ↓reduceIte, Bool.false_or]

/-- Initial LNS state at solution `sol₀` with starting active operators `active₀` and all operators
marked unverified (`isOpt := fun _ _ ↦ false`). -/
@[expose] def LNSState.init {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (sol₀ : X) (active₀ : ∀ k : Fin m, Fin (layerLen k)) : LNSState X m layerLen where
  sol := sol₀
  activeOp := active₀
  isOpt := fun _ _ ↦ false

/-- The solution field of `LNSState.init sol₀ active₀` is `sol₀`. -/
@[simp] theorem LNSState.init_sol {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (sol₀ : X) (active₀ : ∀ k : Fin m, Fin (layerLen k)) :
    (LNSState.init sol₀ active₀).sol = sol₀ := rfl

/-- The active operator of `LNSState.init sol₀ active₀` at layer `k` is `active₀ k`. -/
@[simp] theorem LNSState.init_activeOp {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (sol₀ : X) (active₀ : ∀ k : Fin m, Fin (layerLen k)) (k : Fin m) :
    (LNSState.init sol₀ active₀).activeOp k = active₀ k := rfl

/-- Every optimality flag in `LNSState.init sol₀ active₀` starts at `false`. -/
@[simp] theorem LNSState.init_isOpt {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (sol₀ : X) (active₀ : ∀ k : Fin m, Fin (layerLen k)) (k : Fin m) (j : Fin (layerLen k)) :
    (LNSState.init sol₀ active₀).isOpt k j = false := rfl

/-- Invariant satisfied by `lnsStep` starting from `LNSState.init`: in every layer `k`, either all
operators are verified locally optimal, or the verified operators form a proper cyclic prefix
`start, nextOpIdx start, ..., nextOpIdx^[cnt - 1] start` (`cnt < layerLen k`) right before the
currently active operator `st.activeOp k = nextOpIdx^[cnt] start`. In particular, whenever layer `k`
is not all-optimal, `st.isOpt k (st.activeOp k) = false`. -/
@[expose] def LNSState.IsCyclicReady {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (st : LNSState X m layerLen) : Prop :=
  ∀ k : Fin m,
    (∀ j : Fin (layerLen k), st.isOpt k j = true) ∨
      ∃ (start : Fin (layerLen k)) (cnt : ℕ),
        cnt < layerLen k ∧
        st.activeOp k = nextOpIdx^[cnt] start ∧
        ∀ j : Fin (layerLen k),
          st.isOpt k j = true ↔ ∃ t < cnt, j = nextOpIdx^[t] start

private lemma nextOpIdx_eq_mod {n : ℕ} (start : Fin n) (t : ℕ) :
    (nextOpIdx^[t] start).1 = (start.1 + t) % n := by
  induction t generalizing start with
  | zero => simp [Nat.mod_eq_of_lt start.2]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change (((nextOpIdx^[t] start).1 + 1) % n) = (start.1 + (t + 1)) % n
    rw [ih, Nat.mod_add_mod, add_assoc]

private lemma mod_eq_ite_of_lt_two_mul {a n : ℕ} (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a = n + (a - n) := (Nat.add_sub_cancel' (by omega)).symm
    conv_lhs => rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma nextOpIdx_injOn_lt {n : ℕ} (start : Fin n) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < n) (ht₂ : t₂ < n) (heq : nextOpIdx^[t₁] start = nextOpIdx^[t₂] start) :
    t₁ = t₂ := by
  have hval := congrArg Fin.val heq
  rw [nextOpIdx_eq_mod, nextOpIdx_eq_mod,
    mod_eq_ite_of_lt_two_mul (by omega), mod_eq_ite_of_lt_two_mul (by omega)] at hval
  split_ifs at hval <;> omega

private lemma nextOpIdx_surj_of_card {n : ℕ} (start : Fin n) (j : Fin n) :
    ∃ t < n, j = nextOpIdx^[t] start := by
  have : 0 < n := Fin.pos j
  by_cases hj : start.1 ≤ j.1
  · refine ⟨j.1 - start.1, by omega, Fin.ext ?_⟩
    rw [nextOpIdx_eq_mod, Nat.add_sub_cancel' hj, Nat.mod_eq_of_lt j.2]
  · refine ⟨n + j.1 - start.1, by omega, Fin.ext ?_⟩
    rw [nextOpIdx_eq_mod]
    have heq : start.1 + (n + j.1 - start.1) = n + j.1 := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]

/-- The initial state `LNSState.init sol₀ active₀` is trivially honest for any `ops`. -/
@[simp] theorem LNSState.isHonest_init {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (sol₀ : X) (active₀ : ∀ k : Fin m, Fin (layerLen k)) :
    (LNSState.init sol₀ active₀).IsHonest ops := by
  intro k j h
  simp at h

/-- The initial state `LNSState.init sol₀ active₀` satisfies the cyclic-ready invariant. -/
@[simp] theorem LNSState.isCyclicReady_init {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (sol₀ : X) (active₀ : ∀ k : Fin m, Fin (layerLen k)) :
    (LNSState.init sol₀ active₀).IsCyclicReady := by
  intro k
  right
  refine ⟨active₀ k, 0, Fin.pos (active₀ k), rfl, fun j ↦ ?_⟩
  simp

private lemma LNSState.isOpt_active_eq_false_of_isCyclicReady {X : Type*} {m : ℕ}
    {layerLen : Fin m → ℕ} {st : LNSState X m layerLen} (hC : st.IsCyclicReady)
    (hne : st.nonOptLayers.Nonempty) :
    st.isOpt (Finset.min' st.nonOptLayers hne)
      (st.activeOp (Finset.min' st.nonOptLayers hne)) = false := by
  let l := Finset.min' st.nonOptLayers hne
  have hl_mem : l ∈ st.nonOptLayers := Finset.min'_mem st.nonOptLayers hne
  rw [LNSState.mem_nonOptLayers_iff] at hl_mem
  rcases hC l with hall | ⟨start, cnt, hlt, hact, hiff⟩
  · exfalso
    have ht := (st.layerAllOpt_eq_true_iff l).mpr hall
    rw [ht] at hl_mem
    exact Bool.false_ne_true hl_mem.symm
  · apply Bool.eq_false_iff.mpr
    intro htrue
    obtain ⟨t, ht, heq⟩ := (hiff (st.activeOp l)).mp htrue
    rw [hact] at heq
    have hteq := nextOpIdx_injOn_lt start hlt (lt_trans ht hlt) heq
    omega

private lemma lnsStep_preserves_isCyclicReady_minLayer {X : Type*} {m : ℕ}
    {layerLen : Fin m → ℕ} {st : LNSState X m layerLen} {k l : Fin m} (hk : k = l)
    {start : Fin (layerLen l)} {cnt : ℕ} (hlt : cnt < layerLen l)
    (hact : st.activeOp l = nextOpIdx^[cnt] start)
    (hiff : ∀ j : Fin (layerLen l), st.isOpt l j = true ↔ ∃ t < cnt, j = nextOpIdx^[t] start) :
    (∀ j : Fin (layerLen k),
      (if hk' : k = l then if j = hk' ▸ st.activeOp l then true else st.isOpt k j
       else st.isOpt k j) = true) ∨
    ∃ (start' : Fin (layerLen k)) (cnt' : ℕ),
      cnt' < layerLen k ∧
      (if hk' : k = l then hk' ▸ nextOpIdx (st.activeOp l) else st.activeOp k) =
        nextOpIdx^[cnt'] start' ∧
      ∀ j : Fin (layerLen k),
        (if hk' : k = l then if j = hk' ▸ st.activeOp l then true else st.isOpt k j
         else st.isOpt k j) = true ↔ ∃ t < cnt', j = nextOpIdx^[t] start' := by
  subst hk
  by_cases hfull : cnt + 1 = layerLen k
  · left
    intro j
    simp only [↓reduceDIte]
    by_cases hj : j = st.activeOp k
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      obtain ⟨t, ht_lt, rfl⟩ := nextOpIdx_surj_of_card start j
      have ht_ne : t ≠ cnt := fun heq ↦ hj (heq ▸ hact.symm)
      exact (hiff _).mpr ⟨t, by omega, rfl⟩
  · right
    refine ⟨start, cnt + 1, by omega, ?_, fun j ↦ ?_⟩
    · simp only [↓reduceDIte, hact, Function.iterate_succ_apply']
    · simp only [↓reduceDIte]
      by_cases hj : j = st.activeOp k
      · simp only [hj, ↓reduceIte, true_iff]
        exact ⟨cnt, by omega, hact⟩
      · simp only [hj, ↓reduceIte, hiff]
        refine ⟨fun ⟨t, ht, heq⟩ ↦ ⟨t, by omega, heq⟩, fun ⟨t, ht, heq⟩ ↦ ?_⟩
        refine ⟨t, ?_, heq⟩
        by_contra hge
        have htc : t = cnt := by omega
        subst htc
        exact hj (heq.trans hact.symm)

private lemma lnsStep_preserves_isCyclicReady {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) {st : LNSState X m layerLen} (hC : st.IsCyclicReady) :
    (lnsStep ops mode st).IsCyclicReady := by
  by_cases hne : st.nonOptLayers.Nonempty
  · cases hres : (ops (Finset.min' st.nonOptLayers hne)
        (st.activeOp (Finset.min' st.nonOptLayers hne)) st.sol).1
    · rw [lnsStep_of_nonempty_false ops mode hne hres]
      intro k
      right
      refine ⟨_, 0, Fin.pos (st.activeOp k), rfl, fun j ↦ ?_⟩
      simp
    · rw [lnsStep_of_nonempty_true ops mode hne hres]
      intro k
      by_cases hk : k = Finset.min' st.nonOptLayers hne
      · have hl_mem : Finset.min' st.nonOptLayers hne ∈ st.nonOptLayers :=
          Finset.min'_mem st.nonOptLayers hne
        rw [LNSState.mem_nonOptLayers_iff] at hl_mem
        rcases hC (Finset.min' st.nonOptLayers hne) with hall | ⟨start, cnt, hlt, hact, hiff⟩
        · exfalso
          have ht := (st.layerAllOpt_eq_true_iff _).mpr hall
          rw [ht] at hl_mem
          exact Bool.false_ne_true hl_mem.symm
        · exact lnsStep_preserves_isCyclicReady_minLayer hk hlt hact hiff
      · dsimp only
        have hd : ∀ (a : Fin (layerLen k)),
            (if h : k = Finset.min' st.nonOptLayers hne then
              h ▸ nextOpIdx (st.activeOp _) else a) = a :=
          fun a ↦ by simp only [hk, ↓reduceDIte]
        have hi : ∀ j : Fin (layerLen k),
            (if h : k = Finset.min' st.nonOptLayers hne then
              if j = h ▸ st.activeOp _ then true else st.isOpt k j
             else st.isOpt k j) = st.isOpt k j :=
          fun j ↦ by simp only [hk, ↓reduceDIte]
        rcases hC k with hall | ⟨start, cnt, hlt, hact, hiff⟩
        · left; intro j; rw [hi j]; exact hall j
        · right; refine ⟨start, cnt, hlt, ?_, fun j ↦ ?_⟩
          · rw [hd]; exact hact
          · rw [hi j]; exact hiff j
  · rw [lnsStep_of_empty ops mode hne]
    exact hC

private lemma lnsStep_preserves_and_honest {X α : Type*} [Preorder α]
    {Feas : X → Prop} {f : X → α} {m : ℕ} {layerLen : Fin m → ℕ}
    {ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X}
    (hsound : ∀ k j, IsSoundLNSOperator Feas f (ops k j))
    (mode : IterateMode) {st : LNSState X m layerLen}
    (hF : Feas st.sol) (hH : st.IsHonest ops) :
    Feas (lnsStep ops mode st).sol ∧
      f (lnsStep ops mode st).sol ≤ f st.sol ∧
      (lnsStep ops mode st).IsHonest ops := by
  by_cases hne : st.nonOptLayers.Nonempty
  · cases hres : (ops (Finset.min' st.nonOptLayers hne)
        (st.activeOp (Finset.min' st.nonOptLayers hne)) st.sol).1
    · rw [lnsStep_of_nonempty_false ops mode hne hres]
      have himp := hsound _ _ st.sol hF hres
      refine ⟨himp.1, himp.2.le, fun k j' hopt ↦ ?_⟩
      simp at hopt
    · rw [lnsStep_of_nonempty_true ops mode hne hres]
      refine ⟨hF, le_rfl, fun k j' hopt ↦ ?_⟩
      dsimp only at hopt ⊢
      by_cases hk : k = Finset.min' st.nonOptLayers hne
      · have heq : k = Finset.min' st.nonOptLayers hne := hk
        simp only [heq, ↓reduceDIte] at hopt
        by_cases hj' : j' = heq ▸ st.activeOp (Finset.min' st.nonOptLayers hne)
        · rw [hj']
          cases heq
          exact hres
        · simp only [hj', ↓reduceIte] at hopt
          exact hH k j' hopt
      · simp only [hk, ↓reduceDIte] at hopt
        exact hH k j' hopt
  · rw [lnsStep_of_empty ops mode hne]
    exact ⟨hF, le_rfl, hH⟩

/-- Every step of `lnsRun` preserves feasibility, non-increases `f`, and maintains honesty of
local-optimality flags. -/
theorem lnsRun_preserves {X α : Type*} [Preorder α]
    {Feas : X → Prop} {f : X → α} {m : ℕ} {layerLen : Fin m → ℕ}
    {ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X}
    (hsound : ∀ k j, IsSoundLNSOperator Feas f (ops k j))
    (mode : IterateMode) (t : ℕ) {st : LNSState X m layerLen}
    (hF : Feas st.sol) (hH : st.IsHonest ops) :
    Feas (lnsRun ops mode t st).sol ∧
      f (lnsRun ops mode t st).sol ≤ f st.sol ∧
      (lnsRun ops mode t st).IsHonest ops := by
  induction t generalizing st with
  | zero => exact ⟨hF, le_rfl, hH⟩
  | succ t ih =>
    rw [lnsRun, Function.iterate_succ_apply]
    obtain ⟨hF1, hle1, hH1⟩ := lnsStep_preserves_and_honest hsound mode hF hH
    obtain ⟨hFt, hlet, hHt⟩ := ih hF1 hH1
    exact ⟨hFt, le_trans hlet hle1, hHt⟩

/-- Once `st.allOpt = true`, `lnsStep` fixes `st`. -/
theorem lnsStep_eq_self_of_allOpt {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) {st : LNSState X m layerLen} (hopt : st.allOpt = true) :
    lnsStep ops mode st = st := by
  have hnot : ¬ st.nonOptLayers.Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [LNSState.mem_nonOptLayers_iff] at hk
    have htrue := (st.layerAllOpt_eq_true_iff k).mpr ((st.allOpt_eq_true_iff.mp hopt) k)
    rw [htrue] at hk
    exact Bool.false_ne_true hk.symm
  exact lnsStep_of_empty ops mode hnot

private lemma lnsStep_sublevel_ncard_lt {X α : Type*} [Preorder α]
    {Feas : X → Prop} {f : X → α} {m : ℕ} {layerLen : Fin m → ℕ}
    {ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X}
    (hFin : (f '' {y | Feas y}).Finite)
    (hsound : ∀ k j, IsSoundLNSOperator Feas f (ops k j))
    (mode : IterateMode) {st' : LNSState X m layerLen} (hF' : Feas st'.sol)
    (hne : st'.nonOptLayers.Nonempty)
    (hres : (ops (Finset.min' st'.nonOptLayers hne)
      (st'.activeOp (Finset.min' st'.nonOptLayers hne)) st'.sol).1 = false) :
    (f '' {y | Feas y ∧ f y ≤ f (lnsStep ops mode st').sol}).ncard <
      (f '' {y | Feas y ∧ f y ≤ f st'.sol}).ncard := by
  have himp := hsound _ _ st'.sol hF' hres
  have hsol : (lnsStep ops mode st').sol =
      (ops (Finset.min' st'.nonOptLayers hne)
        (st'.activeOp (Finset.min' st'.nonOptLayers hne)) st'.sol).2 := by
    rw [lnsStep_of_nonempty_false ops mode hne hres]
  rw [hsol]
  have hSub : {y | Feas y ∧ f y ≤ f st'.sol} ⊆ {y | Feas y} := fun _ hy ↦ hy.1
  have hSSub : f '' {y | Feas y ∧ f y ≤ f (ops (Finset.min' st'.nonOptLayers hne)
        (st'.activeOp (Finset.min' st'.nonOptLayers hne)) st'.sol).2} ⊂
      f '' {y | Feas y ∧ f y ≤ f st'.sol} := by
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨Set.image_mono fun _ hy ↦ ⟨hy.1, le_trans hy.2 himp.2.le⟩, fun heq ↦ ?_⟩
    have hMem : f st'.sol ∈ f '' {y | Feas y ∧ f y ≤ f (ops (Finset.min' st'.nonOptLayers hne)
        (st'.activeOp (Finset.min' st'.nonOptLayers hne)) st'.sol).2} :=
      heq.symm ▸ ⟨st'.sol, ⟨hF', le_rfl⟩, rfl⟩
    rcases hMem with ⟨y, ⟨_, hy⟩, hfy⟩
    exact not_lt_of_ge (hfy ▸ hy) himp.2
  exact Set.ncard_lt_ncard hSSub (hFin.subset (Set.image_mono hSub))

private lemma lnsStep_unverifiedCount_lt {X : Type*} {m : ℕ} {layerLen : Fin m → ℕ}
    (ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X)
    (mode : IterateMode) {st' : LNSState X m layerLen} (hne : st'.nonOptLayers.Nonempty)
    (hunv : st'.isOpt (Finset.min' st'.nonOptLayers hne)
      (st'.activeOp (Finset.min' st'.nonOptLayers hne)) = false)
    (hres : (ops (Finset.min' st'.nonOptLayers hne)
      (st'.activeOp (Finset.min' st'.nonOptLayers hne)) st'.sol).1 = true) :
    (lnsStep ops mode st').unverifiedCount < st'.unverifiedCount := by
  set l := Finset.min' st'.nonOptLayers hne
  have hstep_eq := lnsStep_of_nonempty_true ops mode hne hres
  rw [hstep_eq]
  dsimp only [LNSState.unverifiedCount]
  have hl_lt :
      (Finset.univ.filter (fun j' : Fin (layerLen l) ↦
        (if j' = st'.activeOp l then true else st'.isOpt l j') = false)).card <
      (Finset.univ.filter (fun j' : Fin (layerLen l) ↦ st'.isOpt l j' = false)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      by_cases hjj : j' = st'.activeOp l
      · simp only [hjj, ↓reduceIte, Bool.true_eq_false] at hj'
      · simpa only [hjj, ↓reduceIte] using hj'
    · intro heq
      have hj_mem : st'.activeOp l ∈
          Finset.univ.filter (fun j' : Fin (layerLen l) ↦ st'.isOpt l j' = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunv⟩
      rw [← heq] at hj_mem
      simp at hj_mem
  have hl_eq :
      Finset.univ.filter (fun j' : Fin (layerLen l) ↦
        (if hk' : l = Finset.min' st'.nonOptLayers hne then
          if j' = hk' ▸ st'.activeOp (Finset.min' st'.nonOptLayers hne) then true
          else st'.isOpt l j'
        else st'.isOpt l j') = false) =
      Finset.univ.filter (fun j' : Fin (layerLen l) ↦
        (if j' = st'.activeOp l then true else st'.isOpt l j') = false) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [l]
    simp only [↓reduceDIte]
  refine Finset.sum_lt_sum ?_ ⟨l, Finset.mem_univ _, hl_eq ▸ hl_lt⟩
  · intro k _
    by_cases hk : k = l
    · subst hk
      exact (hl_eq ▸ hl_lt).le
    · have hne_min : k ≠ Finset.min' st'.nonOptLayers hne := hk
      have hset :
          Finset.univ.filter (fun j' : Fin (layerLen k) ↦
            (if hk' : k = Finset.min' st'.nonOptLayers hne then
              if j' = hk' ▸ st'.activeOp (Finset.min' st'.nonOptLayers hne) then true
              else st'.isOpt k j'
            else st'.isOpt k j') = false) =
          Finset.univ.filter (fun j' : Fin (layerLen k) ↦ st'.isOpt k j' = false) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hne_min, ↓reduceDIte]
      rw [hset]

/-- Finite-image lexicographic termination theorem for the layered local-search scheduler: if the
feasible objective image `f '' {y | Feas y}` is finite and every operator `ops k j` is sound, then
starting from any feasible, honest, cyclic-ready state `st` (e.g. `LNSState.init sol₀ active₀`),
`lnsRun` terminates in finitely many steps at a feasible joint local optimum (`allOpt = true`,
`(ops k j sol*).1 = true` for all `k, j`) with `f sol* ≤ f st.sol`. -/
theorem exists_lnsRun_allOpt_of_finite {X α : Type*} [Preorder α]
    {Feas : X → Prop} {f : X → α} {m : ℕ} {layerLen : Fin m → ℕ}
    {ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X}
    (hFin : (f '' {y | Feas y}).Finite)
    (hsound : ∀ k j, IsSoundLNSOperator Feas f (ops k j))
    (mode : IterateMode)
    (st : LNSState X m layerLen) (hF : Feas st.sol) (hH : st.IsHonest ops)
    (hC : st.IsCyclicReady) :
    ∃ t : ℕ, (lnsRun ops mode t st).allOpt = true ∧
      Feas (lnsRun ops mode t st).sol ∧
      f (lnsRun ops mode t st).sol ≤ f st.sol ∧
      ∀ k j, (ops k j (lnsRun ops mode t st).sol).1 = true := by
  classical
  let subCard (x : X) : ℕ := (f '' {y | Feas y ∧ f y ≤ f x}).ncard
  -- Step 1: every non-optimal step strictly decreases `(subCard st'.sol, st'.unverifiedCount)`.
  have hstep_dec : ∀ st' : LNSState X m layerLen, Feas st'.sol →
      (hne : st'.nonOptLayers.Nonempty) →
      (st'.isOpt (Finset.min' st'.nonOptLayers hne)
        (st'.activeOp (Finset.min' st'.nonOptLayers hne)) = false) →
      Prod.Lex (· < ·) (· < ·)
        (subCard (lnsStep ops mode st').sol, (lnsStep ops mode st').unverifiedCount)
        (subCard st'.sol, st'.unverifiedCount) := by
    intro st' hF' hne hunv
    cases hres : (ops (Finset.min' st'.nonOptLayers hne)
        (st'.activeOp (Finset.min' st'.nonOptLayers hne)) st'.sol).1
    · exact Prod.Lex.left _ _ (lnsStep_sublevel_ncard_lt hFin hsound mode hF' hne hres)
    · have hsol : (lnsStep ops mode st').sol = st'.sol := by
        rw [lnsStep_of_nonempty_true ops mode hne hres]
      have hsub : subCard (lnsStep ops mode st').sol = subCard st'.sol := by rw [hsol]
      rw [hsub]
      exact Prod.Lex.right _ (lnsStep_unverifiedCount_lt ops mode hne hunv hres)
  -- Step 2: well-founded induction on `Prod.lex Nat.lt_wfRel Nat.lt_wfRel`.
  let wf := Prod.lex (α := ℕ) (β := ℕ) Nat.lt_wfRel Nat.lt_wfRel
  have hrec : ∀ p : ℕ × ℕ, ∀ st' : LNSState X m layerLen,
      p = (subCard st'.sol, st'.unverifiedCount) →
      Feas st'.sol → st'.IsHonest ops → st'.IsCyclicReady →
      ∃ t : ℕ, (lnsRun ops mode t st').allOpt = true ∧
        Feas (lnsRun ops mode t st').sol ∧
        f (lnsRun ops mode t st').sol ≤ f st'.sol ∧
        ∀ k j, (ops k j (lnsRun ops mode t st').sol).1 = true := by
    intro p
    induction p using wf.wf.induction with
    | h p ih =>
      intro st' hp hF' hH' hC'
      by_cases hall : st'.allOpt = true
      · refine ⟨0, hall, hF', le_rfl, fun k j ↦ hH' k j (st'.allOpt_eq_true_iff.mp hall k j)⟩
      · have hne : st'.nonOptLayers.Nonempty := by
          by_contra hnot
          rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnot
          apply hall
          rw [LNSState.allOpt_eq_true_iff]
          intro k
          rw [← st'.layerAllOpt_eq_true_iff k]
          have hk := hnot k
          rw [LNSState.mem_nonOptLayers_iff] at hk
          exact Bool.eq_true_of_not_eq_false hk
        have hunv := LNSState.isOpt_active_eq_false_of_isCyclicReady hC' hne
        have hlt :
            wf.rel (subCard (lnsStep ops mode st').sol, (lnsStep ops mode st').unverifiedCount)
              p := hp ▸ hstep_dec st' hF' hne hunv
        obtain ⟨hF1, hle1, hH1⟩ := lnsStep_preserves_and_honest hsound mode hF' hH'
        have hC1 := lnsStep_preserves_isCyclicReady ops mode hC'
        obtain ⟨t, ht_opt, ht_F, ht_le, ht_all⟩ :=
          ih _ hlt (lnsStep ops mode st') rfl hF1 hH1 hC1
        refine ⟨t + 1, ?_, ?_, ?_, ?_⟩
        · simpa [lnsRun, Function.iterate_succ_apply] using ht_opt
        · simpa [lnsRun, Function.iterate_succ_apply] using ht_F
        · exact le_trans (by simpa [lnsRun, Function.iterate_succ_apply] using ht_le) hle1
        · simpa [lnsRun, Function.iterate_succ_apply] using ht_all
  -- Step 3: apply the inductive invariant to the starting state `st`.
  exact hrec (subCard st.sol, st.unverifiedCount) st rfl hF hH hC

/-- Initialization corollary for layered local-search termination: starting from
`LNSState.init sol₀ active₀` (`isOpt := fun _ _ ↦ false`), no external state invariant is
required. -/
theorem exists_lnsRun_allOpt_of_init_of_finite {X α : Type*} [Preorder α]
    {Feas : X → Prop} {f : X → α} {m : ℕ} {layerLen : Fin m → ℕ}
    {ops : ∀ k : Fin m, Fin (layerLen k) → X → Bool × X}
    (hFin : (f '' {y | Feas y}).Finite)
    (hsound : ∀ k j, IsSoundLNSOperator Feas f (ops k j))
    (mode : IterateMode) (sol₀ : X) (hF : Feas sol₀)
    (active₀ : ∀ k : Fin m, Fin (layerLen k)) :
    let st₀ := LNSState.init sol₀ active₀
    ∃ t : ℕ, (lnsRun ops mode t st₀).allOpt = true ∧
      Feas (lnsRun ops mode t st₀).sol ∧
      f (lnsRun ops mode t st₀).sol ≤ f sol₀ ∧
      ∀ k j, (ops k j (lnsRun ops mode t st₀).sol).1 = true :=
  exists_lnsRun_allOpt_of_finite hFin hsound mode (LNSState.init sol₀ active₀) hF
    (LNSState.isHonest_init ops sol₀ active₀) (LNSState.isCyclicReady_init sol₀ active₀)

end LayeredLNS

/-! ### 4. Concrete witnesses -/

section Witness

/-- Concrete `Fin 4` route-rewiring witness showing 2-opt, swap, relocate, 1-point, 2-point,
`2opt*`, and `CrossString` preserve visited facility multisets while producing genuinely distinct
reordered routes. -/
private theorem exists_routeRewiring_witness :
    let r₁ : List (Fin 4) := [0, 1, 2]
    let r₂ : List (Fin 4) := [3]
    twoOptMove r₁ 0 1 = [1, 0, 2] ∧
      swapMove r₁ 0 2 = [2, 1, 0] ∧
      relocateMove r₁ 0 2 = [1, 2, 0] ∧
      onePointMove r₁ r₂ 1 1 = ([0, 2], [3, 1]) ∧
      twoPointMove r₁ r₂ 2 0 = ([0, 1, 3], [2]) ∧
      twoOptStar r₁ r₂ 2 0 false = ([0, 1, 3], [2]) ∧
      crossStringReconnect [0] [1] [2] [] [3] [] .revFwd = ([0, 3, 2], [1]) := by
  decide

/-- Concrete two-layer LNS witness escaping single-layer local optimality to a global minimum on
`Fin 3`, and terminating under `exists_lnsRun_allOpt_of_init_of_finite` from `LNSState.init 0`. -/
private theorem exists_layeredLNS_witness :
    let f : Fin 3 → ℕ
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 3
      | ⟨2, _⟩ => 1
    let n0 : Fin 3 → Fin 3
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 2
    let n1 : Fin 3 → Fin 3 := fun _ ↦ 2
    let o₀ : Fin 3 → Bool × Fin 3 := fun x ↦
      if f (n0 x) < f x then (false, n0 x) else (true, x)
    let o₁ : Fin 3 → Bool × Fin 3 := fun x ↦
      if f (n1 x) < f x then (false, n1 x) else (true, x)
    (o₀ 0).1 = true ∧ (o₁ 0).1 = false ∧ (o₁ 0).2 = 2 ∧
      (o₀ 2).1 = true ∧ (o₁ 2).1 = true ∧
    (∃ t : ℕ,
      let layerLen : Fin 2 → ℕ := fun _ ↦ 1
      let ops : ∀ k : Fin 2, Fin (layerLen k) → Fin 3 → Bool × Fin 3 :=
        fun k _ ↦ if k.1 = 0 then o₀ else o₁
      let st₀ := LNSState.init (0 : Fin 3) (fun _ ↦ (0 : Fin 1))
      (lnsRun ops .once t st₀).allOpt = true ∧
        f (lnsRun ops .once t st₀).sol ≤ f 0 ∧
        ∀ k j, (ops k j (lnsRun ops .once t st₀).sol).1 = true) := by
  intro f n0 n1 o₀ o₁
  have hbase :
      (o₀ 0).1 = true ∧ (o₁ 0).1 = false ∧ (o₁ 0).2 = 2 ∧
        (o₀ 2).1 = true ∧ (o₁ 2).1 = true := by
    dsimp only [o₀, o₁, n0, n1, f]
    decide
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, ?_⟩
  let layerLen : Fin 2 → ℕ := fun _ ↦ 1
  let ops : ∀ k : Fin 2, Fin (layerLen k) → Fin 3 → Bool × Fin 3 :=
    fun k _ ↦ if k.1 = 0 then o₀ else o₁
  have hsound : ∀ k j, IsSoundLNSOperator (fun _ : Fin 3 ↦ True) f (ops k j) := by
    intro k j x _ hx
    fin_cases k
    · change (o₀ x).1 = false at hx
      change True ∧ f (o₀ x).2 < f x
      by_cases hlt : f (n0 x) < f x
      · simp [o₀, hlt]
      · simp [o₀, hlt] at hx
    · change (o₁ x).1 = false at hx
      change True ∧ f (o₁ x).2 < f x
      by_cases hlt : f (n1 x) < f x
      · simp [o₁, hlt]
      · simp [o₁, hlt] at hx
  obtain ⟨t, ht_opt, _, ht_le, ht_all⟩ :=
    exists_lnsRun_allOpt_of_init_of_finite (Set.finite_univ.image f) hsound .once (0 : Fin 3)
      trivial (fun _ ↦ 0)
  exact ⟨t, ht_opt, ht_le, ht_all⟩

end Witness

end PaperLib.Optimization
