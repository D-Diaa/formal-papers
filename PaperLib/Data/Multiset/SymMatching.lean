/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Data.List.OneDegenerateOrder
public import TauCeti.Data.Sym.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Sublists
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Symmetric-Power Matching and One-Degenerate List Ordering Bridge

This module establishes interoperability between two combinatorial structures:

1. **One-degenerate list orderings and commutation equivalence**
   (`List.IsOneDegenerateOrder`, `List.CommEquiv` from `TauCeti.Data.List.OneDegenerateOrder`),
   proving that commutation equivalence is an equivalence relation on duplicate-free lists
   (with reflexivity requiring no irreflexivity assumption and transitivity requiring no symmetry
   assumption), that one-degeneracy is invariant under commutation equivalence on duplicate-free
   lists and hereditary under sublists, and that commutation- and rotation-invariant functions
   descend across the entire multiset fiber of a duplicate-free one-degenerate list.
2. **Unordered-tuple products and matchings**
   (`Sym.pi`, `Sym.piEquiv`, `Sym.matchingTuple`, `Sym.piInterEquiv` from `TauCeti.Data.Sym.Pi`),
   identifying the ordered-list multiset fiber of every point parametrized by `Sym.piEquiv` with
   `Equiv.Perm (Fin n)` of exact cardinality `n!`, developing the coordinate-recovery,
   matching-inversion, reindexing, self-intersection, and diagonal-permanent API for
   `Sym.matchingTuple` and `Sym.piInterEquiv`, and bridging one-degenerate descent onto the
   `n!`-element multiset fibers of `Sym.piEquiv` and `Sym.matchingTuple`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Data.Multiset.oneDegenerateOrder_commEquiv_invariant`: invariance of
  `List.IsOneDegenerateOrder adj` under `List.CommEquiv adj` on duplicate-free lists.
* `PaperLib.Data.Multiset.eq_on_multisetFiber_of_isOneDegenerateOrder`: descent of
  commutation- and rotation-invariant functions across a multiset fiber containing a
  duplicate-free one-degenerate ordering.
* `PaperLib.Data.Multiset.symPiEquivMultisetFiberEquivPerm` and
  `PaperLib.Data.Multiset.symPiEquiv_multisetFiber_card`: explicit bijection with
  `Equiv.Perm (Fin n)` and exact cardinality `n!` for the ordered-list multiset fiber of any
  `Sym.piEquiv hA x`.
* `PaperLib.Data.Multiset.eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder`: bridge
  showing commutation- and rotation-invariant functions are constant across all `n!` lists in a
  `Sym.piEquiv` multiset fiber admitting a one-degenerate ordering.
* `PaperLib.Data.Multiset.matchingTuple_piInterEquiv_simp`,
  `PaperLib.Data.Multiset.matchingSwapEquiv`, and
  `PaperLib.Data.Multiset.permanent_diag_natCard_eq_prod`: inversion, swap symmetry,
  coordinate recovery, diagonal permanent identity, and concrete `Fin 2`/`Fin 3` witnesses.
-/

public section

namespace PaperLib.Data.Multiset

/-! ### Section 1: Equivalence and structural properties of `List.CommEquiv` -/

section CommEquivAPI

variable {α : Type*} {adj : α → α → Prop}

/-- In any list containing two distinct elements, they occur in at least one relative order as a
two-element sublist. -/
private lemma sublist_pair_or_swap_of_mem_of_ne {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    [x, y].Sublist l ∨ [y, x].Sublist l := by
  induction l with
  | nil => simp at hx
  | cons c t ih =>
    rcases List.mem_cons.1 hx with rfl | hxt
    · rcases List.mem_cons.1 hy with hxy | hyt
      · exact absurd hxy.symm hne
      · exact Or.inl (List.Sublist.cons_cons x (List.singleton_sublist.2 hyt))
    · rcases List.mem_cons.1 hy with rfl | hyt
      · exact Or.inr (List.Sublist.cons_cons y (List.singleton_sublist.2 hxt))
      · rcases ih hxt hyt with hxy | hyx
        · exact Or.inl (hxy.cons c)
        · exact Or.inr (hyx.cons c)

/-- In a list `l₁ ++ x :: y :: l₂`, any two-element sublist `[u, v]` other than `[x, y]` itself
remains a sublist after swapping the adjacent elements `x` and `y`. -/
private lemma sublist_pair_swap_adjacent_of_ne {l₁ l₂ : List α} {x y u v : α}
    (h : [u, v].Sublist (l₁ ++ x :: y :: l₂)) (hne : ¬ (u = x ∧ v = y)) :
    [u, v].Sublist (l₁ ++ y :: x :: l₂) := by
  obtain ⟨a, b, hab, ha, hb⟩ := List.sublist_append_iff.1 h
  rcases a with _ | ⟨a₁, _ | ⟨a₂, a'⟩⟩
  · simp only [List.nil_append] at hab
    subst hab
    refine List.Sublist.trans ?_ (List.sublist_append_right l₁ _)
    rcases List.sublist_cons_iff.1 hb with hb1 | ⟨r, hr, hrb⟩
    · rcases List.sublist_cons_iff.1 hb1 with hb2 | ⟨r, hr, hrb⟩
      · exact (hb2.cons x).cons y
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact List.Sublist.cons_cons u (hrb.cons x)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      rcases List.sublist_cons_iff.1 hrb with hrb1 | ⟨s, hs, _⟩
      · exact (List.Sublist.cons_cons u hrb1).cons y
      · obtain ⟨rfl, -⟩ := List.cons.inj hs
        exact absurd ⟨rfl, rfl⟩ hne
  · rcases b with _ | ⟨b₁, b'⟩
    · simp at hab
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hab
      obtain ⟨rfl, rfl, rfl⟩ := hab
      have hv : v ∈ y :: x :: l₂ := by
        have hmem : v ∈ x :: y :: l₂ := List.singleton_sublist.1 hb
        simpa [List.mem_cons, or_left_comm, or_comm] using hmem
      exact List.Sublist.append ha (List.singleton_sublist.2 hv)
  · rcases a' with _ | ⟨a₃, a''⟩
    · rcases b with _ | ⟨b₁, b'⟩
      · simp only [List.append_nil] at hab
        rw [hab]
        exact ha.trans (List.sublist_append_left l₁ _)
      · have := congrArg List.length hab
        simp at this
    · have := congrArg List.length hab
      simp at this

/-- Commutation-equivalent lists are permutations of one another. -/
theorem commEquiv_perm {l l' : List α} (hce : List.CommEquiv adj l l') :
    l.Perm l' :=
  (List.commEquiv_iff.1 hce).1

/-- Commutation-equivalent lists have the same underlying multiset. -/
theorem commEquiv_coe_multiset {l l' : List α} (hce : List.CommEquiv adj l l') :
    (l : Multiset α) = (l' : Multiset α) :=
  Multiset.coe_eq_coe.2 (commEquiv_perm hce)

/-- Commutation-equivalent lists have the same length. -/
theorem commEquiv_length {l l' : List α} (hce : List.CommEquiv adj l l') :
    l.length = l'.length :=
  (commEquiv_perm hce).length_eq

/-- Duplicate-freeness is preserved by commutation equivalence. -/
theorem commEquiv_nodup_iff {l l' : List α} (hce : List.CommEquiv adj l l') :
    l.Nodup ↔ l'.Nodup :=
  (commEquiv_perm hce).nodup_iff

/-- Commutation-equivalent lists of length `n` represent the same element of `Sym α n`. -/
theorem commEquiv_sym_eq {n : ℕ} {l l' : List α} (hce : List.CommEquiv adj l l')
    (hl : l.length = n) :
    (⟨(l : Multiset α), by simpa using hl⟩ : Sym α n) =
      ⟨(l' : Multiset α), by simpa [← commEquiv_length hce] using hl⟩ :=
  Subtype.ext (commEquiv_coe_multiset hce)

/-- Commutation equivalence is reflexive on duplicate-free lists, without requiring `adj` to be
irreflexive. -/
theorem commEquiv_refl_of_nodup {l : List α} (hnd : l.Nodup) :
    List.CommEquiv adj l l := by
  refine List.commEquiv_iff.2 ⟨List.Perm.refl l, fun x y hxy hyx => ?_⟩
  obtain rfl := List.eq_of_sublist_pair_of_sublist_pair hnd hxy hyx
  exact absurd hxy (List.nodup_iff_sublist.1 hnd x)

/-- Commutation equivalence is symmetric whenever the adjacency relation is symmetric. -/
theorem commEquiv_symm (hsymm : ∀ x y, adj x y → adj y x) {l l' : List α}
    (hce : List.CommEquiv adj l l') :
    List.CommEquiv adj l' l := by
  obtain ⟨hp, hrel⟩ := List.commEquiv_iff.1 hce
  exact List.commEquiv_iff.2 ⟨hp.symm, fun x y hxy hyx hadj => hrel y x hyx hxy (hsymm x y hadj)⟩

/-- For a symmetric adjacency relation, commutation equivalence is symmetric as an equivalence. -/
theorem commEquiv_comm (hsymm : ∀ x y, adj x y → adj y x) {l l' : List α} :
    List.CommEquiv adj l l' ↔ List.CommEquiv adj l' l :=
  ⟨commEquiv_symm hsymm, commEquiv_symm hsymm⟩

/-- Commutation equivalence is transitive on duplicate-free lists, without requiring `adj` to be
symmetric. -/
theorem commEquiv_trans_of_nodup {l₁ l₂ l₃ : List α} (hnd : l₁.Nodup)
    (h₁₂ : List.CommEquiv adj l₁ l₂) (h₂₃ : List.CommEquiv adj l₂ l₃) :
    List.CommEquiv adj l₁ l₃ := by
  obtain ⟨hp₁₂, hr₁₂⟩ := List.commEquiv_iff.1 h₁₂
  obtain ⟨hp₂₃, hr₂₃⟩ := List.commEquiv_iff.1 h₂₃
  refine List.commEquiv_iff.2 ⟨hp₁₂.trans hp₂₃, fun x y hxy hyx => ?_⟩
  have hne : x ≠ y := by
    rintro rfl
    exact List.nodup_iff_sublist.1 hnd x hxy
  have hx₂ : x ∈ l₂ := hp₁₂.subset (hxy.subset (by simp))
  have hy₂ : y ∈ l₂ := hp₁₂.subset (hxy.subset (by simp))
  rcases sublist_pair_or_swap_of_mem_of_ne hx₂ hy₂ hne with hxy₂ | hyx₂
  · exact hr₂₃ x y hxy₂ hyx
  · exact hr₁₂ x y hxy hyx₂

/-- Prepending a fresh letter preserves commutation equivalence. -/
theorem commEquiv_cons {m m' : List α} (hce : List.CommEquiv adj m m') {z : α} (hz : z ∉ m) :
    List.CommEquiv adj (z :: m) (z :: m') := by
  obtain ⟨hp, hrel⟩ := List.commEquiv_iff.1 hce
  have hz' : z ∉ m' := fun h => hz (hp.symm.subset h)
  refine List.commEquiv_iff.2 ⟨hp.cons z, fun x y hxy hyx => ?_⟩
  rcases List.sublist_cons_iff.1 hxy with hxy' | ⟨r, hr, hrx⟩
  · rcases List.sublist_cons_iff.1 hyx with hyx' | ⟨s, hs, _⟩
    · exact hrel x y hxy' hyx'
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      exact absurd (hxy'.subset (by simp)) hz
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
    rcases List.sublist_cons_iff.1 hyx with hyx' | ⟨s, hs, _⟩
    · exact absurd (hyx'.subset (by simp)) hz'
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      exact absurd (List.singleton_sublist.1 hrx) hz

/-- Swapping two adjacent non-adjacent letters in a duplicate-free list yields a
commutation-equivalent list. -/
theorem commEquiv_swap_adjacent {l₁ l₂ : List α} {x y : α}
    (hnd : (l₁ ++ x :: y :: l₂).Nodup) (hadj : ¬ adj x y) :
    List.CommEquiv adj (l₁ ++ x :: y :: l₂) (l₁ ++ y :: x :: l₂) := by
  have hp : (l₁ ++ x :: y :: l₂).Perm (l₁ ++ y :: x :: l₂) :=
    (List.Perm.swap y x l₂).append_left l₁
  have hnd' : (l₁ ++ y :: x :: l₂).Nodup := hp.nodup_iff.1 hnd
  refine List.commEquiv_iff.2 ⟨hp, fun u v huv hvu => ?_⟩
  by_cases hxy : u = x ∧ v = y
  · rcases hxy with ⟨rfl, rfl⟩
    exact hadj
  · have huv' : [u, v].Sublist (l₁ ++ y :: x :: l₂) :=
      sublist_pair_swap_adjacent_of_ne huv hxy
    obtain rfl := List.eq_of_sublist_pair_of_sublist_pair hnd' huv' hvu
    exact absurd huv' (List.nodup_iff_sublist.1 hnd' u)

end CommEquivAPI

/-! ### Section 2: Invariance, hereditary closure, and descent for `List.IsOneDegenerateOrder` -/

section OneDegenerateAPI

variable {α β : Type*} {adj : α → α → Prop}

/-- **Invariance of one-degeneracy under commutation equivalence.** If `S` is a duplicate-free
one-degenerate ordering for `adj` and `S'` is commutation-equivalent to `S`, then `S'` is also
a one-degenerate ordering for `adj`. -/
theorem oneDegenerateOrder_commEquiv_invariant {α : Type*} {adj : α → α → Prop}
    {S S' : List α} (hnd : S.Nodup) (hce : List.CommEquiv adj S S')
    (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj S' := by
  obtain ⟨hp, hrel⟩ := List.commEquiv_iff.1 hce
  have hnd' : S'.Nodup := hp.nodup_iff.1 hnd
  refine List.isOneDegenerateOrder_iff.2 fun S₁' z S₂' hS' x hx y hy hzx hzy => ?_
  have hzS : z ∈ S := hp.symm.subset (by simp [hS'])
  obtain ⟨S₁, S₂, hS⟩ := List.append_of_mem hzS
  have hsub_before : ∀ w ∈ S₁', adj z w → w ∈ S₁ := by
    intro w hw hzw
    have hne : w ≠ z := by
      rintro rfl
      rw [hS', List.nodup_append] at hnd'
      exact hnd'.2.2 w hw w (by simp) rfl
    have hwS : w ∈ S := hp.symm.subset (by simp [hS', hw])
    rw [hS] at hwS
    rcases List.mem_append.1 hwS with hw₁ | hw₂
    · exact hw₁
    · rcases List.mem_cons.1 hw₂ with rfl | hw₂'
      · exact absurd rfl hne
      · exfalso
        have hzw_sub : [z, w].Sublist S := by
          rw [hS]
          exact (List.Sublist.cons_cons z (List.singleton_sublist.2 hw₂')).trans
            (List.sublist_append_right S₁ _)
        have hwz_sub : [w, z].Sublist S' := by
          rw [hS']
          exact List.Sublist.append (List.singleton_sublist.2 hw)
            (List.singleton_sublist.2 (by simp))
        exact hrel z w hzw_sub hwz_sub hzw
  exact (List.isOneDegenerateOrder_iff.1 h) S₁ z S₂ hS x (hsub_before x hx hzx)
    y (hsub_before y hy hzy) hzx hzy

/-- For a symmetric adjacency relation on duplicate-free lists, commutation-equivalent lists are
one-degenerate together. -/
theorem oneDegenerateOrder_commEquiv_iff (hsymm : ∀ x y, adj x y → adj y x)
    {S S' : List α} (hnd : S.Nodup) (hce : List.CommEquiv adj S S') :
    List.IsOneDegenerateOrder adj S ↔ List.IsOneDegenerateOrder adj S' :=
  ⟨oneDegenerateOrder_commEquiv_invariant hnd hce,
    oneDegenerateOrder_commEquiv_invariant ((commEquiv_nodup_iff hce).1 hnd)
      (commEquiv_symm hsymm hce)⟩

/-- Every singleton list is a one-degenerate ordering. -/
theorem isOneDegenerateOrder_singleton (a : α) :
    List.IsOneDegenerateOrder adj [a] := by
  simpa using (List.isOneDegenerateOrder_nil (adj := adj)).append_singleton
    (z := a) (fun x hx => by simp at hx)

/-- Every two-element list is a one-degenerate ordering. -/
theorem isOneDegenerateOrder_pair (a b : α) :
    List.IsOneDegenerateOrder adj [a, b] := by
  have h1 : List.IsOneDegenerateOrder adj ([a] ++ [b]) :=
    (isOneDegenerateOrder_singleton a).append_singleton fun x hx y hy _ _ => by
      simp only [List.mem_singleton] at hx hy
      exact hx.trans hy.symm
  simpa using h1

/-- One-degeneracy is hereditary under taking sublists. -/
theorem isOneDegenerateOrder_of_sublist {T S : List α} (hsub : T.Sublist S)
    (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj T := by
  refine List.isOneDegenerateOrder_iff.2 fun T₁ z T₂ hT x hx y hy hzx hzy => ?_
  rw [hT] at hsub
  obtain ⟨L₁, L₂, hS, hsub₁, hsub₂⟩ := List.append_sublist_iff.1 hsub
  have hsub₂' : ([z] ++ T₂).Sublist L₂ := by simpa using hsub₂
  obtain ⟨M₁, M₂, hL₂, hsubz, -⟩ := List.append_sublist_iff.1 hsub₂'
  have hzM₁ : z ∈ M₁ := List.singleton_sublist.1 hsubz
  obtain ⟨N₁, N₂, hM₁⟩ := List.append_of_mem hzM₁
  have hS' : S = (L₁ ++ N₁) ++ z :: (N₂ ++ M₂) := by
    rw [hS, hL₂, hM₁]
    simp [List.append_assoc]
  exact (List.isOneDegenerateOrder_iff.1 h) (L₁ ++ N₁) z (N₂ ++ M₂) hS'
    x (List.mem_append_left N₁ (hsub₁.subset hx))
    y (List.mem_append_left N₁ (hsub₁.subset hy)) hzx hzy

/-- Every prefix of a one-degenerate ordering is one-degenerate. -/
theorem isOneDegenerateOrder_of_prefix {T S : List α} (hp : T <+: S)
    (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj T :=
  isOneDegenerateOrder_of_sublist hp.sublist h

/-- Every suffix of a one-degenerate ordering is one-degenerate. -/
theorem isOneDegenerateOrder_of_suffix {T S : List α} (hs : T <:+ S)
    (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj T :=
  isOneDegenerateOrder_of_sublist hs.sublist h

/-- Dropping the head of a one-degenerate ordering preserves one-degeneracy. -/
theorem isOneDegenerateOrder_tail {S : List α} (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj S.tail :=
  isOneDegenerateOrder_of_sublist (List.tail_sublist S) h

/-- Erasing an element from a one-degenerate ordering preserves one-degeneracy. -/
theorem isOneDegenerateOrder_erase [DecidableEq α] {S : List α} (a : α)
    (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj (S.erase a) :=
  isOneDegenerateOrder_of_sublist List.erase_sublist h

/-- Filtering a one-degenerate ordering preserves one-degeneracy. -/
theorem isOneDegenerateOrder_filter {S : List α} (p : α → Bool)
    (h : List.IsOneDegenerateOrder adj S) :
    List.IsOneDegenerateOrder adj (S.filter p) :=
  isOneDegenerateOrder_of_sublist List.filter_sublist h

/-- **Multiset-fiber descent for one-degenerate orderings.** If the ordered-list fiber of a
multiset `m` contains a duplicate-free one-degenerate ordering `S` for a symmetric relation
`adj`, then any function `φ : List α → β` that is invariant under commutation equivalence and
cyclic rotation takes the same value on every list in the multiset fiber of `m`. -/
theorem eq_on_multisetFiber_of_isOneDegenerateOrder (hsymm : ∀ x y, adj x y → adj y x)
    {m : Multiset α} {S : List α} (hSm : (S : Multiset α) = m)
    (hnd : S.Nodup) (hel : List.IsOneDegenerateOrder adj S) (φ : List α → β)
    (hcomm : ∀ l l' : List α, (l : Multiset α) = m → List.CommEquiv adj l l' → φ l = φ l')
    (hrot : ∀ a t, ((a :: t : List α) : Multiset α) = m → φ (a :: t) = φ (t ++ [a]))
    {l l' : List α} (hl : (l : Multiset α) = m) (hl' : (l' : Multiset α) = m) :
    φ l = φ l' :=
  List.eq_of_isOneDegenerateOrder hsymm hnd hel φ
    (fun l₁ l₂ hp hce => hcomm l₁ l₂ ((Multiset.coe_eq_coe.2 hp).trans hSm) hce)
    (fun a t hp => hrot a t ((Multiset.coe_eq_coe.2 hp).trans hSm))
    (Multiset.coe_eq_coe.1 (hl.trans hSm.symm))
    (Multiset.coe_eq_coe.1 (hl'.trans hSm.symm))

/-- Equivalent constant-value formulation of `eq_on_multisetFiber_of_isOneDegenerateOrder`: there
exists a single value `c : β` taken by `φ` on every list in the multiset fiber of `m`. -/
theorem exists_const_on_multisetFiber_of_isOneDegenerateOrder (hsymm : ∀ x y, adj x y → adj y x)
    {m : Multiset α} (hdeg : ∃ S : List α, (S : Multiset α) = m ∧ S.Nodup ∧
      List.IsOneDegenerateOrder adj S)
    (φ : List α → β)
    (hcomm : ∀ l l' : List α, (l : Multiset α) = m → List.CommEquiv adj l l' → φ l = φ l')
    (hrot : ∀ a t, ((a :: t : List α) : Multiset α) = m → φ (a :: t) = φ (t ++ [a])) :
    ∃ c : β, ∀ l : List α, (l : Multiset α) = m → φ l = c := by
  obtain ⟨S, hSm, hnd, hel⟩ := hdeg
  exact ⟨φ S, fun l hl =>
    eq_on_multisetFiber_of_isOneDegenerateOrder hsymm hSm hnd hel φ hcomm hrot hl hSm⟩

end OneDegenerateAPI

/-! ### Section 3: `Sym.piEquiv` multiset fibers, cardinality, and 1-degenerate bridge -/

section SymPiFiberAPI

variable {α β : Type*} {n : ℕ} {A : Fin n → Set α}

/-- Choosing one element from each member of a pairwise disjoint family produces an injective
tuple `Fin n → α`. -/
theorem symPiEquiv_val_injective (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    Function.Injective fun i : Fin n => (x i : α) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  exact Set.disjoint_left.1 (hA hne) (x i).2 (hij ▸ (x j).2)

/-- The multiset underlying `Sym.piEquiv hA x` has no duplicates. -/
theorem symPiEquiv_nodup (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    ((Sym.piEquiv hA x : Sym α n) : Multiset α).Nodup := by
  rw [Sym.coe_piEquiv_apply, Sym.coe_ofFn]
  exact List.nodup_ofFn.2 (symPiEquiv_val_injective hA x)

/-- Every ordered list in the multiset fiber of `Sym.piEquiv hA x` is duplicate-free. -/
theorem nodup_of_mem_symPiEquiv_multisetFiber (hA : Pairwise (Function.onFun Disjoint A))
    (x : ∀ i, ↥(A i)) {l : List α}
    (hl : (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α)) :
    l.Nodup :=
  Multiset.coe_nodup.1 (hl ▸ symPiEquiv_nodup hA x)

/-- Every ordered list in the multiset fiber of `Sym.piEquiv hA x` has length `n`. -/
theorem length_of_mem_symPiEquiv_multisetFiber (hA : Pairwise (Function.onFun Disjoint A))
    (x : ∀ i, ↥(A i)) {l : List α}
    (hl : (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α)) :
    l.length = n := by
  simpa using congrArg Multiset.card hl

/-- Filtering the multiset underlying `Sym.piEquiv hA x` by membership in `A i` recovers the
singleton `{(x i : α)}`. -/
theorem symPiEquiv_filter_eq_singleton (hA : Pairwise (Function.onFun Disjoint A))
    (x : ∀ i, ↥(A i)) (i : Fin n) [DecidablePred (· ∈ A i)] :
    Multiset.filter (· ∈ A i) ((Sym.piEquiv hA x : Sym α n) : Multiset α) = {(x i : α)} := by
  apply (Multiset.Nodup.ext ((symPiEquiv_nodup hA x).filter _) (Multiset.nodup_singleton _)).2
  intro b
  rw [Multiset.mem_filter, Multiset.mem_singleton, Sym.mem_coe, Sym.coe_piEquiv_apply,
    Sym.mem_ofFn]
  constructor
  · rintro ⟨⟨j, rfl⟩, hbi⟩
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hA hne) (x j).2 hbi
    subst hji
    rfl
  · rintro rfl
    exact ⟨⟨i, rfl⟩, (x i).2⟩

/-- For a pairwise disjoint family `A : Fin n → Set α`, the cardinality of `Sym.pi A` equals the
product of the cardinalities of the members `A i`. -/
theorem natCard_sym_pi (hA : Pairwise (Function.onFun Disjoint A)) :
    Nat.card ↥(Sym.pi A) = ∏ i : Fin n, Nat.card ↥(A i) := by
  rw [← Nat.card_congr (Sym.piEquiv hA), Nat.card_pi]

/-- Helper producing an element of the `Sym.piEquiv hA x` multiset fiber from a permutation
`σ : Equiv.Perm (Fin n)`. -/
private def permToSymPiFiber (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i))
    (σ : Equiv.Perm (Fin n)) :
    {l : List α // (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α)} :=
  ⟨List.ofFn fun i => (x (σ i) : α), by
    rw [Sym.coe_piEquiv_apply, ← Sym.coe_ofFn]
    exact congrArg (fun s : Sym α n => (s : Multiset α))
      (Sym.ofFn_comp_perm σ fun i => (x i : α))⟩

/-- **Bijection between permutations of `Fin n` and the ordered-list multiset fiber of
`Sym.piEquiv hA x`.** Each permutation `σ` lists the chosen points in the order `i ↦ x (σ i)`. -/
noncomputable def symPiEquivMultisetFiberEquivPerm
    (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    Equiv.Perm (Fin n) ≃
      {l : List α // (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α)} :=
  Equiv.ofBijective (permToSymPiFiber hA x) <| by
    refine ⟨?_, ?_⟩
    · intro σ τ hστ
      have hlist : (List.ofFn fun i => (x (σ i) : α)) = List.ofFn fun i => (x (τ i) : α) :=
        congrArg Subtype.val hστ
      have hfun : (fun i => (x (σ i) : α)) = fun i => (x (τ i) : α) :=
        List.ofFn_inj.1 hlist
      exact Equiv.ext fun i => symPiEquiv_val_injective hA x (congrFun hfun i)
    · rintro ⟨l, hl⟩
      have hlen : l.length = n := length_of_mem_symPiEquiv_multisetFiber hA x hl
      let f : Fin n → α := fun i => l.get (i.cast hlen.symm)
      have hf_list : List.ofFn f = l := by
        apply List.ext_get (by simp [hlen])
        intro i hi₁ hi₂
        simp [f]
      have hsym : Sym.ofFn (fun i => (x i : α)) = Sym.ofFn f := by
        apply Sym.coe_injective
        rw [Sym.coe_ofFn, Sym.coe_ofFn, hf_list, hl, Sym.coe_piEquiv_apply, Sym.coe_ofFn]
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1 hsym
      refine ⟨σ, Subtype.ext ?_⟩
      change List.ofFn (fun i => (x (σ i) : α)) = l
      rw [← hf_list]
      exact congrArg List.ofFn hσ

/-- Evaluation of `symPiEquivMultisetFiberEquivPerm` on a permutation `σ`. -/
@[simp]
theorem symPiEquivMultisetFiberEquivPerm_apply
    (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) (σ : Equiv.Perm (Fin n)) :
    (symPiEquivMultisetFiberEquivPerm hA x σ : List α) =
      List.ofFn fun i => (x (σ i) : α) := by
  rfl

/-- Applying the inverse of `symPiEquivMultisetFiberEquivPerm` to the canonical list
`List.ofFn (fun i => (x (σ i) : α))` recovers `σ`. -/
theorem symPiEquivMultisetFiberEquivPerm_symm_ofFn
    (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) (σ : Equiv.Perm (Fin n))
    (hl : (List.ofFn (fun i => (x (σ i) : α)) : Multiset α) =
      ((Sym.piEquiv hA x : Sym α n) : Multiset α)) :
    (symPiEquivMultisetFiberEquivPerm hA x).symm
      ⟨List.ofFn fun i => (x (σ i) : α), hl⟩ = σ := by
  exact (symPiEquivMultisetFiberEquivPerm hA x).symm_apply_apply σ

/-- **Exact cardinality of the ordered-list multiset fiber of `Sym.piEquiv`.** For any pairwise
disjoint family `A : Fin n → Set α` and choice `x : ∀ i, ↥(A i)`, there are exactly `n!` ordered
lists whose underlying multiset equals `(Sym.piEquiv hA x : Multiset α)`. -/
theorem symPiEquiv_multisetFiber_card {α : Type*} {n : ℕ} {A : Fin n → Set α}
    (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    Nat.card {l : List α // (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α)} =
      n.factorial := by
  rw [← Nat.card_congr (symPiEquivMultisetFiberEquivPerm hA x), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- **Bridge theorem for `Sym.piEquiv` multiset fibers.** If `adj` is symmetric and the multiset
fiber of `Sym.piEquiv hA x` contains a one-degenerate ordering, then any commutation- and
rotation-invariant function `φ : List α → β` is constant across all `n!` lists in that
`Sym.piEquiv` multiset fiber. -/
theorem eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder
    (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i))
    {adj : α → α → Prop} (hsymm : ∀ a b, adj a b → adj b a)
    (hdeg : ∃ S : List α,
      (S : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α) ∧
        List.IsOneDegenerateOrder adj S)
    (φ : List α → β)
    (hcomm : ∀ l l' : List α,
      (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α) →
        List.CommEquiv adj l l' → φ l = φ l')
    (hrot : ∀ a t,
      ((a :: t : List α) : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α) →
        φ (a :: t) = φ (t ++ [a]))
    {l l' : List α}
    (hl : (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α))
    (hl' : (l' : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α)) :
    φ l = φ l' := by
  obtain ⟨S, hSm, hel⟩ := hdeg
  exact eq_on_multisetFiber_of_isOneDegenerateOrder hsymm hSm
    (nodup_of_mem_symPiEquiv_multisetFiber hA x hSm) hel φ hcomm hrot hl hl'

/-- Permutation-indexed form of `eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder`: any
two reindexings `List.ofFn (fun i => (x (σ i) : α))` and `List.ofFn (fun i => (x (τ i) : α))`
yield the same value under `φ`. -/
theorem eq_ofFn_comp_perm_of_isOneDegenerateOrder
    (hA : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i))
    {adj : α → α → Prop} (hsymm : ∀ a b, adj a b → adj b a)
    (hdeg : ∃ S : List α,
      (S : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α) ∧
        List.IsOneDegenerateOrder adj S)
    (φ : List α → β)
    (hcomm : ∀ l l' : List α,
      (l : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α) →
        List.CommEquiv adj l l' → φ l = φ l')
    (hrot : ∀ a t,
      ((a :: t : List α) : Multiset α) = ((Sym.piEquiv hA x : Sym α n) : Multiset α) →
        φ (a :: t) = φ (t ++ [a]))
    (σ τ : Equiv.Perm (Fin n)) :
    φ (List.ofFn fun i => (x (σ i) : α)) = φ (List.ofFn fun i => (x (τ i) : α)) :=
  eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder hA x hsymm hdeg φ hcomm hrot
    (symPiEquivMultisetFiberEquivPerm hA x σ).2
    (symPiEquivMultisetFiberEquivPerm hA x τ).2

end SymPiFiberAPI

/-! ### Section 4: `Sym.matchingTuple` and `Sym.piInterEquiv` interoperability API -/

section MatchingTupleAPI

variable {α β : Type*} {n : ℕ} {A B : Fin n → Set α}

/-- Simplification rule inverting `Sym.piInterEquiv` on `Sym.matchingTuple`. -/
@[simp]
theorem matchingTuple_piInterEquiv_simp {α : Type*} {n : ℕ} {A B : Fin n → Set α}
    (hA : Pairwise (Function.onFun Disjoint A))
    (hB : Pairwise (Function.onFun Disjoint B))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    (Sym.piInterEquiv hA hB).symm (Sym.matchingTuple p) = p := by
  rw [← Sym.piInterEquiv_apply hA hB p, Equiv.symm_apply_apply]

/-- Applying `Sym.matchingTuple` to the inverse of `Sym.piInterEquiv` recovers the input. -/
@[simp]
theorem matchingTuple_piInterEquiv_symm_apply
    (hA : Pairwise (Function.onFun Disjoint A))
    (hB : Pairwise (Function.onFun Disjoint B))
    (s : ↥(Sym.pi A ∩ Sym.pi B)) :
    Sym.matchingTuple ((Sym.piInterEquiv hA hB).symm s) = s := by
  rw [← Sym.piInterEquiv_apply hA hB, Equiv.apply_symm_apply]

/-- The multiset underlying `Sym.matchingTuple p` is the list of chosen points of `p`. -/
theorem coe_matchingTuple_multiset
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    ((Sym.matchingTuple p : Sym α n) : Multiset α) =
      ↑(List.ofFn fun i => (p.2 i : α)) := by
  rw [Sym.coe_matchingTuple_apply, Sym.coe_ofFn]

/-- The multiset underlying `Sym.piInterEquiv hA hB p` is the list of chosen points of `p`. -/
theorem coe_piInterEquiv_multiset
    (hA : Pairwise (Function.onFun Disjoint A))
    (hB : Pairwise (Function.onFun Disjoint B))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    (((Sym.piInterEquiv hA hB p : ↥(Sym.pi A ∩ Sym.pi B)) : Sym α n) : Multiset α) =
      ↑(List.ofFn fun i => (p.2 i : α)) := by
  rw [Sym.piInterEquiv_apply, coe_matchingTuple_multiset]

/-- When `A` is pairwise disjoint, the multiset underlying `Sym.matchingTuple p` is
duplicate-free. -/
theorem matchingTuple_nodup (hA : Pairwise (Function.onFun Disjoint A))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    ((Sym.matchingTuple p : Sym α n) : Multiset α).Nodup := by
  let x : ∀ i, ↥(A i) := fun i => ⟨(p.2 i : α), (p.2 i).2.1⟩
  have hEq : (Sym.matchingTuple p : Sym α n) = (Sym.piEquiv hA x : Sym α n) := by
    rw [Sym.coe_matchingTuple_apply, Sym.coe_piEquiv_apply]
  rw [hEq]
  exact symPiEquiv_nodup hA x

/-- Recovering the `A`-coordinates of `Sym.matchingTuple p` via `(Sym.piEquiv hA).symm`. -/
theorem piEquiv_symm_matchingTuple_fst (hA : Pairwise (Function.onFun Disjoint A))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    (Sym.piEquiv hA).symm ⟨(Sym.matchingTuple p : Sym α n), (Sym.matchingTuple p).2.1⟩ =
      fun i => ⟨(p.2 i : α), (p.2 i).2.1⟩ := by
  apply (Sym.piEquiv hA).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, Sym.coe_piEquiv_apply, Sym.coe_matchingTuple_apply]

/-- Recovering the `B`-coordinates of `Sym.matchingTuple p` via `(Sym.piEquiv hB).symm`: the
`j`-th coordinate is the `(p.1.symm j)`-th point of `p`. -/
theorem piEquiv_symm_matchingTuple_snd (hB : Pairwise (Function.onFun Disjoint B))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    (Sym.piEquiv hB).symm ⟨(Sym.matchingTuple p : Sym α n), (Sym.matchingTuple p).2.2⟩ =
      fun j => ⟨(p.2 (p.1.symm j) : α), by simpa using (p.2 (p.1.symm j)).2.2⟩ := by
  apply (Sym.piEquiv hB).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, Sym.coe_piEquiv_apply, Sym.coe_matchingTuple_apply]
  exact (Sym.ofFn_comp_perm p.1.symm fun i => (p.2 i : α)).symm

/-- Reindexing either family by a permutation of `Fin n` leaves `Sym.pi A ∩ Sym.pi B` unchanged. -/
theorem pi_inter_pi_comp_perm (σ τ : Equiv.Perm (Fin n)) :
    Sym.pi (A ∘ σ) ∩ Sym.pi (B ∘ τ) = Sym.pi A ∩ Sym.pi B := by
  rw [Sym.pi_comp_perm, Sym.pi_comp_perm]

/-- Swapping the roles of `A` and `B` in a matching by inverting the permutation and reindexing
the chosen points. -/
def matchingSwapEquiv (A B : Fin n → Set α) :
    ((σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) ≃
      ((τ : Equiv.Perm (Fin n)) × ∀ j, ↥(B j ∩ A (τ j))) where
  toFun p :=
    ⟨p.1.symm, fun j => ⟨(p.2 (p.1.symm j) : α),
      by simpa using (p.2 (p.1.symm j)).2.2, (p.2 (p.1.symm j)).2.1⟩⟩
  invFun q :=
    ⟨q.1.symm, fun i => ⟨(q.2 (q.1.symm i) : α),
      by simpa using (q.2 (q.1.symm i)).2.2, (q.2 (q.1.symm i)).2.1⟩⟩
  left_inv p := by
    rcases p with ⟨σ, f⟩
    refine Sigma.ext (Equiv.symm_symm σ) (heq_iff_eq.2 ?_)
    funext i
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv q := by
    rcases q with ⟨τ, g⟩
    refine Sigma.ext (Equiv.symm_symm τ) (heq_iff_eq.2 ?_)
    funext j
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- The permutation component of `matchingSwapEquiv A B p` is `p.1.symm`. -/
@[simp]
theorem matchingSwapEquiv_fst (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    (matchingSwapEquiv A B p).1 = p.1.symm := by
  rfl

/-- The `j`-th point value of `matchingSwapEquiv A B p` is the `(p.1.symm j)`-th point value of
`p`. -/
@[simp]
theorem matchingSwapEquiv_snd_val (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i)))
    (j : Fin n) :
    ((matchingSwapEquiv A B p).2 j : α) = (p.2 (p.1.symm j) : α) := by
  rfl

/-- The inverse of `matchingSwapEquiv A B` is `matchingSwapEquiv B A`. -/
theorem matchingSwapEquiv_symm_eq (A B : Fin n → Set α) :
    (matchingSwapEquiv A B).symm = matchingSwapEquiv B A := by
  rfl

/-- Swapping `A` and `B` via `matchingSwapEquiv` preserves the underlying unordered tuple of
`Sym.matchingTuple`. -/
theorem coe_matchingTuple_matchingSwapEquiv
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    (Sym.matchingTuple (matchingSwapEquiv A B p) : Sym α n) =
      (Sym.matchingTuple p : Sym α n) := by
  rw [Sym.coe_matchingTuple_apply, Sym.coe_matchingTuple_apply]
  exact Sym.ofFn_comp_perm p.1.symm fun i => (p.2 i : α)

/-- `matchingSwapEquiv` intertwines `Sym.piInterEquiv hA hB` and `Sym.piInterEquiv hB hA` along
the intersection-commutativity subtype equivalence. -/
theorem piInterEquiv_matchingSwapEquiv
    (hA : Pairwise (Function.onFun Disjoint A))
    (hB : Pairwise (Function.onFun Disjoint B))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    Sym.piInterEquiv hB hA (matchingSwapEquiv A B p) =
      Equiv.subtypeEquivRight (fun _ => and_comm) (Sym.piInterEquiv hA hB p) := by
  apply Subtype.ext
  rw [Sym.piInterEquiv_apply, Sym.piInterEquiv_apply]
  exact coe_matchingTuple_matchingSwapEquiv p

/-- Self-intersection of `Sym.pi A` is `Sym.pi A`. -/
theorem pi_inter_self (A : Fin n → Set α) :
    Sym.pi A ∩ Sym.pi A = Sym.pi A :=
  Set.inter_self (Sym.pi A)

/-- For a pairwise disjoint family `A`, every self-matching `(σ, f)` has permutation `σ = 1`. -/
theorem matching_self_fst_eq_one (hA : Pairwise (Function.onFun Disjoint A))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ A (σ i))) :
    p.1 = 1 := by
  refine Equiv.ext fun i => ?_
  by_contra hne
  exact Set.disjoint_left.1 (hA hne) (p.2 i).2.2 (p.2 i).2.1

/-- **Diagonal permanent identity.** For a pairwise disjoint family `A : Fin n → Set α` of finite
sets, the permanent of the pairwise intersection cardinality matrix `i, j ↦ #(A i ∩ A j)`
equals the product `∏ i, #(A i)`. -/
theorem permanent_diag_natCard_eq_prod (hA : Pairwise (Function.onFun Disjoint A))
    (hfin : ∀ i, (A i).Finite) :
    (Matrix.of fun i j => Nat.card ↥(A i ∩ A j)).permanent =
      ∏ i : Fin n, Nat.card ↥(A i) := by
  rw [← Sym.natCard_pi_inter_pi hA hA (fun i _ => (hfin i).subset Set.inter_subset_left),
    pi_inter_self, natCard_sym_pi hA]

/-- Two unordered-tuple products `Sym.pi A` and `Sym.pi B` meet if and only if some permutation
`σ` pairs each `A i` with an intersecting `B (σ i)`. -/
theorem pi_inter_nonempty_iff :
    (Sym.pi A ∩ Sym.pi B).Nonempty ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, (A i ∩ B (σ i)).Nonempty := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨σ, x, hxA, hxB, -⟩ := Sym.exists_perm_of_mem_pi_inter_pi hs
    exact ⟨σ, fun i => ⟨x i, hxA i, hxB i⟩⟩
  · rintro ⟨σ, h⟩
    choose x hx using h
    exact ⟨Sym.ofFn x, Sym.ofFn_mem_pi_inter_pi (fun i => (hx i).1) (fun i => (hx i).2)⟩

/-- Exact cardinality `n!` of the ordered-list multiset fiber of `Sym.matchingTuple p` whenever
`A` is pairwise disjoint. -/
theorem matchingTuple_multisetFiber_card (hA : Pairwise (Function.onFun Disjoint A))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i))) :
    Nat.card {l : List α // (l : Multiset α) = ((Sym.matchingTuple p : Sym α n) : Multiset α)} =
      n.factorial := by
  let x : ∀ i, ↥(A i) := fun i => ⟨(p.2 i : α), (p.2 i).2.1⟩
  have hEq : (Sym.matchingTuple p : Sym α n) = (Sym.piEquiv hA x : Sym α n) := by
    rw [Sym.coe_matchingTuple_apply, Sym.coe_piEquiv_apply]
  simpa only [hEq] using symPiEquiv_multisetFiber_card hA x

/-- **Bridge theorem for `Sym.matchingTuple` multiset fibers.** If `A` is pairwise disjoint,
`adj` is symmetric, and the multiset fiber of `Sym.matchingTuple p` contains a one-degenerate
ordering, then any commutation- and rotation-invariant function `φ : List α → β` is constant
across all `n!` lists in that matching's multiset fiber. -/
theorem eq_on_matchingTuple_multisetFiber_of_isOneDegenerateOrder
    (hA : Pairwise (Function.onFun Disjoint A))
    (p : (σ : Equiv.Perm (Fin n)) × ∀ i, ↥(A i ∩ B (σ i)))
    {adj : α → α → Prop} (hsymm : ∀ a b, adj a b → adj b a)
    (hdeg : ∃ S : List α,
      (S : Multiset α) = ((Sym.matchingTuple p : Sym α n) : Multiset α) ∧
        List.IsOneDegenerateOrder adj S)
    (φ : List α → β)
    (hcomm : ∀ l l' : List α,
      (l : Multiset α) = ((Sym.matchingTuple p : Sym α n) : Multiset α) →
        List.CommEquiv adj l l' → φ l = φ l')
    (hrot : ∀ a t,
      ((a :: t : List α) : Multiset α) = ((Sym.matchingTuple p : Sym α n) : Multiset α) →
        φ (a :: t) = φ (t ++ [a]))
    {l l' : List α}
    (hl : (l : Multiset α) = ((Sym.matchingTuple p : Sym α n) : Multiset α))
    (hl' : (l' : Multiset α) = ((Sym.matchingTuple p : Sym α n) : Multiset α)) :
    φ l = φ l' := by
  let x : ∀ i, ↥(A i) := fun i => ⟨(p.2 i : α), (p.2 i).2.1⟩
  have hEq : (Sym.matchingTuple p : Sym α n) = (Sym.piEquiv hA x : Sym α n) := by
    rw [Sym.coe_matchingTuple_apply, Sym.coe_piEquiv_apply]
  rw [hEq] at hdeg hcomm hrot hl hl'
  exact eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder hA x hsymm hdeg φ hcomm hrot hl hl'

end MatchingTupleAPI

/-! ### Section 5: Non-vacuity and sharpness witnesses in `Fin 2` and `Fin 3` -/

section Witnesses

/-- Adjacency relation of the 3-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
def pathThreeAdj (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

/-- Characterization of adjacency on the 3-vertex path graph. -/
@[simp]
theorem pathThreeAdj_iff (i j : Fin 3) :
    pathThreeAdj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  Iff.rfl

/-- Adjacency on the 3-vertex path graph is symmetric. -/
theorem pathThreeAdj_symm (i j : Fin 3) (h : pathThreeAdj i j) : pathThreeAdj j i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Positive witness: `[0, 1, 2]` is a one-degenerate ordering of the 3-vertex path graph. -/
theorem isOneDegenerateOrder_pathThree :
    List.IsOneDegenerateOrder pathThreeAdj [0, 1, 2] := by
  have h012 : List.IsOneDegenerateOrder pathThreeAdj ([0, 1] ++ [2]) :=
    (isOneDegenerateOrder_pair 0 1).append_singleton fun x hx y hy hzx hzy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  simpa using h012

/-- Positive commutation witness: `[1, 0, 2]` and `[1, 2, 0]` are commutation-equivalent
one-degenerate orderings of the 3-vertex path graph. -/
private theorem commEquiv_pathThree_witness :
    List.CommEquiv pathThreeAdj [1, 0, 2] [1, 2, 0] ∧
      List.IsOneDegenerateOrder pathThreeAdj [1, 0, 2] ∧
      List.IsOneDegenerateOrder pathThreeAdj [1, 2, 0] := by
  have hnd : ([1, 0, 2] : List (Fin 3)).Nodup := by decide
  have hce : List.CommEquiv pathThreeAdj [1, 0, 2] [1, 2, 0] := by
    simpa using commEquiv_swap_adjacent (adj := pathThreeAdj)
      (l₁ := [(1 : Fin 3)]) (l₂ := []) (x := 0) (y := 2) hnd (by simp)
  have h102 : List.IsOneDegenerateOrder pathThreeAdj [1, 0, 2] := by
    have h := (isOneDegenerateOrder_pair (adj := pathThreeAdj) 1 0).append_singleton
      (z := (2 : Fin 3)) fun x hx y hy hzx hzy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    simpa using h
  exact ⟨hce, h102, oneDegenerateOrder_commEquiv_invariant hnd hce h102⟩

/-- Non-vacuity witness for `symPiEquiv_multisetFiber_card` and
`eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder` on `Fin 3` with singleton families
`i ↦ {i}`: the multiset fiber has cardinality `6`, and every commutation- and rotation-invariant
function agrees on `[0, 1, 2]` and `[2, 1, 0]`. -/
private theorem pathThree_symPiEquiv_fiber_witness :
    let A : Fin 3 → Set (Fin 3) := fun i => {i}
    have hA : Pairwise (Function.onFun Disjoint A) := fun _ _ hne =>
      Set.disjoint_singleton.2 hne
    let x : ∀ i : Fin 3, ↥(A i) := fun i => ⟨i, rfl⟩
    Nat.card {l : List (Fin 3) //
      (l : Multiset (Fin 3)) = ((Sym.piEquiv hA x : Sym (Fin 3) 3) : Multiset (Fin 3))} = 6 ∧
    ∀ {β : Type*} (φ : List (Fin 3) → β),
      (∀ l l' : List (Fin 3),
        (l : Multiset (Fin 3)) = ((Sym.piEquiv hA x : Sym (Fin 3) 3) : Multiset (Fin 3)) →
          List.CommEquiv pathThreeAdj l l' → φ l = φ l') →
      (∀ a t, ((a :: t : List (Fin 3)) : Multiset (Fin 3)) =
        ((Sym.piEquiv hA x : Sym (Fin 3) 3) : Multiset (Fin 3)) → φ (a :: t) = φ (t ++ [a])) →
      φ [0, 1, 2] = φ [2, 1, 0] := by
  dsimp only
  have hA : Pairwise (Function.onFun Disjoint (fun i : Fin 3 => ({i} : Set (Fin 3)))) :=
    fun _ _ hne => Set.disjoint_singleton.2 hne
  let x : ∀ i : Fin 3, ↥({i} : Set (Fin 3)) := fun i => ⟨i, rfl⟩
  have hm012 : (([0, 1, 2] : List (Fin 3)) : Multiset (Fin 3)) =
      ((Sym.piEquiv hA x : Sym (Fin 3) 3) : Multiset (Fin 3)) := by
    rw [Sym.coe_piEquiv_apply, Sym.coe_ofFn]
    have hof : List.ofFn (fun i : Fin 3 => (x i : Fin 3)) = [0, 1, 2] := by decide
    rw [hof]
  have hm210 : (([2, 1, 0] : List (Fin 3)) : Multiset (Fin 3)) =
      ((Sym.piEquiv hA x : Sym (Fin 3) 3) : Multiset (Fin 3)) := by
    rw [← hm012]
    exact Multiset.coe_eq_coe.2 (by decide)
  refine ⟨(symPiEquiv_multisetFiber_card hA x).trans rfl, fun φ hcomm hrot => ?_⟩
  exact eq_on_symPiEquiv_multisetFiber_of_isOneDegenerateOrder hA x pathThreeAdj_symm
    ⟨[0, 1, 2], hm012, isOneDegenerateOrder_pathThree⟩ φ hcomm hrot hm012 hm210

/-- Adjacency relation of the complete 3-vertex graph (3-cycle) `K₃` on `Fin 3`. -/
def completeThreeAdj (i j : Fin 3) : Prop :=
  i ≠ j

/-- Characterization of adjacency on `K₃`. -/
@[simp]
theorem completeThreeAdj_iff (i j : Fin 3) :
    completeThreeAdj i j ↔ i ≠ j :=
  Iff.rfl

/-- Adjacency on `K₃` is symmetric. -/
theorem completeThreeAdj_symm (i j : Fin 3) (h : completeThreeAdj i j) :
    completeThreeAdj j i :=
  Ne.symm h

/-- For the complete adjacency relation `(· ≠ ·)`, commutation equivalence on duplicate-free
lists reduces to equality. -/
theorem eq_of_commEquiv_ne {α : Type*} {l l' : List α} (hnd : l.Nodup)
    (hce : List.CommEquiv (· ≠ ·) l l') :
    l = l' := by
  induction l generalizing l' with
  | nil => exact (List.perm_nil.1 (commEquiv_perm hce).symm).symm
  | cons a t ih =>
    obtain ⟨hp, hrel⟩ := List.commEquiv_iff.1 hce
    rcases l' with _ | ⟨b, t'⟩
    · exact absurd (List.perm_nil.1 hp) (List.cons_ne_nil a t)
    · have hab : a = b := by
        by_contra hne
        have hb : b ∈ t := by
          rcases List.mem_cons.1 (hp.symm.subset List.mem_cons_self) with rfl | hbt
          · exact absurd rfl hne
          · exact hbt
        have ha : a ∈ t' := by
          rcases List.mem_cons.1 (hp.subset List.mem_cons_self) with rfl | hat'
          · exact absurd rfl hne
          · exact hat'
        exact hrel a b (List.Sublist.cons_cons a (List.singleton_sublist.2 hb))
          (List.Sublist.cons_cons b (List.singleton_sublist.2 ha)) hne
      subst hab
      have hce' : List.CommEquiv (· ≠ ·) t t' :=
        List.commEquiv_iff.2 ⟨(List.perm_cons a).1 hp, fun x y hxy hyx =>
          hrel x y (hxy.cons a) (hyx.cons a)⟩
      exact congrArg (a :: ·) (ih (List.nodup_cons.1 hnd).2 hce')

/-- Negative sharpness witness: the 3-cycle `K₃` admits no duplicate-free one-degenerate
ordering of all 3 vertices. -/
theorem not_exists_nodup_isOneDegenerateOrder_completeThree :
    ¬ ∃ S : List (Fin 3),
      S.Nodup ∧ S.length = 3 ∧ List.IsOneDegenerateOrder completeThreeAdj S := by
  rintro ⟨S, hnd, hlen, hdeg⟩
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hEq := (List.isOneDegenerateOrder_iff.1 hdeg) [a, b] c [] rfl
      a (by simp) b (by simp) (Ne.symm hnd.1.2) (Ne.symm hnd.2.1)
    exact hnd.1.1 hEq
  · simp at hlen

/-- Sharpness witness for `eq_on_multisetFiber_of_isOneDegenerateOrder`: on the 3-cycle `K₃`,
cyclic orientation is both commutation-invariant and rotation-invariant on the multiset fiber of
`[0, 1, 2]`, yet distinguishes `[0, 1, 2]` from `[0, 2, 1]`. -/
theorem completeThree_not_const_of_commEquiv_and_rot :
    ∃ φ : List (Fin 3) → Bool,
      (∀ l l' : List (Fin 3),
        (l : Multiset (Fin 3)) = (([0, 1, 2] : List (Fin 3)) : Multiset (Fin 3)) →
          List.CommEquiv completeThreeAdj l l' → φ l = φ l') ∧
      (∀ a t, ((a :: t : List (Fin 3)) : Multiset (Fin 3)) =
        (([0, 1, 2] : List (Fin 3)) : Multiset (Fin 3)) → φ (a :: t) = φ (t ++ [a])) ∧
      φ [0, 1, 2] ≠ φ [0, 2, 1] := by
  let φ : List (Fin 3) → Bool := fun l =>
    decide (l = [0, 1, 2] ∨ l = [1, 2, 0] ∨ l = [2, 0, 1])
  refine ⟨φ, ?_, ?_, by decide⟩
  · intro l l' hl hce
    have hndm : (l : Multiset (Fin 3)).Nodup := by
      rw [hl]
      exact Multiset.coe_nodup.2 (by decide)
    have hnd : l.Nodup := Multiset.coe_nodup.1 hndm
    have hce' : List.CommEquiv (· ≠ ·) l l' := by
      obtain ⟨hp, hrel⟩ := List.commEquiv_iff.1 hce
      exact List.commEquiv_iff.2 ⟨hp, fun x y hxy hyx => hrel x y hxy hyx⟩
    rw [eq_of_commEquiv_ne hnd hce']
  · intro a t hat
    have hperm : (a :: t).Perm [0, 1, 2] := Multiset.coe_eq_coe.1 hat
    have hlen : t.length = 2 :=
      Nat.succ.inj (by simpa only [List.length_cons, List.length_nil] using hperm.length_eq)
    rcases t with _ | ⟨b, _ | ⟨c, _ | ⟨d, u⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · have hnd : ([a, b, c] : List (Fin 3)).Nodup := hperm.nodup_iff.2 (by decide)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hrot_triple : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → φ [x, y, z] = φ [y, z, x] := by
        decide
      exact hrot_triple a b c hnd.1.1 hnd.1.2 hnd.2.1
    · simp at hlen

/-- First pairwise disjoint family on `Fin 2 → Set ℕ` for the `2 × 2` permanent witness:
`A 0 = {0, 1, 2}` and `A 1 = {3, 4, 5, 6}`. -/
private def witnessFamA : Fin 2 → Set ℕ
  | 0 => {0, 1, 2}
  | 1 => {3, 4, 5, 6}

/-- Second pairwise disjoint family on `Fin 2 → Set ℕ` for the `2 × 2` permanent witness:
`B 0 = {0, 1, 3}` and `B 1 = {2, 4, 5, 6}`. -/
private def witnessFamB : Fin 2 → Set ℕ
  | 0 => {0, 1, 3}
  | 1 => {2, 4, 5, 6}

/-- Evaluation of `witnessFamA` at `0`. -/
private theorem witnessFamA_zero : witnessFamA 0 = {0, 1, 2} := by
  rfl

/-- Evaluation of `witnessFamA` at `1`. -/
private theorem witnessFamA_one : witnessFamA 1 = {3, 4, 5, 6} := by
  rfl

/-- Evaluation of `witnessFamB` at `0`. -/
private theorem witnessFamB_zero : witnessFamB 0 = {0, 1, 3} := by
  rfl

/-- Evaluation of `witnessFamB` at `1`. -/
private theorem witnessFamB_one : witnessFamB 1 = {2, 4, 5, 6} := by
  rfl

/-- `witnessFamA` is pairwise disjoint. -/
private theorem witnessFamA_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint witnessFamA) := by
  have h01 : Disjoint (witnessFamA 0) (witnessFamA 1) := Set.disjoint_left.2 fun x hx0 hx1 => by
    simp only [witnessFamA_zero, witnessFamA_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      at hx0 hx1
    omega
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact h01
  · exact h01.symm
  · exact absurd rfl hne

/-- `witnessFamB` is pairwise disjoint. -/
private theorem witnessFamB_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint witnessFamB) := by
  have h01 : Disjoint (witnessFamB 0) (witnessFamB 1) := Set.disjoint_left.2 fun x hx0 hx1 => by
    simp only [witnessFamB_zero, witnessFamB_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      at hx0 hx1
    omega
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact h01
  · exact h01.symm
  · exact absurd rfl hne

private lemma witness_inter_00 : witnessFamA 0 ∩ witnessFamB 0 = ({0, 1} : Set ℕ) := by
  ext x; simp only [Set.mem_inter_iff, witnessFamA_zero, witnessFamB_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma witness_inter_01 : witnessFamA 0 ∩ witnessFamB 1 = ({2} : Set ℕ) := by
  ext x; simp only [Set.mem_inter_iff, witnessFamA_zero, witnessFamB_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma witness_inter_10 : witnessFamA 1 ∩ witnessFamB 0 = ({3} : Set ℕ) := by
  ext x; simp only [Set.mem_inter_iff, witnessFamA_one, witnessFamB_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma witness_inter_11 : witnessFamA 1 ∩ witnessFamB 1 = ({4, 5, 6} : Set ℕ) := by
  ext x; simp only [Set.mem_inter_iff, witnessFamA_one, witnessFamB_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Concrete `2 × 2` matching permanent witness: for `witnessFamA` and `witnessFamB`, the
intersection matrix is `[[2, 1], [1, 3]]` with permanent `2 · 3 + 1 · 1 = 7`, so
`Sym.pi witnessFamA ∩ Sym.pi witnessFamB` has cardinality `7`. -/
private theorem witness_twoByTwo_matching_permanent :
    Nat.card ↥(Sym.pi witnessFamA ∩ Sym.pi witnessFamB) = 7 := by
  have hfin : ∀ i j : Fin 2, (witnessFamA i ∩ witnessFamB j).Finite := by
    intro i j
    fin_cases i <;> fin_cases j
    · change (witnessFamA 0 ∩ witnessFamB 0).Finite; rw [witness_inter_00]; exact Set.toFinite _
    · change (witnessFamA 0 ∩ witnessFamB 1).Finite; rw [witness_inter_01]; exact Set.toFinite _
    · change (witnessFamA 1 ∩ witnessFamB 0).Finite; rw [witness_inter_10]; exact Set.toFinite _
    · change (witnessFamA 1 ∩ witnessFamB 1).Finite; rw [witness_inter_11]; exact Set.toFinite _
  rw [Sym.natCard_pi_inter_pi witnessFamA_pairwise_disjoint witnessFamB_pairwise_disjoint hfin]
  have hc00 : Nat.card ↥(witnessFamA 0 ∩ witnessFamB 0) = 2 := by rw [witness_inter_00]; simp
  have hc01 : Nat.card ↥(witnessFamA 0 ∩ witnessFamB 1) = 1 := by rw [witness_inter_01]; simp
  have hc10 : Nat.card ↥(witnessFamA 1 ∩ witnessFamB 0) = 1 := by rw [witness_inter_10]; simp
  have hc11 : Nat.card ↥(witnessFamA 1 ∩ witnessFamB 1) = 3 := by rw [witness_inter_11]; simp
  rw [Matrix.permanent]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
    decide
  rw [hperm, Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, Matrix.of_apply, Equiv.Perm.one_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hc00, hc01, hc10, hc11]
  norm_num

/-- Non-vacuity witness combining `matchingTuple_piInterEquiv_simp` and
`matchingTuple_multisetFiber_card` on `witnessFamA` and `witnessFamB`: an explicit matching
recovers itself under `(Sym.piInterEquiv _ _).symm` and has a 2-element ordered-list multiset
fiber. -/
private theorem witness_twoByTwo_matching_fiber_card :
    ∃ p : (σ : Equiv.Perm (Fin 2)) × ∀ i, ↥(witnessFamA i ∩ witnessFamB (σ i)),
      (Sym.piInterEquiv witnessFamA_pairwise_disjoint witnessFamB_pairwise_disjoint).symm
        (Sym.matchingTuple p) = p ∧
      Nat.card {l : List ℕ //
        (l : Multiset ℕ) = ((Sym.matchingTuple p : Sym ℕ 2) : Multiset ℕ)} = 2 := by
  let f : ∀ i : Fin 2, ↥(witnessFamA i ∩ witnessFamB ((1 : Equiv.Perm (Fin 2)) i))
    | 0 => ⟨0, by simp [witnessFamA_zero], by simp [witnessFamB_zero]⟩
    | 1 => ⟨4, by simp [witnessFamA_one], by simp [witnessFamB_one]⟩
  let p : (σ : Equiv.Perm (Fin 2)) × ∀ i, ↥(witnessFamA i ∩ witnessFamB (σ i)) := ⟨1, f⟩
  refine ⟨p, matchingTuple_piInterEquiv_simp witnessFamA_pairwise_disjoint
    witnessFamB_pairwise_disjoint p, ?_⟩
  simpa using matchingTuple_multisetFiber_card witnessFamA_pairwise_disjoint p

end Witnesses

end PaperLib.Data.Multiset

end
