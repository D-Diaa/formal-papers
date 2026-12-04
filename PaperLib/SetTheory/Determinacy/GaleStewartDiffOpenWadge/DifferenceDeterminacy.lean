module

public import PaperLib.SetTheory.Descriptive.PrunedTreeDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Hausdorff

import PaperLib.SetTheory.Descriptive.PrunedTree
import PaperLib.SetTheory.Determinacy.GaleStewartDiffOpenWadge.OpenTreeRank
import PaperLib.SetTheory.FineStructureDeterminacy.BorelCovering
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.OpenDeterminacy
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Chain
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.SetTheory.Descriptive.Tree

/-!
# Transfinite Hausdorff Difference Hierarchy and Open Boolean Determinacy

Develops under standard Lean axioms the transfinite Hausdorff difference hierarchy and its
determinacy on both full sequence spaces `ℕ → A` and arbitrary pruned trees `T`:
- transfinite ordinal parity (`ordinalParity`) and transfinite Hausdorff differences
  (`ordHausdorffDiff`) with exact successor recurrences
  (`ordHausdorffDiff_add_one_eq_biUnion_sdiff`, `ordHausdorffDiff_add_one_of_subset`),
- finite equivalence between `ordHausdorffDiff` and `Descriptive.hausdorffDiff` via `chainToOrdSeq`
  (`ordHausdorffDiff_eq_hausdorffDiff_of_isChain`, `isOpenBooleanComb_exists_ordHausdorffDiff`),
- universe-polymorphic prefix-free strategy grafting and transfinite induction yielding determinacy
  of `ordHausdorffDiff α B` and `(ordHausdorffDiff α B)ᶜ` for every ordinal `α` and every discrete
  alphabet `A` (`isDetermined_ordHausdorffDiff_and_compl`),
- pruned-tree transfinite Hausdorff difference determinacy
  (`isDeterminedIn_ordHausdorffDiff_and_compl`), and
- the combined determinacy package (`galeStewart_closedOpenDiff_determined`) including a concrete
  non-open non-closed open-Boolean witness on Baire space `ℕ → ℕ`.
-/

universe u v w

public section

open Order Function PiNat Set TopologicalSpace Topology

namespace SetTheory.ErdosRadoBorelDeterm

/-! ### Universe-Polymorphic Tree Strategy Infrastructure -/

private structure PolyStratOne {A : Type u} (T : Descriptive.tree A) : Type u where
  tree : Descriptive.tree A
  sub : tree ≤ T
  nonempty : [] ∈ tree
  even_unique : ∀ ⦃u : List A⦄, u ∈ tree → Even u.length → ∃! a : A, u ++ [a] ∈ tree
  odd_all : ∀ ⦃u : List A⦄, u ∈ tree → Odd u.length → ∀ a : A, u ++ [a] ∈ T → u ++ [a] ∈ tree

private structure PolyStratTwo {A : Type u} (T : Descriptive.tree A) : Type u where
  tree : Descriptive.tree A
  sub : tree ≤ T
  nonempty : [] ∈ tree
  even_all : ∀ ⦃u : List A⦄, u ∈ tree → Even u.length → ∀ a : A, u ++ [a] ∈ T → u ++ [a] ∈ tree
  odd_unique : ∀ ⦃u : List A⦄, u ∈ tree → Odd u.length → ∃! a : A, u ++ [a] ∈ tree

private def PolyDet {A : Type u} (T : Descriptive.tree A) (P : Set (ℕ → A)) : Prop :=
  (∃ σ : PolyStratOne T, Descriptive.Tree.body σ.tree ⊆ P) ∨
    (∃ τ : PolyStratTwo T, Descriptive.Tree.body τ.tree ⊆ Pᶜ)

private def IsOpenPoly {A : Type u} (T : Descriptive.tree A) (U : Set (ℕ → A)) : Prop :=
  ∀ x ∈ Descriptive.Tree.body T, x ∈ U →
    ∃ n : ℕ, ∀ y ∈ Descriptive.Tree.body T,
      Descriptive.seqPrefix y n = Descriptive.seqPrefix x n → y ∈ U

private def toStrategyOne {T : Descriptive.PrunedTree} (σ : PolyStratOne T.tree) :
    Descriptive.StrategyOne T :=
  ⟨σ.tree, σ.sub, σ.nonempty, σ.even_unique, σ.odd_all⟩

private def toStrategyTwo {T : Descriptive.PrunedTree} (τ : PolyStratTwo T.tree) :
    Descriptive.StrategyTwo T :=
  ⟨τ.tree, τ.sub, τ.nonempty, τ.even_all, τ.odd_unique⟩

private def ofStrategyOne {T : Descriptive.PrunedTree} (σ : Descriptive.StrategyOne T) :
    PolyStratOne T.tree :=
  ⟨σ.tree, σ.sub, σ.nonempty, σ.even_unique, σ.odd_all⟩

private def ofStrategyTwo {T : Descriptive.PrunedTree} (τ : Descriptive.StrategyTwo T) :
    PolyStratTwo T.tree :=
  ⟨τ.tree, τ.sub, τ.nonempty, τ.even_all, τ.odd_unique⟩

private lemma polyDet_iff_isDeterminedIn {T : Descriptive.PrunedTree} {P : Set (ℕ → T.Alpha)} :
    PolyDet T.tree P ↔ Descriptive.IsDeterminedIn T P := by
  rw [Descriptive.isDeterminedIn_iff]
  exact or_congr
    ⟨fun ⟨σ, hσ⟩ ↦ ⟨toStrategyOne σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ ⟨ofStrategyOne σ, hσ⟩⟩
    ⟨fun ⟨τ, hτ⟩ ↦ ⟨toStrategyTwo τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨ofStrategyTwo τ, hτ⟩⟩

private lemma seqPrefix_take_succ {A : Type*} (x : ℕ → A) (n : ℕ) :
    (Descriptive.seqPrefix x (n + 1)).take n = Descriptive.seqPrefix x n := by
  rw [Descriptive.take_seqPrefix, Nat.min_eq_left (Nat.le_succ n)]

private lemma seqPrefix_add_eq_append {A : Type*} (x : ℕ → A) (m n : ℕ) :
    Descriptive.seqPrefix x (m + n) =
      Descriptive.seqPrefix x m ++ Descriptive.seqPrefix (fun i ↦ x (m + i)) n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]; have hi' : i < m + n := by simpa using hi
  rcases lt_or_ge i m with him | hmi
  · rw [List.getElem_append_left (by simpa using him), Descriptive.getElem_seqPrefix]
  · rw [List.getElem_append_right (by simpa using hmi)]; simp [Nat.add_sub_cancel' hmi]

private lemma drop_seqPrefix_add {A : Type*} (x : ℕ → A) (m n : ℕ) :
    (Descriptive.seqPrefix x (m + n)).drop m = Descriptive.seqPrefix (fun i ↦ x (m + i)) n := by
  rw [seqPrefix_add_eq_append, List.drop_left' (by simp)]

private lemma seqPrefix_cons_tail {A : Type*} (x : ℕ → A) (n : ℕ) :
    Descriptive.seqPrefix x (n + 1) =
      x 0 :: Descriptive.seqPrefix (fun i ↦ x (1 + i)) n := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]; rcases i with _ | i <;> simp [Nat.add_comm]

private lemma prependWord_tail_of_seqPrefix_eq {A : Type*} {s : List A} {x : ℕ → A}
    (hxs : Descriptive.seqPrefix x s.length = s) :
    prependWord s (fun i ↦ x (s.length + i)) = x :=
  prependWord_eq_self (w := s) (y := x) fun i hi ↦ by
    have h := congrArg (fun l ↦ l[i]?) hxs
    rw [List.getElem?_eq_getElem (by simpa using hi), Descriptive.getElem_seqPrefix,
      List.getElem?_eq_getElem hi] at h
    exact Option.some.inj h

private lemma seqPrefix_append_drop {A : Type*} {x : ℕ → A} {s : List A}
    (hxs : Descriptive.seqPrefix x s.length = s) (t : ℕ) :
    s <+: Descriptive.seqPrefix x (s.length + t) ∧
      (Descriptive.seqPrefix x (s.length + t)).drop s.length =
        Descriptive.seqPrefix (fun i ↦ x (s.length + i)) t :=
  ⟨⟨_, by rw [seqPrefix_add_eq_append, hxs]⟩, drop_seqPrefix_add x s.length t⟩

private lemma isOpenPoly_subAt {A : Type u} {T : Descriptive.tree A} {s : List A}
    {U : Set (ℕ → A)} (hU : IsOpenPoly T U) :
    IsOpenPoly (Descriptive.Tree.subAt T s) (prependWord s ⁻¹' U) := by
  intro y hy hyU; rw [Descriptive.Tree.body_subAt] at hy
  obtain ⟨n, hn⟩ := hU (prependWord s y) hy hyU
  refine ⟨n, fun y' hy' hpref ↦ ?_⟩; rw [Descriptive.Tree.body_subAt] at hy'
  refine hn (prependWord s y') hy' ?_
  have hlen : Descriptive.seqPrefix (prependWord s y') (s.length + n) =
      Descriptive.seqPrefix (prependWord s y) (s.length + n) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    have hi' : i < s.length + n := by simpa using hi
    rcases lt_or_ge i s.length with hil | hig
    · rw [prependWord_apply_of_lt hil, prependWord_apply_of_lt hil]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hig
      rw [prependWord_apply_length_add, prependWord_apply_length_add]
      have hj : j < n := by omega
      have h := congrArg (fun l ↦ l[j]?) hpref
      rw [List.getElem?_eq_getElem (by simpa using hj), Descriptive.getElem_seqPrefix,
        List.getElem?_eq_getElem (by simpa using hj), Descriptive.getElem_seqPrefix] at h
      exact Option.some.inj h
  simpa [Descriptive.take_seqPrefix, Nat.min_eq_left (by omega : n ≤ s.length + n)] using
    congrArg (List.take n) hlen

private lemma isOpenPoly_iUnion {A : Type u} (T : Descriptive.tree A) {ι : Sort*}
    {F : ι → Set (ℕ → A)} (hF : ∀ i, IsOpenPoly T (F i)) : IsOpenPoly T (⋃ i, F i) := by
  intro x hxT hxU; rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
  obtain ⟨n, hn⟩ := hF i x hxT hxi
  exact ⟨n, fun y hyT hpref ↦ mem_iUnion.mpr ⟨i, hn y hyT hpref⟩⟩

private noncomputable def polyStratOneOfFn {A : Type u} (T : Descriptive.tree A)
    (hne : [] ∈ T) (f : List A → A) (hf : ∀ u ∈ T, Even u.length → u ++ [f u] ∈ T) :
    PolyStratOne T where
  tree := ⟨{ u | u ∈ T ∧ ∀ j : ℕ, (hj : 2 * j < u.length) → u[2 * j] = f (u.take (2 * j)) },
    fun u _ ⟨huT, hs⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, fun j hj ↦ by
      have h1 := hs j (by simp; omega)
      rwa [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨hne, fun _ hj ↦ absurd hj (by simp)⟩
  even_unique := fun u hu he ↦ ⟨f u, ⟨hf u hu.1 he, fun j hj ↦ by
    rcases lt_or_eq_of_le (show 2 * j ≤ u.length by simp at hj; omega) with hlt | heq
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt
    · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]⟩,
    fun b hb ↦ by
      rcases he with ⟨r, hr⟩; have hstep := hb.2 r (by simp; omega)
      have hr2 : 2 * r = u.length := by omega
      rwa [List.getElem_append_right (by omega), List.getElem_singleton,
        hr2, List.take_left] at hstep⟩
  odd_all := fun u hu ho b hubT ↦ ⟨hubT, fun j hj ↦ by
    have hlt : 2 * j < u.length := by
      rcases ho with ⟨r, _⟩; simp only [List.length_append, List.length_singleton] at hj; omega
    rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt⟩

private noncomputable def polyStratTwoOfFn {A : Type u} (T : Descriptive.tree A)
    (hne : [] ∈ T) (f : List A → A) (hf : ∀ u ∈ T, Odd u.length → u ++ [f u] ∈ T) :
    PolyStratTwo T where
  tree := ⟨{ u | u ∈ T ∧
      ∀ j : ℕ, (hj : 2 * j + 1 < u.length) → u[2 * j + 1] = f (u.take (2 * j + 1)) },
    fun u _ ⟨huT, hs⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, fun j hj ↦ by
      have h1 := hs j (by simp; omega)
      rwa [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨hne, fun _ hj ↦ absurd hj (by simp)⟩
  even_all := fun u hu he a huaT ↦ ⟨huaT, fun j hj ↦ by
    have hlt : 2 * j + 1 < u.length := by
      rcases he with ⟨r, _⟩
      simp only [List.length_append, List.length_singleton] at hj; omega
    rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt⟩
  odd_unique := fun u hu ho ↦ ⟨f u, ⟨hf u hu.1 ho, fun j hj ↦ by
    rcases lt_or_eq_of_le (show 2 * j + 1 ≤ u.length by simp at hj; omega) with hlt | heq
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt
    · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]⟩,
    fun b hb ↦ by
      rcases ho with ⟨r, hr⟩; have hstep := hb.2 r (by simp; omega)
      rwa [List.getElem_append_right (by omega), List.getElem_singleton,
        ← hr, List.take_left] at hstep⟩

private lemma body_polyStratOneOfFn_two_mul {A : Type u} {T : Descriptive.tree A}
    (hne : [] ∈ T) (f : List A → A) (hf : ∀ u ∈ T, Even u.length → u ++ [f u] ∈ T)
    {x : ℕ → A} (hx : x ∈ Descriptive.Tree.body (polyStratOneOfFn T hne f hf).tree) (k : ℕ) :
    x (2 * k) = f (Descriptive.seqPrefix x (2 * k)) := by
  simpa [seqPrefix_take_succ] using (hx (2 * k + 1)).2 k (by simp)

private lemma body_polyStratTwoOfFn_two_mul_add_one {A : Type u} {T : Descriptive.tree A}
    (hne : [] ∈ T) (f : List A → A) (hf : ∀ u ∈ T, Odd u.length → u ++ [f u] ∈ T)
    {x : ℕ → A} (hx : x ∈ Descriptive.Tree.body (polyStratTwoOfFn T hne f hf).tree) (k : ℕ) :
    x (2 * k + 1) = f (Descriptive.seqPrefix x (2 * k + 1)) := by
  simpa [seqPrefix_take_succ] using (hx (2 * k + 2)).2 k (by simp)

private noncomputable def polyStratOneFn {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) (σ : PolyStratOne T) (u : List A) : A := by
  classical
  exact if hu : u ∈ σ.tree then
    if he : Even u.length then (σ.even_unique hu he).choose else (hT (σ.sub hu)).choose
  else if huT : u ∈ T then (hT huT).choose else (hT hne).choose

private noncomputable def polyStratTwoFn {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) (τ : PolyStratTwo T) (u : List A) : A := by
  classical
  exact if hu : u ∈ τ.tree then
    if ho : Odd u.length then (τ.odd_unique hu ho).choose else (hT (τ.sub hu)).choose
  else if huT : u ∈ T then (hT huT).choose else (hT hne).choose

private lemma polyStratOneFn_mem {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) (σ : PolyStratOne T) {u : List A}
    (hu : u ∈ σ.tree) (he : Even u.length) : u ++ [polyStratOneFn hT hne σ u] ∈ σ.tree := by
  dsimp only [polyStratOneFn]; rw [dite_eq_left hu, dite_eq_left he]
  exact (σ.even_unique hu he).choose_spec.1

private lemma polyStratTwoFn_mem {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) (τ : PolyStratTwo T) {u : List A}
    (hu : u ∈ τ.tree) (ho : Odd u.length) : u ++ [polyStratTwoFn hT hne τ u] ∈ τ.tree := by
  dsimp only [polyStratTwoFn]; rw [dite_eq_left hu, dite_eq_left ho]
  exact (τ.odd_unique hu ho).choose_spec.1

private lemma body_of_follows_polyStratOneFn {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) (σ : PolyStratOne T) {x : ℕ → A}
    (hxT : x ∈ Descriptive.Tree.body T)
    (hfol : ∀ k : ℕ, Descriptive.seqPrefix x (2 * k) ∈ σ.tree →
      x (2 * k) = polyStratOneFn hT hne σ (Descriptive.seqPrefix x (2 * k))) :
    x ∈ Descriptive.Tree.body σ.tree := fun n ↦ by
  induction n with
  | zero => simpa using σ.nonempty
  | succ n ih =>
    rw [Descriptive.seqPrefix_succ]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [hfol k ih]
      exact polyStratOneFn_mem hT hne σ ih (Descriptive.even_length_seqPrefix_two_mul x k)
    · exact σ.odd_all ih (Descriptive.odd_length_seqPrefix_two_mul_add_one x k) (x (2 * k + 1))
        (by rw [← Descriptive.seqPrefix_succ]; exact hxT (2 * k + 2))

private lemma body_of_follows_polyStratTwoFn {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) (τ : PolyStratTwo T) {x : ℕ → A}
    (hxT : x ∈ Descriptive.Tree.body T)
    (hfol : ∀ k : ℕ, Descriptive.seqPrefix x (2 * k + 1) ∈ τ.tree →
      x (2 * k + 1) = polyStratTwoFn hT hne τ (Descriptive.seqPrefix x (2 * k + 1))) :
    x ∈ Descriptive.Tree.body τ.tree := fun n ↦ by
  induction n with
  | zero => simpa using τ.nonempty
  | succ n ih =>
    rw [Descriptive.seqPrefix_succ]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact τ.even_all ih (Descriptive.even_length_seqPrefix_two_mul x k) (x (2 * k))
        (by rw [← Descriptive.seqPrefix_succ]; exact hxT (2 * k + 1))
    · rw [hfol k ih]
      exact polyStratTwoFn_mem hT hne τ ih (Descriptive.odd_length_seqPrefix_two_mul_add_one x k)

private noncomputable def polyPrependMoveOne {A : Type u} {T : Descriptive.tree A}
    (hne : [] ∈ T) (a₀ : A) (ha₀ : [a₀] ∈ T)
    (τ : PolyStratTwo (Descriptive.Tree.subAt T [a₀])) : PolyStratOne T where
  tree := ⟨{ u | u ∈ T ∧ match u with | [] => True | a :: t => a = a₀ ∧ t ∈ τ.tree },
    fun u _ ⟨huT, hm⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, by
      cases u with
      | nil => trivial
      | cons _ _ => exact ⟨hm.1, Descriptive.Tree.mem_of_append hm.2⟩⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨hne, trivial⟩
  even_unique := fun u hu he ↦ by
    cases u with
    | nil => exact ⟨a₀, ⟨ha₀, rfl, τ.nonempty⟩, fun _ ⟨_, hba₀, _⟩ ↦ hba₀⟩
    | cons a t =>
      rcases hu.2 with ⟨rfl, htτ⟩
      have hot : Odd t.length := by
        rcases he with ⟨k, hk⟩; simp only [List.length_cons] at hk
        rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]
      obtain ⟨b, hbτ, huniq⟩ := τ.odd_unique htτ hot
      exact ⟨b, ⟨τ.sub hbτ, rfl, hbτ⟩, fun b' ⟨_, _, hb'τ⟩ ↦ huniq b' hb'τ⟩
  odd_all := fun u hu ho b hubT ↦ by
    cases u with
    | nil => exfalso; rcases ho with ⟨k, hk⟩; simp at hk
    | cons a t =>
      rcases hu.2 with ⟨rfl, htτ⟩
      have het : Even t.length := by
        rcases ho with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k, by omega⟩
      exact ⟨hubT, rfl, τ.even_all htτ het b hubT⟩

private noncomputable def polyJoinFirstMoveTwo {A : Type u} {T : Descriptive.tree A}
    (hne : [] ∈ T)
    (F : ∀ a₀ : A, [a₀] ∈ T → PolyStratOne (Descriptive.Tree.subAt T [a₀])) :
    PolyStratTwo T where
  tree := ⟨{ u | u ∈ T ∧
      match u with | [] => True | a :: t => ∃ ha : [a] ∈ T, t ∈ (F a ha).tree },
    fun u _ ⟨huT, hm⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, by
      cases u with
      | nil => trivial
      | cons _ _ => exact ⟨hm.1, Descriptive.Tree.mem_of_append hm.2⟩⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨hne, trivial⟩
  even_all := fun u hu he b hubT ↦ by
    cases u with
    | nil =>
      have hbT : [b] ∈ T := by simpa using hubT
      exact ⟨hubT, hbT, (F b hbT).nonempty⟩
    | cons a t =>
      rcases hu.2 with ⟨haT, htσ⟩
      have hot : Odd t.length := by
        rcases he with ⟨k, hk⟩; simp only [List.length_cons] at hk
        rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]
      exact ⟨hubT, haT, (F a haT).odd_all htσ hot b hubT⟩
  odd_unique := fun u hu ho ↦ by
    cases u with
    | nil => exfalso; rcases ho with ⟨k, hk⟩; simp at hk
    | cons a t =>
      rcases hu.2 with ⟨haT, htσ⟩
      have het : Even t.length := by
        rcases ho with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k, by omega⟩
      obtain ⟨b, hbσ, huniq⟩ := (F a haT).even_unique htσ het
      exact ⟨b, ⟨(F a haT).sub hbσ, haT, hbσ⟩, fun b' ⟨_, _, hb'σ⟩ ↦ huniq b' hb'σ⟩

private lemma polyDet_of_forall_firstMove {A : Type u} {T : Descriptive.tree A}
    (hne : [] ∈ T) {P : Set (ℕ → A)}
    (h : ∀ a₀, [a₀] ∈ T → PolyDet (Descriptive.Tree.subAt T [a₀]) (prependWord [a₀] ⁻¹' Pᶜ)) :
    PolyDet T P := by
  classical
  have htail (a₀ : A) {x : ℕ → A} (hx0 : x 0 = a₀) :
      prependWord [a₀] (fun n ↦ x (1 + n)) = x :=
    prependWord_eq_self (w := [a₀]) (y := x) fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact hx0
  by_cases hex : ∃ (a₀ : A) (ha₀ : [a₀] ∈ T)
      (τ : PolyStratTwo (Descriptive.Tree.subAt T [a₀])),
      Descriptive.Tree.body τ.tree ⊆ (prependWord [a₀] ⁻¹' Pᶜ)ᶜ
  · rcases hex with ⟨a₀, ha₀, τ, hτ⟩
    refine Or.inl ⟨polyPrependMoveOne hne a₀ ha₀ τ, fun x hx ↦ ?_⟩
    have hx0 : x 0 = a₀ := by
      have hx1 := (hx 1).2; rw [Descriptive.seqPrefix_one] at hx1; exact hx1.1
    have hy : (fun n ↦ x (1 + n)) ∈ Descriptive.Tree.body τ.tree := fun n ↦ by
      have hxn := (hx (n + 1)).2; rw [seqPrefix_cons_tail] at hxn; exact hxn.2
    have hmem := hτ hy; simp only [mem_compl_iff, mem_preimage, not_not] at hmem
    rwa [htail a₀ hx0] at hmem
  · have hall : ∀ a₀ (ha₀ : [a₀] ∈ T),
        ∃ σ : PolyStratOne (Descriptive.Tree.subAt T [a₀]),
          Descriptive.Tree.body σ.tree ⊆ prependWord [a₀] ⁻¹' Pᶜ :=
      fun a₀ ha₀ ↦ (h a₀ ha₀).resolve_right fun hτ ↦ hex ⟨a₀, ha₀, hτ⟩
    choose F hF using hall
    refine Or.inr ⟨polyJoinFirstMoveTwo hne F, fun x hx ↦ ?_⟩
    have ha₀ : [x 0] ∈ T := by
      have hx1 := (hx 1).2; rw [Descriptive.seqPrefix_one] at hx1; exact hx1.1
    have hy : (fun n ↦ x (1 + n)) ∈ Descriptive.Tree.body (F (x 0) ha₀).tree := fun n ↦ by
      have hxn := (hx (n + 1)).2; rw [seqPrefix_cons_tail] at hxn; exact hxn.2
    have hmem := hF (x 0) ha₀ hy; simp only [mem_preimage, mem_compl_iff] at hmem
    rwa [htail (x 0) rfl] at hmem

/-! ### Transfinite Hausdorff Difference Hierarchy and Open Boolean Determinacy -/

/-- Transfinite ordinal parity (`false` at `0` and limit ordinals, toggling at successors). -/
noncomputable def ordinalParity (α : Ordinal.{u}) : Bool :=
  Ordinal.limitRecOn α false (fun _ b ↦ !b) (fun _ _ _ ↦ false)

lemma ordinalParity_def (α : Ordinal.{u}) :
    ordinalParity α = Ordinal.limitRecOn α false (fun _ b ↦ !b) (fun _ _ _ ↦ false) := by
  rfl

@[simp, grind =]
lemma ordinalParity_zero : ordinalParity (0 : Ordinal.{u}) = false := by
  exact Ordinal.limitRecOn_zero _ _ _

@[simp, grind =]
lemma ordinalParity_add_one (α : Ordinal.{u}) : ordinalParity (α + 1) = !ordinalParity α := by
  exact Ordinal.limitRecOn_add_one α _ _ _

lemma ordinalParity_succ (α : Ordinal.{u}) : ordinalParity (Order.succ α) = !ordinalParity α := by
  rw [Order.succ_eq_add_one, ordinalParity_add_one]

lemma ordinalParity_limit {o : Ordinal.{u}} (ho : IsSuccLimit o) : ordinalParity o = false := by
  exact Ordinal.limitRecOn_limit _ _ _ _ ho

lemma ordinalParity_natCast (n : ℕ) : ordinalParity (n : Ordinal.{u}) = decide (Odd n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ordinalParity_add_one, ih]
    by_cases h : Odd n <;> simp [h, Nat.odd_add_one]

/-- **Transfinite Hausdorff difference hierarchy** `ordHausdorffDiff α B`:
`x ∈ ordHausdorffDiff α B` iff the least `ξ < α` with `x ∈ B ξ` has opposite parity to `α`. -/
def ordHausdorffDiff {X : Type w} (α : Ordinal.{u}) (B : Ordinal.{u} → Set X) : Set X :=
  { x : X | ∃ ξ < α, x ∈ B ξ ∧ (∀ η < ξ, x ∉ B η) ∧ ordinalParity α ≠ ordinalParity ξ }

lemma ordHausdorffDiff_def {X : Type w} (α : Ordinal.{u}) (B : Ordinal.{u} → Set X) :
    ordHausdorffDiff α B =
      { x : X | ∃ ξ < α, x ∈ B ξ ∧ (∀ η < ξ, x ∉ B η) ∧ ordinalParity α ≠ ordinalParity ξ } := by
  rfl

lemma mem_ordHausdorffDiff_iff {X : Type w} {α : Ordinal.{u}} {B : Ordinal.{u} → Set X} {x : X} :
    x ∈ ordHausdorffDiff α B ↔
      ∃ ξ < α, x ∈ B ξ ∧ (∀ η < ξ, x ∉ B η) ∧ ordinalParity α ≠ ordinalParity ξ := by
  rfl

@[simp, grind =]
lemma ordHausdorffDiff_zero {X : Type w} (B : Ordinal.{u} → Set X) :
    ordHausdorffDiff (0 : Ordinal.{u}) B = ∅ := by
  ext x; simp [mem_ordHausdorffDiff_iff]

@[simp, grind =]
lemma preimage_ordHausdorffDiff {X : Type*} {Y : Type*} (f : X → Y) (α : Ordinal.{u})
    (B : Ordinal.{u} → Set Y) :
    f ⁻¹' ordHausdorffDiff α B = ordHausdorffDiff α (fun ξ ↦ f ⁻¹' B ξ) := by
  ext x; simp only [mem_preimage, mem_ordHausdorffDiff_iff]

lemma ordHausdorffDiff_congr {X : Type*} {α : Ordinal.{u}} {B₁ B₂ : Ordinal.{u} → Set X}
    (h : ∀ ξ < α, B₁ ξ = B₂ ξ) : ordHausdorffDiff α B₁ = ordHausdorffDiff α B₂ := by
  ext x; simp only [mem_ordHausdorffDiff_iff]
  refine exists_congr fun ξ ↦ and_congr_right fun hξ ↦ ?_; rw [h ξ hξ]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun η ↦ imp_congr_right fun hη ↦ by rw [h η (hη.trans hξ)]

/-- Exact successor recurrence `D_{α+1}(B) = (⋃ ξ ≤ α, B ξ) \ D_α(B)`. -/
theorem ordHausdorffDiff_add_one_eq_biUnion_sdiff {X : Type*} (α : Ordinal.{u})
    (B : Ordinal.{u} → Set X) :
    ordHausdorffDiff (α + 1) B = (⋃ ξ ≤ α, B ξ) \ ordHausdorffDiff α B := by
  ext x; simp only [mem_ordHausdorffDiff_iff, mem_sdiff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ξ, hξ, hxξ, hmin, hpar⟩
    refine ⟨⟨ξ, Order.lt_succ_iff.mp hξ, hxξ⟩, ?_⟩
    rintro ⟨ξ', _, hxξ', hmin', hpar'⟩
    rcases lt_trichotomy ξ ξ' with hlt | rfl | hgt
    · exact hmin' ξ hlt hxξ
    · rw [ordinalParity_add_one] at hpar
      cases h1 : ordinalParity α <;> cases h2 : ordinalParity ξ <;> simp [h1, h2] at hpar hpar'
    · exact hmin ξ' hgt hxξ'
  · rintro ⟨⟨η, hηle, hxη⟩, hnot⟩
    let ξ₀ : Ordinal.{u} := sInf { ξ : Ordinal.{u} | x ∈ B ξ }
    have hξ₀_mem : x ∈ B ξ₀ := csInf_mem (s := { ξ : Ordinal.{u} | x ∈ B ξ }) ⟨η, hxη⟩
    have hξ₀_min : ∀ ζ < ξ₀, x ∉ B ζ := fun ζ hζ hxζ ↦ not_le_of_gt hζ (csInf_le' hxζ)
    have hξ₀_le : ξ₀ ≤ η := csInf_le' hxη
    refine ⟨ξ₀, Order.lt_succ_iff.mpr (hξ₀_le.trans hηle), hξ₀_mem, hξ₀_min, ?_⟩
    rw [ordinalParity_add_one]; intro heq; apply hnot
    have hξ₀_lt_α : ξ₀ < α := by
      rcases lt_or_eq_of_le (hξ₀_le.trans hηle) with hlt | rfl
      · exact hlt
      · exfalso; cases h1 : ordinalParity ξ₀ <;> simp [h1] at heq
    refine ⟨ξ₀, hξ₀_lt_α, hξ₀_mem, hξ₀_min, ?_⟩
    intro hpar_eq; rw [hpar_eq] at heq; cases h1 : ordinalParity ξ₀ <;> simp [h1] at heq

/-- Successor recurrence `D_{α+1}(B) = B α \ D_α(B)` when `B ξ ⊆ B α` for all `ξ ≤ α`. -/
theorem ordHausdorffDiff_add_one_of_subset {X : Type*} {α : Ordinal.{u}}
    {B : Ordinal.{u} → Set X} (hmono : ∀ ξ ≤ α, B ξ ⊆ B α) :
    ordHausdorffDiff (α + 1) B = B α \ ordHausdorffDiff α B := by
  rw [ordHausdorffDiff_add_one_eq_biUnion_sdiff]
  congr 1; exact Subset.antisymm (iUnion₂_subset hmono) fun _ hx ↦ mem_iUnion₂.mpr ⟨α, le_rfl, hx⟩

private lemma mem_ordHausdorffDiff_iff_add_one_of_mem {X : Type*} {α η : Ordinal.{u}}
    {B : Ordinal.{u} → Set X} {x : X} (hη : η < α) (hxη : x ∈ B η)
    (hpar : ordinalParity α = ordinalParity (η + 1)) :
    x ∈ ordHausdorffDiff α B ↔ x ∈ ordHausdorffDiff (η + 1) B := by
  simp only [mem_ordHausdorffDiff_iff]; constructor
  · rintro ⟨ξ, _, hxξ, hmin, hne⟩
    exact ⟨ξ, Order.lt_succ_iff.mpr (not_lt.mp fun hlt ↦ hmin η hlt hxη), hxξ, hmin, hpar ▸ hne⟩
  · rintro ⟨ξ, hξ, hxξ, hmin, hne⟩
    exact ⟨ξ, (Order.lt_succ_iff.mp hξ).trans_lt hη, hxξ, hmin, hpar.symm ▸ hne⟩

private lemma mem_ordHausdorffDiff_iff_self_of_mem {X : Type*} {α η : Ordinal.{u}}
    {B : Ordinal.{u} → Set X} {x : X} (hη : η < α) (hxη : x ∈ B η)
    (hpar : ordinalParity α ≠ ordinalParity (η + 1)) :
    x ∈ ordHausdorffDiff α B ↔ x ∈ ordHausdorffDiff η B := by
  have hpareq : ordinalParity α = ordinalParity η := by
    rw [ordinalParity_add_one] at hpar
    cases h1 : ordinalParity α <;> cases h2 : ordinalParity η <;> simp [h1, h2] at hpar ⊢
  simp only [mem_ordHausdorffDiff_iff]; constructor
  · rintro ⟨ξ, _, hxξ, hmin, hne⟩
    rcases lt_or_eq_of_le (not_lt.mp fun hlt ↦ hmin η hlt hxη) with hlt | rfl
    · exact ⟨ξ, hlt, hxξ, hmin, hpareq ▸ hne⟩
    · exact False.elim (hne hpareq)
  · rintro ⟨ξ, hξ, hxξ, hmin, hne⟩; exact ⟨ξ, hξ.trans hη, hxξ, hmin, hpareq.symm ▸ hne⟩

private lemma mem_ordHausdorffDiff_add_one_iff_not_mem_of_mem {X : Type*} {η : Ordinal.{u}}
    {B : Ordinal.{u} → Set X} {x : X} (hxη : x ∈ B η) :
    x ∈ ordHausdorffDiff (η + 1) B ↔ x ∉ ordHausdorffDiff η B := by
  rw [ordHausdorffDiff_add_one_eq_biUnion_sdiff]
  simp only [mem_sdiff, mem_iUnion, exists_prop]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨η, le_rfl, hxη⟩, h⟩⟩

/-- Convert a finite list `Us` into an ordinal-indexed sequence sending `(k : Ordinal)` to
`Us.reverse[k]?.getD ∅` for `k < Us.length`. -/
def chainToOrdSeq {X : Type*} (Us : List (Set X)) (ξ : Ordinal.{u}) : Set X :=
  ⋃ (k : ℕ) (_ : k < Us.length ∧ ξ = (k : Ordinal.{u})), Us.reverse[k]?.getD ∅

lemma chainToOrdSeq_def {X : Type*} (Us : List (Set X)) (ξ : Ordinal.{u}) :
    chainToOrdSeq Us ξ =
      ⋃ (k : ℕ) (_ : k < Us.length ∧ ξ = (k : Ordinal.{u})), Us.reverse[k]?.getD ∅ := by
  rfl

lemma chainToOrdSeq_natCast {X : Type*} (Us : List (Set X)) {k : ℕ} (hk : k < Us.length) :
    chainToOrdSeq Us (k : Ordinal.{u}) = Us.reverse[k]?.getD ∅ := by
  ext x; simp only [chainToOrdSeq, mem_iUnion, exists_prop]; constructor
  · rintro ⟨j, ⟨_, hj⟩, hxj⟩; obtain rfl : j = k := Nat.cast_inj.mp hj.symm; exact hxj
  · exact fun hx ↦ ⟨k, ⟨hk, rfl⟩, hx⟩

private lemma chainToOrdSeq_cons_of_lt {X : Type*} (U₀ : Set X) (Vs : List (Set X))
    {ξ : Ordinal.{u}} (hξ : ξ < (Vs.length : Ordinal.{u})) :
    chainToOrdSeq (U₀ :: Vs) ξ = chainToOrdSeq Vs ξ := by
  ext x; simp only [chainToOrdSeq, mem_iUnion, exists_prop]; constructor
  · rintro ⟨k, ⟨_, rfl⟩, hxk⟩
    have hkv : k < Vs.length := Nat.cast_lt.mp hξ
    have hlen : k < Vs.reverse.length := by simpa using hkv
    refine ⟨k, ⟨hkv, rfl⟩, ?_⟩
    rw [List.reverse_cons, List.getElem?_append_left hlen] at hxk
    exact hxk
  · rintro ⟨k, ⟨hk, rfl⟩, hxk⟩
    have hlen : k < Vs.reverse.length := by simpa using hk
    refine ⟨k, ⟨Nat.lt_succ_of_lt hk, rfl⟩, ?_⟩
    rw [List.reverse_cons, List.getElem?_append_left hlen]
    exact hxk

lemma isOpen_chainToOrdSeq {X : Type*} [TopologicalSpace X] {Us : List (Set X)}
    (hopen : ∀ U ∈ Us, IsOpen U) (ξ : Ordinal.{u}) : IsOpen (chainToOrdSeq Us ξ) := by
  refine isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ ?_
  cases hget : Us.reverse[k]? with
  | none => exact isOpen_empty
  | some U => exact hopen U (List.mem_reverse.mp (List.mem_of_getElem? hget))

private lemma mem_head_of_isChain_superset {X : Type*} {U₀ : Set X} {Vs : List (Set X)}
    (hchain : (U₀ :: Vs).IsChain (· ⊇ ·)) {V : Set X} (hV : V ∈ Vs) : V ⊆ U₀ := by
  induction Vs generalizing U₀ with
  | nil => cases hV
  | cons U₁ Ws ih =>
    rcases List.isChain_cons_cons.mp hchain with ⟨h01, htail⟩
    rcases List.mem_cons.mp hV with rfl | hW
    · exact h01
    · exact (ih htail hW).trans h01

/-- **Finite equivalence with `Descriptive.hausdorffDiff`**: on any descending chain `Us`,
`ordHausdorffDiff (Us.length : Ordinal.{u}) (chainToOrdSeq Us) = Descriptive.hausdorffDiff Us`. -/
theorem ordHausdorffDiff_eq_hausdorffDiff_of_isChain {X : Type*} {Us : List (Set X)}
    (hchain : Us.IsChain (· ⊇ ·)) :
    ordHausdorffDiff (Us.length : Ordinal.{u}) (chainToOrdSeq Us) =
      Descriptive.hausdorffDiff Us := by
  induction Us with
  | nil => simp
  | cons U₀ Vs ih =>
    have hVs_chain : Vs.IsChain (· ⊇ ·) := by
      cases Vs with
      | nil => exact List.isChain_nil
      | cons _ _ => exact (List.isChain_cons_cons.mp hchain).2
    have htop : chainToOrdSeq (U₀ :: Vs) (Vs.length : Ordinal.{u}) = U₀ := by
      rw [chainToOrdSeq_natCast _ (by simp)]; simp
    have hsub : ∀ ξ ≤ (Vs.length : Ordinal.{u}),
        chainToOrdSeq (U₀ :: Vs) ξ ⊆ chainToOrdSeq (U₀ :: Vs) (Vs.length : Ordinal.{u}) := by
      rw [htop]; intro ξ hξ x hx
      rcases lt_or_eq_of_le hξ with hlt | rfl
      · rw [chainToOrdSeq_cons_of_lt U₀ Vs hlt] at hx
        simp only [chainToOrdSeq, mem_iUnion, exists_prop] at hx
        rcases hx with ⟨k, ⟨hk, _⟩, hxk⟩
        have hlen : k < Vs.reverse.length := by simpa using hk
        have hx' : x ∈ Vs.reverse[k] := by simpa [List.getElem?_eq_getElem hlen] using hxk
        exact mem_head_of_isChain_superset hchain (List.mem_reverse.mp (List.getElem_mem hlen)) hx'
      · exact (htop ▸ hx)
    rw [List.length_cons, Nat.cast_succ, ordHausdorffDiff_add_one_of_subset hsub, htop,
      ordHausdorffDiff_congr (fun ξ hξ ↦ chainToOrdSeq_cons_of_lt U₀ Vs hξ),
      ih hVs_chain, Descriptive.hausdorffDiff_cons]

/-- Every `Descriptive.IsOpenBooleanComb S` equals `ordHausdorffDiff (n : Ordinal.{u}) B` for
some `n` and open family `B`. -/
theorem isOpenBooleanComb_exists_ordHausdorffDiff {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : Descriptive.IsOpenBooleanComb S) :
    ∃ (n : ℕ) (B : Ordinal.{u} → Set X),
      (∀ ξ : Ordinal.{u}, IsOpen (B ξ)) ∧ S = ordHausdorffDiff (n : Ordinal.{u}) B := by
  obtain ⟨Us, hchain, hopen, hEq⟩ := hS.exists_hausdorffDiff
  exact ⟨Us.length, chainToOrdSeq Us, isOpen_chainToOrdSeq hopen,
    hEq.trans (ordHausdorffDiff_eq_hausdorffDiff_of_isChain hchain).symm⟩

private lemma prefixFree_of_minimal {A : Type*} {R : List A → Prop} {s₁ s₂ w : List A}
    (h₁ : R s₁ ∧ ∀ k < s₁.length, ¬ R (s₁.take k))
    (h₂ : R s₂ ∧ ∀ k < s₂.length, ¬ R (s₂.take k)) (hp₁ : s₁ <+: w) (hp₂ : s₂ <+: w) : s₁ = s₂ := by
  wlog hle : s₁.length ≤ s₂.length generalizing s₁ s₂
  · exact (this h₂ h₁ hp₂ hp₁ (le_of_not_ge hle)).symm
  have h12 : s₁ <+: s₂ := by
    rcases hp₂ with ⟨t₂, rfl⟩; rcases hp₁ with ⟨t₁, heq⟩
    have htake : (s₂ ++ t₂).take s₁.length = s₁ := by
      rw [← heq, List.take_append_of_le_length le_rfl, List.take_length]
    rw [List.take_append_of_le_length hle] at htake; exact List.prefix_iff_eq_take.mpr htake.symm
  exact (lt_or_eq_of_le hle).elim
    (fun hlt ↦ False.elim (h₂.2 s₁.length hlt
      (by rw [← List.prefix_iff_eq_take.mp h12]; exact h₁.1)))
    fun heq ↦ h12.eq_of_length_le heq.ge

private lemma prefixFree_take_lt {A : Type*} {F : List A → Prop}
    (hpf : ∀ ⦃s₁ s₂ w : List A⦄, F s₁ → F s₂ → s₁ <+: w → s₂ <+: w → s₁ = s₂)
    {x : ℕ → A} {s : List A} (hs : F s) (hxs : Descriptive.seqPrefix x s.length = s)
    {n : ℕ} {s' : List A} (hn : n < s.length) (hs' : F s') :
    ¬ s' <+: Descriptive.seqPrefix x n := by
  intro hp'
  have h1 : s' <+: Descriptive.seqPrefix x s.length :=
    hp'.trans (Descriptive.seqPrefix_prefix_of_le x hn.le)
  have h2 : s <+: Descriptive.seqPrefix x s.length := by rw [hxs]
  have heq := hpf hs' hs h1 h2
  have hlen : s'.length ≤ n := by simpa using hp'.length_le
  rw [heq] at hlen; omega

private def ResWinOnePoly {A : Type u} (T : Descriptive.tree A) (P : Set (ℕ → A))
    (s : List A) : Prop :=
  s ∈ T ∧
    if Even s.length then ∃ σ : PolyStratOne (Descriptive.Tree.subAt T s),
      Descriptive.Tree.body σ.tree ⊆ prependWord s ⁻¹' P
    else ∃ τ : PolyStratTwo (Descriptive.Tree.subAt T s),
      Descriptive.Tree.body τ.tree ⊆ prependWord s ⁻¹' P

private def ResWinTwoPoly {A : Type u} (T : Descriptive.tree A) (P : Set (ℕ → A))
    (s : List A) : Prop :=
  s ∈ T ∧
    if Even s.length then ∃ τ : PolyStratTwo (Descriptive.Tree.subAt T s),
      Descriptive.Tree.body τ.tree ⊆ (prependWord s ⁻¹' P)ᶜ
    else ∃ σ : PolyStratOne (Descriptive.Tree.subAt T s),
      Descriptive.Tree.body σ.tree ⊆ (prependWord s ⁻¹' P)ᶜ

private noncomputable def graftMoveOnePoly {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) {P : Set (ℕ → A)}
    (u : List A) (hu : u ∈ T) (heu : Even u.length)
    (s : List A) (hsw : ResWinOnePoly T P s) (hp : s <+: u) :
    { a : A // u ++ [a] ∈ T } := by
  classical
  have hdrop_app : s ++ u.drop s.length = u := by
    have := List.take_append_drop s.length u; rwa [← List.prefix_iff_eq_take.mp hp] at this
  have hhsT : [] ∈ Descriptive.Tree.subAt T s := by simpa using hsw.1
  by_cases hev : Even s.length
  · have hex : ∃ σ : PolyStratOne (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body σ.tree ⊆ prependWord s ⁻¹' P := by
      simpa [ResWinOnePoly, hsw.1, hev] using hsw.2
    by_cases ht : u.drop s.length ∈ hex.choose.tree
    · have het : Even (u.drop s.length).length := by
        rcases heu with ⟨k, _⟩; rcases hev with ⟨j, _⟩; have :=
          hp.length_le; exact ⟨k - j, by simp; omega⟩
      refine ⟨polyStratOneFn (hT.subAt s) hhsT hex.choose (u.drop s.length), ?_⟩
      have hspec := hex.choose.sub (polyStratOneFn_mem (hT.subAt s) hhsT hex.choose ht het)
      change s ++ (u.drop s.length ++ [_]) ∈ T at hspec; simpa [← List.append_assoc,
        hdrop_app] using hspec
    · exact ⟨(hT hu).choose, (hT hu).choose_spec⟩
  · have hex : ∃ τ : PolyStratTwo (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body τ.tree ⊆ prependWord s ⁻¹' P := by
      simpa [ResWinOnePoly, hsw.1, hev] using hsw.2
    by_cases ht : u.drop s.length ∈ hex.choose.tree
    · have hot : Odd (u.drop s.length).length := by
        rcases heu with ⟨k, _⟩; rcases Nat.not_even_iff_odd.mp hev with ⟨j, _⟩
        have := hp.length_le; exact ⟨k - j - 1, by simp; omega⟩
      refine ⟨polyStratTwoFn (hT.subAt s) hhsT hex.choose (u.drop s.length), ?_⟩
      have hspec := hex.choose.sub (polyStratTwoFn_mem (hT.subAt s) hhsT hex.choose ht hot)
      change s ++ (u.drop s.length ++ [_]) ∈ T at hspec; simpa [← List.append_assoc,
        hdrop_app] using hspec
    · exact ⟨(hT hu).choose, (hT hu).choose_spec⟩

private lemma graftMoveOnePoly_eq_of_eq {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) {P : Set (ℕ → A)}
    {u : List A} {hu : u ∈ T} {heu : Even u.length} {s₁ s₂ : List A}
    {hw₁ : ResWinOnePoly T P s₁} {hw₂ : ResWinOnePoly T P s₂}
    {hp₁ : s₁ <+: u} {hp₂ : s₂ <+: u} (h : s₁ = s₂) :
    (graftMoveOnePoly hT u hu heu s₁ hw₁ hp₁).1 =
      (graftMoveOnePoly hT u hu heu s₂ hw₂ hp₂).1 := by
  subst h; rfl

private noncomputable def graftMoveTwoPoly {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) {P : Set (ℕ → A)}
    (u : List A) (hu : u ∈ T) (hou : Odd u.length)
    (s : List A) (hsw : ResWinTwoPoly T P s) (hp : s <+: u) :
    { a : A // u ++ [a] ∈ T } := by
  classical
  have hdrop_app : s ++ u.drop s.length = u := by
    have := List.take_append_drop s.length u; rwa [← List.prefix_iff_eq_take.mp hp] at this
  have hhsT : [] ∈ Descriptive.Tree.subAt T s := by simpa using hsw.1
  by_cases hev : Even s.length
  · have hex : ∃ τ : PolyStratTwo (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body τ.tree ⊆ (prependWord s ⁻¹' P)ᶜ := by
      simpa [ResWinTwoPoly, hsw.1, hev] using hsw.2
    by_cases ht : u.drop s.length ∈ hex.choose.tree
    · have hot : Odd (u.drop s.length).length := by
        rcases hou with ⟨k, _⟩; rcases hev with ⟨j, _⟩; have :=
          hp.length_le; exact ⟨k - j, by simp; omega⟩
      refine ⟨polyStratTwoFn (hT.subAt s) hhsT hex.choose (u.drop s.length), ?_⟩
      have hspec := hex.choose.sub (polyStratTwoFn_mem (hT.subAt s) hhsT hex.choose ht hot)
      change s ++ (u.drop s.length ++ [_]) ∈ T at hspec; simpa [← List.append_assoc,
        hdrop_app] using hspec
    · exact ⟨(hT hu).choose, (hT hu).choose_spec⟩
  · have hex : ∃ σ : PolyStratOne (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body σ.tree ⊆ (prependWord s ⁻¹' P)ᶜ := by
      simpa [ResWinTwoPoly, hsw.1, hev] using hsw.2
    by_cases ht : u.drop s.length ∈ hex.choose.tree
    · have het : Even (u.drop s.length).length := by
        rcases hou with ⟨k, _⟩; rcases Nat.not_even_iff_odd.mp hev with ⟨j, _⟩
        have := hp.length_le; exact ⟨k - j, by simp; omega⟩
      refine ⟨polyStratOneFn (hT.subAt s) hhsT hex.choose (u.drop s.length), ?_⟩
      have hspec := hex.choose.sub (polyStratOneFn_mem (hT.subAt s) hhsT hex.choose ht het)
      change s ++ (u.drop s.length ++ [_]) ∈ T at hspec; simpa [← List.append_assoc,
        hdrop_app] using hspec
    · exact ⟨(hT hu).choose, (hT hu).choose_spec⟩

private lemma graftMoveTwoPoly_eq_of_eq {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) {P : Set (ℕ → A)}
    {u : List A} {hu : u ∈ T} {hou : Odd u.length} {s₁ s₂ : List A}
    {hw₁ : ResWinTwoPoly T P s₁} {hw₂ : ResWinTwoPoly T P s₂}
    {hp₁ : s₁ <+: u} {hp₂ : s₂ <+: u} (h : s₁ = s₂) :
    (graftMoveTwoPoly hT u hu hou s₁ hw₁ hp₁).1 =
      (graftMoveTwoPoly hT u hu hou s₂ hw₂ hp₂).1 := by
  subst h; rfl

private lemma exists_polyWinningOne_of_prefixFree_union {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) {P : Set (ℕ → A)} (F : List A → Prop)
    (hF_tree : ∀ ⦃s⦄, F s → s ∈ T)
    (hpf : ∀ ⦃s₁ s₂ w : List A⦄, F s₁ → F s₂ → s₁ <+: w → s₂ <+: w → s₁ = s₂)
    (σ₀ : PolyStratOne T)
    (hσ₀ : Descriptive.Tree.body σ₀.tree ⊆
      ⋃ (s : List A) (_ : F s ∧ ResWinOnePoly T P s), wordCylinder s) :
    ∃ σ : PolyStratOne T, Descriptive.Tree.body σ.tree ⊆ P := by
  classical
  let f₁ : List A → A := fun u ↦
    if hu : u ∈ T then
      if heu : Even u.length then
        if hex : ∃ s, (F s ∧ ResWinOnePoly T P s) ∧ s <+: u then
          (graftMoveOnePoly hT u hu heu hex.choose hex.choose_spec.1.2 hex.choose_spec.2).1
        else polyStratOneFn hT hne σ₀ u
      else (hT hne).choose
    else (hT hne).choose
  have hf₁ (u : List A) (hu : u ∈ T) (he : Even u.length) : u ++ [f₁ u] ∈ T := by
    dsimp only [f₁]; rw [dite_eq_left hu, dite_eq_left he]; split_ifs with hex
    · exact (graftMoveOnePoly hT u hu he hex.choose hex.choose_spec.1.2 hex.choose_spec.2).2
    · by_cases huσ : u ∈ σ₀.tree
      · exact σ₀.sub (polyStratOneFn_mem hT hne σ₀ huσ he)
      · dsimp only [polyStratOneFn]; rw [dite_eq_right huσ, dite_eq_left hu]
        exact (hT hu).choose_spec
  let σ := polyStratOneOfFn T hne f₁ hf₁
  refine ⟨σ, fun x hx ↦ ?_⟩
  have hxT := Descriptive.Tree.body_mono σ.sub hx
  have hex_hit : ∃ s, (F s ∧ ResWinOnePoly T P s) ∧ x ∈ wordCylinder s := by
    by_contra hno
    have hno_pref (n : ℕ) : ¬ ∃ s, (F s ∧ ResWinOnePoly T P s) ∧ s <+: Descriptive.seqPrefix x n :=
      fun ⟨s, hs, hp⟩ ↦ hno ⟨s, hs, Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mpr (by
        have htake := congrArg (List.take s.length) (List.prefix_iff_eq_take.mp hp)
        rw [List.take_length, Descriptive.take_seqPrefix,
          Nat.min_eq_left (by simpa using hp.length_le)] at htake
        have htake2 : List.take s.length (Descriptive.seqPrefix x s.length) =
            Descriptive.seqPrefix x s.length :=
          List.take_of_length_le (by simp)
        rw [htake2] at htake
        exact htake.symm)⟩
    have hxσ₀ := body_of_follows_polyStratOneFn hT hne σ₀ hxT fun k _ ↦ by
      rw [body_polyStratOneOfFn_two_mul hne f₁ hf₁ hx k]
      dsimp only [f₁]
      rw [dite_eq_left (hxT (2 * k)),
        dite_eq_left (Descriptive.even_length_seqPrefix_two_mul x k),
        dite_eq_right (hno_pref (2 * k))]
    rcases mem_iUnion₂.mp (hσ₀ hxσ₀) with ⟨s, hs, hxs⟩; exact hno ⟨s, hs, hxs⟩
  rcases hex_hit with ⟨s, ⟨hsF, hsw⟩, hxs⟩
  have hxs_pref := Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hxs
  have hsT : s ∈ T := hF_tree hsF
  have hhsT : [] ∈ Descriptive.Tree.subAt T s := by simpa using hsT
  let y : ℕ → A := fun i ↦ x (s.length + i)
  have hxy : prependWord s y = x := prependWord_tail_of_seqPrefix_eq hxs_pref
  have hyT : y ∈ Descriptive.Tree.body (Descriptive.Tree.subAt T s) := fun m ↦ by
    change s ++ Descriptive.seqPrefix y m ∈ T
    rw [← hxs_pref, ← seqPrefix_add_eq_append]; exact hxT (s.length + m)
  by_cases hev : Even s.length
  · have hex_s : ∃ σ_s : PolyStratOne (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body σ_s.tree ⊆ prependWord s ⁻¹' P := by
      simpa [ResWinOnePoly, hsT, hev] using hsw.2
    have hyσ := body_of_follows_polyStratOneFn (hT.subAt s) hhsT hex_s.choose hyT fun j hj ↦ by
      have ⟨r, _⟩ := hev; have hidx : s.length + 2 * j = 2 * (r + j) := by omega
      obtain ⟨hp_s, hdrop⟩ := seqPrefix_append_drop hxs_pref (2 * j); rw [hidx] at hp_s hdrop
      have hex : ∃ s', (F s' ∧ ResWinOnePoly T P s') ∧
          s' <+: Descriptive.seqPrefix x (2 * (r + j)) := ⟨s, ⟨hsF, hsw⟩, hp_s⟩
      have hfx : f₁ (Descriptive.seqPrefix x (2 * (r + j))) =
          polyStratOneFn (hT.subAt s) hhsT hex_s.choose (Descriptive.seqPrefix y (2 * j)) := by
        dsimp only [f₁]
        rw [dite_eq_left (hxT _),
          dite_eq_left (Descriptive.even_length_seqPrefix_two_mul x (r + j)), dite_eq_left hex,
          graftMoveOnePoly_eq_of_eq hT (hw₂ := hsw) (hp₂ := hp_s)
            (hpf hex.choose_spec.1.1 hsF hex.choose_spec.2 hp_s)]
        dsimp only [graftMoveOnePoly]; rw [dite_eq_left hev, dite_eq_left (by rwa [hdrop])]
        dsimp only; rw [hdrop]
      rw [show y (2 * j) = x (2 * (r + j)) from congrArg x hidx,
        body_polyStratOneOfFn_two_mul hne f₁ hf₁ hx (r + j), hfx]
    exact hxy ▸ hex_s.choose_spec hyσ
  · have hex_s : ∃ τ_s : PolyStratTwo (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body τ_s.tree ⊆ prependWord s ⁻¹' P := by
      simpa [ResWinOnePoly, hsT, hev] using hsw.2
    have hyτ := body_of_follows_polyStratTwoFn (hT.subAt s) hhsT hex_s.choose hyT fun j hj ↦ by
      obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp hev
      have hidx : s.length + (2 * j + 1) = 2 * (r + j + 1) := by omega
      obtain ⟨hp_s, hdrop⟩ := seqPrefix_append_drop hxs_pref (2 * j + 1); rw [hidx] at hp_s hdrop
      have hex : ∃ s', (F s' ∧ ResWinOnePoly T P s') ∧
          s' <+: Descriptive.seqPrefix x (2 * (r + j + 1)) := ⟨s, ⟨hsF, hsw⟩, hp_s⟩
      have hfx : f₁ (Descriptive.seqPrefix x (2 * (r + j + 1))) =
          polyStratTwoFn (hT.subAt s) hhsT hex_s.choose (Descriptive.seqPrefix y (2 * j + 1)) := by
        dsimp only [f₁]
        rw [dite_eq_left (hxT _),
          dite_eq_left (Descriptive.even_length_seqPrefix_two_mul x (r + j + 1)), dite_eq_left hex,
          graftMoveOnePoly_eq_of_eq hT (hw₂ := hsw) (hp₂ := hp_s)
            (hpf hex.choose_spec.1.1 hsF hex.choose_spec.2 hp_s)]
        dsimp only [graftMoveOnePoly]; rw [dite_eq_right hev, dite_eq_left (by rwa [hdrop])]
        dsimp only; rw [hdrop]
      rw [show y (2 * j + 1) = x (2 * (r + j + 1)) from congrArg x hidx,
        body_polyStratOneOfFn_two_mul hne f₁ hf₁ hx (r + j + 1), hfx]
    exact hxy ▸ hex_s.choose_spec hyτ

private lemma polyStratTwo_subAt_isPruned {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (τ₀ : PolyStratTwo T) (s : List A) :
    Descriptive.Tree.IsPruned (Descriptive.Tree.subAt τ₀.tree s) := fun u hu ↦ by
  rcases Nat.even_or_odd (s.length + u.length) with he | ho
  · obtain ⟨a, ha⟩ := hT (τ₀.sub hu)
    exact ⟨a, by
      change s ++ (u ++ [a]) ∈ τ₀.tree; rw [← List.append_assoc]
      exact τ₀.even_all hu (by simpa [List.length_append] using he) a
        (by simpa [List.append_assoc] using ha)⟩
  · obtain ⟨a, ha, _⟩ := τ₀.odd_unique hu (by simpa [List.length_append] using ho)
    exact ⟨a, by change s ++ (u ++ [a]) ∈ τ₀.tree; rwa [← List.append_assoc]⟩

private lemma exists_polyWinningTwo_of_prefixFree_avoid {A : Type u} {T : Descriptive.tree A}
    (hT : Descriptive.Tree.IsPruned T) (hne : [] ∈ T) {P : Set (ℕ → A)} (F : List A → Prop)
    (hF_tree : ∀ ⦃s⦄, F s → s ∈ T)
    (hpf : ∀ ⦃s₁ s₂ w : List A⦄, F s₁ → F s₂ → s₁ <+: w → s₂ <+: w → s₁ = s₂)
    (hcov : ∀ x ∈ Descriptive.Tree.body T, x ∈ P → ∃ s, F s ∧ x ∈ wordCylinder s)
    (hdet : ∀ s, F s → ResWinOnePoly T P s ∨ ResWinTwoPoly T P s)
    (τ₀ : PolyStratTwo T)
    (hτ₀ : Descriptive.Tree.body τ₀.tree ⊆
      (⋃ (s : List A) (_ : F s ∧ ResWinOnePoly T P s), wordCylinder s)ᶜ) :
    ∃ τ : PolyStratTwo T, Descriptive.Tree.body τ.tree ⊆ Pᶜ := by
  classical
  let f₂ : List A → A := fun u ↦
    if hu : u ∈ T then
      if hou : Odd u.length then
        if hex : ∃ s, (F s ∧ ResWinTwoPoly T P s) ∧ s <+: u then
          (graftMoveTwoPoly hT u hu hou hex.choose hex.choose_spec.1.2 hex.choose_spec.2).1
        else polyStratTwoFn hT hne τ₀ u
      else (hT hne).choose
    else (hT hne).choose
  have hf₂ (u : List A) (hu : u ∈ T) (ho : Odd u.length) : u ++ [f₂ u] ∈ T := by
    dsimp only [f₂]; rw [dite_eq_left hu, dite_eq_left ho]; split_ifs with hex
    · exact (graftMoveTwoPoly hT u hu ho hex.choose hex.choose_spec.1.2 hex.choose_spec.2).2
    · by_cases huτ : u ∈ τ₀.tree
      · exact τ₀.sub (polyStratTwoFn_mem hT hne τ₀ huτ ho)
      · dsimp only [polyStratTwoFn]; rw [dite_eq_right huτ, dite_eq_left hu]
        exact (hT hu).choose_spec
  let τ := polyStratTwoOfFn T hne f₂ hf₂
  refine ⟨τ, fun x hx hxP ↦ ?_⟩
  have hxT := Descriptive.Tree.body_mono τ.sub hx
  obtain ⟨s, hsF, hxs⟩ := hcov x hxT hxP
  have hxs_pref := Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hxs
  have hsT : s ∈ T := hF_tree hsF
  have hhsT : [] ∈ Descriptive.Tree.subAt T s := by simpa using hsT
  have hxτ₀ (n : ℕ) (hn : n ≤ s.length) : Descriptive.seqPrefix x n ∈ τ₀.tree := by
    induction n with
    | zero => simpa using τ₀.nonempty
    | succ n ih =>
      have hn_lt := Nat.lt_of_succ_le hn; have ih' := ih hn_lt.le; rw [Descriptive.seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact τ₀.even_all ih' (Descriptive.even_length_seqPrefix_two_mul x k) (x (2 * k))
          (by rw [← Descriptive.seqPrefix_succ]; exact hxT (2 * k + 1))
      · have hno : ¬ ∃ s', (F s' ∧ ResWinTwoPoly T P s') ∧
            s' <+: Descriptive.seqPrefix x (2 * k + 1) :=
          fun ⟨s', hs', hp'⟩ ↦ prefixFree_take_lt hpf hsF hxs_pref hn_lt hs'.1 hp'
        have hfx : x (2 * k + 1) =
            polyStratTwoFn hT hne τ₀ (Descriptive.seqPrefix x (2 * k + 1)) := by
          rw [body_polyStratTwoOfFn_two_mul_add_one hne f₂ hf₂ hx k]
          dsimp only [f₂]
          rw [dite_eq_left (hxT (2 * k + 1)),
            dite_eq_left (Descriptive.odd_length_seqPrefix_two_mul_add_one x k),
            dite_eq_right hno]
        rw [hfx]
        exact polyStratTwoFn_mem hT hne τ₀ ih'
          (Descriptive.odd_length_seqPrefix_two_mul_add_one x k)
  have hs_win : ResWinTwoPoly T P s := (hdet s hsF).resolve_left fun hs1 ↦ by
    have hnil_sub : [] ∈ Descriptive.Tree.subAt τ₀.tree s := by
      simpa using (hxs_pref ▸ hxτ₀ s.length le_rfl)
    obtain ⟨z₀, hz₀⟩ := (polyStratTwo_subAt_isPruned hT τ₀ s).nonempty_body hnil_sub
    have hz_body : prependWord s z₀ ∈ Descriptive.Tree.body τ₀.tree := by
      rw [Descriptive.Tree.body_subAt] at hz₀; exact hz₀
    exact hτ₀ hz_body (mem_iUnion₂.mpr ⟨s, ⟨hsF, hs1⟩, prependWord_mem_wordCylinder s z₀⟩)
  let y : ℕ → A := fun i ↦ x (s.length + i)
  have hxy : prependWord s y = x := prependWord_tail_of_seqPrefix_eq hxs_pref
  have hyT : y ∈ Descriptive.Tree.body (Descriptive.Tree.subAt T s) := fun m ↦ by
    change s ++ Descriptive.seqPrefix y m ∈ T
    rw [← hxs_pref, ← seqPrefix_add_eq_append]; exact hxT (s.length + m)
  by_cases hev : Even s.length
  · have hex_s : ∃ τ_s : PolyStratTwo (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body τ_s.tree ⊆ (prependWord s ⁻¹' P)ᶜ := by
      simpa [ResWinTwoPoly, hsT, hev] using hs_win.2
    have hyτ := body_of_follows_polyStratTwoFn (hT.subAt s) hhsT hex_s.choose hyT fun j hj ↦ by
      have ⟨r, _⟩ := hev; have hidx : s.length + (2 * j + 1) = 2 * (r + j) + 1 := by omega
      obtain ⟨hp_s, hdrop⟩ := seqPrefix_append_drop hxs_pref (2 * j + 1); rw [hidx] at hp_s hdrop
      have hex : ∃ s', (F s' ∧ ResWinTwoPoly T P s') ∧
          s' <+: Descriptive.seqPrefix x (2 * (r + j) + 1) := ⟨s, ⟨hsF, hs_win⟩, hp_s⟩
      have hfx : f₂ (Descriptive.seqPrefix x (2 * (r + j) + 1)) =
          polyStratTwoFn (hT.subAt s) hhsT hex_s.choose (Descriptive.seqPrefix y (2 * j + 1)) := by
        dsimp only [f₂]
        rw [dite_eq_left (hxT _),
          dite_eq_left (Descriptive.odd_length_seqPrefix_two_mul_add_one x (r + j)),
          dite_eq_left hex, graftMoveTwoPoly_eq_of_eq hT (hw₂ := hs_win) (hp₂ := hp_s)
            (hpf hex.choose_spec.1.1 hsF hex.choose_spec.2 hp_s)]
        dsimp only [graftMoveTwoPoly]; rw [dite_eq_left hev, dite_eq_left (by rwa [hdrop])]
        dsimp only; rw [hdrop]
      rw [show y (2 * j + 1) = x (2 * (r + j) + 1) from congrArg x hidx,
        body_polyStratTwoOfFn_two_mul_add_one hne f₂ hf₂ hx (r + j), hfx]
    exact hex_s.choose_spec hyτ (by simpa [hxy] using hxP)
  · have hex_s : ∃ σ_s : PolyStratOne (Descriptive.Tree.subAt T s),
        Descriptive.Tree.body σ_s.tree ⊆ (prependWord s ⁻¹' P)ᶜ := by
      simpa [ResWinTwoPoly, hsT, hev] using hs_win.2
    have hyσ := body_of_follows_polyStratOneFn (hT.subAt s) hhsT hex_s.choose hyT fun j hj ↦ by
      obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp hev
      have hidx : s.length + 2 * j = 2 * (r + j) + 1 := by omega
      obtain ⟨hp_s, hdrop⟩ := seqPrefix_append_drop hxs_pref (2 * j); rw [hidx] at hp_s hdrop
      have hex : ∃ s', (F s' ∧ ResWinTwoPoly T P s') ∧
          s' <+: Descriptive.seqPrefix x (2 * (r + j) + 1) := ⟨s, ⟨hsF, hs_win⟩, hp_s⟩
      have hfx : f₂ (Descriptive.seqPrefix x (2 * (r + j) + 1)) =
          polyStratOneFn (hT.subAt s) hhsT hex_s.choose (Descriptive.seqPrefix y (2 * j)) := by
        dsimp only [f₂]
        rw [dite_eq_left (hxT _),
          dite_eq_left (Descriptive.odd_length_seqPrefix_two_mul_add_one x (r + j)),
          dite_eq_left hex, graftMoveTwoPoly_eq_of_eq hT (hw₂ := hs_win) (hp₂ := hp_s)
            (hpf hex.choose_spec.1.1 hsF hex.choose_spec.2 hp_s)]
        dsimp only [graftMoveTwoPoly]; rw [dite_eq_right hev, dite_eq_left (by rwa [hdrop])]
        dsimp only; rw [hdrop]
      rw [show y (2 * j) = x (2 * (r + j) + 1) from congrArg x hidx,
        body_polyStratTwoOfFn_two_mul_add_one hne f₂ hf₂ hx (r + j), hfx]
    exact hex_s.choose_spec hyσ (by simpa [hxy] using hxP)

private lemma polyDet_congr_on_body {A : Type u} {T : Descriptive.tree A} {P₁ P₂ : Set (ℕ → A)}
    (h : ∀ x ∈ Descriptive.Tree.body T, x ∈ P₁ ↔ x ∈ P₂) :
    PolyDet T P₁ ↔ PolyDet T P₂ := by
  refine or_congr
    (exists_congr fun σ ↦ ⟨fun hσ x hx ↦ (h x (Descriptive.Tree.body_mono σ.sub hx)).mp (hσ hx),
      fun hσ x hx ↦ (h x (Descriptive.Tree.body_mono σ.sub hx)).mpr (hσ hx)⟩)
    (exists_congr fun τ ↦
      ⟨fun hτ x hx ↦ (not_congr (h x (Descriptive.Tree.body_mono τ.sub hx))).mp (hτ hx),
       fun hτ x hx ↦ (not_congr (h x (Descriptive.Tree.body_mono τ.sub hx))).mpr (hτ hx)⟩)

private lemma polyDet_ordHausdorffDiff_and_compl {A : Type u}
    (P : Descriptive.tree A → Prop)
    (hP : ∀ ⦃S : Descriptive.tree A⦄, P S →
      Descriptive.Tree.IsPruned S ∧ [] ∈ S ∧
        (∀ s ∈ S, P (Descriptive.Tree.subAt S s)) ∧
        (∀ U : Set (ℕ → A), IsOpenPoly S U → PolyDet S U))
    (α : Ordinal.{v}) {T : Descriptive.tree A} (hT : P T)
    {B : Ordinal.{v} → Set (ℕ → A)} (hB : ∀ ξ < α, IsOpenPoly T (B ξ)) :
    PolyDet T (ordHausdorffDiff α B) ∧ PolyDet T (ordHausdorffDiff α B)ᶜ := by
  classical
  have hind : ∀ (α : Ordinal.{v}) (T : Descriptive.tree A) (B : Ordinal.{v} → Set (ℕ → A)),
      P T → (∀ ξ < α, IsOpenPoly T (B ξ)) → PolyDet T (ordHausdorffDiff α B) := by
    intro α₀
    induction α₀ using WellFoundedLT.induction with
    | ind α ih =>
      intro T B hT hB
      have ih_both (β : Ordinal.{v}) (hβ : β < α) (T' : Descriptive.tree A)
          (B' : Ordinal.{v} → Set (ℕ → A)) (hT' : P T') (hB' : ∀ ξ < β, IsOpenPoly T' (B' ξ)) :
          PolyDet T' (ordHausdorffDiff β B') ∧ PolyDet T' (ordHausdorffDiff β B')ᶜ :=
        ⟨ih β hβ T' B' hT' hB', polyDet_of_forall_firstMove (hP hT').2.1 fun a₀ ha₀ ↦ by
          rw [compl_compl, preimage_ordHausdorffDiff]
          exact ih β hβ (Descriptive.Tree.subAt T' [a₀]) _
            ((hP hT').2.2.1 [a₀] ha₀) fun ξ hξ ↦ isOpenPoly_subAt (hB' ξ hξ)⟩
      obtain ⟨hT_pruned, hT_ne, hT_sub, hT_open⟩ := hP hT
      let isRes : List A → Prop := fun s ↦
        s ∈ T ∧ ∃ η < α, wordCylinder s ∩ Descriptive.Tree.body T ⊆ B η
      let isMinRes : List A → Prop := fun s ↦ isRes s ∧ ∀ k < s.length, ¬ isRes (s.take k)
      have hpf : ∀ ⦃s₁ s₂ w : List A⦄, isMinRes s₁ → isMinRes s₂ →
          s₁ <+: w → s₂ <+: w → s₁ = s₂ := fun _ _ _ h₁ h₂ ↦ prefixFree_of_minimal h₁ h₂
      have hcov : ∀ x ∈ Descriptive.Tree.body T,
          x ∈ ordHausdorffDiff α B → ∃ s, isMinRes s ∧ x ∈ wordCylinder s := by
        intro x hxT hx; rcases mem_ordHausdorffDiff_iff.mp hx with ⟨ξ, hξ, hxξ, _, _⟩
        have hex : ∃ n : ℕ, isRes (Descriptive.seqPrefix x n) := by
          obtain ⟨n, hn⟩ := hB ξ hξ x hxT hxξ
          exact ⟨n, hxT n, ξ, hξ, fun y ⟨hyc, hyT⟩ ↦
            hn y hyT (by simpa using Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hyc)⟩
        let n₀ := Nat.find hex
        refine ⟨Descriptive.seqPrefix x n₀, ⟨Nat.find_spec hex, fun k hk ↦ ?_⟩,
          Descriptive.self_mem_wordCylinder_seqPrefix x n₀⟩
        have hk_lt : k < n₀ := by simpa using hk
        simpa [Nat.min_eq_left hk_lt.le] using Nat.find_min hex hk_lt
      have hsub_det (s : List A) (hs : isMinRes s) :
          PolyDet (Descriptive.Tree.subAt T s) (prependWord s ⁻¹' ordHausdorffDiff α B) ∧
          PolyDet (Descriptive.Tree.subAt T s) (prependWord s ⁻¹' ordHausdorffDiff α B)ᶜ := by
        rcases hs.1.2 with ⟨η, hη, hsB⟩
        let Ts := Descriptive.Tree.subAt T s
        let Bs : Ordinal.{v} → Set (ℕ → A) := fun ξ ↦ prependWord s ⁻¹' B ξ
        have hTs : P Ts := hT_sub s hs.1.1
        have hBs : ∀ ξ < α, IsOpenPoly Ts (Bs ξ) := fun ξ hξ ↦ isOpenPoly_subAt (hB ξ hξ)
        have hmem_s {y : ℕ → A} (hy : y ∈ Descriptive.Tree.body Ts) : prependWord s y ∈ B η := by
          rw [Descriptive.Tree.body_subAt] at hy; exact hsB ⟨prependWord_mem_wordCylinder s y, hy⟩
        have htransfer {γ : Ordinal.{v}} (hγ : γ < α)
            (heq : ∀ y ∈ Descriptive.Tree.body Ts,
              y ∈ prependWord s ⁻¹' ordHausdorffDiff α B ↔ y ∈ ordHausdorffDiff γ Bs) :
            PolyDet Ts (prependWord s ⁻¹' ordHausdorffDiff α B) ∧
              PolyDet Ts (prependWord s ⁻¹' ordHausdorffDiff α B)ᶜ :=
          ⟨(polyDet_congr_on_body heq).mpr
              (ih_both γ hγ Ts Bs hTs fun ξ hξ ↦ hBs ξ (hξ.trans hγ)).1,
           (polyDet_congr_on_body fun y hy ↦ not_congr (heq y hy)).mpr
              (ih_both γ hγ Ts Bs hTs fun ξ hξ ↦ hBs ξ (hξ.trans hγ)).2⟩
        rcases lt_or_eq_of_le (Order.succ_le_iff.mpr hη) with hsucc_lt | hsucc_eq
        · by_cases hpar : ordinalParity α = ordinalParity (η + 1)
          · exact htransfer (Order.succ_eq_add_one η ▸ hsucc_lt) fun y hy ↦ by
              rw [mem_preimage, mem_ordHausdorffDiff_iff_add_one_of_mem hη (hmem_s hy) hpar,
                ← preimage_ordHausdorffDiff, mem_preimage]
          · exact htransfer hη fun y hy ↦ by
              rw [mem_preimage, mem_ordHausdorffDiff_iff_self_of_mem hη (hmem_s hy) hpar,
                ← preimage_ordHausdorffDiff, mem_preimage]
        · have hsucc_eq' : η + 1 = α := by rwa [Order.succ_eq_add_one] at hsucc_eq
          have heq : ∀ y ∈ Descriptive.Tree.body Ts,
              y ∈ prependWord s ⁻¹' ordHausdorffDiff α B ↔ y ∈ (ordHausdorffDiff η Bs)ᶜ :=
            fun y hy ↦ by
              rw [mem_preimage, ← hsucc_eq',
                mem_ordHausdorffDiff_add_one_iff_not_mem_of_mem (hmem_s hy),
                mem_compl_iff, ← preimage_ordHausdorffDiff, mem_preimage]
          exact ⟨(polyDet_congr_on_body heq).mpr
              (ih_both η hη Ts Bs hTs fun ξ hξ ↦ hBs ξ (hξ.trans hη)).2,
            (polyDet_congr_on_body fun y hy ↦ by
              simpa only [mem_compl_iff, not_not] using not_congr (heq y hy)).mpr
              (ih_both η hη Ts Bs hTs fun ξ hξ ↦ hBs ξ (hξ.trans hη)).1⟩
      have hdet : ∀ s, isMinRes s →
          ResWinOnePoly T (ordHausdorffDiff α B) s ∨
            ResWinTwoPoly T (ordHausdorffDiff α B) s := fun s hs ↦ by
        by_cases hev : Even s.length
        · simpa [PolyDet, ResWinOnePoly, ResWinTwoPoly, hs.1.1, hev] using (hsub_det s hs).1
        · simpa [PolyDet, ResWinOnePoly, ResWinTwoPoly, hs.1.1, hev, or_comm] using
            (hsub_det s hs).2
      let O : Set (ℕ → A) :=
        ⋃ (s : List A) (_ : isMinRes s ∧ ResWinOnePoly T (ordHausdorffDiff α B) s),
          wordCylinder s
      have hO : IsOpenPoly T O := isOpenPoly_iUnion T fun s ↦ isOpenPoly_iUnion T fun _ ↦
        fun x _ hx ↦ ⟨s.length, fun y _ hpref ↦ by
          rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq] at hx ⊢; rwa [hpref]⟩
      rcases hT_open O hO with ⟨σ₀, hσ₀⟩ | ⟨τ₀, hτ₀⟩
      · exact Or.inl (exists_polyWinningOne_of_prefixFree_union hT_pruned hT_ne isMinRes
          (fun _ hs ↦ hs.1.1) hpf σ₀ hσ₀)
      · exact Or.inr (exists_polyWinningTwo_of_prefixFree_avoid hT_pruned hT_ne isMinRes
          (fun _ hs ↦ hs.1.1) hpf hcov hdet τ₀ hτ₀)
  refine ⟨hind α T B hT hB, polyDet_of_forall_firstMove (hP hT).2.1 fun a₀ ha₀ ↦ ?_⟩
  rw [compl_compl, preimage_ordHausdorffDiff]
  exact hind α (Descriptive.Tree.subAt T [a₀]) _ ((hP hT).2.2.1 [a₀] ha₀)
    fun ξ hξ ↦ isOpenPoly_subAt (hB ξ hξ)

private lemma polyDet_iff_isDetermined_top {A : Type u} [Nonempty A] (P : Set (ℕ → A)) :
    PolyDet (⊤ : Descriptive.tree A) P ↔ Descriptive.IsDetermined P := by
  classical
  constructor
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · refine Or.inl ⟨fun h ↦ polyStratOneFn Descriptive.Tree.isPruned_top trivial σ h.1,
        fun x hx ↦ hσ ?_⟩
      exact body_of_follows_polyStratOneFn Descriptive.Tree.isPruned_top trivial σ
        (fun _ ↦ trivial) fun k _ ↦ hx k
    · refine Or.inr ⟨fun h ↦ polyStratTwoFn Descriptive.Tree.isPruned_top trivial τ h.1,
        fun x hx ↦ hτ ?_⟩
      exact body_of_follows_polyStratTwoFn Descriptive.Tree.isPruned_top trivial τ
        (fun _ ↦ trivial) fun k _ ↦ hx k
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · let f₁ : List A → A :=
        fun u ↦ if he : Even u.length then σ ⟨u, he⟩ else Classical.arbitrary A
      refine Or.inl ⟨polyStratOneOfFn ⊤ trivial f₁ (fun _ _ _ ↦ trivial), fun x hx ↦ hσ ?_⟩
      intro k
      rw [body_polyStratOneOfFn_two_mul (T := (⊤ : Descriptive.tree A)) trivial f₁
        (fun _ _ _ ↦ trivial) hx k]
      dsimp only [f₁]
      rw [dite_eq_left (Descriptive.even_length_seqPrefix_two_mul x k)]
    · let f₂ : List A → A :=
        fun u ↦ if ho : Odd u.length then τ ⟨u, ho⟩ else Classical.arbitrary A
      refine Or.inr ⟨polyStratTwoOfFn ⊤ trivial f₂ (fun _ _ _ ↦ trivial), fun x hx ↦ hτ ?_⟩
      intro k
      rw [body_polyStratTwoOfFn_two_mul_add_one (T := (⊤ : Descriptive.tree A)) trivial f₂
        (fun _ _ _ ↦ trivial) hx k]
      dsimp only [f₂]
      rw [dite_eq_left (Descriptive.odd_length_seqPrefix_two_mul_add_one x k)]

/-- **Transfinite Hausdorff Difference Determinacy on `ℕ → A`**: for all ordinals `α : Ordinal.{v}`
and all discrete alphabets `A : Type u`, both `ordHausdorffDiff α B` and `(ordHausdorffDiff α B)ᶜ`
are determined whenever each `B ξ` (`ξ < α`) is open. -/
theorem isDetermined_ordHausdorffDiff_and_compl {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] (α : Ordinal.{v}) {B : Ordinal.{v} → Set (ℕ → A)}
    (hB : ∀ ξ < α, IsOpen (B ξ)) :
    Descriptive.IsDetermined (ordHausdorffDiff α B) ∧
      Descriptive.IsDetermined (ordHausdorffDiff α B)ᶜ := by
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨Descriptive.isDetermined_of_isEmpty _, Descriptive.isDetermined_of_isEmpty _⟩
  · have hres := polyDet_ordHausdorffDiff_and_compl (A := A) (· = ⊤) (fun S hS ↦ by
      subst hS
      refine ⟨Descriptive.Tree.isPruned_top, trivial, fun s _ ↦ ?_, fun U hU ↦ ?_⟩
      · ext u; simp
      · rw [polyDet_iff_isDetermined_top]
        refine IsOpen.isDetermined (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
        obtain ⟨n, hn⟩ := hU x (by simp) hx
        exact ⟨wordCylinder (Descriptive.seqPrefix x n),
          fun y hy ↦ hn y (by simp) (by
            simpa [Descriptive.length_seqPrefix] using
              Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hy),
          isOpen_wordCylinder _, Descriptive.self_mem_wordCylinder_seqPrefix x n⟩)
      α (T := ⊤) rfl fun ξ hξ x _ hx ↦ by
        obtain ⟨n, hn⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset (hB ξ hξ) hx
        exact ⟨n, fun y _ hpref ↦ hn (Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mpr
          (by simpa [Descriptive.length_seqPrefix] using hpref))⟩
    exact ⟨(polyDet_iff_isDetermined_top _).mp hres.1, (polyDet_iff_isDetermined_top _).mp hres.2⟩

/-- **Transfinite Hausdorff Difference Determinacy on arbitrary pruned trees**: for every pruned
tree `T`, every ordinal `α : Ordinal.{u}`, and every `IsOpenIn T` family `B`, both
`ordHausdorffDiff α B` and `(ordHausdorffDiff α B)ᶜ` are `IsDeterminedIn T`. -/
theorem isDeterminedIn_ordHausdorffDiff_and_compl (T : Descriptive.PrunedTree)
    (α : Ordinal.{u}) {B : Ordinal.{u} → Set (ℕ → T.Alpha)}
    (hB : ∀ ξ < α, Descriptive.IsOpenIn T (B ξ)) :
    Descriptive.IsDeterminedIn T (ordHausdorffDiff α B) ∧
      Descriptive.IsDeterminedIn T (ordHausdorffDiff α B)ᶜ := by
  have hres := polyDet_ordHausdorffDiff_and_compl (A := T.Alpha)
    (fun S ↦ Descriptive.Tree.IsPruned S ∧ [] ∈ S)
    (fun S ⟨hS_p, hS_ne⟩ ↦ ⟨hS_p, hS_ne, fun s hs ↦ ⟨hS_p.subAt s, by simpa using hs⟩,
      fun U hU ↦ polyDet_iff_isDeterminedIn.mpr
        (galeStewart_open_determinedIn_tree ⟨T.Alpha, S, hS_p, hS_ne⟩ hU)⟩)
    α ⟨T.pruned, T.nonempty⟩ hB
  exact ⟨polyDet_iff_isDeterminedIn.mp hres.1, polyDet_iff_isDeterminedIn.mp hres.2⟩

/-- **Gale–Stewart Open, Closed, Open-Boolean, and Transfinite Hausdorff Determinacy**:
packages open/closed determinacy on `ℕ → A` and arbitrary pruned trees `T`,
`Descriptive.IsOpenBooleanComb`, transfinite `ordHausdorffDiff` determinacy for all ordinals and
alphabets, finite equivalence with `Descriptive.hausdorffDiff`, and a non-open non-closed difference
witness on `ℕ → ℕ`. -/
theorem galeStewart_closedOpenDiff_determined :
    (∀ {A : Type u} [TopologicalSpace A] (U : Set (ℕ → A)),
      IsOpen U → Descriptive.IsDetermined U) ∧
    (∀ {A : Type u} [TopologicalSpace A] (F : Set (ℕ → A)),
      IsClosed F → Descriptive.IsDetermined F) ∧
    (∀ (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha)),
      Descriptive.IsOpenIn T U → Descriptive.IsDeterminedIn T U) ∧
    (∀ (T : Descriptive.PrunedTree) (F : Set (ℕ → T.Alpha)),
      Descriptive.IsClosedIn T F → Descriptive.IsDeterminedIn T F) ∧
    (∀ {A : Type u} [TopologicalSpace A] [DiscreteTopology A] (S : Set (ℕ → A)),
      Descriptive.IsOpenBooleanComb S → Descriptive.IsDetermined S) ∧
    (∀ {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
      (α : Ordinal.{u}) (B : Ordinal.{u} → Set (ℕ → A)),
      (∀ ξ < α, IsOpen (B ξ)) →
      Descriptive.IsDetermined (ordHausdorffDiff α B) ∧
        Descriptive.IsDetermined (ordHausdorffDiff α B)ᶜ) ∧
    (∀ (T : Descriptive.PrunedTree) (α : Ordinal.{u}) (B : Ordinal.{u} → Set (ℕ → T.Alpha)),
      (∀ ξ < α, Descriptive.IsOpenIn T (B ξ)) →
      Descriptive.IsDeterminedIn T (ordHausdorffDiff α B) ∧
        Descriptive.IsDeterminedIn T (ordHausdorffDiff α B)ᶜ) ∧
    (∀ {X : Type*} [TopologicalSpace X] (Us : List (Set X)),
      Us.IsChain (· ⊇ ·) → (∀ U ∈ Us, IsOpen U) →
      ∃ (n : ℕ) (B : Ordinal.{u} → Set X),
        (∀ ξ : Ordinal.{u}, IsOpen (B ξ)) ∧
        Descriptive.hausdorffDiff Us = ordHausdorffDiff (n : Ordinal.{u}) B) ∧
    (∃ S : Set (ℕ → ℕ), Descriptive.IsOpenBooleanComb S ∧ ¬ IsOpen S ∧ ¬ IsClosed S ∧
      Descriptive.IsDetermined S) := by
  refine ⟨fun _ hU ↦ hU.isDetermined, fun _ hF ↦ hF.isDetermined,
    fun T _ hU ↦ galeStewart_open_determinedIn_tree T hU,
    fun T _ hF ↦ galeStewart_closed_determinedIn_tree T hF,
    fun _ hS ↦ hS.isDetermined,
    fun α _ hB ↦ isDetermined_ordHausdorffDiff_and_compl α hB,
    fun T α _ hB ↦ isDeterminedIn_ordHausdorffDiff_and_compl T α hB,
    fun Us hchain hopen ↦ ⟨Us.length, chainToOrdSeq Us, isOpen_chainToOrdSeq hopen,
      (ordHausdorffDiff_eq_hausdorffDiff_of_isChain hchain).symm⟩, ?_⟩
  let U₀ : Set (ℕ → ℕ) := { x | ∃ n, x (2 * n) ≠ 0 }
  let U₁ : Set (ℕ → ℕ) := { x | ∃ n, x (2 * n + 1) ≠ 0 }
  let S : Set (ℕ → ℕ) := U₀ \ U₁
  have hopen_parity (r : ℕ) : IsOpen { x : ℕ → ℕ | ∃ n, x (2 * n + r) ≠ 0 } := by
    rw [show { x : ℕ → ℕ | ∃ n, x (2 * n + r) ≠ 0 } =
      ⋃ n : ℕ, { x : ℕ → ℕ | x (2 * n + r) ≠ 0 } by ext; simp]
    exact isOpen_iUnion fun n ↦
      show IsOpen ((fun x : ℕ → ℕ ↦ x (2 * n + r)) ⁻¹' { a : ℕ | a ≠ 0 }) from
        (isOpen_discrete _).preimage (continuous_apply (2 * n + r))
  have hU₀ : IsOpen U₀ := by simpa [U₀] using hopen_parity 0
  have hS_obc : Descriptive.IsOpenBooleanComb S :=
    hU₀.isOpenBooleanComb.sdiff (hopen_parity 1).isOpenBooleanComb
  have hcyl_eq {x y : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, y i = x i) :
      y ∈ wordCylinder (Descriptive.seqPrefix x N) := by
    rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hiN : i < N := by simpa using hi
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix, h i hiN]
  have hS_not_open : ¬ IsOpen S := fun hopen ↦ by
    let x₀ : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 0
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hopen
      (show x₀ ∈ S by refine ⟨⟨0, by simp [x₀]⟩, ?_⟩; rintro ⟨k, hk⟩; simp [x₀] at hk)
    let y : ℕ → ℕ := fun n ↦ if n = 0 ∨ n = 2 * N + 1 then 1 else 0
    have hy_cyl : y ∈ wordCylinder (Descriptive.seqPrefix x₀ N) :=
      hcyl_eq fun i hi ↦ by have hne : i ≠ 2 * N + 1 := (by omega); simp [x₀, y, hne]
    exact (hN hy_cyl).2 ⟨N, by simp [y]⟩
  have hS_not_closed : ¬ IsClosed S := fun hclosed ↦ by
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hclosed.isOpen_compl
      (show (fun _ : ℕ ↦ 0) ∈ Sᶜ by rintro ⟨⟨k, hk⟩, _⟩; simp at hk)
    let w : ℕ → ℕ := fun n ↦ if n = 2 * N then 1 else 0
    have hw_cyl : w ∈ wordCylinder (Descriptive.seqPrefix (fun _ : ℕ ↦ 0) N) :=
      hcyl_eq fun i hi ↦ by have hne : i ≠ 2 * N := (by omega); simp [w, hne]
    refine hN hw_cyl ⟨⟨N, by simp [w]⟩, ?_⟩
    rintro ⟨k, hk⟩; simp [w] at hk; omega
  exact ⟨S, hS_obc, hS_not_open, hS_not_closed, hS_obc.isDetermined⟩

end SetTheory.ErdosRadoBorelDeterm
