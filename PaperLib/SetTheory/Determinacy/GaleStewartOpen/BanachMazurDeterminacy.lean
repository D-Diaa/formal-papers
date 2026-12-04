/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import PaperLib.SetTheory.Determinacy.GaleStewartOpen.OpenClosedDeterminacy

import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.OpenDeterminacy

/-!
# Banach–Mazur Game (Oxtoby's Theorem) and Non-Determined Games under Choice

This module builds on pruned-tree Gale–Stewart games from `OpenClosedDeterminacy` to formalize
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Banach–Mazur game and Oxtoby's category characterization**:
   `PaperLib.SetTheory.Determinacy.BanachMazurGame` on descending sequences of nonempty open sets
   in any nonempty topological space, Oxtoby's theorem `banachMazur_playerTwo_wins_iff_comeager` via
   Zorn's lemma, the dual Player I forcing characterization
   `banachMazur_playerOne_forces_iff_exists_open_meager`, and corollaries for dense open and
   closed sets.
2. **Undetermined games under Choice and concrete examples**:
   `PaperLib.SetTheory.Determinacy.exists_nonDeterminedGame_underChoice` on the full binary tree,
   together with proper pruned subtree examples on `noConsecTrueTree`.

## Main definitions

* `PaperLib.SetTheory.Determinacy.NonemptyOpen`: subtype of nonempty open subsets of a
  topological space `X`.
* `PaperLib.SetTheory.Determinacy.banachMazurTree`: descriptive tree of descending finite chains
  of nonempty open subsets of `X`.
* `PaperLib.SetTheory.Determinacy.BanachMazurGame`: the topological Banach–Mazur game
  `BM(X, S)` as a `GaleStewartGame (NonemptyOpen X)`.
* `PaperLib.SetTheory.Determinacy.fullTreeGame`: Gale–Stewart game on the full tree `⊤` over
  an alphabet `A`.
* `PaperLib.SetTheory.Determinacy.bodyTopHomeomorph`: canonical homeomorphism between
  `Descriptive.Tree.body (⊤ : Descriptive.tree A)` and `ℕ → A`.
* `PaperLib.SetTheory.Determinacy.noConsecTrueTree`: pruned proper subtree of `⊤` on `Bool`
  forbidding consecutive `true` entries.

## Main results

* `PaperLib.SetTheory.Determinacy.isPruned_banachMazurTree`: `banachMazurTree X` is pruned over
  any nonempty topological space `X`.
* `PaperLib.SetTheory.Determinacy.banachMazur_playerTwo_wins_iff_comeager` and
  `PaperLib.SetTheory.Determinacy.banachMazur_playerTwo_wins_iff_mem_residual`: Oxtoby's theorem
  characterizing Player II winning strategies by comeagerness / membership in `residual X`.
* `PaperLib.SetTheory.Determinacy.banachMazur_playerOne_forces_iff_exists_open_meager`: dual
  Player I forcing characterization via locally meager nonempty open intersections.
* `PaperLib.SetTheory.Determinacy.exists_nonDeterminedGame_underChoice` and
  `PaperLib.SetTheory.Determinacy.exists_nonDeterminedGame_fullTree`: existence of a
  non-determined Gale–Stewart game on `Bool` under standard Lean axioms.
* `PaperLib.SetTheory.Determinacy.exists_properSubtree_isWinningOne_bool` and
  `PaperLib.SetTheory.Determinacy.exists_properSubtree_isWinningTwo_bool`: explicit winning
  strategy examples on `noConsecTrueTree`.

## References

* J. C. Oxtoby, *The Banach–Mazur game and Banach category theorem*, in *Contributions to the
  Theory of Games*, Vol. III, Ann. of Math. Stud. **39**, Princeton Univ. Press, 1957, pp. 159–163,
  doi:10.1515/9781400882151-009.
* D. Gale and F. M. Stewart, *Infinite games with perfect information*, in *Contributions to the
  Theory of Games*, Vol. II, Ann. of Math. Stud. **28**, Princeton Univ. Press, 1953, pp. 245–266,
  doi:10.1515/9781400881970-014.
* J. C. Oxtoby, *Measure and Category*, Graduate Texts in Mathematics, Vol. 2, Springer, 1971,
  doi:10.1007/978-1-4615-9964-7.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, Vol. 156,
  Springer, 1995, doi:10.1007/978-1-4612-4190-4.
-/

public section

universe u

open Filter Function Set TopologicalSpace Topology
open SetTheory.KonigDeltaDeterminacy

namespace PaperLib.SetTheory.Determinacy

private lemma odd_length_take_two_mul_add_one {A : Type u} {u : List A} {k : ℕ}
    (hk : 2 * k + 1 ≤ u.length) :
    Odd (u.take (2 * k + 1)).length :=
  ⟨k, by rw [List.length_take, Nat.min_eq_left hk]⟩

private lemma strategyOne_congr {A : Type u} {G : GaleStewartGame A} (σ : StrategyOne G)
    {u v : EvenNode G} (h : u.1 = v.1) : (σ u).1 = (σ v).1 := by
  cases u; cases v; simp only at h; subst h; rfl

private lemma strategyTwo_congr {A : Type u} {G : GaleStewartGame A} (τ : StrategyTwo G)
    {u v : OddNode G} (h : u.1 = v.1) : (τ u).1 = (τ v).1 := by
  cases u; cases v; simp only at h; subst h; rfl

private lemma list_all_adj_append_singleton {α : Type*} {P : α → α → Prop}
    {u : List α} (hu : ∀ i (hi : i + 1 < u.length), P u[i] u[i + 1]) (a : α)
    (ha : ∀ hne : u ≠ [], P (u.getLast hne) a) :
    ∀ i (hi : i + 1 < (u ++ [a]).length), P (u ++ [a])[i] (u ++ [a])[i + 1] := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
  · rw [List.getElem_append_left hlt, List.getElem_append_left (Nat.lt_of_succ_lt hlt)]
    exact hu i hlt
  · have hne : u ≠ [] := by rintro rfl; simp at heq
    have hi_eq : i = u.length - 1 := by omega
    subst hi_eq
    have h1 : u.length - 1 + 1 = u.length := by omega
    simp only [h1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
      List.getElem_append_left (show u.length - 1 < u.length by omega),
      ← List.getLast_eq_getElem hne]
    exact ha hne

/-! ### Banach–Mazur Game and Oxtoby's Category Characterization -/

section BanachMazur

/-- The type of nonempty open subsets of a topological space `X`. -/
@[expose]
def NonemptyOpen (X : Type u) [TopologicalSpace X] : Type u :=
  {U : Set X // IsOpen U ∧ U.Nonempty}

/-- The descriptive tree of nested descending sequences of nonempty open subsets of `X`. -/
@[expose]
def banachMazurTree (X : Type u) [TopologicalSpace X] :
    Descriptive.tree (NonemptyOpen X) where
  val := {u : List (NonemptyOpen X) |
    ∀ i (hi : i + 1 < u.length), (u[i + 1]).1 ⊆ (u[i]).1}
  property := by
    intro u a hu i hi
    have hi' : i + 1 < (u ++ [a]).length := by simp; omega
    have hsub := hu i hi'
    rwa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at hsub

/-- Definitional characterization of `banachMazurTree X`. -/
lemma banachMazurTree_def (X : Type u) [TopologicalSpace X] :
    (banachMazurTree X : Set (List (NonemptyOpen X))) =
      {u : List (NonemptyOpen X) |
        ∀ i (hi : i + 1 < u.length), (u[i + 1]).1 ⊆ (u[i]).1} := rfl

/-- Membership characterization for `banachMazurTree X`. -/
lemma mem_banachMazurTree_iff {X : Type u} [TopologicalSpace X] {u : List (NonemptyOpen X)} :
    u ∈ banachMazurTree X ↔
      ∀ i (hi : i + 1 < u.length), (u[i + 1]).1 ⊆ (u[i]).1 := Iff.rfl

/-- The empty sequence belongs to `banachMazurTree X`. -/
@[simp]
lemma nil_mem_banachMazurTree (X : Type u) [TopologicalSpace X] :
    ([] : List (NonemptyOpen X)) ∈ banachMazurTree X := by
  rw [mem_banachMazurTree_iff]; intro i hi; simp at hi

private lemma append_singleton_mem_banachMazurTree {X : Type u} [TopologicalSpace X]
    {u : List (NonemptyOpen X)} (hu : u ∈ banachMazurTree X) (W : NonemptyOpen X)
    (hsub : ∀ hne : u ≠ [], W.1 ⊆ (u.getLast hne).1) :
    u ++ [W] ∈ banachMazurTree X :=
  mem_banachMazurTree_iff.mpr
    (list_all_adj_append_singleton (P := fun A B : NonemptyOpen X ↦ B.1 ⊆ A.1)
      (mem_banachMazurTree_iff.mp hu) W hsub)

/-- Over any nonempty topological space `X`, `banachMazurTree X` is pruned. -/
theorem isPruned_banachMazurTree (X : Type u) [TopologicalSpace X] [Nonempty X] :
    Descriptive.Tree.IsPruned (banachMazurTree X) := by
  intro u hu
  by_cases hne : u = []
  · subst hne
    refine ⟨⟨Set.univ, isOpen_univ, Set.univ_nonempty⟩, ?_⟩
    rw [mem_banachMazurTree_iff]
    intro i hi
    change i + 1 < 1 at hi
    omega
  · refine ⟨u.getLast hne, append_singleton_mem_banachMazurTree hu (u.getLast hne)
      fun _ ↦ Subset.rfl⟩

/-- The **Banach–Mazur game** `BanachMazurGame X S` on a nonempty topological space `X` with
target set `S : Set X`: Players I and II alternately choose nested nonempty open sets
`U₀ ⊇ V₀ ⊇ U₁ ⊇ V₁ ⊇ ...`, and Player II wins if and only if `⋂ n, (x n).1 ⊆ S`. -/
@[expose]
def BanachMazurGame (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    GaleStewartGame (NonemptyOpen X) where
  tree := banachMazurTree X
  isPruned := isPruned_banachMazurTree X
  root_mem := nil_mem_banachMazurTree X
  payoff := {x : Descriptive.Tree.body (banachMazurTree X) |
    ¬ (⋂ n : ℕ, (x.1 n).1) ⊆ S}

/-- Definitional unfolding of `BanachMazurGame X S`. -/
lemma banachMazurGame_def (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    BanachMazurGame X S =
      ⟨banachMazurTree X, isPruned_banachMazurTree X, nil_mem_banachMazurTree X,
        {x : Descriptive.Tree.body (banachMazurTree X) | ¬ (⋂ n : ℕ, (x.1 n).1) ⊆ S}⟩ := rfl

/-- The game tree of `BanachMazurGame X S` is `banachMazurTree X`. -/
@[simp, grind =]
lemma banachMazurGame_tree (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    (BanachMazurGame X S).tree = banachMazurTree X := rfl

/-- The Player I payoff set of `BanachMazurGame X S`. -/
@[simp, grind =]
lemma banachMazurGame_payoff (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    (BanachMazurGame X S).payoff =
      {x : Descriptive.Tree.body (banachMazurTree X) | ¬ (⋂ n : ℕ, (x.1 n).1) ⊆ S} := rfl

/-- Characterization of winning strategies for Player II in `BanachMazurGame X S`: `τ` wins iff
every legal play `x` following `τ` satisfies `⋂ n, (x.1 n).1 ⊆ S`. -/
theorem banachMazur_isWinningTwo_iff {X : Type u} [TopologicalSpace X] [Nonempty X]
    {S : Set X} {τ : StrategyTwo (BanachMazurGame X S)} :
    IsWinningTwo (BanachMazurGame X S) τ ↔
      ∀ ⦃x : Descriptive.Tree.body (banachMazurTree X)⦄,
        FollowsStrategyTwo (BanachMazurGame X S) τ x → (⋂ n : ℕ, (x.1 n).1) ⊆ S := by
  constructor
  · intro h x hx
    have hnot := h hx
    change ¬ (¬ (⋂ n : ℕ, (x.1 n).1) ⊆ S) at hnot
    exact not_not.mp hnot
  · intro h x hx
    change ¬ (¬ (⋂ n : ℕ, (x.1 n).1) ⊆ S)
    exact not_not.mpr (h hx)

private lemma banachMazur_chain_antitone {X : Type u} [TopologicalSpace X]
    {u : List (NonemptyOpen X)} (hu : u ∈ banachMazurTree X)
    {i j : ℕ} (hij : i ≤ j) (hj : j < u.length) :
    (u[j]).1 ⊆ (u[i]).1 := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact Subset.rfl
  | succ j ih =>
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (hu j hj).trans (ih (Nat.lt_succ_iff.mp hlt) (by omega))
    · exact Subset.rfl

private def bmActiveOpen {X : Type u} [TopologicalSpace X]
    (u : List (NonemptyOpen X)) : Set X :=
  if h : u = [] then Set.univ else (u.getLast h).1

private lemma isOpen_bmActiveOpen {X : Type u} [TopologicalSpace X]
    (u : List (NonemptyOpen X)) : IsOpen (bmActiveOpen u) := by
  dsimp [bmActiveOpen]; split_ifs with h
  · exact isOpen_univ
  · exact (u.getLast h).2.1

private lemma nonempty_bmActiveOpen {X : Type u} [TopologicalSpace X] [Nonempty X]
    (u : List (NonemptyOpen X)) : (bmActiveOpen u).Nonempty := by
  dsimp [bmActiveOpen]; split_ifs with h
  · exact Set.univ_nonempty
  · exact (u.getLast h).2.2

private lemma bmActiveOpen_subset_take {X : Type u} [TopologicalSpace X]
    {w : List (NonemptyOpen X)} (hw : w ∈ banachMazurTree X)
    {m : ℕ} (hm : m ≤ w.length) :
    bmActiveOpen w ⊆ bmActiveOpen (w.take m) := by
  rcases m with _ | m
  · simp [bmActiveOpen]
  · have hw_ne : w ≠ [] := by rintro rfl; simp at hm
    have htake_ne : w.take (m + 1) ≠ [] := by
      intro h; have hlen := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hlen; omega
    dsimp [bmActiveOpen]
    rw [dite_eq_right hw_ne, dite_eq_right htake_ne,
      List.getLast_eq_getElem hw_ne, List.getLast_eq_getElem htake_ne]
    have hlen_take : (w.take (m + 1)).length = m + 1 := List.length_take_of_le hm
    simp only [hlen_take, Nat.add_sub_cancel, List.getElem_take]
    exact banachMazur_chain_antitone hw (by omega) (by omega)

private def IsBMHistory {X : Type u} [TopologicalSpace X] [Nonempty X] (S : Set X)
    (τ : StrategyTwo (BanachMazurGame X S)) (n : ℕ) (u : List (NonemptyOpen X)) : Prop :=
  ∃ (hu : u ∈ banachMazurTree X), u.length = 2 * n ∧
    ∀ (k : ℕ) (hk : 2 * k + 1 < u.length),
      u[2 * k + 1] = (τ ⟨u.take (2 * k + 1),
        Descriptive.Tree.mem_of_prefix (u.take_prefix (2 * k + 1)) hu,
        odd_length_take_two_mul_add_one hk.le⟩).1

private structure BMLevel {X : Type u} [TopologicalSpace X] [Nonempty X] (S : Set X)
    (τ : StrategyTwo (BanachMazurGame X S)) (n : ℕ) where
  histories : Set (List (NonemptyOpen X))
  isBM : ∀ u ∈ histories, IsBMHistory S τ n u
  pairwiseDisjoint : ∀ u₁ ∈ histories, ∀ u₂ ∈ histories,
    u₁ ≠ u₂ → Disjoint (bmActiveOpen u₁) (bmActiveOpen u₂)
  denseUnion : Dense (⋃ u ∈ histories, bmActiveOpen u)

private structure BMLevelSucc {X : Type u} [TopologicalSpace X] [Nonempty X] (S : Set X)
    (τ : StrategyTwo (BanachMazurGame X S)) {n : ℕ} (L : BMLevel S τ n) where
  level : BMLevel S τ (n + 1)
  take_mem : ∀ v ∈ level.histories, v.take (2 * n) ∈ L.histories

private def bmLevelZero {X : Type u} [TopologicalSpace X] [Nonempty X] (S : Set X)
    (τ : StrategyTwo (BanachMazurGame X S)) : BMLevel S τ 0 where
  histories := {([] : List (NonemptyOpen X))}
  isBM := by rintro u rfl; exact ⟨nil_mem_banachMazurTree X, rfl, fun _ hk ↦ by simp at hk⟩
  pairwiseDisjoint := by rintro u₁ rfl u₂ rfl hne; exact False.elim (hne rfl)
  denseUnion := by
    have huniv : (⋃ u ∈ ({[]} : Set (List (NonemptyOpen X))), bmActiveOpen u) = Set.univ := by
      ext x; simp [bmActiveOpen]
    rw [huniv]; exact dense_univ

private noncomputable def bmLevelSucc {X : Type u} [TopologicalSpace X] [Nonempty X] (S : Set X)
    (τ : StrategyTwo (BanachMazurGame X S)) {n : ℕ} (L : BMLevel S τ n) :
    BMLevelSucc S τ L := by
  classical
  let 𝒞 : Set (Set (List (NonemptyOpen X))) :=
    {𝒜 | (∀ v ∈ 𝒜, IsBMHistory S τ (n + 1) v ∧ v.take (2 * n) ∈ L.histories) ∧
      (∀ v₁ ∈ 𝒜, ∀ v₂ ∈ 𝒜, v₁ ≠ v₂ → Disjoint (bmActiveOpen v₁) (bmActiveOpen v₂))}
  have hzorn : ∃ ℱ, Maximal (· ∈ 𝒞) ℱ := by
    refine zorn_subset 𝒞 fun c hc hchain ↦ ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rintro v ⟨𝒜, h𝒜c, hv𝒜⟩; exact (hc h𝒜c).1 v hv𝒜
    · rintro v₁ ⟨𝒜₁, h𝒜₁, hv₁⟩ v₂ ⟨𝒜₂, h𝒜₂, hv₂⟩ hne
      rcases hchain.total h𝒜₁ h𝒜₂ with h12 | h21
      · exact (hc h𝒜₂).2 v₁ (h12 hv₁) v₂ hv₂ hne
      · exact (hc h𝒜₁).2 v₁ hv₁ v₂ (h21 hv₂) hne
    · exact fun 𝒜 h𝒜 ↦ Set.subset_sUnion_of_mem h𝒜
  let ℱ := hzorn.choose
  have hℱ_max : Maximal (· ∈ 𝒞) ℱ := hzorn.choose_spec
  have hℱ_mem : ℱ ∈ 𝒞 := hℱ_max.prop
  refine ⟨⟨ℱ, fun v hv ↦ (hℱ_mem.1 v hv).1, hℱ_mem.2, ?_⟩, fun v hv ↦ (hℱ_mem.1 v hv).2⟩
  rw [dense_iff_inter_open]
  intro O hO_open hO_ne
  obtain ⟨x₀, hx₀O, hx₀U⟩ := L.denseUnion.inter_open_nonempty O hO_open hO_ne
  simp only [Set.mem_iUnion, exists_prop] at hx₀U
  rcases hx₀U with ⟨u, huL, hx₀u⟩
  obtain ⟨hu_tree, hu_len, hu_tau⟩ := L.isBM u huL
  let W : NonemptyOpen X :=
    ⟨O ∩ bmActiveOpen u, hO_open.inter (isOpen_bmActiveOpen u), ⟨x₀, hx₀O, hx₀u⟩⟩
  have huW : u ++ [W] ∈ banachMazurTree X :=
    append_singleton_mem_banachMazurTree hu_tree W fun hne ↦ by
      dsimp only [W, bmActiveOpen]; rw [dite_eq_right hne]; exact Set.inter_subset_right
  have huW_odd : Odd (u ++ [W]).length := ⟨n, by simp [hu_len]⟩
  let V := τ ⟨u ++ [W], huW, huW_odd⟩
  have hVW : V.1.1 ⊆ W.1 := by
    have hV := V.2
    change (u ++ [W]) ++ [V.1] ∈ banachMazurTree X at hV
    have hsub := hV u.length (by simp)
    have hlen_uW : (u ++ [W]).length = u.length + 1 := by simp
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hsub
    simpa [hlen_uW] using hsub
  have hv_tree : (u ++ [W]) ++ [V.1] ∈ banachMazurTree X :=
    append_singleton_mem_banachMazurTree huW V.1 fun hne ↦ by
      rw [List.getLast_append_singleton]; exact hVW
  have hv_len : ((u ++ [W]) ++ [V.1]).length = 2 * (n + 1) := by simp [hu_len]; omega
  have hv_take : ((u ++ [W]) ++ [V.1]).take (2 * n) = u := by
    rw [List.append_assoc, ← hu_len]; simp
  have hv_bm : IsBMHistory S τ (n + 1) ((u ++ [W]) ++ [V.1]) := by
    refine ⟨hv_tree, hv_len, fun k hk ↦ ?_⟩
    rw [hv_len] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : 2 * k + 1 < 2 * n + 2)) with
      hlt | heq
    · have hlt_u : 2 * k + 1 < u.length := by omega
      have hlt_uW : 2 * k + 1 < (u ++ [W]).length := by simp; omega
      rw [List.getElem_append_left hlt_uW, List.getElem_append_left hlt_u]
      refine (hu_tau k hlt_u).trans (strategyTwo_congr τ ?_)
      dsimp only
      rw [List.take_append_of_le_length hlt_uW.le, List.take_append_of_le_length hlt_u.le]
    · have hk_eq : k = n := by omega
      subst k
      have hlen_uW_eq : (u ++ [W]).length = 2 * n + 1 := by simp [hu_len]
      rw [List.getElem_append_right hlen_uW_eq.le]
      have hz : 2 * n + 1 - (u ++ [W]).length = 0 := by simp [hlen_uW_eq]
      simp only [hz, List.getElem_singleton]
      refine strategyTwo_congr τ ?_
      dsimp only
      rw [List.take_append_of_le_length hlen_uW_eq.ge, List.take_of_length_le hlen_uW_eq.le]
  have hv_active : bmActiveOpen ((u ++ [W]) ++ [V.1]) = V.1.1 := by
    have hne : (u ++ [W]) ++ [V.1] ≠ [] := by simp
    dsimp only [bmActiveOpen]; rw [dite_eq_right hne, List.getLast_append_singleton]
  have hv_sub_O : bmActiveOpen ((u ++ [W]) ++ [V.1]) ⊆ O :=
    hv_active ▸ hVW.trans Set.inter_subset_left
  let v := (u ++ [W]) ++ [V.1]
  by_cases hdisj : ∀ w ∈ ℱ, Disjoint (bmActiveOpen v) (bmActiveOpen w)
  · have hins : insert v ℱ ∈ 𝒞 := by
      refine ⟨?_, ?_⟩
      · rintro w (rfl | hw)
        · exact ⟨hv_bm, hv_take ▸ huL⟩
        · exact hℱ_mem.1 w hw
      · rintro w₁ (rfl | hw₁) w₂ (rfl | hw₂) hne
        · exact False.elim (hne rfl)
        · exact hdisj w₂ hw₂
        · exact (hdisj w₁ hw₁).symm
        · exact hℱ_mem.2 w₁ hw₁ w₂ hw₂ hne
    have hvℱ : v ∈ ℱ :=
      hℱ_max.eq_of_subset hins (Set.subset_insert v ℱ) ▸ Set.mem_insert v ℱ
    obtain ⟨p, hp⟩ := nonempty_bmActiveOpen v
    exact ⟨p, hv_sub_O hp, Set.mem_biUnion hvℱ hp⟩
  · push Not at hdisj
    rcases hdisj with ⟨w, hwℱ, hnotdisj⟩
    obtain ⟨p, hpv, hpw⟩ := Set.not_disjoint_iff.mp hnotdisj
    exact ⟨p, hv_sub_O hpv, Set.mem_biUnion hwℱ hpw⟩

private noncomputable def bmTower {X : Type u} [TopologicalSpace X] [Nonempty X] (S : Set X)
    (τ : StrategyTwo (BanachMazurGame X S)) : ∀ n : ℕ, BMLevel S τ n
  | 0 => bmLevelZero S τ
  | n + 1 => (bmLevelSucc S τ (bmTower S τ n)).level

private lemma exists_seq_dense_open_of_mem_residual {X : Type u} [TopologicalSpace X]
    {T : Set X} (hT : T ∈ residual X) :
    ∃ G : ℕ → Set X, (∀ k, IsOpen (G k)) ∧ (∀ k, Dense (G k)) ∧ (⋂ k, G k) ⊆ T := by
  rw [mem_residual_iff] at hT
  rcases hT with ⟨𝒞, h𝒞_open, h𝒞_dense, h𝒞_count, h𝒞_sub⟩
  by_cases hne : 𝒞.Nonempty
  · obtain ⟨G, rfl⟩ := h𝒞_count.exists_eq_range hne
    exact ⟨G, fun k ↦ h𝒞_open (G k) ⟨k, rfl⟩, fun k ↦ h𝒞_dense (G k) ⟨k, rfl⟩,
      by simpa using h𝒞_sub⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    rw [Set.sInter_empty, Set.univ_subset_iff] at h𝒞_sub
    exact ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ ↦ dense_univ, by simp [h𝒞_sub]⟩

/-- **Oxtoby's Theorem (Player II characterization)**: over any nonempty topological space `X`,
Player II has a winning strategy in `BanachMazurGame X S` if and only if `Sᶜ` is meager
(equivalently `S` is comeager). -/
theorem banachMazur_playerTwo_wins_iff_comeager
    (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    (∃ τ : StrategyTwo (BanachMazurGame X S), IsWinningTwo (BanachMazurGame X S) τ) ↔
      IsMeagre Sᶜ := by
  classical
  constructor
  · -- Step 1: From a winning Player II strategy, build dense open level unions G n covering S.
    rintro ⟨τ, hτ⟩
    let L := bmTower S τ
    let G : ℕ → Set X := fun n ↦ ⋃ v ∈ (L (n + 1)).histories, bmActiveOpen v
    have hG_open (n : ℕ) : IsOpen (G n) := isOpen_biUnion fun v _ ↦ isOpen_bmActiveOpen v
    have hG_dense (n : ℕ) : Dense (G n) := (L (n + 1)).denseUnion
    -- Step 2: Any point p ∈ ⋂ n, G n induces a coherent τ-play x with p ∈ ⋂ n, (x n).1 ⊆ S.
    have hG_sub : (⋂ n : ℕ, G n) ⊆ S := by
      intro p hp
      rw [Set.mem_iInter] at hp
      have hex (n : ℕ) : ∃ v ∈ (L (n + 1)).histories, p ∈ bmActiveOpen v := by
        simpa [G] using hp n
      let v : ℕ → List (NonemptyOpen X) := fun n ↦ (hex n).choose
      have hv_mem (n : ℕ) : v n ∈ (L (n + 1)).histories := (hex n).choose_spec.1
      have hpv (n : ℕ) : p ∈ bmActiveOpen (v n) := (hex n).choose_spec.2
      have hv_tree (n : ℕ) : v n ∈ banachMazurTree X := ((L (n + 1)).isBM (v n) (hv_mem n)).1
      have hv_len (n : ℕ) : (v n).length = 2 * (n + 1) := ((L (n + 1)).isBM (v n) (hv_mem n)).2.1
      have hv_tau (n : ℕ) : ∀ (k : ℕ) (hk : 2 * k + 1 < (v n).length),
          (v n)[2 * k + 1] = (τ ⟨(v n).take (2 * k + 1),
            Descriptive.Tree.mem_of_prefix ((v n).take_prefix (2 * k + 1)) (hv_tree n),
            odd_length_take_two_mul_add_one hk.le⟩).1 :=
        ((L (n + 1)).isBM (v n) (hv_mem n)).2.2
      have hv_coh (n : ℕ) : (v (n + 1)).take (2 * (n + 1)) = v n := by
        let u := (v (n + 1)).take (2 * (n + 1))
        have hu_mem : u ∈ (L (n + 1)).histories :=
          (bmLevelSucc S τ (L (n + 1))).take_mem (v (n + 1)) (hv_mem (n + 1))
        have hpu : p ∈ bmActiveOpen u :=
          bmActiveOpen_subset_take (hv_tree (n + 1)) (by rw [hv_len (n + 1)]; omega) (hpv (n + 1))
        by_contra hne
        exact Set.not_disjoint_iff.mpr ⟨p, hpu, hpv n⟩
          ((L (n + 1)).pairwiseDisjoint u hu_mem (v n) (hv_mem n) hne)
      have hv_coh_add (m d : ℕ) : (v (m + d)).take (2 * (m + 1)) = v m := by
        induction d with
        | zero => exact List.take_of_length_le (by rw [hv_len m])
        | succ d ih =>
          have h1 := congrArg (List.take (2 * (m + 1))) (hv_coh (m + d))
          rw [List.take_take, Nat.min_eq_left (by omega)] at h1
          exact h1.trans ih
      let x : ℕ → NonemptyOpen X := fun m ↦ (v m)[m]'(by rw [hv_len m]; omega)
      have hseq (m : ℕ) : Descriptive.seqPrefix x m = (v m).take m := by
        refine List.ext_getElem
          (by rw [Descriptive.length_seqPrefix, List.length_take, hv_len m]; omega)
          fun i hi₁ hi₂ ↦ ?_
        rw [Descriptive.length_seqPrefix] at hi₁
        rw [Descriptive.getElem_seqPrefix, List.getElem_take]
        have hm_eq : i + (m - i) = m := Nat.add_sub_cancel' hi₁.le
        have htake_i : (v m).take (2 * (i + 1)) = v i := by
          simpa [hm_eq] using hv_coh_add i (m - i)
        have hget : (v i)[i]'(by rw [hv_len i]; omega) =
            ((v m).take (2 * (i + 1)))[i]'(by rw [htake_i, hv_len i]; omega) := by
          simp_rw [htake_i]
        rw [List.getElem_take] at hget
        exact hget
      have hx_body : x ∈ Descriptive.Tree.body (banachMazurTree X) := fun m ↦ by
        rw [hseq m]; exact Descriptive.Tree.mem_of_prefix ((v m).take_prefix m) (hv_tree m)
      have hx_fol : FollowsStrategyTwo (BanachMazurGame X S) τ ⟨x, hx_body⟩ := fun k ↦ by
        have hk_eq : k + (k + 1) = 2 * k + 1 := by omega
        have htake_k : (v (2 * k + 1)).take (2 * (k + 1)) = v k := by
          simpa [hk_eq] using hv_coh_add k (k + 1)
        have hx_eq : x (2 * k + 1) = (v k)[2 * k + 1]'(by rw [hv_len k]; omega) := by
          have h1 : (v (2 * k + 1))[2 * k + 1]'(by rw [hv_len (2 * k + 1)]; omega) =
              ((v (2 * k + 1)).take (2 * (k + 1)))[2 * k + 1]'(by
                rw [htake_k, hv_len k]; omega) := by rw [List.getElem_take]
          simpa [x, htake_k] using h1
        change x (2 * k + 1) = (τ ⟨Descriptive.seqPrefix x (2 * k + 1), _⟩).1
        rw [hx_eq, hv_tau k k (by rw [hv_len k]; omega)]
        refine strategyTwo_congr τ ?_
        dsimp only
        rw [hseq (2 * k + 1), ← htake_k, List.take_take, Nat.min_eq_left (by omega)]
      have hnot := hτ hx_fol
      change ¬ (¬ (⋂ n : ℕ, (x n).1) ⊆ S) at hnot
      rw [not_not] at hnot
      refine hnot (Set.mem_iInter.mpr fun j ↦ ?_)
      have hj_ne : v j ≠ [] := by
        intro h; have hlen := congrArg List.length h; rw [hv_len j] at hlen; simp at hlen
      have hsub_j : bmActiveOpen (v j) ⊆ (x j).1 := by
        dsimp [bmActiveOpen, x]
        rw [dite_eq_right hj_ne, List.getLast_eq_getElem hj_ne]
        exact banachMazur_chain_antitone (hv_tree j) (by rw [hv_len j]; omega)
          (by rw [hv_len j]; omega)
      exact hsub_j (hpv j)
    rw [IsMeagre, compl_compl, mem_residual_iff]
    refine ⟨Set.range G, ?_, ?_, Set.countable_range G, by simpa using hG_sub⟩
    · rintro _ ⟨n, rfl⟩; exact hG_open n
    · rintro _ ⟨n, rfl⟩; exact hG_dense n
  · -- Step 3: Conversely, intersect with dense open sets G k on move 2 * k + 1.
    intro hmeagre
    rw [IsMeagre, compl_compl] at hmeagre
    obtain ⟨G, hG_open, hG_dense, hG_sub⟩ := exists_seq_dense_open_of_mem_residual hmeagre
    refine ⟨fun u ↦ ?_, fun x hx ↦ ?_⟩
    · have hu_ne : u.1 ≠ [] := by
        rintro h; rcases u.2.2 with ⟨k, hk⟩; simp [h] at hk
      let k := u.1.length / 2
      let U := u.1.getLast hu_ne
      let V : NonemptyOpen X :=
        ⟨U.1 ∩ G k, U.2.1.inter (hG_open k), (hG_dense k).inter_open_nonempty U.1 U.2.1 U.2.2⟩
      exact ⟨V, append_singleton_mem_banachMazurTree u.2.1 V fun _ ↦ Set.inter_subset_left⟩
    · change ¬ (¬ (⋂ n : ℕ, (x.1 n).1) ⊆ S)
      rw [not_not]
      refine Set.Subset.trans ?_ hG_sub
      intro p hp
      rw [Set.mem_iInter] at hp ⊢
      intro k
      have hstep := hx k
      have hdiv : (Descriptive.seqPrefix x.1 (2 * k + 1)).length / 2 = k := by simp; omega
      have hp_mem : p ∈ (x.1 (2 * k + 1)).1 := hp (2 * k + 1)
      dsimp only at hstep
      rw [hstep, hdiv] at hp_mem
      exact hp_mem.2

/-- **Oxtoby's Theorem (residual filter formulation)**: Player II has a winning strategy in
`BanachMazurGame X S` if and only if `S ∈ residual X`. -/
theorem banachMazur_playerTwo_wins_iff_mem_residual
    (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    (∃ τ : StrategyTwo (BanachMazurGame X S), IsWinningTwo (BanachMazurGame X S) τ) ↔
      S ∈ residual X := by
  rw [banachMazur_playerTwo_wins_iff_comeager, IsMeagre, compl_compl]

private def bmLiftOpen {X : Type u} [TopologicalSpace X] (U₀ : NonemptyOpen X)
    (W : NonemptyOpen U₀.1) : NonemptyOpen X :=
  ⟨(Subtype.val : U₀.1 → X) '' W.1,
    U₀.2.1.isOpenEmbedding_subtypeVal.isOpenMap W.1 W.2.1,
    W.2.2.image Subtype.val⟩

private def bmRestrictOpen {X : Type u} [TopologicalSpace X] (U₀ : NonemptyOpen X)
    (V : NonemptyOpen X) (hsub : V.1 ⊆ U₀.1) : NonemptyOpen U₀.1 :=
  ⟨(Subtype.val : U₀.1 → X) ⁻¹' V.1,
    V.2.1.preimage continuous_subtype_val,
    ⟨⟨V.2.2.some, hsub V.2.2.some_mem⟩, V.2.2.some_mem⟩⟩

private lemma bmLiftOpen_bmRestrictOpen {X : Type u} [TopologicalSpace X]
    (U₀ V : NonemptyOpen X) (hsub : V.1 ⊆ U₀.1) :
    bmLiftOpen U₀ (bmRestrictOpen U₀ V hsub) = V := by
  apply Subtype.ext
  dsimp [bmLiftOpen, bmRestrictOpen]
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact Set.inter_eq_left.mpr hsub

private lemma bmRestrictOpen_subset {X : Type u} [TopologicalSpace X]
    (U₀ : NonemptyOpen X) (W : NonemptyOpen U₀.1) (V : NonemptyOpen X)
    (hsub : V.1 ⊆ U₀.1) (hsubW : V.1 ⊆ (bmLiftOpen U₀ W).1) :
    (bmRestrictOpen U₀ V hsub).1 ⊆ W.1 := by
  dsimp [bmRestrictOpen, bmLiftOpen] at hsubW ⊢
  calc
    (Subtype.val : U₀.1 → X) ⁻¹' V.1 ⊆
        (Subtype.val : U₀.1 → X) ⁻¹' ((Subtype.val : U₀.1 → X) '' W.1) :=
      Set.preimage_mono hsubW
    _ = W.1 := Subtype.val_injective.preimage_image W.1

private lemma cons_map_bmLiftOpen_mem {X : Type u} [TopologicalSpace X] (U₀ : NonemptyOpen X)
    {w : List (NonemptyOpen U₀.1)} (hw : w ∈ banachMazurTree U₀.1) :
    U₀ :: w.map (bmLiftOpen U₀) ∈ banachMazurTree X := by
  rw [mem_banachMazurTree_iff]
  intro i hi
  simp only [List.length_cons, List.length_map] at hi
  rcases i with _ | i
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
    exact Subtype.coe_image_subset U₀.1 _
  · simp only [List.getElem_cons_succ, List.getElem_map]
    exact Set.image_mono (hw i (by omega))

private lemma seqPrefix_cons_map {X : Type u} [TopologicalSpace X] (U₀ : NonemptyOpen X)
    (y : ℕ → NonemptyOpen U₀.1) (m : ℕ) :
    Descriptive.seqPrefix (fun n : ℕ ↦ match n with
      | 0 => U₀
      | k + 1 => bmLiftOpen U₀ (y k)) (m + 1) =
      U₀ :: (Descriptive.seqPrefix y m).map (bmLiftOpen U₀) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]
  rcases i with _ | i <;> simp

/-- **Dual Player I characterization in the Banach–Mazur game**: over any nonempty topological
space `X`, Player I has a strategy forcing `⋂ n, (x.1 n).1 ⊆ Sᶜ` if and only if there exists a
nonempty open set `U ⊆ X` such that `U ∩ S` is meager.

Note that this characterizes the forcing condition `(⋂ n, (x.1 n).1) ⊆ Sᶜ` rather than
`IsWinningOne (BanachMazurGame X S)` (which requires `¬ (⋂ n, (x.1 n).1) ⊆ S`, hence nonemptiness
of the intersection). -/
theorem banachMazur_playerOne_forces_iff_exists_open_meager
    (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    (∃ σ : StrategyOne (BanachMazurGame X S),
      ∀ ⦃x : Descriptive.Tree.body (banachMazurTree X)⦄,
        FollowsStrategyOne (BanachMazurGame X S) σ x → (⋂ n : ℕ, (x.1 n).1) ⊆ Sᶜ) ↔
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U ∩ S) := by
  classical
  constructor
  · -- Step 1: Turn Player I's tail after U₀ = σ [] into a Player II strategy on U₀.1.
    rintro ⟨σ, hσ⟩
    let U₀ : NonemptyOpen X := (σ ⟨[], nil_mem_banachMazurTree X, Even.zero⟩).1
    have hY_ne : Nonempty U₀.1 := ⟨⟨U₀.2.2.some, U₀.2.2.some_mem⟩⟩
    let T_Y : Set U₀.1 := (Subtype.val : U₀.1 → X) ⁻¹' Sᶜ
    let τ : StrategyTwo (BanachMazurGame U₀.1 T_Y) := fun w ↦
      have hw_ne : w.1 ≠ [] := by
        rintro h; rcases w.2.2 with ⟨k, hk⟩; simp [h] at hk
      let u : List (NonemptyOpen X) := U₀ :: w.1.map (bmLiftOpen U₀)
      have hu_mem : u ∈ banachMazurTree X := cons_map_bmLiftOpen_mem U₀ w.2.1
      have hu_even : Even u.length := by
        rcases w.2.2 with ⟨k, hk⟩; exact ⟨k + 1, by simp [u, hk, two_mul]; omega⟩
      let mv := σ ⟨u, hu_mem, hu_even⟩
      have hmv_last : mv.1.1 ⊆ (bmLiftOpen U₀ (w.1.getLast hw_ne)).1 := by
        have hmv_tree := mv.2
        change u ++ [mv.1] ∈ banachMazurTree X at hmv_tree
        have hu_ne : u ≠ [] := by simp [u]
        have hsub := hmv_tree (u.length - 1) (by simp [u])
        have hlen_u : u.length - 1 + 1 = u.length := by simp [u]
        simp only [hlen_u, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.getElem_append_left (show u.length - 1 < u.length by simp [u]),
          ← List.getLast_eq_getElem hu_ne] at hsub
        have hlast : u.getLast hu_ne = bmLiftOpen U₀ (w.1.getLast hw_ne) := by
          dsimp only [u]
          rw [List.getLast_cons (by simpa using hw_ne), List.getLast_map]
        rwa [hlast] at hsub
      have hmv_sub_U₀ : mv.1.1 ⊆ U₀.1 :=
        hmv_last.trans (Subtype.coe_image_subset U₀.1 _)
      let V_Y : NonemptyOpen U₀.1 := bmRestrictOpen U₀ mv.1 hmv_sub_U₀
      ⟨V_Y, append_singleton_mem_banachMazurTree w.2.1 V_Y fun _ ↦
        bmRestrictOpen_subset U₀ (w.1.getLast hw_ne) mv.1 hmv_sub_U₀ hmv_last⟩
    have hτ : IsWinningTwo (BanachMazurGame U₀.1 T_Y) τ := by
      rw [banachMazur_isWinningTwo_iff]
      intro y hy p hp
      let x : ℕ → NonemptyOpen X := fun n ↦ match n with
        | 0 => U₀
        | k + 1 => bmLiftOpen U₀ (y.1 k)
      have hx_body : x ∈ Descriptive.Tree.body (banachMazurTree X) := fun n ↦ by
        rcases n with _ | n
        · simp [x]
        · rw [seqPrefix_cons_map U₀ y.1 n]; exact cons_map_bmLiftOpen_mem U₀ (y.2 n)
      have hx_fol : FollowsStrategyOne (BanachMazurGame X S) σ ⟨x, hx_body⟩ := fun k ↦ by
        rcases k with _ | k
        · dsimp [x, U₀]; exact strategyOne_congr σ (by simp)
        · have hpref : Descriptive.seqPrefix x (2 * (k + 1)) =
              U₀ :: (Descriptive.seqPrefix y.1 (2 * k + 1)).map (bmLiftOpen U₀) := by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
            exact seqPrefix_cons_map U₀ y.1 (2 * k + 1)
          have hy_step := hy k
          have hcoord : x (2 * (k + 1)) = bmLiftOpen U₀ (y.1 (2 * k + 1)) := by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          change x (2 * (k + 1)) = (σ ⟨Descriptive.seqPrefix x (2 * (k + 1)), _⟩).1
          rw [hcoord, hy_step]
          dsimp only [τ]
          rw [bmLiftOpen_bmRestrictOpen]
          exact strategyOne_congr σ hpref.symm
      have hp_inter : p.1 ∈ ⋂ n : ℕ, (x n).1 := by
        rw [Set.mem_iInter]
        intro n
        rcases n with _ | n
        · exact p.2
        · exact ⟨p, Set.mem_iInter.mp hp n, rfl⟩
      exact hσ hx_fol hp_inter
    -- Step 2: Apply Oxtoby's theorem on U₀.1 and transfer meagerness along the open embedding.
    have hmeagre_Y : IsMeagre T_Yᶜ :=
      (banachMazur_playerTwo_wins_iff_comeager U₀.1 T_Y).mp ⟨τ, hτ⟩
    have hmeagre_img : IsMeagre ((Subtype.val : U₀.1 → X) '' T_Yᶜ) :=
      Topology.IsInducing.subtypeVal.isMeagre_image hmeagre_Y
    have himg_eq : (Subtype.val : U₀.1 → X) '' T_Yᶜ = U₀.1 ∩ S := by
      have hcompl : T_Yᶜ = (Subtype.val : U₀.1 → X) ⁻¹' S := by ext z; simp [T_Y]
      rw [hcompl, Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_comm]
    exact ⟨U₀.1, U₀.2.1, U₀.2.2, himg_eq ▸ hmeagre_img⟩
  · -- Step 3: Conversely, play U on move 0 and intersect with dense open G k thereafter.
    rintro ⟨U, hU_open, hU_ne, hmeagre⟩
    rw [IsMeagre] at hmeagre
    obtain ⟨G, hG_open, hG_dense, hG_sub⟩ := exists_seq_dense_open_of_mem_residual hmeagre
    let U₀ : NonemptyOpen X := ⟨U, hU_open, hU_ne⟩
    refine ⟨fun u ↦ ?_, fun x hx p hp ↦ ?_⟩
    · by_cases hnil : u.1 = []
      · refine ⟨U₀, ?_⟩
        rw [hnil, List.nil_append, banachMazurGame_tree, mem_banachMazurTree_iff]
        intro i hi; simp at hi
      · let k := u.1.length / 2 - 1
        let V := u.1.getLast hnil
        let W : NonemptyOpen X :=
          ⟨V.1 ∩ G k, V.2.1.inter (hG_open k), (hG_dense k).inter_open_nonempty V.1 V.2.1 V.2.2⟩
        exact ⟨W, append_singleton_mem_banachMazurTree u.2.1 W fun _ ↦ Set.inter_subset_left⟩
    · rw [Set.mem_iInter] at hp
      have hpU : p ∈ U := by
        have h0 := hx 0
        have hp0 : p ∈ (x.1 0).1 := hp 0
        dsimp only at h0
        rw [h0] at hp0
        exact hp0
      have hpG : p ∈ ⋂ k : ℕ, G k := by
        rw [Set.mem_iInter]
        intro k
        have hk := hx (k + 1)
        have hne : Descriptive.seqPrefix x.1 (2 * (k + 1)) ≠ [] := by
          intro h; have hlen := congrArg List.length h; simp at hlen
        have hpk : p ∈ (x.1 (2 * (k + 1))).1 := hp (2 * (k + 1))
        dsimp only at hk
        rw [dite_eq_right hne] at hk
        rw [hk] at hpk
        have hdiv : (Descriptive.seqPrefix x.1 (2 * (k + 1))).length / 2 - 1 = k := by
          simp only [Descriptive.length_seqPrefix]; omega
        rw [hdiv] at hpk
        exact hpk.2
      exact fun hpS ↦ hG_sub hpG ⟨hpU, hpS⟩

/-- Compatibility alias for `banachMazur_playerOne_forces_iff_exists_open_meager`. -/
theorem banachMazur_playerOne_wins_iff_exists_open_meager
    (X : Type u) [TopologicalSpace X] [Nonempty X] (S : Set X) :
    (∃ σ : StrategyOne (BanachMazurGame X S),
      ∀ ⦃x : Descriptive.Tree.body (banachMazurTree X)⦄,
        FollowsStrategyOne (BanachMazurGame X S) σ x → (⋂ n : ℕ, (x.1 n).1) ⊆ Sᶜ) ↔
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U ∩ S) :=
  banachMazur_playerOne_forces_iff_exists_open_meager X S

/-- **Dense-open reduction**: if `S : Set X` is open and dense in a nonempty space `X`, Player II
has an immediate winning strategy in `BanachMazurGame X S`. -/
theorem banachMazur_denseOpen_playerTwo_wins {X : Type u} [TopologicalSpace X] [Nonempty X]
    {S : Set X} (hOpen : IsOpen S) (hDense : Dense S) :
    ∃ τ : StrategyTwo (BanachMazurGame X S), IsWinningTwo (BanachMazurGame X S) τ :=
  (banachMazur_playerTwo_wins_iff_mem_residual X S).mpr (residual_of_dense_open hOpen hDense)

/-- **Set with nonempty interior**: if `S : Set X` has nonempty interior in a nonempty space `X`,
then Player I has a strategy in `BanachMazurGame X Sᶜ` forcing `⋂ n, (x.1 n).1 ⊆ S`. -/
theorem banachMazur_closed_nonemptyInterior_playerOne_forces
    {X : Type u} [TopologicalSpace X] [Nonempty X] {S : Set X}
    (hInt : (interior S).Nonempty) :
    ∃ σ : StrategyOne (BanachMazurGame X Sᶜ),
      ∀ ⦃x : Descriptive.Tree.body (banachMazurTree X)⦄,
        FollowsStrategyOne (BanachMazurGame X Sᶜ) σ x → (⋂ n : ℕ, (x.1 n).1) ⊆ S := by
  have hmeagre : IsMeagre (interior S ∩ Sᶜ) := by
    have hempty : interior S ∩ Sᶜ = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left interior_subset disjoint_compl_right)
    rw [hempty]; exact IsMeagre.empty
  obtain ⟨σ, hσ⟩ := (banachMazur_playerOne_forces_iff_exists_open_meager X Sᶜ).mpr
    ⟨interior S, isOpen_interior, hInt, hmeagre⟩
  exact ⟨σ, fun x hx ↦ by simpa using hσ hx⟩

/-- In a nonempty Baire space, if `S : Set X` has nonempty interior, then Player II cannot win
`BanachMazurGame X Sᶜ`. -/
theorem banachMazur_closed_nonemptyInterior_not_playerTwo_forces_compl
    {X : Type u} [TopologicalSpace X] [Nonempty X] [BaireSpace X] {S : Set X}
    (hInt : (interior S).Nonempty) :
    ¬ ∃ τ : StrategyTwo (BanachMazurGame X Sᶜ), IsWinningTwo (BanachMazurGame X Sᶜ) τ := by
  rw [banachMazur_playerTwo_wins_iff_comeager, compl_compl]
  exact fun hmeagre ↦ not_isMeagre_of_isOpen isOpen_interior hInt (hmeagre.mono interior_subset)

/-- In a nonempty Baire space, if `S : Set X` is closed and `S ≠ Set.univ`, then Player II has
no winning strategy in `BanachMazurGame X S`. -/
theorem banachMazur_closed_proper_not_playerTwo_wins
    {X : Type u} [TopologicalSpace X] [Nonempty X] [BaireSpace X] {S : Set X}
    (hClosed : IsClosed S) (hProper : S ≠ Set.univ) :
    ¬ ∃ τ : StrategyTwo (BanachMazurGame X S), IsWinningTwo (BanachMazurGame X S) τ := by
  rw [banachMazur_playerTwo_wins_iff_comeager]
  exact not_isMeagre_of_isOpen hClosed.isOpen_compl (Set.nonempty_compl.mpr hProper)

/-- If `S : Set X` is closed with empty interior (hence nowhere dense), then Player II has a
winning strategy in `BanachMazurGame X Sᶜ`. -/
theorem banachMazur_closed_nowhereDense_playerTwo_wins_compl
    {X : Type u} [TopologicalSpace X] [Nonempty X] {S : Set X}
    (hClosed : IsClosed S) (hInt : interior S = ∅) :
    ∃ τ : StrategyTwo (BanachMazurGame X Sᶜ), IsWinningTwo (BanachMazurGame X Sᶜ) τ := by
  rw [banachMazur_playerTwo_wins_iff_comeager, compl_compl]
  exact ((hClosed.isNowhereDense_iff).mpr hInt).isMeagre

end BanachMazur

/-! ### Undetermined Games under Choice and Concrete Examples -/

section CounterexampleAndExamples

/-- Gale–Stewart game on the full tree `⊤ : Descriptive.tree A` with sequence payoff
`P : Set (ℕ → A)`. -/
@[expose]
def fullTreeGame (A : Type u) [Nonempty A] (P : Set (ℕ → A)) : GaleStewartGame A where
  tree := (⊤ : Descriptive.tree A)
  isPruned := Descriptive.Tree.isPruned_top
  root_mem := trivial
  payoff := (Subtype.val : Descriptive.Tree.body (⊤ : Descriptive.tree A) → ℕ → A) ⁻¹' P

/-- Definitional unfolding of `fullTreeGame A P`. -/
lemma fullTreeGame_def (A : Type u) [Nonempty A] (P : Set (ℕ → A)) :
    fullTreeGame A P =
      ⟨(⊤ : Descriptive.tree A), Descriptive.Tree.isPruned_top, trivial,
        (Subtype.val : Descriptive.Tree.body (⊤ : Descriptive.tree A) → ℕ → A) ⁻¹' P⟩ := rfl

/-- The game tree of `fullTreeGame A P` is the full tree `⊤`. -/
@[simp, grind =]
lemma fullTreeGame_tree (A : Type u) [Nonempty A] (P : Set (ℕ → A)) :
    (fullTreeGame A P).tree = (⊤ : Descriptive.tree A) := rfl

/-- The Player I payoff set of `fullTreeGame A P`. -/
@[simp, grind =]
lemma fullTreeGame_payoff (A : Type u) [Nonempty A] (P : Set (ℕ → A)) :
    (fullTreeGame A P).payoff =
      (Subtype.val : Descriptive.Tree.body (⊤ : Descriptive.tree A) → ℕ → A) ⁻¹' P := rfl

/-- Canonical homeomorphism between `Descriptive.Tree.body (⊤ : Descriptive.tree A)` and `ℕ → A`.
-/
@[expose]
def bodyTopHomeomorph (A : Type u) [TopologicalSpace A] :
    Descriptive.Tree.body (⊤ : Descriptive.tree A) ≃ₜ (ℕ → A) where
  toFun := Subtype.val
  invFun x := ⟨x, fun _ ↦ trivial⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Application formula for `bodyTopHomeomorph`. -/
@[simp, grind =]
lemma bodyTopHomeomorph_apply (A : Type u) [TopologicalSpace A]
    (x : Descriptive.Tree.body (⊤ : Descriptive.tree A)) :
    bodyTopHomeomorph A x = x.1 := rfl

/-- Inverse application formula for `bodyTopHomeomorph`. -/
@[simp, grind =]
lemma bodyTopHomeomorph_symm_apply (A : Type u) [TopologicalSpace A] (x : ℕ → A) :
    (bodyTopHomeomorph A).symm x = ⟨x, fun _ ↦ trivial⟩ := rfl

private theorem fullTreeGame_isDetermined_iff (A : Type u) [Nonempty A] (P : Set (ℕ → A)) :
    IsDetermined (fullTreeGame A P) ↔ Descriptive.IsDetermined P := by
  constructor
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · refine Or.inl ⟨fun u ↦ (σ ⟨u.1, trivial, u.2⟩).1, fun x hx ↦ ?_⟩
      exact hσ (x := ⟨x, fun _ ↦ trivial⟩) fun k ↦ hx k
    · refine Or.inr ⟨fun u ↦ (τ ⟨u.1, trivial, u.2⟩).1, fun x hx ↦ ?_⟩
      exact hτ (x := ⟨x, fun _ ↦ trivial⟩) fun k ↦ hx k
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · exact Or.inl ⟨fun u ↦ ⟨σ ⟨u.1, u.2.2⟩, trivial⟩, fun x hx ↦ hσ fun k ↦ hx k⟩
    · exact Or.inr ⟨fun u ↦ ⟨τ ⟨u.1, u.2.2⟩, trivial⟩, fun x hx ↦ hτ fun k ↦ hx k⟩

/-- **Existence of a non-determined Gale–Stewart game under Choice**: under standard Lean axioms,
there exists a Gale–Stewart game on `Bool` that is not determined. -/
theorem exists_nonDeterminedGame_underChoice :
    ∃ G : GaleStewartGame Bool, ¬ IsDetermined G := by
  obtain ⟨P, hP⟩ := Descriptive.exists_not_isDetermined_bool
  exact ⟨fullTreeGame Bool P, (fullTreeGame_isDetermined_iff Bool P).not.mpr hP⟩

/-- There exists a non-determined Gale–Stewart game on the full binary tree
`⊤ : Descriptive.tree Bool`. -/
theorem exists_nonDeterminedGame_fullTree :
    ∃ G : GaleStewartGame Bool, G.tree = ⊤ ∧ ¬ IsDetermined G := by
  obtain ⟨P, hP⟩ := Descriptive.exists_not_isDetermined_bool
  exact ⟨fullTreeGame Bool P, rfl, (fullTreeGame_isDetermined_iff Bool P).not.mpr hP⟩

/-- The pruned proper subtree of `Descriptive.tree Bool` consisting of finite Boolean words with
no two consecutive `true` entries. -/
@[expose]
def noConsecTrueTree : Descriptive.tree Bool where
  val := {u : List Bool | ∀ i (hi : i + 1 < u.length), ¬ (u[i] = true ∧ u[i + 1] = true)}
  property := by
    intro u a hu i hi
    have hi' : i + 1 < (u ++ [a]).length := by simp; omega
    have h := hu i hi'
    rwa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at h

/-- Membership characterization for `noConsecTrueTree`. -/
lemma mem_noConsecTrueTree_iff {u : List Bool} :
    u ∈ noConsecTrueTree ↔
      ∀ i (hi : i + 1 < u.length), ¬ (u[i] = true ∧ u[i + 1] = true) := Iff.rfl

@[simp]
private lemma nil_mem_noConsecTrueTree : ([] : List Bool) ∈ noConsecTrueTree := by
  rw [mem_noConsecTrueTree_iff]; intro i hi; simp at hi

private lemma append_singleton_mem_noConsecTrueTree {u : List Bool}
    (hu : u ∈ noConsecTrueTree) (b : Bool)
    (hb : ∀ hne : u ≠ [], ¬ (u.getLast hne = true ∧ b = true)) :
    u ++ [b] ∈ noConsecTrueTree :=
  mem_noConsecTrueTree_iff.mpr
    (list_all_adj_append_singleton (P := fun x y : Bool ↦ ¬ (x = true ∧ y = true))
      (mem_noConsecTrueTree_iff.mp hu) b hb)

/-- `noConsecTrueTree` is a pruned descriptive tree on `Bool`. -/
theorem isPruned_noConsecTrueTree : Descriptive.Tree.IsPruned noConsecTrueTree :=
  fun _ hu ↦ ⟨false, append_singleton_mem_noConsecTrueTree hu false fun _ h ↦ by simp at h⟩

/-- `noConsecTrueTree` is a proper subtree of `⊤ : Descriptive.tree Bool`. -/
theorem noConsecTrueTree_ne_top : noConsecTrueTree ≠ (⊤ : Descriptive.tree Bool) := by
  intro h
  have hmem : [true, true] ∈ noConsecTrueTree := h ▸ trivial
  have h0 := hmem 0 (by simp)
  simp at h0

/-- Example of a Player I winning strategy on the proper pruned tree `noConsecTrueTree`:
playing `true` at move `0` forces Player II's first response to be `false`. -/
theorem exists_properSubtree_isWinningOne_bool :
    ∃ G : GaleStewartGame Bool,
      G.tree ≠ ⊤ ∧ G.payoff.Nonempty ∧ G.payoff ≠ Set.univ ∧
        ∃ σ : StrategyOne G, IsWinningOne G σ := by
  have hroot : ([] : List Bool) ∈ noConsecTrueTree := nil_mem_noConsecTrueTree
  let G : GaleStewartGame Bool :=
    { tree := noConsecTrueTree
      isPruned := isPruned_noConsecTrueTree
      root_mem := hroot
      payoff := {x : Descriptive.Tree.body noConsecTrueTree | x.1 0 = true ∧ x.1 1 = false} }
  let xWin : ℕ → Bool := fun n ↦ if n = 0 then true else false
  have hxWin : xWin ∈ Descriptive.Tree.body noConsecTrueTree := fun n i hi ↦ by
    simp only [Descriptive.length_seqPrefix] at hi
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    dsimp [xWin]; split_ifs <;> simp_all
  let xLose : ℕ → Bool := fun _ ↦ false
  have hxLose : xLose ∈ Descriptive.Tree.body noConsecTrueTree := fun n i hi ↦ by
    simp only [Descriptive.length_seqPrefix] at hi
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    simp [xLose]
  refine ⟨G, noConsecTrueTree_ne_top, ⟨⟨xWin, hxWin⟩, by simp [G, xWin]⟩, ?_,
    fun u ↦ if h : u.1 = [] then ⟨true, by
        rw [h, List.nil_append, mem_noConsecTrueTree_iff]
        intro i hi; simp at hi⟩
      else ⟨false, append_singleton_mem_noConsecTrueTree u.2.1 false fun _ h' ↦ by simp at h'⟩,
    fun x hx ↦ ?_⟩
  · intro huniv
    have hmem : (⟨xLose, hxLose⟩ : Descriptive.Tree.body noConsecTrueTree) ∈ G.payoff :=
      huniv ▸ Set.mem_univ _
    simp [G, xLose] at hmem
  · have hx0 : x.1 0 = true := by simpa using hx 0
    have h01 := (x.2 2) 0 (by simp)
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix, hx0] at h01
    cases h1 : x.1 1 with
    | false => exact ⟨hx0, h1⟩
    | true => exact False.elim (h01 ⟨rfl, h1⟩)

/-- Example of a Player II winning strategy on the proper pruned tree `noConsecTrueTree`:
Player II wins `{x | x 1 = x 0}` by playing `!(x 0)` at move `1` and `false` thereafter. -/
theorem exists_properSubtree_isWinningTwo_bool :
    ∃ G : GaleStewartGame Bool,
      G.tree ≠ ⊤ ∧ G.payoff.Nonempty ∧ G.payoff ≠ Set.univ ∧
        ∃ τ : StrategyTwo G, IsWinningTwo G τ := by
  have hroot : ([] : List Bool) ∈ noConsecTrueTree := nil_mem_noConsecTrueTree
  let G : GaleStewartGame Bool :=
    { tree := noConsecTrueTree
      isPruned := isPruned_noConsecTrueTree
      root_mem := hroot
      payoff := {x : Descriptive.Tree.body noConsecTrueTree | x.1 1 = x.1 0} }
  let xWin : ℕ → Bool := fun _ ↦ false
  have hxWin : xWin ∈ Descriptive.Tree.body noConsecTrueTree := fun n i hi ↦ by
    simp only [Descriptive.length_seqPrefix] at hi
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    simp [xWin]
  let xLose : ℕ → Bool := fun n ↦ if n = 0 then true else false
  have hxLose : xLose ∈ Descriptive.Tree.body noConsecTrueTree := fun n i hi ↦ by
    simp only [Descriptive.length_seqPrefix] at hi
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    dsimp [xLose]; split_ifs <;> simp_all
  let τ : StrategyTwo G := fun u ↦
    if h1 : u.1.length = 1 then
      ⟨!(u.1[0]'(by omega)), append_singleton_mem_noConsecTrueTree u.2.1 _ fun hne ↦ by
        rw [List.getLast_eq_getElem hne]
        simp only [h1, Nat.sub_self]
        cases u.1[0] <;> simp⟩
    else ⟨false, append_singleton_mem_noConsecTrueTree u.2.1 false fun _ h' ↦ by simp at h'⟩
  refine ⟨G, noConsecTrueTree_ne_top, ⟨⟨xWin, hxWin⟩, by simp [G, xWin]⟩, ?_, τ,
    fun x hx hmem ↦ ?_⟩
  · intro huniv
    have hmem' : (⟨xLose, hxLose⟩ : Descriptive.Tree.body noConsecTrueTree) ∈ G.payoff :=
      huniv ▸ Set.mem_univ _
    simp [G, xLose] at hmem'
  · have hx1 : x.1 1 = !(x.1 0) := by
      have h0 := hx 0
      have hlen : (Descriptive.seqPrefix x.1 1).length = 1 := by simp
      dsimp only [τ] at h0
      rw [dite_eq_left hlen] at h0
      simpa using h0
    have heq : x.1 1 = x.1 0 := hmem
    rw [hx1] at heq
    cases h0 : x.1 0 <;> simp [h0] at heq

end CounterexampleAndExamples

end PaperLib.SetTheory.Determinacy
