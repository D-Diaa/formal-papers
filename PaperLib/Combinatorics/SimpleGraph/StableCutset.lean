/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Cutsets and Matching Cuts in Simple Graphs

This module develops the theory of vertex cutsets, stable (independent) cutsets, and matching cuts
in undirected simple graphs, including separation characterizations, isomorphism invariance,
computable decidability on finite graphs, the neighborhood-stability and triangle criterion,
extremal minimum-degree bounds, common-neighbor existence above half-degree, and Chvátal's duality
between matching cuts in graphs of minimum degree at least `2` and stable cutsets in their line
graphs. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.IsCutset`: a vertex subset `S : Set V` whose deletion leaves `Sᶜ` nonempty
  and `G.induce Sᶜ` disconnected (at least two connected components).
* `PaperLib.SimpleGraph.IsStableCutset`: a vertex subset `S : Set V` that is both an independent
  set (`G.IsIndepSet S`) and a disconnecting cutset (`IsCutset G S`).
* `PaperLib.SimpleGraph.HasStableCutset`: existence of a stable cutset in `G`.
* `PaperLib.SimpleGraph.HasMatchingCut`: existence of a partition of `V` into two nonempty disjoint
  shores `A` and `B` across which every vertex has at most one neighbor on the opposite shore.

## Main results

* `PaperLib.SimpleGraph.isCutset_iff_not_preconnected`,
  `PaperLib.SimpleGraph.isCutset_iff_exists_not_reachable`,
  `PaperLib.SimpleGraph.isCutset_iff_nontrivial_connectedComponent`,
  `PaperLib.SimpleGraph.isCutset_iff_exists_separation`,
  `PaperLib.SimpleGraph.isStableCutset_iff_exists_separation`: equivalent characterizations of
  vertex cutsets and stable cutsets.
* `PaperLib.SimpleGraph.IsCutset.nonempty_of_connected`,
  `PaperLib.SimpleGraph.not_hasStableCutset_top`: nonemptiness of cutsets in connected graphs and
  absence of stable cutsets in complete graphs.
* `PaperLib.SimpleGraph.Iso.isCutset_image_iff`,
  `PaperLib.SimpleGraph.Iso.isStableCutset_image_iff`,
  `PaperLib.SimpleGraph.Iso.hasStableCutset_iff`,
  `PaperLib.SimpleGraph.Iso.hasMatchingCut_iff`: transfer across graph isomorphisms.
* `PaperLib.SimpleGraph.not_isIndepSet_neighborSet_iff_exists_isThreeClique`,
  `PaperLib.SimpleGraph.hasStableCutset_of_isIndepSet_neighborSet`: a vertex fails to have a stable
  open neighborhood iff it belongs to a triangle, and any graph on at least three vertices having a
  vertex with a stable open neighborhood admits a stable cutset.
* `PaperLib.SimpleGraph.three_mul_minDegree_le_of_hasStableCutset`,
  `PaperLib.SimpleGraph.not_hasStableCutset_of_two_thirds_lt_minDegree`: every finite simple graph
  admitting a stable cutset satisfies `3 * G.minDegree ≤ 2 * (Fintype.card V - 1)`.
* `PaperLib.SimpleGraph.two_le_card_commonNeighbors_of_not_adj`,
  `PaperLib.SimpleGraph.nonempty_commonNeighbors_of_not_adj`: non-adjacent vertices in a finite
  graph with `Fintype.card V ≤ 2 * G.minDegree` share common neighbors.
* `PaperLib.SimpleGraph.lineGraph_hasStableCutset_iff_hasMatchingCut`: Chvátal's theorem that for
  any simple graph `G` in which every vertex has degree at least `2`, the line graph `G.lineGraph`
  has a stable cutset if and only if `G` has a matching cut.

## References

* V. Chvátal, *Recognizing decomposable graphs*, Journal of Graph Theory **8** (1984), no. 1,
  51–53, doi:10.1002/jgt.3190080106.
* A. Tucker, *Coloring graphs with stable cutsets*, Journal of Combinatorial Theory, Series B
  **34** (1983), no. 3, 258–267, doi:10.1016/0095-8956(83)90039-4.
* A. Brandstädt, F. F. Dragan, V. B. Le, and T. Szymczak, *On stable cutsets in graphs*, Discrete
  Applied Mathematics **105** (2000), 39–50, doi:10.1016/S0166-218X(00)00197-9.
* V. B. Le and B. Randerath, *On stable cutsets in line graphs*, Theoretical Computer Science
  **301** (2003), 463–475, doi:10.1016/S0304-3975(03)00048-3.

## Tags

simple graph, stable cutset, independent cutset, matching cut, line graph, minimum degree
-/

public section

namespace PaperLib.SimpleGraph

section Definitions

variable {V W : Type*}

/-- A subset `S : Set V` is a disconnecting **vertex cutset** of `G` if `Sᶜ` is nonempty and the
induced subgraph `G.induce Sᶜ` is not connected (equivalently, `G - S` has at least two connected
components). -/
@[expose] def IsCutset (G : _root_.SimpleGraph V) (S : Set V) : Prop :=
  Nonempty ↑(Sᶜ : Set V) ∧ ¬ (G.induce Sᶜ).Connected

/-- A subset `S : Set V` is a **stable cutset** (or independent cutset) of `G` if `S` is pairwise
non-adjacent and `S` is a disconnecting vertex cutset of `G`. -/
@[expose] def IsStableCutset (G : _root_.SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ IsCutset G S

/-- A simple graph `G` admits a stable cutset if some `S : Set V` satisfies `IsStableCutset G S`. -/
@[expose] def HasStableCutset (G : _root_.SimpleGraph V) : Prop :=
  ∃ S : Set V, IsStableCutset G S

/-- A simple graph `G` admits a **matching cut** if `V` can be partitioned into two nonempty
disjoint vertex sets `A` and `B` such that the edges crossing between `A` and `B` form a matching
(every vertex in `A` has at most one neighbor in `B`, and every vertex in `B` has at most one
neighbor in `A`). -/
@[expose] def HasMatchingCut (G : _root_.SimpleGraph V) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    (∀ u ∈ A, ∀ v₁ ∈ B, ∀ v₂ ∈ B, G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂) ∧
    (∀ v ∈ B, ∀ u₁ ∈ A, ∀ u₂ ∈ A, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂)

end Definitions

section Characterizations

variable {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}

/-- `IsCutset G S` holds iff `Sᶜ` is nonempty and `G.induce Sᶜ` is not preconnected. -/
theorem isCutset_iff_not_preconnected {S : Set V} :
    IsCutset G S ↔ Nonempty ↑(Sᶜ : Set V) ∧ ¬ (G.induce Sᶜ).Preconnected := by
  rw [IsCutset, _root_.SimpleGraph.connected_iff]
  exact ⟨fun ⟨hne, hnc⟩ ↦ ⟨hne, fun hp ↦ hnc ⟨hp, hne⟩⟩,
    fun ⟨hne, hnp⟩ ↦ ⟨hne, fun hc ↦ hnp hc.1⟩⟩

/-- `IsCutset G S` holds iff there exist two vertices in `Sᶜ` that are not reachable from each
other in `G.induce Sᶜ`. -/
theorem isCutset_iff_exists_not_reachable {S : Set V} :
    IsCutset G S ↔ ∃ u v : ↑(Sᶜ : Set V), ¬ (G.induce Sᶜ).Reachable u v := by
  rw [isCutset_iff_not_preconnected, _root_.SimpleGraph.Preconnected]
  push Not
  exact ⟨fun ⟨_, u, v, h⟩ ↦ ⟨u, v, h⟩, fun ⟨u, v, h⟩ ↦ ⟨⟨u⟩, u, v, h⟩⟩

/-- `IsCutset G S` holds iff `G.induce Sᶜ` has at least two distinct connected components. -/
theorem isCutset_iff_nontrivial_connectedComponent {S : Set V} :
    IsCutset G S ↔ Nontrivial (G.induce Sᶜ).ConnectedComponent := by
  rw [isCutset_iff_exists_not_reachable, nontrivial_iff]
  constructor
  · rintro ⟨u, v, hnr⟩
    exact ⟨(G.induce Sᶜ).connectedComponentMk u, (G.induce Sᶜ).connectedComponentMk v,
      fun heq ↦ hnr (_root_.SimpleGraph.ConnectedComponent.exact heq)⟩
  · rintro ⟨c₁, c₂, hne⟩
    induction c₁ using _root_.SimpleGraph.ConnectedComponent.ind with
    | h u =>
      induction c₂ using _root_.SimpleGraph.ConnectedComponent.ind with
      | h v =>
        exact ⟨u, v, fun hr ↦ hne (_root_.SimpleGraph.ConnectedComponent.sound hr)⟩

/-- A vertex subset `S` is a disconnecting cutset iff `Sᶜ` splits into two nonempty disjoint sets
`A` and `B` with no edge of `G` between `A` and `B`. -/
theorem isCutset_iff_exists_separation {S : Set V} :
    IsCutset G S ↔ ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  rw [isCutset_iff_exists_not_reachable]
  constructor
  · rintro ⟨u, v, hnr⟩
    let A : Set V := {x : V | ∃ hx : x ∈ Sᶜ, (G.induce Sᶜ).Reachable u ⟨x, hx⟩}
    let B : Set V := Sᶜ \ A
    refine ⟨A, B, ⟨u.1, u.2, .refl u⟩, ⟨v.1, v.2, fun ⟨_, hr⟩ ↦ hnr hr⟩,
      Set.disjoint_sdiff_right, ?_, ?_⟩
    · ext x
      simp only [Set.mem_union, B, Set.mem_sdiff]
      constructor
      · exact fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ hx) And.left
      · intro hx
        by_cases hA : x ∈ A
        · exact Or.inl hA
        · exact Or.inr ⟨hx, hA⟩
    · rintro x ⟨hx, hrx⟩ y ⟨hy, hyA⟩ hadj
      exact hyA ⟨hy, hrx.trans (_root_.SimpleGraph.Adj.reachable (G := G.induce Sᶜ) hadj)⟩
  · rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hno⟩
    have haS : a ∈ Sᶜ := hunion ▸ Or.inl ha
    have hbS : b ∈ Sᶜ := hunion ▸ Or.inr hb
    refine ⟨⟨a, haS⟩, ⟨b, hbS⟩, fun hr ↦ ?_⟩
    obtain ⟨p⟩ := hr
    have hstay : ∀ {w₁ w₂ : ↑(Sᶜ : Set V)},
        (G.induce Sᶜ).Walk w₁ w₂ → w₁.1 ∈ A → w₂.1 ∈ A := by
      intro w₁ w₂ pw hw₁
      induction pw with
      | nil => exact hw₁
      | @cons x y z hadj _ ih =>
        have hyAB : y.1 ∈ A ∪ B := by rw [hunion]; exact y.2
        rcases hyAB with hyA | hyB
        · exact ih hyA
        · exact (hno x.1 hw₁ y.1 hyB hadj).elim
    exact Set.disjoint_left.mp hdisj (hstay p ha) hb

/-- Characterization of `IsStableCutset G S` via an explicit nonempty separation `(A, B)` of
`Sᶜ`. -/
theorem isStableCutset_iff_exists_separation {S : Set V} :
    IsStableCutset G S ↔ G.IsIndepSet S ∧
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  rw [IsStableCutset, isCutset_iff_exists_separation]

/-- In a connected graph `G`, every disconnecting cutset `S` is nonempty. -/
theorem IsCutset.nonempty_of_connected (hG : G.Connected) {S : Set V} (hS : IsCutset G S) :
    S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hno⟩ := isCutset_iff_exists_separation.mp hS
  obtain ⟨p⟩ := hG.preconnected a b
  have hstay : ∀ {x y : V}, G.Walk x y → x ∈ A → y ∈ A := by
    intro x y pxy hx
    induction pxy with
    | nil => exact hx
    | @cons u w z hadj _ ih =>
      have hw : w ∈ A ∪ B := by simp [hunion]
      rcases hw with hwA | hwB
      · exact ih hwA
      · exact (hno u hx w hwB hadj).elim
  exact Set.disjoint_left.mp hdisj (hstay p ha) hb

/-- The empty vertex set is never a cutset of a connected graph. -/
theorem not_isCutset_empty_of_connected (hG : G.Connected) : ¬ IsCutset G ∅ :=
  fun h ↦ Set.not_nonempty_empty (h.nonempty_of_connected hG)

@[simp]
theorem not_isCutset_univ : ¬ IsCutset G Set.univ := by
  rintro ⟨⟨x, hx⟩, _⟩
  exact hx (Set.mem_univ x)

@[simp]
theorem not_isStableCutset_univ : ¬ IsStableCutset G Set.univ :=
  fun h ↦ not_isCutset_univ h.2

/-- A graph on at most one vertex cannot have a stable cutset. -/
theorem not_hasStableCutset_of_subsingleton [Subsingleton V] : ¬ HasStableCutset G := by
  rintro ⟨S, _, hcut⟩
  obtain ⟨u, v, hnr⟩ := isCutset_iff_exists_not_reachable.mp hcut
  exact hnr (Subsingleton.elim u v ▸ .refl u)

/-- A complete graph `⊤` never admits a stable cutset. -/
theorem not_hasStableCutset_top : ¬ HasStableCutset (⊤ : _root_.SimpleGraph V) := by
  rintro ⟨S, _, hcut⟩
  obtain ⟨u, v, hnr⟩ := isCutset_iff_exists_not_reachable.mp hcut
  by_cases huv : u = v
  · exact hnr (huv ▸ .refl u)
  · have hadj : ((⊤ : _root_.SimpleGraph V).induce Sᶜ).Adj u v := Subtype.coe_ne_coe.mpr huv
    exact hnr hadj.reachable

private def induceComplIso (e : G ≃g H) (S : Set V) :
    G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.1, fun ⟨_, hu, hux⟩ ↦ x.2 (e.injective hux ▸ hu)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

namespace Iso

/-- Graph isomorphisms preserve disconnecting vertex cutsets. -/
theorem isCutset_image_iff (e : G ≃g H) (S : Set V) :
    IsCutset H (e '' S) ↔ IsCutset G S := by
  let φ := induceComplIso e S
  simp only [IsCutset, φ.connected_iff]
  exact and_congr ⟨fun ⟨y⟩ ↦ ⟨φ.symm y⟩, fun ⟨x⟩ ↦ ⟨φ x⟩⟩ Iff.rfl

/-- Graph isomorphisms preserve stable cutsets. -/
theorem isStableCutset_image_iff (e : G ≃g H) (S : Set V) :
    IsStableCutset H (e '' S) ↔ IsStableCutset G S := by
  refine and_congr ?_ (isCutset_image_iff e S)
  constructor
  · intro h u hu v hv huv hadj
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne huv) (e.map_rel_iff.mpr hadj)
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact h hu hv (fun huv ↦ hne (congrArg e huv)) (e.map_rel_iff.mp hadj)

/-- Graph isomorphisms preserve existence of a stable cutset. -/
theorem hasStableCutset_iff (e : G ≃g H) :
    HasStableCutset H ↔ HasStableCutset G := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨e.symm '' T, (isStableCutset_image_iff e.symm T).mpr hT⟩
  · rintro ⟨S, hS⟩
    exact ⟨e '' S, (isStableCutset_image_iff e S).mpr hS⟩

private theorem hasMatchingCut_of_iso (e : G ≃g H) :
    HasMatchingCut G → HasMatchingCut H := by
  rintro ⟨A, B, hA, hB, hdisj, hunion, hAB, hBA⟩
  refine ⟨e '' A, e '' B, hA.image e, hB.image e,
    Set.disjoint_image_of_injective e.injective hdisj, ?_, ?_, ?_⟩
  · rw [← Set.image_union, hunion, Set.image_univ_of_surjective e.surjective]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ h₁ h₂
    exact congrArg e (hAB u hu v₁ hv₁ v₂ hv₂ (e.map_rel_iff.mp h₁) (e.map_rel_iff.mp h₂))
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ h₁ h₂
    exact congrArg e (hBA v hv u₁ hu₁ u₂ hu₂ (e.map_rel_iff.mp h₁) (e.map_rel_iff.mp h₂))

/-- Graph isomorphisms preserve existence of a matching cut. -/
theorem hasMatchingCut_iff (e : G ≃g H) :
    HasMatchingCut H ↔ HasMatchingCut G :=
  ⟨hasMatchingCut_of_iso e.symm, hasMatchingCut_of_iso e⟩

end Iso

end Characterizations

section Decidability

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

/-- Computable decidability of `IsCutset G (S : Set V)` when `S` has decidable membership. -/
instance instDecidableIsCutset (S : Set V) [DecidablePred (· ∈ S)] :
    Decidable (IsCutset G S) :=
  let rest : Finset V := Finset.univ.filter (· ∉ S)
  decidable_of_iff
    (∃ Af : Finset V, Af.Nonempty ∧ (rest \ Af).Nonempty ∧ Af ⊆ rest ∧
      ∀ u ∈ Af, ∀ v ∈ rest \ Af, ¬ G.Adj u v)
    (by
      rw [isCutset_iff_exists_separation]
      constructor
      · rintro ⟨Af, hAf, hBf, hsub, hno⟩
        refine ⟨(Af : Set V), ((rest \ Af : Finset V) : Set V), Finset.coe_nonempty.mpr hAf,
          Finset.coe_nonempty.mpr hBf, ?_, ?_, ?_⟩
        · exact Finset.disjoint_coe.mpr Finset.disjoint_sdiff
        · ext x
          simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, rest, Finset.mem_filter,
            Finset.mem_univ, true_and, Set.mem_compl_iff]
          exact ⟨fun h ↦ h.elim (fun hx ↦ (Finset.mem_filter.mp (hsub hx)).2) And.left,
            fun hx ↦ if hxA : x ∈ Af then Or.inl hxA else Or.inr ⟨hx, hxA⟩⟩
        · intro u hu v hv
          exact hno u hu v hv
      · rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hno⟩
        classical
        let Af : Finset V := A.toFinset
        have hsub : Af ⊆ rest := by
          intro x hx
          have hxA : x ∈ A := Set.mem_toFinset.mp hx
          have hxSc : x ∈ Sᶜ := by rw [← hunion]; exact Or.inl hxA
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxSc⟩
        have haAf : a ∈ Af := Set.mem_toFinset.mpr ha
        have hbBf : b ∈ rest \ Af := by
          have hbSc : b ∈ Sᶜ := by rw [← hunion]; exact Or.inr hb
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbSc⟩,
            fun hbA ↦ Set.disjoint_left.mp hdisj (Set.mem_toFinset.mp hbA) hb⟩
        refine ⟨Af, ⟨a, haAf⟩, ⟨b, hbBf⟩, hsub, fun u hu v hv ↦ ?_⟩
        have huA : u ∈ A := Set.mem_toFinset.mp hu
        obtain ⟨hvR, hvnA⟩ := Finset.mem_sdiff.mp hv
        have hvAB : v ∈ A ∪ B := by rw [hunion]; exact (Finset.mem_filter.mp hvR).2
        have hvB : v ∈ B := hvAB.resolve_left fun hvA ↦ hvnA (Set.mem_toFinset.mpr hvA)
        exact hno u huA v hvB)

/-- Computable decidability of `IsStableCutset G (S : Set V)` when `S` has decidable membership. -/
instance instDecidableIsStableCutset (S : Set V) [DecidablePred (· ∈ S)] :
    Decidable (IsStableCutset G S) :=
  decidable_of_iff ((∀ u : V, u ∈ S → ∀ v : V, v ∈ S → u ≠ v → ¬ G.Adj u v) ∧ IsCutset G S)
    (by
      rw [IsStableCutset]
      exact ⟨fun ⟨hi, hc⟩ ↦ ⟨fun _ hu _ hv hne ↦ hi _ hu _ hv hne, hc⟩,
        fun ⟨hi, hc⟩ ↦ ⟨fun _ hu _ hv hne ↦ hi hu hv hne, hc⟩⟩)

/-- Computable decidability of `HasStableCutset G` on finite graphs via `Finset V`. -/
instance instDecidableHasStableCutset : Decidable (HasStableCutset G) :=
  decidable_of_iff (∃ S : Finset V, IsStableCutset G (S : Set V))
    (by
      rw [HasStableCutset]
      refine ⟨fun ⟨S, hS⟩ ↦ ⟨(S : Set V), hS⟩, fun ⟨S, hS⟩ ↦ ?_⟩
      classical
      refine ⟨S.toFinset, ?_⟩
      simpa only [Set.coe_toFinset] using hS)

end Decidability

section TrianglesAndNeighborhoods

variable {V : Type*} {G : _root_.SimpleGraph V}

/-- The open neighborhood `G.neighborSet v` fails to be an independent set if and only if `v`
belongs to a triangle (`G.IsNClique 3 T`) in `G`. -/
theorem not_isIndepSet_neighborSet_iff_exists_isThreeClique (v : V) :
    ¬ G.IsIndepSet (G.neighborSet v) ↔ ∃ T : Finset V, v ∈ T ∧ G.IsNClique 3 T := by
  classical
  constructor
  · intro hni
    rw [_root_.SimpleGraph.IsIndepSet, Set.Pairwise] at hni
    push Not at hni
    obtain ⟨u, hu, w, hw, _, hadj⟩ := hni
    refine ⟨{v, u, w}, by simp, ?_⟩
    rw [_root_.SimpleGraph.is3Clique_iff]
    exact ⟨v, u, w, hu, hw, hadj, rfl⟩
  · rintro ⟨T, hvT, hT⟩ hi
    rw [_root_.SimpleGraph.is3Clique_iff] at hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with rfl | rfl | rfl
    · exact hi hab hac (G.ne_of_adj hbc) hbc
    · exact hi hab.symm hbc (G.ne_of_adj hac) hac
    · exact hi hac.symm hbc.symm (G.ne_of_adj hab) hab

/-- In any simple graph `G` with at least three distinct vertices, if some vertex `v` has an
independent open neighborhood `G.neighborSet v`, then `G` admits a stable cutset. -/
theorem hasStableCutset_of_isIndepSet_neighborSet
    (hcard : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) {v : V}
    (hv : G.IsIndepSet (G.neighborSet v)) : HasStableCutset G := by
  by_cases hrest : (({v} ∪ G.neighborSet v)ᶜ : Set V).Nonempty
  · obtain ⟨w, hw⟩ := hrest
    refine ⟨G.neighborSet v, hv, isCutset_iff_exists_separation.mpr ?_⟩
    refine ⟨{v}, ({v} ∪ G.neighborSet v)ᶜ, Set.singleton_nonempty v, ⟨w, hw⟩, ?_, ?_, ?_⟩
    · rw [Set.disjoint_singleton_left]
      intro hmem
      exact hmem (Or.inl rfl)
    · ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or]
      constructor
      · exact fun h ↦ h.elim (fun hxv ↦ hxv ▸ G.notMem_neighborSet_self) And.right
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxv, hx⟩
    · rintro x rfl y hy hadj
      exact hy (Or.inr hadj)
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hrest
    obtain ⟨a, b, c, hab, hbc, hac⟩ := hcard
    have hex : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ u₁ ∈ G.neighborSet v ∧ u₂ ∈ G.neighborSet v := by
      by_cases hav : a = v
      · subst hav
        refine ⟨b, c, hbc, ?_, ?_⟩
        · exact (hrest ▸ Set.mem_univ b).resolve_left hab.symm
        · exact (hrest ▸ Set.mem_univ c).resolve_left hac.symm
      · by_cases hbv : b = v
        · subst hbv
          exact ⟨a, c, hac, (hrest ▸ Set.mem_univ a).resolve_left hav,
            (hrest ▸ Set.mem_univ c).resolve_left hbc.symm⟩
        · exact ⟨a, b, hab, (hrest ▸ Set.mem_univ a).resolve_left hav,
            (hrest ▸ Set.mem_univ b).resolve_left hbv⟩
    obtain ⟨u₁, u₂, hu₁₂, hu₁, hu₂⟩ := hex
    refine ⟨{v}, Set.subsingleton_singleton.pairwise _, isCutset_iff_exists_separation.mpr ?_⟩
    refine ⟨{u₁}, ({v}ᶜ : Set V) \ {u₁}, Set.singleton_nonempty u₁,
      ⟨u₂, G.ne_of_adj hu₂.symm, hu₁₂.symm⟩, Set.disjoint_sdiff_right, ?_, ?_⟩
    · ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_compl_iff]
      constructor
      · exact fun h ↦ h.elim (fun hxu ↦ hxu ▸ G.ne_of_adj hu₁.symm) And.left
      · intro hxv
        by_cases hxu : x = u₁
        · exact Or.inl hxu
        · exact Or.inr ⟨hxv, hxu⟩
    · rintro x rfl y ⟨hyv, hyu₁⟩ hadj
      have hyN : y ∈ G.neighborSet v := (hrest ▸ Set.mem_univ y).resolve_left hyv
      exact hv hu₁ hyN (Ne.symm hyu₁) hadj

end TrianglesAndNeighborhoods

section DegreeBounds

variable {V : Type*} [Fintype V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

/-- Every finite simple graph admitting a stable cutset satisfies
`3 * G.minDegree ≤ 2 * (Fintype.card V - 1)`. -/
theorem three_mul_minDegree_le_of_hasStableCutset (h : HasStableCutset G) :
    3 * G.minDegree ≤ 2 * (Fintype.card V - 1) := by
  classical
  obtain ⟨S, hSindep, hScut⟩ := h
  obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisjAB, hunion, hnoAB⟩ :=
    isCutset_iff_exists_separation.mp hScut
  let Af : Finset V := A.toFinset
  let Bf : Finset V := B.toFinset
  let Sf : Finset V := S.toFinset
  have hdisj_AB : Disjoint Af Bf := Set.disjoint_toFinset.mpr hdisjAB
  have hdisj_ABS : Disjoint (Af ∪ Bf) Sf := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset] at hx
    have hxSc : x ∈ Sᶜ := hunion ▸ hx
    exact hxSc (Set.mem_toFinset.mp hxS)
  have hcard_tot : Af.card + Bf.card + Sf.card = Fintype.card V := by
    have huniv : (Af ∪ Bf) ∪ Sf = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true, Af, Bf, Sf]
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · have hxAB : x ∈ A ∪ B := by rw [hunion]; exact hxS
        exact Or.inl hxAB
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj_ABS,
      Finset.card_union_of_disjoint hdisj_AB]
  have ha_sub : G.neighborFinset a ⊆ (Af.erase a) ∪ Sf := by
    intro x hx
    rw [_root_.SimpleGraph.mem_neighborFinset] at hx
    rw [Finset.mem_union, Finset.mem_erase]
    by_cases hxS : x ∈ S
    · exact Or.inr (Set.mem_toFinset.mpr hxS)
    · have hxAB : x ∈ A ∪ B := hunion.symm ▸ hxS
      rcases hxAB with hxA | hxB
      · exact Or.inl ⟨(G.ne_of_adj hx).symm, Set.mem_toFinset.mpr hxA⟩
      · exact (hnoAB a ha x hxB hx).elim
  have hb_sub : G.neighborFinset b ⊆ (Bf.erase b) ∪ Sf := by
    intro x hx
    rw [_root_.SimpleGraph.mem_neighborFinset] at hx
    rw [Finset.mem_union, Finset.mem_erase]
    by_cases hxS : x ∈ S
    · exact Or.inr (Set.mem_toFinset.mpr hxS)
    · have hxAB : x ∈ A ∪ B := hunion.symm ▸ hxS
      rcases hxAB with hxA | hxB
      · exact (hnoAB x hxA b hb hx.symm).elim
      · exact Or.inl ⟨(G.ne_of_adj hx).symm, Set.mem_toFinset.mpr hxB⟩
  have hAf_pos : 1 ≤ Af.card := Finset.card_pos.mpr ⟨a, Set.mem_toFinset.mpr ha⟩
  have hBf_pos : 1 ≤ Bf.card := Finset.card_pos.mpr ⟨b, Set.mem_toFinset.mpr hb⟩
  have hdeg_a : G.minDegree ≤ Af.card - 1 + Sf.card := by
    calc G.minDegree ≤ G.degree a := G.minDegree_le_degree a
      _ ≤ ((Af.erase a) ∪ Sf).card := Finset.card_le_card ha_sub
      _ ≤ (Af.erase a).card + Sf.card := Finset.card_union_le _ _
      _ = Af.card - 1 + Sf.card := by rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr ha)]
  have hdeg_b : G.minDegree ≤ Bf.card - 1 + Sf.card := by
    calc G.minDegree ≤ G.degree b := G.minDegree_le_degree b
      _ ≤ ((Bf.erase b) ∪ Sf).card := Finset.card_le_card hb_sub
      _ ≤ (Bf.erase b).card + Sf.card := Finset.card_union_le _ _
      _ = Bf.card - 1 + Sf.card := by rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hb)]
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs⟩ := hS
    have hs_sub : G.neighborFinset s ⊆ Af ∪ Bf := by
      intro x hx
      rw [_root_.SimpleGraph.mem_neighborFinset] at hx
      have hxS : x ∉ S := fun hxS ↦ hSindep hs hxS (G.ne_of_adj hx) hx
      have hxAB : x ∈ A ∪ B := hunion.symm ▸ hxS
      rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset]
      exact hxAB
    have hdeg_s : G.minDegree ≤ Af.card + Bf.card := by
      calc G.minDegree ≤ G.degree s := G.minDegree_le_degree s
        _ ≤ (Af ∪ Bf).card := Finset.card_le_card hs_sub
        _ ≤ Af.card + Bf.card := Finset.card_union_le _ _
    omega
  · have hSf_zero : Sf.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hS ⟨x, Set.mem_toFinset.mp hx⟩
    omega

/-- Real-valued form of the extremal degree bound: any finite graph with minimum degree strictly
greater than `(2 / 3) * (|V| - 1)` contains no stable cutset. -/
theorem not_hasStableCutset_of_two_thirds_lt_minDegree
    (h : (2 / 3 : ℝ) * ((Fintype.card V : ℝ) - 1) < (G.minDegree : ℝ)) :
    ¬ HasStableCutset G := by
  intro hscs
  by_cases hV : Fintype.card V = 0
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact @not_hasStableCutset_of_subsingleton V G hsub hscs
  · have h1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV
    have hnat := three_mul_minDegree_le_of_hasStableCutset hscs
    have hreal : (3 : ℝ) * (G.minDegree : ℝ) ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
      have : ((3 * G.minDegree : ℕ) : ℝ) ≤ ((2 * (Fintype.card V - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa [Nat.cast_sub h1] using this
    linarith

/-- In a finite graph with `Fintype.card V ≤ 2 * G.minDegree`, any two distinct non-adjacent
vertices share at least two common neighbors. -/
theorem two_le_card_commonNeighbors_of_not_adj [DecidableEq V]
    (hdeg : Fintype.card V ≤ 2 * G.minDegree) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    2 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have hunion_sub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    rw [Finset.mem_union, _root_.SimpleGraph.mem_neighborFinset,
      _root_.SimpleGraph.mem_neighborFinset] at hw
    rcases hw with huw | hvw
    · exact ⟨fun hwv ↦ hnadj (hwv ▸ huw), (G.ne_of_adj huw).symm⟩
    · exact ⟨(G.ne_of_adj hvw).symm, fun hwu ↦ hnadj (hwu ▸ hvw.symm)⟩
  have hcard_u : G.minDegree ≤ (G.neighborFinset u).card := G.minDegree_le_degree u
  have hcard_v : G.minDegree ≤ (G.neighborFinset v).card := G.minDegree_le_degree v
  have hcard_er : ((Finset.univ.erase u).erase v).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  have hunion_le : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V - 2 :=
    (Finset.card_le_card hunion_sub).trans_eq hcard_er
  have h2 : 2 ≤ Fintype.card V := by
    have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair hne
    have hle := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
    rw [hpair, Finset.card_univ] at hle
    exact hle
  have hadd := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  omega

/-- In a finite graph with `(Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ)`, any two non-adjacent
vertices (including `u = v` when `V` is nonempty) have at least one common neighbor. -/
theorem nonempty_commonNeighbors_of_not_adj
    (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ)) {u v : V} (hnadj : ¬ G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v).Nonempty := by
  classical
  have hnat : Fintype.card V ≤ 2 * G.minDegree := by
    have : (Fintype.card V : ℝ) ≤ ((2 * G.minDegree : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  by_cases huv : u = v
  · subst huv
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    have hd : 1 ≤ G.degree u := by
      have := G.minDegree_le_degree u
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hd
    rw [_root_.SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw, hw⟩
  · have h2 := two_le_card_commonNeighbors_of_not_adj hnat huv hnadj
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩
      G.neighborFinset v).card)
    rw [Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset,
      _root_.SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw⟩

end DegreeBounds

section LineGraphDuality

variable {V : Type*} {G : _root_.SimpleGraph V}

/-- **Chvátal's line-graph / matching-cut duality**: for any simple graph `G` in which every vertex
has degree at least `2`, the line graph `G.lineGraph` admits a stable cutset if and only if `G`
admits a matching cut. -/
theorem lineGraph_hasStableCutset_iff_hasMatchingCut
    (hdeg2 : ∀ v : V, ∃ u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w) :
    HasStableCutset G.lineGraph ↔ HasMatchingCut G := by
  constructor
  · rintro ⟨S, hSindep, hScut⟩
    obtain ⟨AE, BE, ⟨eA, heA⟩, ⟨eB, heB⟩, hdisjE, hunionE, hnoE⟩ :=
      isCutset_iff_exists_separation.mp hScut
    let A : Set V := {v : V | ∃ e ∈ AE, v ∈ (e : Sym2 V)}
    let B : Set V := {v : V | ∃ e ∈ BE, v ∈ (e : Sym2 V)}
    have hAnon : A.Nonempty := by
      rcases eA with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact ⟨x, ⟨⟨s(x, y), he⟩, heA, Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
    have hBnon : B.Nonempty := by
      rcases eB with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact ⟨x, ⟨⟨s(x, y), he⟩, heB, Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
    have hdisjAB : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro v ⟨e₁, he₁, hv₁⟩ ⟨e₂, he₂, hv₂⟩
      have hne : e₁ ≠ e₂ := fun h ↦ Set.disjoint_left.mp hdisjE he₁ (h ▸ he₂)
      exact hnoE e₁ he₁ e₂ he₂
        (_root_.SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hv₁, hv₂⟩)
    have hunionAB : A ∪ B = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨u, w, huw, hvu, hvw⟩ := hdeg2 v
      let e₁ : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr hvu⟩
      let e₂ : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
      have hne : e₁ ≠ e₂ := by
        intro h
        have hs : s(v, u) = s(v, w) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hs with ⟨_, huw'⟩ | ⟨hvw', _⟩
        · exact huw huw'
        · exact G.ne_of_adj hvw hvw'
      have hadjL : G.lineGraph.Adj e₁ e₂ :=
        _root_.SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne, v, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
      have hnotboth : ¬ (e₁ ∈ S ∧ e₂ ∈ S) := fun ⟨h₁, h₂⟩ ↦ hSindep h₁ h₂ hne hadjL
      by_cases h₁ : e₁ ∈ S
      · have h₂ : e₂ ∈ AE ∪ BE := hunionE.symm ▸ fun h₂ ↦ hnotboth ⟨h₁, h₂⟩
        exact h₂.imp (fun hAE ↦ ⟨e₂, hAE, Sym2.mem_iff.mpr (Or.inl rfl)⟩)
          (fun hBE ↦ ⟨e₂, hBE, Sym2.mem_iff.mpr (Or.inl rfl)⟩)
      · have h₁' : e₁ ∈ AE ∪ BE := hunionE.symm ▸ h₁
        exact h₁'.imp (fun hAE ↦ ⟨e₁, hAE, Sym2.mem_iff.mpr (Or.inl rfl)⟩)
          (fun hBE ↦ ⟨e₁, hBE, Sym2.mem_iff.mpr (Or.inl rfl)⟩)
    have hmatchAB : ∀ u ∈ A, ∀ v₁ ∈ B, ∀ v₂ ∈ B, G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂ := by
      intro u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂
      by_contra hne_v
      let f₁ : G.edgeSet := ⟨s(u, v₁), G.mem_edgeSet.mpr hadj₁⟩
      let f₂ : G.edgeSet := ⟨s(u, v₂), G.mem_edgeSet.mpr hadj₂⟩
      have hf₁S : f₁ ∈ S := by
        by_contra hf₁nS
        rcases (hunionE.symm ▸ hf₁nS : f₁ ∈ AE ∪ BE) with hAE | hBE
        · exact Set.disjoint_left.mp hdisjAB ⟨f₁, hAE, Sym2.mem_iff.mpr (Or.inr rfl)⟩ hv₁
        · exact Set.disjoint_left.mp hdisjAB hu ⟨f₁, hBE, Sym2.mem_iff.mpr (Or.inl rfl)⟩
      have hf₂S : f₂ ∈ S := by
        by_contra hf₂nS
        rcases (hunionE.symm ▸ hf₂nS : f₂ ∈ AE ∪ BE) with hAE | hBE
        · exact Set.disjoint_left.mp hdisjAB ⟨f₂, hAE, Sym2.mem_iff.mpr (Or.inr rfl)⟩ hv₂
        · exact Set.disjoint_left.mp hdisjAB hu ⟨f₂, hBE, Sym2.mem_iff.mpr (Or.inl rfl)⟩
      have hne_f : f₁ ≠ f₂ := by
        intro hf
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hf) with ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact hne_v h2
        · exact Set.disjoint_left.mp hdisjAB hu hv₂
      exact hSindep hf₁S hf₂S hne_f
        (_root_.SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne_f, u, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩)
    have hmatchBA : ∀ v ∈ B, ∀ u₁ ∈ A, ∀ u₂ ∈ A, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
      intro v hv u₁ hu₁ u₂ hu₂ hadj₁ hadj₂
      by_contra hne_u
      let f₁ : G.edgeSet := ⟨s(v, u₁), G.mem_edgeSet.mpr hadj₁⟩
      let f₂ : G.edgeSet := ⟨s(v, u₂), G.mem_edgeSet.mpr hadj₂⟩
      have hf₁S : f₁ ∈ S := by
        by_contra hf₁nS
        rcases (hunionE.symm ▸ hf₁nS : f₁ ∈ AE ∪ BE) with hAE | hBE
        · exact Set.disjoint_left.mp hdisjAB ⟨f₁, hAE, Sym2.mem_iff.mpr (Or.inl rfl)⟩ hv
        · exact Set.disjoint_left.mp hdisjAB hu₁ ⟨f₁, hBE, Sym2.mem_iff.mpr (Or.inr rfl)⟩
      have hf₂S : f₂ ∈ S := by
        by_contra hf₂nS
        rcases (hunionE.symm ▸ hf₂nS : f₂ ∈ AE ∪ BE) with hAE | hBE
        · exact Set.disjoint_left.mp hdisjAB ⟨f₂, hAE, Sym2.mem_iff.mpr (Or.inl rfl)⟩ hv
        · exact Set.disjoint_left.mp hdisjAB hu₂ ⟨f₂, hBE, Sym2.mem_iff.mpr (Or.inr rfl)⟩
      have hne_f : f₁ ≠ f₂ := by
        intro hf
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hf) with ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact hne_u h2
        · exact Set.disjoint_left.mp hdisjAB hu₂ hv
      exact hSindep hf₁S hf₂S hne_f
        (_root_.SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne_f, v, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩)
    exact ⟨A, B, hAnon, hBnon, hdisjAB, hunionAB, hmatchAB, hmatchBA⟩
  · rintro ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisjAB, hunionAB, hmatchAB, hmatchBA⟩
    let S : Set G.edgeSet := {e | ∃ u ∈ A, ∃ v ∈ B, (e : Sym2 V) = s(u, v)}
    let AE : Set G.edgeSet := {e | ∀ w ∈ (e : Sym2 V), w ∈ A}
    let BE : Set G.edgeSet := {e | ∀ w ∈ (e : Sym2 V), w ∈ B}
    have hSindep : G.lineGraph.IsIndepSet S := by
      rintro e₁ ⟨u₁, hu₁, v₁, hv₁, he₁⟩ e₂ ⟨u₂, hu₂, v₂, hv₂, he₂⟩ hne hadj
      obtain ⟨_, x, hx₁, hx₂⟩ := _root_.SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      rw [he₁, Sym2.mem_iff] at hx₁
      rw [he₂, Sym2.mem_iff] at hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
      · have hv_eq : v₁ = v₂ := hmatchAB x hu₁ v₁ hv₁ v₂ hv₂
          (G.mem_edgeSet.mp (he₁ ▸ e₁.2)) (G.mem_edgeSet.mp (he₂ ▸ e₂.2))
        exact hne (Subtype.ext (he₁.trans (hv_eq ▸ he₂.symm)))
      · exact Set.disjoint_left.mp hdisjAB hu₁ hv₂
      · exact Set.disjoint_left.mp hdisjAB hu₂ hv₁
      · have hu_eq : u₁ = u₂ := hmatchBA x hv₁ u₁ hu₁ u₂ hu₂
          (G.mem_edgeSet.mp (he₁ ▸ e₁.2)).symm (G.mem_edgeSet.mp (he₂ ▸ e₂.2)).symm
        exact hne (Subtype.ext (he₁.trans (hu_eq ▸ he₂.symm)))
    have hAEnon : AE.Nonempty := by
      obtain ⟨w₁, w₂, hw₁₂, haw₁, haw₂⟩ := hdeg2 a₀
      have hnotboth : ¬ (w₁ ∈ B ∧ w₂ ∈ B) :=
        fun ⟨h₁, h₂⟩ ↦ hw₁₂ (hmatchAB a₀ ha₀ w₁ h₁ w₂ h₂ haw₁ haw₂)
      have hexA : ∃ w ∈ A, G.Adj a₀ w := by
        by_cases h₁ : w₁ ∈ B
        · have h₂ : w₂ ∈ A := (hunionAB ▸ Set.mem_univ w₂).resolve_right fun h₂ ↦ hnotboth ⟨h₁, h₂⟩
          exact ⟨w₂, h₂, haw₂⟩
        · exact ⟨w₁, (hunionAB ▸ Set.mem_univ w₁).resolve_right h₁, haw₁⟩
      obtain ⟨w, hwA, haw⟩ := hexA
      refine ⟨⟨s(a₀, w), G.mem_edgeSet.mpr haw⟩, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hBEnon : BE.Nonempty := by
      obtain ⟨w₁, w₂, hw₁₂, hbw₁, hbw₂⟩ := hdeg2 b₀
      have hnotboth : ¬ (w₁ ∈ A ∧ w₂ ∈ A) :=
        fun ⟨h₁, h₂⟩ ↦ hw₁₂ (hmatchBA b₀ hb₀ w₁ h₁ w₂ h₂ hbw₁ hbw₂)
      have hexB : ∃ w ∈ B, G.Adj b₀ w := by
        by_cases h₁ : w₁ ∈ A
        · have h₂ : w₂ ∈ B := (hunionAB ▸ Set.mem_univ w₂).resolve_left fun h₂ ↦ hnotboth ⟨h₁, h₂⟩
          exact ⟨w₂, h₂, hbw₂⟩
        · exact ⟨w₁, (hunionAB ▸ Set.mem_univ w₁).resolve_left h₁, hbw₁⟩
      obtain ⟨w, hwB, hbw⟩ := hexB
      refine ⟨⟨s(b₀, w), G.mem_edgeSet.mpr hbw⟩, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hdisjE : Disjoint AE BE := by
      rw [Set.disjoint_left]
      rintro ⟨e, he⟩ hAE hBE
      induction e using Sym2.ind with
      | _ x y =>
        exact Set.disjoint_left.mp hdisjAB (hAE x (Sym2.mem_iff.mpr (Or.inl rfl)))
          (hBE x (Sym2.mem_iff.mpr (Or.inl rfl)))
    have hunionE : AE ∪ BE = Sᶜ := by
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_union, Set.mem_compl_iff, AE, BE, S, Set.mem_ofPred_eq]
        constructor
        · rintro (hA | hB) ⟨u, hu, v, hv, heq⟩
          · rcases Sym2.eq_iff.mp heq with ⟨_, hyv⟩ | ⟨hxv, _⟩
            · exact Set.disjoint_left.mp hdisjAB (hyv ▸ hA y (Sym2.mem_iff.mpr (Or.inr rfl))) hv
            · exact Set.disjoint_left.mp hdisjAB (hxv ▸ hA x (Sym2.mem_iff.mpr (Or.inl rfl))) hv
          · rcases Sym2.eq_iff.mp heq with ⟨hxu, _⟩ | ⟨_, hyu⟩
            · exact Set.disjoint_left.mp hdisjAB hu (hxu ▸ hB x (Sym2.mem_iff.mpr (Or.inl rfl)))
            · exact Set.disjoint_left.mp hdisjAB hu (hyu ▸ hB y (Sym2.mem_iff.mpr (Or.inr rfl)))
        · intro hnS
          rcases (hunionAB ▸ Set.mem_univ x : x ∈ A ∪ B) with hxA | hxB <;>
            rcases (hunionAB ▸ Set.mem_univ y : y ∈ A ∪ B) with hyA | hyB
          · exact Or.inl fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hxA) (· ▸ hyA)
          · exact (hnS ⟨x, hxA, y, hyB, rfl⟩).elim
          · exact (hnS ⟨y, hyA, x, hxB, Sym2.eq_swap⟩).elim
          · exact Or.inr fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hxB) (· ▸ hyB)
    have hnoE : ∀ e₁ ∈ AE, ∀ e₂ ∈ BE, ¬ G.lineGraph.Adj e₁ e₂ := by
      intro e₁ he₁ e₂ he₂ hadj
      obtain ⟨_, z, hz₁, hz₂⟩ := _root_.SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      exact Set.disjoint_left.mp hdisjAB (he₁ z hz₁) (he₂ z hz₂)
    exact ⟨S, hSindep, isCutset_iff_exists_separation.mpr
      ⟨AE, BE, hAEnon, hBEnon, hdisjE, hunionE, hnoE⟩⟩

/-! ### Private intended-domain non-vacuity and sharpness witnesses -/

private def fourCycle : _root_.SimpleGraph (Fin 4) :=
  _root_.SimpleGraph.fromRel fun i j ↦ j = i + 1

private theorem fourCycle_hasStableCutset :
    HasStableCutset fourCycle := by
  refine ⟨{(0 : Fin 4), (2 : Fin 4)}, ?_, isCutset_iff_exists_separation.mpr ?_⟩
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;>
      simp_all [fourCycle, _root_.SimpleGraph.fromRel_adj]
  · refine ⟨{(1 : Fin 4)}, {(3 : Fin 4)}, Set.singleton_nonempty _, Set.singleton_nonempty _,
      by simp, ?_, ?_⟩
    · ext x
      fin_cases x <;> simp
    · rintro u rfl v rfl
      simp [fourCycle, _root_.SimpleGraph.fromRel_adj]

end LineGraphDuality

end PaperLib.SimpleGraph
