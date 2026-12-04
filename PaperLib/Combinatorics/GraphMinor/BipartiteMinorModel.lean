/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking
public import PaperLib.Combinatorics.GraphMinor.OddMinor

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Bipartite Minor Models and Bipartite-Pattern Odd-Minor Bridge

This module defines bipartite minor models (`SimpleGraph.IsBipartiteMinorModel`) and the
bipartite-minor relation (`SimpleGraph.HasBipartiteMinor`) on simple graphs, develops their
structural API and odd-cycle packing obstructions, establishes the color-flipping bridge showing
that every bipartite minor model of a bipartite pattern graph yields an odd minor, and supplies
concrete positive and negative witnesses. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bipartite minor models (`SimpleGraph.IsBipartiteMinorModel`)**: a minor model `B : W → Set V`
   of `H` in `G` whose union support `minorModelSupp B` induces a bipartite subgraph
   `G.induce (minorModelSupp B)`, together with unfolding lemmas, projection accessors, subgraph and
   bipartite host monotonicity, and exclusion of odd cycles in `G[minorModelSupp B]`.
2. **Color-flipping bridge
   (`SimpleGraph.IsBipartiteMinorModel.exists_isOddMinorModel_of_isBipartite`)**:
   when `H` is bipartite and `B` is a bipartite minor model of `H` in `G`, flipping a proper
   `2`-coloring of `G[minorModelSupp B]` across one part of a proper `2`-coloring of `H` preserves
   properness within every branch set `B w` while making all cross-branch witness edges
   monochromatic, producing an odd minor model of `H` in `G`.
3. **Bipartite-minor relation (`SimpleGraph.HasBipartiteMinor`)**: existence of a bipartite minor
   model, reduction to ordinary minors, the bridge to `SimpleGraph.IsOddMinor` for bipartite
   patterns, monotonicity from bipartite hosts and pattern subgraphs, graph embedding and
   isomorphism functoriality, and finite vertex-cardinality bounds.
4. **Concrete positive and negative witnesses**: `cycleGraph 4` has a bipartite
   `completeGraph (Fin 2)` minor model
   (`SimpleGraph.hasBipartiteMinor_completeGraph_fin2_cycleGraph_four`),
   whereas `completeGraph (Fin 3)` does not admit itself as a bipartite minor
   (`SimpleGraph.not_hasBipartiteMinor_completeGraph_fin3_self`).

Note that `SimpleGraph.HasBipartiteMinor H G` requires the *induced* subgraph
`G.induce (minorModelSupp B)` to be bipartite. Consequently, it is functorial under induced
embeddings `G₁ ↪g G₂` rather than arbitrary supergraphs `G₁ ≤ G₂`, and it permits non-bipartite
patterns (for instance `K₃` inside `C₄`), unlike the bipartite-preserving minor relation of
Chudnovsky–Kalai–Nevo–Novik–Seymour (2016).

## Main definitions

* `SimpleGraph.IsBipartiteMinorModel`: branch-set minor model whose union support induces a
  bipartite subgraph.
* `SimpleGraph.HasBipartiteMinor`: existence of a bipartite minor model of `H` in `G`.

## Main results

* `SimpleGraph.IsBipartiteMinorModel.isMinorModel`,
  `SimpleGraph.IsBipartiteMinorModel.isBipartite_induce`,
  `SimpleGraph.IsBipartiteMinorModel.nonempty`, `SimpleGraph.IsBipartiteMinorModel.connected`,
  `SimpleGraph.IsBipartiteMinorModel.disjoint`, `SimpleGraph.IsBipartiteMinorModel.exists_adj`:
  projection accessors for bipartite minor models.
* `SimpleGraph.IsBipartiteMinorModel.of_isBipartite`,
  `SimpleGraph.IsBipartiteMinorModel.of_le_left`,
  `SimpleGraph.IsBipartiteMinorModel.not_hasOddCyclePacking_one_induce`,
  `SimpleGraph.IsBipartiteMinorModel.oddCyclePackingNum_induce_eq_zero`:
  bipartite host and pattern-subgraph monotonicity and odd-cycle packing obstructions.
* `SimpleGraph.IsBipartiteMinorModel.exists_isOddMinorModel_of_isBipartite`,
  `SimpleGraph.HasBipartiteMinor.isOddMinor_of_isBipartite`:
  color-flipping bridge from bipartite minor models of bipartite pattern graphs to odd minors.
* `SimpleGraph.HasBipartiteMinor.isMinor`, `SimpleGraph.HasBipartiteMinor.of_isBipartite`,
  `SimpleGraph.HasBipartiteMinor.of_le_left`, `SimpleGraph.HasBipartiteMinor.of_embedding`,
  `SimpleGraph.Iso.hasBipartiteMinor_congr_left`,
  `SimpleGraph.Iso.hasBipartiteMinor_congr_right`, `SimpleGraph.HasBipartiteMinor.card_le`:
  functoriality, invariance under graph isomorphism, and vertex-cardinality bounds.
* `SimpleGraph.isBipartiteMinorModel_completeGraph_fin2_cycleGraph_four`,
  `SimpleGraph.hasBipartiteMinor_completeGraph_fin2_cycleGraph_four`,
  `SimpleGraph.not_hasBipartiteMinor_completeGraph_fin3_self`:
  concrete positive and negative witnesses separating bipartite minors from ordinary minors.

## References

* M. Chudnovsky, G. Kalai, E. Nevo, I. Novik, and P. D. Seymour, *Bipartite minors*,
  *J. Combin. Theory Ser. B* **116** (2016), 219–228, `doi:10.1016/j.jctb.2015.08.001`.
* J. Geelen, B. Gerards, B. Reed, P. D. Seymour, and A. Vetta, *On the odd-minor variant of
  Hadwiger's conjecture*, *J. Combin. Theory Ser. B* **99** (2009), no. 1, 20–29,
  `doi:10.1016/j.jctb.2008.03.006`.
* R. Diestel, *Graph Theory*, 6th ed., Springer, 2025, `doi:10.1007/978-3-662-70107-2`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.

## Tags

graph minor, bipartite minor, minor model, odd minor, odd cycle packing
-/

public section

namespace SimpleGraph

section BipartiteMinorModel

variable {W V : Type*}

/-- A branch-set family `B : W → Set V` is a *bipartite minor model* of `H` in `G` if `B` is an
ordinary minor model of `H` in `G` and the induced subgraph `G[minorModelSupp B]` on the union of
its branch sets is bipartite. -/
@[expose] def IsBipartiteMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    Prop :=
  IsMinorModel H G B ∧ (G.induce (minorModelSupp B)).IsBipartite

/-- Definitional expansion of `SimpleGraph.IsBipartiteMinorModel`. -/
lemma isBipartiteMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsBipartiteMinorModel H G B =
      (IsMinorModel H G B ∧ (G.induce (minorModelSupp B)).IsBipartite) := rfl

/-- Unfolding characterization of `SimpleGraph.IsBipartiteMinorModel`. -/
@[grind =]
lemma isBipartiteMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsBipartiteMinorModel H G B ↔
      IsMinorModel H G B ∧ (G.induce (minorModelSupp B)).IsBipartite := Iff.rfl

/-- Every bipartite minor model is an ordinary minor model. -/
theorem IsBipartiteMinorModel.isMinorModel {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsBipartiteMinorModel H G B) : IsMinorModel H G B :=
  h.1

/-- The subgraph induced by the support of a bipartite minor model is bipartite. -/
theorem IsBipartiteMinorModel.isBipartite_induce {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (h : IsBipartiteMinorModel H G B) :
    (G.induce (minorModelSupp B)).IsBipartite :=
  h.2

/-- Every branch set in a bipartite minor model is nonempty. -/
theorem IsBipartiteMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsBipartiteMinorModel H G B) (u : W) : (B u).Nonempty :=
  h.isMinorModel.nonempty u

/-- Every branch set in a bipartite minor model induces a connected subgraph of `G`. -/
theorem IsBipartiteMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsBipartiteMinorModel H G B) (u : W) : (G.induce (B u)).Connected :=
  h.isMinorModel.connected u

/-- Distinct vertices have disjoint branch sets in any bipartite minor model. -/
theorem IsBipartiteMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsBipartiteMinorModel H G B) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.isMinorModel.disjoint hne

/-- Every edge of the pattern graph is witnessed by an edge of `G` between the corresponding branch
sets in a bipartite minor model. -/
theorem IsBipartiteMinorModel.exists_adj {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsBipartiteMinorModel H G B) {u v : W} (hadj : H.Adj u v) :
    ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.isMinorModel.exists_adj hadj

/-- Every minor model in a bipartite host graph `G` is automatically a bipartite minor model. -/
theorem IsBipartiteMinorModel.of_isBipartite {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hG : G.IsBipartite) (hB : IsMinorModel H G B) : IsBipartiteMinorModel H G B :=
  ⟨hB, Colorable.of_hom (Embedding.induce (minorModelSupp B)).toHom hG⟩

/-- Deleting edges from the pattern graph preserves bipartite minor models. -/
theorem IsBipartiteMinorModel.of_le_left {H₁ H₂ : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hle : H₁ ≤ H₂) (h : IsBipartiteMinorModel H₂ G B) : IsBipartiteMinorModel H₁ G B :=
  ⟨⟨h.nonempty, h.connected, fun _ _ hne ↦ h.disjoint hne,
    fun _ _ hadj ↦ h.exists_adj (hle hadj)⟩, h.isBipartite_induce⟩

/-- The induced subgraph on the support of a bipartite minor model contains no odd cycle packing of
size `1`. -/
theorem IsBipartiteMinorModel.not_hasOddCyclePacking_one_induce {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (h : IsBipartiteMinorModel H G B) :
    ¬ (G.induce (minorModelSupp B)).HasOddCyclePacking 1 := by
  rw [HasOddCyclePacking.one_iff_not_isBipartite, not_not]
  exact h.isBipartite_induce

/-- For a finite host graph, the induced subgraph on the support of a bipartite minor model has
vanishing odd cycle packing number. -/
theorem IsBipartiteMinorModel.oddCyclePackingNum_induce_eq_zero [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (h : IsBipartiteMinorModel H G B) :
    (G.induce (minorModelSupp B)).oddCyclePackingNum = 0 :=
  (G.induce (minorModelSupp B)).oddCyclePackingNum_eq_zero_iff_isBipartite.mpr h.isBipartite_induce

private lemma unique_branch_of_mem {W V : Type*} {B : W → Set V}
    (hdisj : Pairwise (fun u v ↦ Disjoint (B u) (B v))) {u₁ u₂ : W} {x : V}
    (hx₁ : x ∈ B u₁) (hx₂ : x ∈ B u₂) : u₁ = u₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) hx₁ hx₂

private lemma decide_eq_zero_ne_of_coloring_ne {a b : Fin 2} (hab : a ≠ b) :
    decide (a = 0) ≠ decide (b = 0) := by
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

private lemma flipBool_ne_flipBool_of_ne {a b f : Bool} (hab : a ≠ b) :
    (if f then !a else a) ≠ (if f then !b else b) := by
  cases f <;> cases a <;> cases b <;> simp_all

private lemma flipBool_eq_of_ne_of_ne {a b f₁ f₂ : Bool} (hab : a ≠ b) (hf : f₁ ≠ f₂) :
    (if f₁ then !a else a) = (if f₂ then !b else b) := by
  cases f₁ <;> cases f₂ <;> cases a <;> cases b <;> simp_all

/-- Color-flipping bridge: if `H` is bipartite and `B` is a bipartite minor model of `H` in `G`,
then there exists a Boolean vertex `2`-coloring `c : V → Bool` such that `(B, c)` is an odd minor
model of `H` in `G`. -/
theorem IsBipartiteMinorModel.exists_isOddMinorModel_of_isBipartite {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (hH : H.IsBipartite) (hB : IsBipartiteMinorModel H G B) :
    ∃ c : V → Bool, IsOddMinorModel H G B c := by
  classical
  obtain ⟨χ⟩ := hH
  obtain ⟨col⟩ := hB.isBipartite_induce
  -- Step 1: Extend the proper 2-coloring of `G[supp(B)]` to `V` and flip it on `χ⁻¹({0})`.
  let c₀ : V → Bool := fun v ↦
    if hv : v ∈ minorModelSupp B then decide (col ⟨v, hv⟩ = 0) else false
  let wOf : V → Option W := fun v ↦
    if hv : v ∈ minorModelSupp B then some (mem_minorModelSupp_iff.mp hv).choose else none
  have hwOf_eq : ∀ {w : W} {v : V}, v ∈ B w → wOf v = some w := fun {w v} hv ↦ by
    have hsupp : v ∈ minorModelSupp B := mem_minorModelSupp_iff.mpr ⟨w, hv⟩
    simp only [wOf, hsupp, ↓reduceDIte]
    congr 1
    exact unique_branch_of_mem (fun _ _ hne ↦ hB.disjoint hne)
      (mem_minorModelSupp_iff.mp hsupp).choose_spec hv
  let c : V → Bool := fun v ↦
    match wOf v with
    | some w => if decide (χ w = 0) then !(c₀ v) else c₀ v
    | none => false
  have hc_mem : ∀ {w : W} {v : V}, v ∈ B w →
      c v = if decide (χ w = 0) then !(c₀ v) else c₀ v := fun hv ↦ by
    simp [c, hwOf_eq hv]
  have hc₀_adj : ∀ {x y : V}, x ∈ minorModelSupp B → y ∈ minorModelSupp B → G.Adj x y →
      c₀ x ≠ c₀ y := fun hx hy hadj ↦ by
    simp only [c₀, hx, hy, ↓reduceDIte]
    exact decide_eq_zero_ne_of_coloring_ne (col.valid hadj)
  -- Step 2: Verify `c` stays proper on each branch set and turns inter-branch edges monochromatic.
  refine ⟨c, IsOddMinorModel.of_proper_on_branch hB.nonempty hB.connected
    (fun _ _ hne ↦ hB.disjoint hne) (fun w x y hx hy hadj ↦ ?_) (fun u v hadj ↦ ?_)⟩
  · rw [hc_mem hx, hc_mem hy]
    exact flipBool_ne_flipBool_of_ne
      (hc₀_adj (mem_minorModelSupp_iff.mpr ⟨w, hx⟩) (mem_minorModelSupp_iff.mpr ⟨w, hy⟩) hadj)
  · obtain ⟨x, hx, y, hy, hadjG⟩ := hB.exists_adj hadj
    refine ⟨x, hx, y, hy, hadjG, ?_⟩
    rw [hc_mem hx, hc_mem hy]
    exact flipBool_eq_of_ne_of_ne
      (hc₀_adj (mem_minorModelSupp_iff.mpr ⟨u, hx⟩) (mem_minorModelSupp_iff.mpr ⟨v, hy⟩) hadjG)
      (decide_eq_zero_ne_of_coloring_ne (χ.valid hadj))

end BipartiteMinorModel

section HasBipartiteMinor

variable {U W V : Type*}

/-- A simple graph `H` is a *bipartite minor* of `G` (`SimpleGraph.HasBipartiteMinor H G`) if
there exists a bipartite minor model `B : W → Set V` of `H` in `G`. -/
@[expose] def HasBipartiteMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsBipartiteMinorModel H G B

/-- Definitional expansion of `SimpleGraph.HasBipartiteMinor`. -/
lemma hasBipartiteMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    HasBipartiteMinor H G = ∃ B : W → Set V, IsBipartiteMinorModel H G B := rfl

/-- Unfolding characterization of `SimpleGraph.HasBipartiteMinor`. -/
lemma hasBipartiteMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    HasBipartiteMinor H G ↔ ∃ B : W → Set V, IsBipartiteMinorModel H G B := Iff.rfl

/-- Every bipartite minor of `G` is in particular an ordinary minor of `G`. -/
theorem HasBipartiteMinor.isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : HasBipartiteMinor H G) : IsMinor H G :=
  let ⟨B, hB⟩ := h
  ⟨B, hB.isMinorModel⟩

/-- Color-flipping bridge: if `H` is bipartite and `H` is a bipartite minor of `G`, then `H` is an
odd minor of `G`. -/
theorem HasBipartiteMinor.isOddMinor_of_isBipartite {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : H.IsBipartite) (h : HasBipartiteMinor H G) : IsOddMinor H G :=
  let ⟨B, hB⟩ := h
  let ⟨c, hc⟩ := hB.exists_isOddMinorModel_of_isBipartite hH
  ⟨B, c, hc⟩

/-- If `G` is bipartite and `H` is a minor of `G`, then `H` is a bipartite minor of `G`. -/
theorem HasBipartiteMinor.of_isBipartite {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsBipartite) (h : IsMinor H G) : HasBipartiteMinor H G :=
  let ⟨B, hB⟩ := isMinor_iff H G |>.mp h
  ⟨B, IsBipartiteMinorModel.of_isBipartite hG hB⟩

/-- Deleting edges from the pattern graph preserves bipartite minor containment. -/
theorem HasBipartiteMinor.of_le_left {H₁ H₂ : SimpleGraph W} {G : SimpleGraph V} (hle : H₁ ≤ H₂)
    (h : HasBipartiteMinor H₂ G) : HasBipartiteMinor H₁ G :=
  let ⟨B, hB⟩ := h
  ⟨B, hB.of_le_left hle⟩

/-- Bipartite minor containment transfers along induced graph embeddings into a larger host graph.
-/
theorem HasBipartiteMinor.of_embedding {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ↪g G₂) (h : HasBipartiteMinor H G₁) :
    HasBipartiteMinor H G₂ := by
  classical
  obtain ⟨B, hB⟩ := h
  refine ⟨fun u ↦ e '' B u, ⟨fun u ↦ (hB.nonempty u).image e, fun u ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (hB.disjoint hne),
    fun _ _ hadj ↦ ?_⟩, ?_⟩
  · let φ : G₁.induce (B u) ≃g G₂.induce (e '' B u) :=
      { toEquiv := Equiv.Set.image e (B u) e.injective
        map_rel_iff' := by simp }
    exact φ.connected_iff.mp (hB.connected u)
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, e.map_rel_iff.mpr hxy⟩
  · have hmem : ∀ y : V, y ∈ minorModelSupp (fun u ↦ e '' B u) →
        ∃ x ∈ minorModelSupp B, e x = y := by
      intro y hy
      rcases mem_minorModelSupp_iff.mp hy with ⟨u, x, hx, rfl⟩
      exact ⟨x, mem_minorModelSupp_iff.mpr ⟨u, hx⟩, rfl⟩
    let ψinv : G₂.induce (minorModelSupp (fun u ↦ e '' B u)) →g G₁.induce (minorModelSupp B) :=
      { toFun := fun y ↦ ⟨(hmem y.1 y.2).choose, (hmem y.1 y.2).choose_spec.1⟩
        map_rel' := by
          intro y₁ y₂ hadj
          have hy₁ : e (hmem y₁.1 y₁.2).choose = y₁.1 := (hmem y₁.1 y₁.2).choose_spec.2
          have hy₂ : e (hmem y₂.1 y₂.2).choose = y₂.1 := (hmem y₂.1 y₂.2).choose_spec.2
          rw [induce_adj, ← e.map_rel_iff, hy₁, hy₂]
          exact hadj }
    exact Colorable.of_hom ψinv hB.isBipartite_induce

private lemma hasBipartiteMinor_of_iso_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} (φ : H₁ ≃g H₂) (h : HasBipartiteMinor H₂ G) :
    HasBipartiteMinor H₁ G := by
  obtain ⟨B, hB⟩ := h
  have hmem : ∀ x : V, x ∈ minorModelSupp (fun u ↦ B (φ u)) → x ∈ minorModelSupp B := by
    intro x hx
    rcases mem_minorModelSupp_iff.mp hx with ⟨u, hu⟩
    exact mem_minorModelSupp_iff.mpr ⟨φ u, hu⟩
  refine ⟨fun u ↦ B (φ u), ⟨fun u ↦ hB.nonempty (φ u), fun u ↦ hB.connected (φ u),
    fun _ _ hne ↦ hB.disjoint (φ.injective.ne hne),
    fun _ _ hadj ↦ hB.exists_adj (φ.map_rel_iff.mpr hadj)⟩, ?_⟩
  let ψ : G.induce (minorModelSupp (fun u ↦ B (φ u))) →g G.induce (minorModelSupp B) :=
    { toFun := fun x ↦ ⟨x.1, hmem x.1 x.2⟩
      map_rel' := fun hadj ↦ hadj }
  exact Colorable.of_hom ψ hB.isBipartite_induce

/-- Graph isomorphism invariance of `SimpleGraph.HasBipartiteMinor` in the left argument. -/
theorem Iso.hasBipartiteMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    HasBipartiteMinor H₁ G ↔ HasBipartiteMinor H₂ G :=
  ⟨hasBipartiteMinor_of_iso_left e.symm, hasBipartiteMinor_of_iso_left e⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasBipartiteMinor` in the right argument. -/
theorem Iso.hasBipartiteMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) :
    HasBipartiteMinor H G₁ ↔ HasBipartiteMinor H G₂ :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- If `H` is a bipartite minor of `G` between finite graphs, then
`Fintype.card W ≤ Fintype.card V`. -/
theorem HasBipartiteMinor.card_le [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : HasBipartiteMinor H G) : Fintype.card W ≤ Fintype.card V :=
  h.isMinor.card_le

end HasBipartiteMinor

section Witnesses

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite := by
  refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv
  rw [cycleGraph_adj] at huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

private lemma connected_induce_pair_of_adj {V : Type*} {G : SimpleGraph V} {B : Set V}
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (hmem : ∀ x ∈ B, x = u ∨ x = v) (hadj : G.Adj u v) :
    (G.induce B).Connected := by
  have hadj' : (G.induce B).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
  rw [connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨u, hu⟩⟩⟩
  rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
  · rfl
  · exact hadj'.reachable
  · exact hadj'.symm.reachable
  · rfl

/-- Positive witness: `cycleGraph 4` admits a bipartite minor model of `completeGraph (Fin 2)` with
branch sets `{0, 1}` and `{2, 3}`. -/
theorem isBipartiteMinorModel_completeGraph_fin2_cycleGraph_four :
    IsBipartiteMinorModel (completeGraph (Fin 2)) (cycleGraph 4)
      (fun i : Fin 2 ↦ if i = 0 then {0, 1} else {2, 3}) := by
  let B : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  refine IsBipartiteMinorModel.of_isBipartite isBipartite_cycleGraph_four
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩]
  · fin_cases i
    · exact connected_induce_pair_of_adj (u := (0 : Fin 4)) (v := 1)
        (by simp) (by simp) (fun x hx ↦ by simpa [B] using hx)
        (by rw [cycleGraph_adj]; decide)
    · exact connected_induce_pair_of_adj (u := (2 : Fin 4)) (v := 3)
        (by simp) (by simp) (fun x hx ↦ by simpa [B] using hx)
        (by rw [cycleGraph_adj]; decide)
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨1, by simp, 2, by simp, by rw [cycleGraph_adj]; decide⟩
    · exact ⟨2, by simp, 1, by simp, by rw [cycleGraph_adj]; decide⟩
    · exact absurd rfl hij

/-- Positive witness: `completeGraph (Fin 2)` is a bipartite minor of `cycleGraph 4`. -/
theorem hasBipartiteMinor_completeGraph_fin2_cycleGraph_four :
    HasBipartiteMinor (completeGraph (Fin 2)) (cycleGraph 4) :=
  ⟨_, isBipartiteMinorModel_completeGraph_fin2_cycleGraph_four⟩

/-- Negative witness: `completeGraph (Fin 3)` is not a bipartite minor of itself. -/
theorem not_hasBipartiteMinor_completeGraph_fin3_self :
    ¬ HasBipartiteMinor (completeGraph (Fin 3)) (completeGraph (Fin 3)) := by
  classical
  rintro ⟨B, hB⟩
  let f : Fin 3 → Fin 3 := fun i ↦ (hB.nonempty i).some
  have hf_mem : ∀ i : Fin 3, f i ∈ B i := fun i ↦ (hB.nonempty i).some_mem
  have hf_inj : Function.Injective f := fun i j hij ↦
    unique_branch_of_mem (fun _ _ hne ↦ hB.disjoint hne) (hf_mem i) (hij ▸ hf_mem j)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hmem : ∀ v : Fin 3, v ∈ minorModelSupp B := fun v ↦ by
    obtain ⟨i, hi⟩ := hf_surj v
    exact mem_minorModelSupp_iff.mpr ⟨i, hi ▸ hf_mem i⟩
  obtain ⟨col⟩ := hB.isBipartite_induce
  have h01 : col ⟨0, hmem 0⟩ ≠ col ⟨1, hmem 1⟩ := col.valid (by simp)
  have h12 : col ⟨1, hmem 1⟩ ≠ col ⟨2, hmem 2⟩ := col.valid (by simp)
  have h02 : col ⟨0, hmem 0⟩ ≠ col ⟨2, hmem 2⟩ := col.valid (by simp)
  omega

end Witnesses

end SimpleGraph
