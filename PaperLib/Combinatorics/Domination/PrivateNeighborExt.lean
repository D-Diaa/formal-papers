module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

/-!
# External Private Neighbors and the Bollobás–Cockayne Theorem

This module defines external private neighbors with respect to a vertex subset of a simple graph
and proves the **Bollobás–Cockayne theorem** (Bollobás and Cockayne, *Graph-theoretic parameters
concerning domination, independence, and irredundance*, 1979; Haynes, Hedetniemi, and Henning,
*Domination in Graphs: Core Concepts*, 2023) under standard Lean axioms: every finite simple graph
without isolated vertices admits a minimum dominating set `D` in which every vertex `u ∈ D`
possesses an external private neighbor `q ∈ V \ D` satisfying `N_G(q) ∩ D = {u}`. As an immediate
consequence, we obtain **Ore's domination bound** `2 * γ(G) ≤ |V(G)|` for finite simple graphs
without isolated vertices.

## Main declarations

- **External private neighbors and API**:
  - `SimpleGraph.IsExternalPrivateNeighbor`, `SimpleGraph.isExternalPrivateNeighbor_def`,
    `SimpleGraph.isExternalPrivateNeighbor_iff`, `SimpleGraph.IsExternalPrivateNeighbor.mem_left`,
    `SimpleGraph.IsExternalPrivateNeighbor.notMem_right`,
    `SimpleGraph.IsExternalPrivateNeighbor.neighborSet_inter_eq`,
    `SimpleGraph.IsExternalPrivateNeighbor.adj`, `SimpleGraph.IsExternalPrivateNeighbor.adj_symm`,
    `SimpleGraph.IsExternalPrivateNeighbor.eq_of_adj`,
    `SimpleGraph.isExternalPrivateNeighbor_iff_adj_unique`,
    `SimpleGraph.IsExternalPrivateNeighbor.eq_of_right_eq`,
    `SimpleGraph.isExternalPrivateNeighbor_finset_iff`,
    `SimpleGraph.Iso.isExternalPrivateNeighbor_image_iff`.
  - `SimpleGraph.HasExternalPrivateNeighbors`, `SimpleGraph.hasExternalPrivateNeighbors_def`,
    `SimpleGraph.hasExternalPrivateNeighbors_iff`, `SimpleGraph.hasExternalPrivateNeighbors_empty`,
    `SimpleGraph.hasExternalPrivateNeighbors_bot_iff`,
    `SimpleGraph.hasExternalPrivateNeighbors_singleton_iff`,
    `SimpleGraph.hasExternalPrivateNeighbors_finset_iff`,
    `SimpleGraph.Iso.hasExternalPrivateNeighbors_image_iff`,
    `SimpleGraph.HasExternalPrivateNeighbors.two_mul_card_le`,
    `SimpleGraph.HasExternalPrivateNeighbors.two_mul_ncard_le`.
- **Bollobás–Cockayne theorem and Ore's bound**:
  - `SimpleGraph.exists_isDominatingSet_card_eq_dominationNumber_hasExternalPrivateNeighbors`,
    `SimpleGraph.exists_set_isDominatingSet_ncard_eq_hasExternalPrivateNeighbors`,
    `SimpleGraph.exists_isDominatingSet_min_ncard_hasExternalPrivateNeighbors`,
    `SimpleGraph.exists_minDominatingSet_privateNeighbor_map`,
    `SimpleGraph.two_mul_dominationNumber_le_card`.
- **Concrete positive and sharpness witnesses**:
  - `SimpleGraph.dominationNumber_pathGraph_four`,
    `SimpleGraph.isDominatingSet_pair_zero_two_pathGraph_four`,
    `SimpleGraph.not_hasExternalPrivateNeighbors_pair_zero_two_pathGraph_four`,
    `SimpleGraph.isDominatingSet_pair_one_two_pathGraph_four`,
    `SimpleGraph.hasExternalPrivateNeighbors_pair_one_two_pathGraph_four`,
    `SimpleGraph.dominationNumber_bot_fin_one`,
    `SimpleGraph.not_exists_isDominatingSet_hasExternalPrivateNeighbors_bot_fin_one`.
-/

public section

namespace SimpleGraph

/-! ### 1. External Private Neighbors and Basic API -/

section ExternalPrivateNeighborAPI

variable {V W : Type*}

/-- A vertex `q` is an *external private neighbor* of `u` with respect to a vertex subset
`D : Set V` in `G : SimpleGraph V` if `u ∈ D`, `q ∉ D`, and `u` is the unique neighbor of `q`
belonging to `D` (`G.neighborSet q ∩ D = {u}`). -/
def IsExternalPrivateNeighbor (G : SimpleGraph V) (D : Set V) (u q : V) : Prop :=
  u ∈ D ∧ q ∉ D ∧ G.neighborSet q ∩ D = {u}

/-- Definitional expansion of `SimpleGraph.IsExternalPrivateNeighbor`. -/
theorem isExternalPrivateNeighbor_def (G : SimpleGraph V) (D : Set V) (u q : V) :
    G.IsExternalPrivateNeighbor D u q = (u ∈ D ∧ q ∉ D ∧ G.neighborSet q ∩ D = {u}) := by
  unfold IsExternalPrivateNeighbor; rfl

/-- Logical characterization of `SimpleGraph.IsExternalPrivateNeighbor`. -/
@[simp, grind =]
theorem isExternalPrivateNeighbor_iff (G : SimpleGraph V) (D : Set V) (u q : V) :
    G.IsExternalPrivateNeighbor D u q ↔ u ∈ D ∧ q ∉ D ∧ G.neighborSet q ∩ D = {u} := Iff.rfl

/-- If `q` is an external private neighbor of `u` with respect to `D`, then `u ∈ D`. -/
theorem IsExternalPrivateNeighbor.mem_left {G : SimpleGraph V} {D : Set V} {u q : V}
    (h : G.IsExternalPrivateNeighbor D u q) : u ∈ D := h.1

/-- If `q` is an external private neighbor of `u` with respect to `D`, then `q ∉ D`. -/
theorem IsExternalPrivateNeighbor.notMem_right {G : SimpleGraph V} {D : Set V} {u q : V}
    (h : G.IsExternalPrivateNeighbor D u q) : q ∉ D := h.2.1

/-- If `q` is an external private neighbor of `u` with respect to `D`, then
`G.neighborSet q ∩ D = {u}`. -/
theorem IsExternalPrivateNeighbor.neighborSet_inter_eq {G : SimpleGraph V} {D : Set V} {u q : V}
    (h : G.IsExternalPrivateNeighbor D u q) : G.neighborSet q ∩ D = {u} := h.2.2

/-- An external private neighbor `q` of `u` is adjacent to `u` (`G.Adj q u`). -/
theorem IsExternalPrivateNeighbor.adj {G : SimpleGraph V} {D : Set V} {u q : V}
    (h : G.IsExternalPrivateNeighbor D u q) : G.Adj q u :=
  (h.2.2.symm ▸ Set.mem_singleton u).1

/-- Symmetric adjacency `G.Adj u q` for an external private neighbor `q` of `u`. -/
theorem IsExternalPrivateNeighbor.adj_symm {G : SimpleGraph V} {D : Set V} {u q : V}
    (h : G.IsExternalPrivateNeighbor D u q) : G.Adj u q := h.adj.symm

/-- Uniqueness in `D`: any neighbor `d ∈ D` of an external private neighbor `q` of `u` equals
`u`. -/
theorem IsExternalPrivateNeighbor.eq_of_adj {G : SimpleGraph V} {D : Set V} {u q : V}
    (h : G.IsExternalPrivateNeighbor D u q) {d : V} (hd : d ∈ D) (hadj : G.Adj q d) : d = u := by
  have hmem : d ∈ G.neighborSet q ∩ D := ⟨hadj, hd⟩
  rwa [h.2.2, Set.mem_singleton_iff] at hmem

/-- Pointwise adjacency-and-uniqueness characterization of
`SimpleGraph.IsExternalPrivateNeighbor`. -/
theorem isExternalPrivateNeighbor_iff_adj_unique (G : SimpleGraph V) (D : Set V) (u q : V) :
    G.IsExternalPrivateNeighbor D u q ↔
      u ∈ D ∧ q ∉ D ∧ G.Adj q u ∧ ∀ d ∈ D, G.Adj q d → d = u := by
  constructor
  · exact fun h ↦ ⟨h.mem_left, h.notMem_right, h.adj, fun _ hd hadj ↦ h.eq_of_adj hd hadj⟩
  · rintro ⟨hu, hq, hadj, huniq⟩
    refine ⟨hu, hq, Set.ext fun d ↦ ?_⟩
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨hadj', hd⟩ ↦ huniq d hd hadj', fun hdu ↦ hdu ▸ ⟨hadj, hu⟩⟩

/-- Distinct vertices in `D` cannot share an external private neighbor `q`. -/
theorem IsExternalPrivateNeighbor.eq_of_right_eq {G : SimpleGraph V} {D : Set V} {u₁ u₂ q : V}
    (h₁ : G.IsExternalPrivateNeighbor D u₁ q) (h₂ : G.IsExternalPrivateNeighbor D u₂ q) :
    u₁ = u₂ :=
  Set.singleton_eq_singleton_iff.mp (h₁.2.2.symm.trans h₂.2.2)

/-- `Finset` characterization of `SimpleGraph.IsExternalPrivateNeighbor` via `G.neighborFinset`. -/
theorem isExternalPrivateNeighbor_finset_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (u q : V) :
    G.IsExternalPrivateNeighbor (D : Set V) u q ↔
      u ∈ D ∧ q ∉ D ∧ G.neighborFinset q ∩ D = {u} := by
  rw [isExternalPrivateNeighbor_iff, ← Finset.coe_inj]; simp

/-- Graph isomorphisms preserve and reflect external private neighbors. -/
theorem Iso.isExternalPrivateNeighbor_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) (u q : V) :
    H.IsExternalPrivateNeighbor (e '' D) (e u) (e q) ↔ G.IsExternalPrivateNeighbor D u q := by
  rw [isExternalPrivateNeighbor_iff_adj_unique, isExternalPrivateNeighbor_iff_adj_unique,
    e.injective.mem_set_image, not_congr e.injective.mem_set_image, e.map_adj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h d hd hadj ↦ e.injective (h (e d) ⟨d, hd, rfl⟩ (e.map_adj_iff.mpr hadj)),
    fun h _ ⟨d, hd, hy⟩ hadj ↦ hy ▸ congrArg e (h d hd (e.map_adj_iff.mp (hy ▸ hadj)))⟩

/-- A vertex subset `D : Set V` *has external private neighbors* in `G` if every vertex `u ∈ D`
admits at least one external private neighbor `q` with respect to `D`. -/
def HasExternalPrivateNeighbors (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ u ∈ D, ∃ q : V, G.IsExternalPrivateNeighbor D u q

/-- Definitional expansion of `SimpleGraph.HasExternalPrivateNeighbors`. -/
theorem hasExternalPrivateNeighbors_def (G : SimpleGraph V) (D : Set V) :
    G.HasExternalPrivateNeighbors D = ∀ u ∈ D, ∃ q : V, G.IsExternalPrivateNeighbor D u q := by
  unfold HasExternalPrivateNeighbors; rfl

/-- Logical characterization of `SimpleGraph.HasExternalPrivateNeighbors`. -/
@[simp, grind =]
theorem hasExternalPrivateNeighbors_iff (G : SimpleGraph V) (D : Set V) :
    G.HasExternalPrivateNeighbors D ↔ ∀ u ∈ D, ∃ q : V, G.IsExternalPrivateNeighbor D u q := Iff.rfl

/-- The empty vertex subset vacuously has external private neighbors. -/
theorem hasExternalPrivateNeighbors_empty (G : SimpleGraph V) :
    G.HasExternalPrivateNeighbors ∅ := by simp

/-- In the edgeless graph `⊥`, only the empty set has external private neighbors. -/
theorem hasExternalPrivateNeighbors_bot_iff (D : Set V) :
    (⊥ : SimpleGraph V).HasExternalPrivateNeighbors D ↔ D = ∅ := by
  rw [hasExternalPrivateNeighbors_iff]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_, fun h ↦ h ▸ by simp⟩
  obtain ⟨q, hq⟩ := h u hu
  exact hq.adj

/-- A singleton `{u}` has external private neighbors iff `u` is not an isolated vertex in `G`. -/
theorem hasExternalPrivateNeighbors_singleton_iff (G : SimpleGraph V) (u : V) :
    G.HasExternalPrivateNeighbors {u} ↔ ∃ q : V, G.Adj u q := by
  rw [hasExternalPrivateNeighbors_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  refine exists_congr fun q ↦ ?_
  rw [isExternalPrivateNeighbor_iff_adj_unique]
  simp only [Set.mem_singleton_iff, forall_eq, imp_true_iff, and_true, true_and]
  exact ⟨fun ⟨_, hadj⟩ ↦ hadj.symm, fun hadj ↦ ⟨hadj.ne', hadj.symm⟩⟩

/-- Decidable `Finset` characterization of `SimpleGraph.HasExternalPrivateNeighbors`. -/
theorem hasExternalPrivateNeighbors_finset_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    G.HasExternalPrivateNeighbors (D : Set V) ↔
      ∀ u ∈ D, ∃ q : V, q ∉ D ∧ G.neighborFinset q ∩ D = {u} := by
  rw [hasExternalPrivateNeighbors_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h u hu
    rw [isExternalPrivateNeighbor_finset_iff] at hq
    exact ⟨q, hq.2.1, hq.2.2⟩
  · obtain ⟨q, hqnot, hqinter⟩ := h u hu
    exact ⟨q, (isExternalPrivateNeighbor_finset_iff G D u q).mpr ⟨hu, hqnot, hqinter⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasExternalPrivateNeighbors`. -/
theorem Iso.hasExternalPrivateNeighbors_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    H.HasExternalPrivateNeighbors (e '' D) ↔ G.HasExternalPrivateNeighbors D := by
  rw [hasExternalPrivateNeighbors_iff, hasExternalPrivateNeighbors_iff]
  constructor
  · intro h u hu
    obtain ⟨q', hq'⟩ := h (e u) ⟨u, hu, rfl⟩
    refine ⟨e.symm q', (e.isExternalPrivateNeighbor_image_iff D u (e.symm q')).mp ?_⟩
    simpa using hq'
  · rintro h _ ⟨u, hu, rfl⟩
    obtain ⟨q, hq⟩ := h u hu
    exact ⟨e q, (e.isExternalPrivateNeighbor_image_iff D u q).mpr hq⟩

/-- Every `Finset` having external private neighbors has cardinality at most half the order of the
graph (`2 * D.card ≤ Fintype.card V`), since external private neighbors inject `D` into `Dᶜ`. -/
theorem HasExternalPrivateNeighbors.two_mul_card_le [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (h : G.HasExternalPrivateNeighbors (D : Set V)) : 2 * D.card ≤ Fintype.card V := by
  classical
  let f : D → (Dᶜ : Finset V) := fun u ↦
    ⟨Classical.choose (h u.1 u.2),
      Finset.mem_compl.mpr (Classical.choose_spec (h u.1 u.2)).notMem_right⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have hq_eq : Classical.choose (h u₁.1 u₁.2) = Classical.choose (h u₂.1 u₂.2) :=
      congrArg Subtype.val heq
    have h₁ : G.IsExternalPrivateNeighbor (D : Set V) u₁.1 (Classical.choose (h u₂.1 u₂.2)) :=
      hq_eq ▸ Classical.choose_spec (h u₁.1 u₁.2)
    have h₂ : G.IsExternalPrivateNeighbor (D : Set V) u₂.1 (Classical.choose (h u₂.1 u₂.2)) :=
      Classical.choose_spec (h u₂.1 u₂.2)
    exact Subtype.ext (h₁.eq_of_right_eq h₂)
  have hle : D.card ≤ (Dᶜ : Finset V).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hsum : D.card + (Dᶜ : Finset V).card = Fintype.card V := Finset.card_add_card_compl D
  omega

/-- `Set.ncard` version of `SimpleGraph.HasExternalPrivateNeighbors.two_mul_card_le` on finite
vertex types. -/
theorem HasExternalPrivateNeighbors.two_mul_ncard_le [Finite V] {G : SimpleGraph V} {D : Set V}
    (h : G.HasExternalPrivateNeighbors D) : 2 * D.ncard ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hfin : G.HasExternalPrivateNeighbors (D.toFinset : Set V) := by simpa using h
  have hle := hfin.two_mul_card_le
  rwa [← Set.ncard_eq_toFinset_card', ← Nat.card_eq_fintype_card] at hle

end ExternalPrivateNeighborAPI

/-! ### 2. The Bollobás–Cockayne Theorem and Ore's Bound -/

section BollobasCockayne

/-- **Bollobás–Cockayne theorem** (1979): every finite simple graph `G` without isolated vertices
admits a minimum dominating `Finset` `D` (`D.card = G.dominationNumber`) in which every vertex has
an external private neighbor. -/
theorem exists_isDominatingSet_card_eq_dominationNumber_hasExternalPrivateNeighbors {V : Type*}
    [Fintype V] (G : SimpleGraph V) (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber ∧
      G.HasExternalPrivateNeighbors (D : Set V) := by
  classical
  let M : Finset (Finset V) := G.dominatingSetsOfCard G.dominationNumber
  obtain ⟨S₀, hS₀_dom, hS₀_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hM_ne : M.Nonempty := ⟨S₀, (G.mem_dominatingSetsOfCard _ _).mpr ⟨hS₀_dom, hS₀_card⟩⟩
  let isoSub : Finset V → Finset V := fun S ↦ S.filter fun u ↦ ∀ d ∈ S, ¬ G.Adj u d
  obtain ⟨D, hD_mem, hD_min⟩ := Finset.exists_min_image M (fun S ↦ (isoSub S).card) hM_ne
  obtain ⟨hD_dom, hD_card⟩ := (G.mem_dominatingSetsOfCard _ _).mp hD_mem
  refine ⟨D, hD_dom, hD_card, ?_⟩
  by_contra hnot_epn
  rw [hasExternalPrivateNeighbors_iff] at hnot_epn
  push Not at hnot_epn
  obtain ⟨u, huD, hno_epn⟩ := hnot_epn
  have hstep1 : ∀ x : V, x ∉ D → ∃ d ∈ D.erase u, G.Adj x d := by
    intro x hx
    obtain ⟨d₁, hd₁D, hadj₁⟩ := hD_dom x hx
    by_cases hd₁u : d₁ = u
    · subst hd₁u
      have hnot_u := hno_epn x
      rw [isExternalPrivateNeighbor_iff_adj_unique] at hnot_u
      push Not at hnot_u
      obtain ⟨d₂, hd₂D, hadj₂, hd₂_ne⟩ := hnot_u huD hx hadj₁
      exact ⟨d₂, Finset.mem_erase.mpr ⟨hd₂_ne, hd₂D⟩, hadj₂⟩
    · exact ⟨d₁, Finset.mem_erase.mpr ⟨hd₁u, hd₁D⟩, hadj₁⟩
  have hiso_u : ∀ d ∈ D, ¬ G.Adj u d := by
    intro d hdD hadj_ud
    have hd_erase : d ∈ D.erase u := Finset.mem_erase.mpr ⟨hadj_ud.ne', hdD⟩
    have herase_dom : G.IsDominatingSet ((D.erase u : Finset V) : Set V) := by
      intro z hz
      rw [Finset.mem_coe] at hz
      by_cases hzu : z = u
      · exact ⟨d, Finset.mem_coe.mpr hd_erase, hzu ▸ hadj_ud⟩
      · have hzD : z ∉ D := fun hz_in ↦ hz (Finset.mem_erase.mpr ⟨hzu, hz_in⟩)
        obtain ⟨d', hd'_er, hadj'⟩ := hstep1 z hzD
        exact ⟨d', Finset.mem_coe.mpr hd'_er, hadj'⟩
    have hle := G.dominationNumber_le_of_isDominatingSet herase_dom
    have hcard_er : (D.erase u).card = D.card - 1 := Finset.card_erase_of_mem huD
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨u, huD⟩
    omega
  obtain ⟨v, huv⟩ := hno_iso u
  have hv_notD : v ∉ D := fun hvD ↦ hiso_u v hvD huv
  obtain ⟨u', hu'_er, hvu'⟩ := hstep1 v hv_notD
  let D' : Finset V := insert v (D.erase u)
  have hv_not_er : v ∉ D.erase u := fun hv_er ↦ hv_notD (Finset.mem_of_mem_erase hv_er)
  have hD'_card : D'.card = G.dominationNumber := by
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨u, huD⟩
    rw [Finset.card_insert_of_notMem hv_not_er, Finset.card_erase_of_mem huD]
    omega
  have hD'_dom : G.IsDominatingSet (D' : Set V) := by
    intro z hz
    rw [Finset.mem_coe] at hz
    by_cases hzu : z = u
    · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _), hzu ▸ huv⟩
    · have hz_not_er : z ∉ D.erase u := fun h ↦ hz (Finset.mem_insert_of_mem h)
      have hz_notD : z ∉ D := fun h ↦ hz_not_er (Finset.mem_erase.mpr ⟨hzu, h⟩)
      obtain ⟨d, hd_er, hadj_zd⟩ := hstep1 z hz_notD
      exact ⟨d, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hd_er), hadj_zd⟩
  have hD'_mem : D' ∈ M := (G.mem_dominatingSetsOfCard _ _).mpr ⟨hD'_dom, hD'_card⟩
  have hsub : isoSub D' ⊆ (isoSub D).erase u := by
    intro z hz
    obtain ⟨hzD', hz_iso'⟩ := Finset.mem_filter.mp hz
    have hzv : z ≠ v := by
      rintro rfl
      exact hz_iso' u' (Finset.mem_insert_of_mem hu'_er) hvu'
    have hz_er : z ∈ D.erase u := (Finset.mem_insert.mp hzD').resolve_left hzv
    obtain ⟨hzu, hzD⟩ := Finset.mem_erase.mp hz_er
    refine Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨hzD, fun d hdD hadj_zd ↦ ?_⟩⟩
    by_cases hdu : d = u
    · exact hiso_u z hzD (hdu ▸ hadj_zd.symm)
    · exact hz_iso' d (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdu, hdD⟩)) hadj_zd
  have hu_iso : u ∈ isoSub D := Finset.mem_filter.mpr ⟨huD, hiso_u⟩
  have hlt : (isoSub D').card < (isoSub D).card :=
    (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hu_iso)
  exact Nat.not_lt_of_ge (hD_min D' hD'_mem) hlt

/-- `Set.ncard` formulation of the Bollobás–Cockayne theorem on a `Fintype` vertex type. -/
theorem exists_set_isDominatingSet_ncard_eq_hasExternalPrivateNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ D : Set V, G.IsDominatingSet D ∧ D.ncard = G.dominationNumber ∧
      G.HasExternalPrivateNeighbors D := by
  obtain ⟨D, hdom, hcard, hepn⟩ :=
    G.exists_isDominatingSet_card_eq_dominationNumber_hasExternalPrivateNeighbors hno_iso
  exact ⟨(D : Set V), hdom, (Set.ncard_coe_finset D).trans hcard, hepn⟩

/-- `[Finite V]` formulation of the Bollobás–Cockayne theorem: every finite simple graph without
isolated vertices admits a `Set.ncard`-minimum dominating set with external private neighbors. -/
theorem exists_isDominatingSet_min_ncard_hasExternalPrivateNeighbors {V : Type*} [Finite V]
    (G : SimpleGraph V) (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ D : Set V, G.IsDominatingSet D ∧ (∀ S : Set V, G.IsDominatingSet S → D.ncard ≤ S.ncard) ∧
      G.HasExternalPrivateNeighbors D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hdom, hcard, hepn⟩ :=
    G.exists_isDominatingSet_card_eq_dominationNumber_hasExternalPrivateNeighbors hno_iso
  refine ⟨(D : Set V), hdom, fun S hS ↦ ?_, hepn⟩
  rw [Set.ncard_coe_finset, hcard, Set.ncard_eq_toFinset_card']
  exact G.dominationNumber_le_of_isDominatingSet (by simpa using hS)

/-- Explicit private-neighbor map form of the Bollobás–Cockayne theorem: there exist a minimum
dominating `Finset` `D` and an assignment `q : V → V` injective on `D` sending each `u ∈ D` to an
external private neighbor `q u ∉ D` with `G.neighborSet (q u) ∩ D = {u}`. -/
theorem exists_minDominatingSet_privateNeighbor_map {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ (D : Finset V) (q : V → V),
      G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber ∧
        (∀ u ∈ D, q u ∉ D ∧ G.neighborSet (q u) ∩ (D : Set V) = {u}) ∧
        Set.InjOn q (D : Set V) := by
  classical
  obtain ⟨D, hdom, hcard, hepn⟩ :=
    G.exists_isDominatingSet_card_eq_dominationNumber_hasExternalPrivateNeighbors hno_iso
  let q : V → V := fun u ↦ if hu : u ∈ D then Classical.choose (hepn u hu) else u
  have hq_epn : ∀ {u : V}, u ∈ D → G.IsExternalPrivateNeighbor (D : Set V) u (q u) := by
    intro u hu
    have hdef : q u = Classical.choose (hepn u hu) := by simp [q, hu]
    exact hdef ▸ Classical.choose_spec (hepn u hu)
  refine ⟨D, q, hdom, hcard, fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_⟩
  · have h := hq_epn hu
    exact ⟨h.notMem_right, h.neighborSet_inter_eq⟩
  · have h₁ : G.IsExternalPrivateNeighbor (D : Set V) u₁ (q u₂) := heq ▸ hq_epn hu₁
    exact h₁.eq_of_right_eq (hq_epn hu₂)

/-- **Ore's theorem** (1962): every finite simple graph without isolated vertices has domination
number at most half its number of vertices (`2 * G.dominationNumber ≤ Fintype.card V`). -/
private theorem two_mul_dominationNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * G.dominationNumber ≤ Fintype.card V := by
  obtain ⟨D, _, hcard, hepn⟩ :=
    G.exists_isDominatingSet_card_eq_dominationNumber_hasExternalPrivateNeighbors hno_iso
  exact hcard ▸ hepn.two_mul_card_le

end BollobasCockayne

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- On the four-vertex path `P₄` (`pathGraph 4`), the domination number is `2` (achieving equality
`2 * 2 = 4` in Ore's bound). -/
private theorem dominationNumber_pathGraph_four : (pathGraph 4).dominationNumber = 2 := by
  have hdom : (pathGraph 4).IsDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hle : (pathGraph 4).dominationNumber ≤ 2 :=
    ((pathGraph 4).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  have hno_lt :
      ∀ S : Finset (Fin 4), S.card < 2 → ¬ (pathGraph 4).IsDominatingSet (S : Set (Fin 4)) := by
    decide
  obtain ⟨S, hS, hcard⟩ := (pathGraph 4).exists_isDominatingSet_card_eq_dominationNumber
  have hge : 2 ≤ (pathGraph 4).dominationNumber :=
    Nat.not_lt.mp fun hlt ↦ hno_lt S (hcard ▸ hlt) hS
  exact le_antisymm hle hge

/-- Negative minimum-dominating witness on `P₄` (`pathGraph 4`): `{0, 2}` is a minimum dominating
set (`card = 2 = γ(P₄)`). -/
theorem isDominatingSet_pair_zero_two_pathGraph_four :
    (pathGraph 4).IsDominatingSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ({0, 2} : Finset (Fin 4)).card = (pathGraph 4).dominationNumber := by
  rw [dominationNumber_pathGraph_four]
  decide

/-- Although `{0, 2}` is a minimum dominating set of the isolate-free graph `P₄`, it does **not**
have external private neighbors (vertex `0` only sees `1`, which also sees `2`). -/
theorem not_hasExternalPrivateNeighbors_pair_zero_two_pathGraph_four :
    ¬ (pathGraph 4).HasExternalPrivateNeighbors (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [hasExternalPrivateNeighbors_finset_iff]
  decide

/-- Positive minimum-dominating witness on `P₄` (`pathGraph 4`): `{1, 2}` is a minimum dominating
set (`card = 2 = γ(P₄)`). -/
theorem isDominatingSet_pair_one_two_pathGraph_four :
    (pathGraph 4).IsDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ({1, 2} : Finset (Fin 4)).card = (pathGraph 4).dominationNumber := by
  rw [dominationNumber_pathGraph_four]
  decide

/-- Positive witness for the Bollobás–Cockayne theorem on `P₄`: `{1, 2}` satisfies
`HasExternalPrivateNeighbors` (with external private neighbors `0` for `1` and `3` for `2`). -/
theorem hasExternalPrivateNeighbors_pair_one_two_pathGraph_four :
    (pathGraph 4).HasExternalPrivateNeighbors (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [hasExternalPrivateNeighbors_finset_iff]
  decide

/-- Isolated-vertex sharpness witness: the single-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)`
has domination number `1` (violating Ore's bound `2 * 1 ≤ 1` when isolates are permitted). -/
theorem dominationNumber_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).dominationNumber = 1 :=
  le_antisymm ((⊥ : SimpleGraph (Fin 1)).dominationNumber_le_card.trans_eq (by simp))
    (⊥ : SimpleGraph (Fin 1)).one_le_dominationNumber_of_nonempty

/-- Isolated-vertex sharpness witness: on `⊥ : SimpleGraph (Fin 1)`, no dominating set satisfies
`HasExternalPrivateNeighbors`, showing the necessity of `∀ v, ∃ w, G.Adj v w` in the
Bollobás–Cockayne theorem. -/
theorem not_exists_isDominatingSet_hasExternalPrivateNeighbors_bot_fin_one :
    ¬ ∃ D : Set (Fin 1), (⊥ : SimpleGraph (Fin 1)).IsDominatingSet D ∧
      (⊥ : SimpleGraph (Fin 1)).HasExternalPrivateNeighbors D := by
  rintro ⟨D, hdom, hepn⟩
  rw [hasExternalPrivateNeighbors_bot_iff] at hepn
  subst hepn
  rw [isDominatingSet_empty_iff] at hdom
  exact hdom.false 0

end Witnesses

end SimpleGraph
