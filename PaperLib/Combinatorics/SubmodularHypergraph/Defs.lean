/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Data.Finset.BooleanAlgebra
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Submodular Hypergraphs, Cut Conductance, and Multi-Way Cheeger Constants

This module defines vertex-weighted submodular hypergraphs `SubmodularHypergraph V` on finite
vertex sets and develops their degree, volume, cut-boundary, conductance, and multi-way Cheeger
invariants:

1. **Submodular hypergraph carrier and constructors**: `SubmodularHypergraph`, normalized symmetric
   submodular hyperedge cut weights, hyperedge cardinality lower bound (`two_le_card_of_mem_edges`),
   bridge to `Hypergraph V` (`toHypergraph`), homogeneity predicate (`IsHomogeneous`), and
   canonical constructors from homogeneous hypergraphs (`ofHomogeneous`) and weighted simple graphs
   (`ofSimpleGraph`).
2. **Degrees, volumes, cut boundaries, and multi-way Cheeger constants**: `degree`, `maxDegRatio`,
   `maxEdgeCard`, `vol`, `boundary`, `cutVol` (with symmetric submodularity and boundary-restricted
   sum formula), `expansion`, `conductance`, `kWayPartitions`, `maxBlockConductance`, and
   `cheegerConstant` (with finite attainment and `k = 1, 2` specializations).

## Main declarations

* `SubmodularHypergraph`, `SubmodularHypergraph.toHypergraph`, `SubmodularHypergraph.IsHomogeneous`,
  `SubmodularHypergraph.homogeneousEdgeCut`, `SubmodularHypergraph.ofHomogeneous`,
  `SubmodularHypergraph.ofSimpleGraph`.
* `SubmodularHypergraph.degree`, `SubmodularHypergraph.maxDegRatio`,
  `SubmodularHypergraph.maxEdgeCard`, `SubmodularHypergraph.vol`, `SubmodularHypergraph.boundary`,
  `SubmodularHypergraph.cutVol`, `SubmodularHypergraph.expansion`,
  `SubmodularHypergraph.conductance`, `SubmodularHypergraph.kWayPartitions`,
  `SubmodularHypergraph.maxBlockConductance`, `SubmodularHypergraph.cheegerConstant`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset

/-! ### Submodular hypergraph carrier and normalized cut properties -/

/-- A finite vertex-weighted *submodular hypergraph* `G = (V, E, μ, ϑ, w)` on vertex type `V`:
each active hyperedge `e ∈ edges` carries a positive normalization scale `ϑ_e = edgeScale e > 0`
and a `[0, 1]`-valued symmetric submodular cut function `w_e = edgeCut e` satisfying `w_e ∅ = 0`,
`w_e (S ∩ e) = w_e S`, and `max_{S ⊆ e} w_e S = 1`, while each vertex `v : V` carries a strictly
positive weight `μ v > 0`. -/
structure SubmodularHypergraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Active hyperedge collection `E ⊆ P(V)`. -/
  edges : Finset (Finset V)
  /-- Positive vertex weight function `μ : V → ℝ`. -/
  mu : V → ℝ
  /-- Strict positivity `0 < μ v` at every vertex `v : V`. -/
  mu_pos : ∀ v : V, 0 < mu v
  /-- Normalization scale `ϑ_e` for each subset `e : Finset V`. -/
  edgeScale : Finset V → ℝ
  /-- Strict positivity `0 < ϑ_e` on active hyperedges `e ∈ edges`. -/
  edgeScale_pos : ∀ e ∈ edges, 0 < edgeScale e
  /-- Vanishing scale outside `edges`. -/
  edgeScale_eq_zero : ∀ e ∉ edges, edgeScale e = 0
  /-- Normalized hyperedge cut function `w_e : Finset V → ℝ`. -/
  edgeCut : Finset V → Finset V → ℝ
  /-- Empty-set normalization `w_e ∅ = 0`. -/
  edgeCut_empty : ∀ e : Finset V, edgeCut e ∅ = 0
  /-- Support locality `w_e (S ∩ e) = w_e S`. -/
  edgeCut_inter : ∀ e S : Finset V, edgeCut e (S ∩ e) = edgeCut e S
  /-- Complement symmetry and submodularity of `w_e` on every active hyperedge `e ∈ edges`. -/
  edgeCut_symmSubmodular : ∀ e ∈ edges, TauCeti.IsSymmSubmodular (edgeCut e)
  /-- Pointwise nonnegativity `0 ≤ w_e S`. -/
  edgeCut_nonneg : ∀ e S : Finset V, 0 ≤ edgeCut e S
  /-- Unit normalization bound `w_e S ≤ 1`. -/
  edgeCut_le_one : ∀ e S : Finset V, edgeCut e S ≤ 1
  /-- Attainment of unit maximum `w_e S = 1` on every active hyperedge `e ∈ edges`. -/
  exists_edgeCut_eq_one : ∀ e ∈ edges, ∃ S ⊆ e, edgeCut e S = 1
  /-- Vanishing cut weight outside `edges`. -/
  edgeCut_eq_zero : ∀ e ∉ edges, ∀ S : Finset V, edgeCut e S = 0

namespace SubmodularHypergraph

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Every vertex weight `G.mu v` is nonnegative. -/
theorem mu_nonneg (v : V) : 0 ≤ G.mu v := (G.mu_pos v).le

/-- Every hyperedge scale `G.edgeScale e` is nonnegative. -/
theorem edgeScale_nonneg (e : Finset V) : 0 ≤ G.edgeScale e := by
  by_cases he : e ∈ G.edges
  · exact (G.edgeScale_pos e he).le
  · rw [G.edgeScale_eq_zero e he]

/-- For every subset `e : Finset V` (active or inactive), `G.edgeCut e` is symmetric submodular. -/
theorem isSymmSubmodular_edgeCut (e : Finset V) : TauCeti.IsSymmSubmodular (G.edgeCut e) := by
  by_cases he : e ∈ G.edges
  · exact G.edgeCut_symmSubmodular e he
  · refine ⟨fun S ↦ by simp [G.edgeCut_eq_zero e he],
      (TauCeti.isSubmodular_def _).mpr fun A B ↦ by simp [G.edgeCut_eq_zero e he]⟩

/-- For every `e : Finset V`, `G.edgeCut e` is submodular on `Finset V`. -/
theorem isSubmodular_edgeCut (e : Finset V) : TauCeti.IsSubmodular (G.edgeCut e) :=
  (G.isSymmSubmodular_edgeCut e).submodular

/-- Complement symmetry `G.edgeCut e Sᶜ = G.edgeCut e S` holds for all `e, S : Finset V`. -/
@[simp]
theorem edgeCut_compl (e S : Finset V) : G.edgeCut e Sᶜ = G.edgeCut e S :=
  (G.isSymmSubmodular_edgeCut e).symm S

/-- Full-ground-set normalization `G.edgeCut e Finset.univ = 0`. -/
@[simp]
theorem edgeCut_univ (e : Finset V) : G.edgeCut e Finset.univ = 0 := by
  rw [← Finset.compl_empty, G.edgeCut_compl, G.edgeCut_empty]

/-- Self-cut vanishing `G.edgeCut e e = 0`. -/
@[simp]
theorem edgeCut_self (e : Finset V) : G.edgeCut e e = 0 :=
  calc G.edgeCut e e
    _ = G.edgeCut e (Finset.univ ∩ e) := by rw [Finset.univ_inter]
    _ = G.edgeCut e Finset.univ := G.edgeCut_inter e Finset.univ
    _ = 0 := G.edgeCut_univ e

/-- Relative complement symmetry `G.edgeCut e (e \ S) = G.edgeCut e S`. -/
theorem edgeCut_sdiff_self (e S : Finset V) : G.edgeCut e (e \ S) = G.edgeCut e S := by
  have h : e \ S = Sᶜ ∩ e := by ext x; simp [and_comm]
  rw [h, G.edgeCut_inter, G.edgeCut_compl]

/-- If `S` and `e` are disjoint, then `G.edgeCut e S = 0`. -/
theorem edgeCut_eq_zero_of_disjoint {e S : Finset V} (h : Disjoint S e) :
    G.edgeCut e S = 0 := by
  rw [← G.edgeCut_inter, Finset.disjoint_iff_inter_eq_empty.mp h, G.edgeCut_empty]

/-- If `e ⊆ S`, then `G.edgeCut e S = 0`. -/
theorem edgeCut_eq_zero_of_subset {e S : Finset V} (h : e ⊆ S) : G.edgeCut e S = 0 := by
  rw [← G.edgeCut_inter, Finset.inter_eq_right.mpr h, G.edgeCut_self]

/-- Every active hyperedge `e ∈ G.edges` contains at least two distinct vertices. -/
theorem two_le_card_of_mem_edges {e : Finset V} (he : e ∈ G.edges) : 2 ≤ e.card := by
  obtain ⟨S, hSe, hS1⟩ := G.exists_edgeCut_eq_one e he
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; have := G.edgeCut_empty e; linarith
  have hSdiff : (e \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have heS : e ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hSe_eq : S = e := Finset.Subset.antisymm hSe heS
    rw [hSe_eq, G.edgeCut_self] at hS1; norm_num at hS1
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨v, hv⟩ := hSdiff
  have huv : u ≠ v := by rintro rfl; exact (Finset.mem_sdiff.mp hv).2 hu
  exact Finset.one_lt_card.mpr ⟨u, hSe hu, v, (Finset.mem_sdiff.mp hv).1, huv⟩

/-- Every active hyperedge `e ∈ G.edges` is nonempty. -/
theorem nonempty_of_mem_edges {e : Finset V} (he : e ∈ G.edges) : e.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two (G.two_le_card_of_mem_edges he))

/-- Subadditivity of `G.edgeCut e` on arbitrary finite unions: `w_e (A ∪ B) ≤ w_e A + w_e B`. -/
theorem edgeCut_union_le_add (e A B : Finset V) :
    G.edgeCut e (A ∪ B) ≤ G.edgeCut e A + G.edgeCut e B := by
  have hsub := (G.isSubmodular_edgeCut e).apply A B
  have hnn : 0 ≤ G.edgeCut e (A ∩ B) := G.edgeCut_nonneg e (A ∩ B)
  change G.edgeCut e (A ∪ B) + G.edgeCut e (A ∩ B) ≤ G.edgeCut e A + G.edgeCut e B at hsub
  linarith

/-- If a singleton `{v}` has `G.edgeCut e {v} = 0`, then `v` does not affect `G.edgeCut e`. -/
theorem edgeCut_insert_eq_of_singleton_zero {e S : Finset V} {v : V}
    (hv0 : G.edgeCut e {v} = 0) : G.edgeCut e (insert v S) = G.edgeCut e S := by
  have hle1 : G.edgeCut e (insert v S) ≤ G.edgeCut e S := by
    simpa [hv0] using G.edgeCut_union_le_add e {v} S
  have hle2 : G.edgeCut e S ≤ G.edgeCut e (insert v S) := by
    have h := G.edgeCut_union_le_add e {v} (insert v S)ᶜ
    rw [G.edgeCut_compl e (insert v S), hv0, zero_add] at h
    have hu : {v} ∪ (insert v S)ᶜ = (S \ {v})ᶜ := by
      ext x; by_cases hx : x = v <;> simp [hx]
    rw [hu, G.edgeCut_compl] at h
    by_cases hvS : v ∈ S
    · have hS : S = {v} ∪ (S \ {v}) := by ext x; by_cases hx : x = v <;> simp [hx, hvS]
      have h3 := G.edgeCut_union_le_add e {v} (S \ {v})
      rw [← hS, hv0, zero_add] at h3
      exact h3.trans h
    · simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hvS] using h
  exact le_antisymm hle1 hle2

/-- The underlying set-based `Hypergraph V` with vertex set `Set.univ` and active hyperedges. -/
def toHypergraph : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s | ∃ e ∈ G.edges, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional formula for `SubmodularHypergraph.toHypergraph`. -/
theorem toHypergraph_def :
    G.toHypergraph =
      ⟨Set.univ, {s | ∃ e ∈ G.edges, (e : Set V) = s}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

/-- A submodular hypergraph is *homogeneous* if every nontrivial cut of every active hyperedge
has unit normalized cut weight `w_e S = 1`. -/
def IsHomogeneous : Prop :=
  ∀ e ∈ G.edges, ∀ S : Finset V, (S ∩ e).Nonempty → (e \ S).Nonempty → G.edgeCut e S = 1

/-- Definitional formula for `SubmodularHypergraph.IsHomogeneous`. -/
theorem isHomogeneous_def :
    G.IsHomogeneous =
      (∀ e ∈ G.edges, ∀ S : Finset V, (S ∩ e).Nonempty → (e \ S).Nonempty →
        G.edgeCut e S = 1) := rfl

end Basic

/-! ### Canonical homogeneous and simple-graph constructors -/

section Constructors

/-- Normalized `{0, 1}` homogeneous hyperedge cut indicator on `e : Finset V`. -/
def homogeneousEdgeCut {V : Type*} [DecidableEq V] (e S : Finset V) : ℝ :=
  if (S ∩ e).Nonempty ∧ (e \ S).Nonempty then 1 else 0

/-- Definitional formula for `SubmodularHypergraph.homogeneousEdgeCut`. -/
theorem homogeneousEdgeCut_def {V : Type*} [DecidableEq V] (e S : Finset V) :
    homogeneousEdgeCut e S = if (S ∩ e).Nonempty ∧ (e \ S).Nonempty then 1 else 0 := rfl

private theorem homogeneousEdgeCut_le_of_not_left {V : Type*} [DecidableEq V]
    {e A B : Finset V} (hA : ¬ ((A ∩ e).Nonempty ∧ (e \ A).Nonempty)) :
    homogeneousEdgeCut e (A ∪ B) + homogeneousEdgeCut e (A ∩ B) ≤
      homogeneousEdgeCut e B := by
  rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hA
  rcases hA with hA0 | hA1
  · have hu1 : (A ∪ B) ∩ e = B ∩ e := by
      rw [Finset.union_inter_distrib_right, hA0, Finset.empty_union]
    have hu2 : e \ (A ∪ B) = e \ B := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 ∘ Or.inr⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      rintro (hxA | hxB)
      · exact Finset.notMem_empty x (hA0 ▸ Finset.mem_inter.mpr ⟨hxA, h1⟩)
      · exact h2 hxB
    have hi0 : (A ∩ B) ∩ e = ∅ := Finset.subset_empty.mp <| hA0 ▸ fun x hx ↦ by
      simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
    rw [homogeneousEdgeCut_def, homogeneousEdgeCut_def, homogeneousEdgeCut_def, hu1, hu2, hi0]
    simp
  · have heA : e ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hA1
    have hu : ¬ (e \ (A ∪ B)).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
      exact heA.trans Finset.subset_union_left
    have hi1 : (A ∩ B) ∩ e = B ∩ e := by
      ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨_, hB⟩, he⟩ ↦ ⟨hB, he⟩, fun ⟨hB, he⟩ ↦ ⟨⟨heA he, hB⟩, he⟩⟩
    have hi2 : e \ (A ∩ B) = e \ B := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun hB ↦ h ⟨heA he, hB⟩⟩, fun ⟨he, hB⟩ ↦ ⟨he, fun h ↦ hB h.2⟩⟩
    rw [homogeneousEdgeCut_def, homogeneousEdgeCut_def, homogeneousEdgeCut_def, hi1, hi2]
    simp [hu]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `homogeneousEdgeCut e` is symmetric and submodular for every `e : Finset V`. -/
theorem isSymmSubmodular_homogeneousEdgeCut (e : Finset V) :
    TauCeti.IsSymmSubmodular (homogeneousEdgeCut e) := by
  refine ⟨fun S ↦ ?_, (TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_⟩
  · rw [homogeneousEdgeCut_def, homogeneousEdgeCut_def]
    have h1 : Sᶜ ∩ e = e \ S := by ext x; simp [and_comm]
    have h2 : e \ Sᶜ = S ∩ e := by ext x; simp [and_comm]
    simp only [h1, h2, and_comm]
  · by_cases hA : (A ∩ e).Nonempty ∧ (e \ A).Nonempty
    · by_cases hB : (B ∩ e).Nonempty ∧ (e \ B).Nonempty
      · have hA1 : homogeneousEdgeCut e A = 1 := by simp [homogeneousEdgeCut_def, hA]
        have hB1 : homogeneousEdgeCut e B = 1 := by simp [homogeneousEdgeCut_def, hB]
        have hle1 : homogeneousEdgeCut e (A ∪ B) ≤ 1 := by
          rw [homogeneousEdgeCut_def]; split_ifs <;> norm_num
        have hle2 : homogeneousEdgeCut e (A ∩ B) ≤ 1 := by
          rw [homogeneousEdgeCut_def]; split_ifs <;> norm_num
        linarith
      · have hle := homogeneousEdgeCut_le_of_not_left (e := e) (A := B) (B := A) hB
        rw [Finset.union_comm, Finset.inter_comm] at hle
        have h0 : homogeneousEdgeCut e B = 0 := by simp [homogeneousEdgeCut_def, hB]
        linarith
    · have hle := homogeneousEdgeCut_le_of_not_left (e := e) (A := A) (B := B) hA
      have h0 : homogeneousEdgeCut e A = 0 := by simp [homogeneousEdgeCut_def, hA]
      linarith

/-- Canonical constructor of a homogeneous `SubmodularHypergraph V` from a hyperedge family
`edges` whose members have size at least `2`, positive vertex weights `mu`, and positive hyperedge
weights `w`. -/
def ofHomogeneous (edges : Finset (Finset V)) (hcard : ∀ e ∈ edges, 2 ≤ e.card)
    (mu : V → ℝ) (hmu : ∀ v, 0 < mu v) (w : Finset V → ℝ) (hw : ∀ e ∈ edges, 0 < w e) :
    SubmodularHypergraph V where
  edges := edges
  mu := mu
  mu_pos := hmu
  edgeScale := fun e ↦ if e ∈ edges then w e else 0
  edgeScale_pos := fun e he ↦ by simp [he, hw e he]
  edgeScale_eq_zero := fun e he ↦ by simp [he]
  edgeCut := fun e S ↦ if e ∈ edges then homogeneousEdgeCut e S else 0
  edgeCut_empty := fun e ↦ by simp [homogeneousEdgeCut_def]
  edgeCut_inter := fun e S ↦ by
    by_cases he : e ∈ edges
    · have h1 : (S ∩ e) ∩ e = S ∩ e := by ext x; simp
      have h2 : e \ (S ∩ e) = e \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun hS ↦ hn ⟨hS, h⟩⟩, fun ⟨h, hn⟩ ↦ ⟨h, fun hs ↦ hn hs.1⟩⟩
      simp only [he, ↓reduceIte, homogeneousEdgeCut_def, h1, h2]
    · simp [he]
  edgeCut_symmSubmodular := fun e he ↦ by
    have hfun : (fun S ↦ if e ∈ edges then homogeneousEdgeCut e S else 0) = homogeneousEdgeCut e :=
      funext fun S ↦ by simp [he]
    rw [hfun]; exact isSymmSubmodular_homogeneousEdgeCut e
  edgeCut_nonneg := fun e S ↦ by
    by_cases he : e ∈ edges <;> simp only [he, ↓reduceIte, le_refl]
    rw [homogeneousEdgeCut_def]; split_ifs <;> norm_num
  edgeCut_le_one := fun e S ↦ by
    by_cases he : e ∈ edges <;> simp only [he, ↓reduceIte, zero_le_one]
    rw [homogeneousEdgeCut_def]; split_ifs <;> norm_num
  exists_edgeCut_eq_one := fun e he ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hcard e he)
    refine ⟨{u}, Finset.singleton_subset_iff.mpr hu, ?_⟩
    have h1 : ({u} ∩ e).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hu⟩⟩
    have h2 : (e \ {u}).Nonempty :=
      ⟨v, Finset.mem_sdiff.mpr ⟨hv, Finset.notMem_singleton.mpr huv.symm⟩⟩
    simp [he, homogeneousEdgeCut_def, h1, h2]
  edgeCut_eq_zero := fun e he _ ↦ by simp [he]

/-- Every hypergraph constructed via `ofHomogeneous` satisfies `IsHomogeneous`. -/
theorem isHomogeneous_ofHomogeneous (edges : Finset (Finset V))
    (hcard : ∀ e ∈ edges, 2 ≤ e.card) (mu : V → ℝ) (hmu : ∀ v, 0 < mu v)
    (w : Finset V → ℝ) (hw : ∀ e ∈ edges, 0 < w e) :
    (ofHomogeneous edges hcard mu hmu w hw).IsHomogeneous := by
  rw [isHomogeneous_def]
  intro e he S h1 h2
  change e ∈ edges at he
  simp [ofHomogeneous, he, homogeneousEdgeCut_def, h1, h2]

/-- Canonical constructor viewing a simple graph `H : SimpleGraph V` with positive vertex weights
`mu` and positive edge weights `w : Finset V → ℝ` on `2`-cliques as a homogeneous `2`-uniform
submodular hypergraph. -/
def ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (mu : V → ℝ) (hmu : ∀ v, 0 < mu v)
    (w : Finset V → ℝ) (hw : ∀ e ∈ H.cliqueFinset 2, 0 < w e) : SubmodularHypergraph V :=
  ofHomogeneous (H.cliqueFinset 2)
    (fun _ he ↦ ((H.mem_cliqueFinset_iff.mp he).2).symm.le) mu hmu w hw

/-- Definitional formula for `SubmodularHypergraph.ofSimpleGraph`. -/
theorem ofSimpleGraph_def (H : SimpleGraph V) [DecidableRel H.Adj] (mu : V → ℝ)
    (hmu : ∀ v, 0 < mu v) (w : Finset V → ℝ) (hw : ∀ e ∈ H.cliqueFinset 2, 0 < w e) :
    ofSimpleGraph H mu hmu w hw =
      ofHomogeneous (H.cliqueFinset 2)
        (fun _ he ↦ ((H.mem_cliqueFinset_iff.mp he).2).symm.le) mu hmu w hw := rfl

/-- Every hypergraph constructed via `ofSimpleGraph` satisfies `IsHomogeneous`. -/
theorem isHomogeneous_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (mu : V → ℝ)
    (hmu : ∀ v, 0 < mu v) (w : Finset V → ℝ) (hw : ∀ e ∈ H.cliqueFinset 2, 0 < w e) :
    (ofSimpleGraph H mu hmu w hw).IsHomogeneous :=
  isHomogeneous_ofHomogeneous _ _ _ _ _ _

end Constructors

/-! ### Degrees, volumes, cut boundaries, conductance, and $k$-way Cheeger constants -/

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Weighted hyperedge degree `d_v = ∑_{e ∈ E : v ∈ e} ϑ_e` of a vertex `v : V`. -/
def degree (v : V) : ℝ := ∑ e ∈ G.edges with v ∈ e, G.edgeScale e

/-- Definitional formula for `SubmodularHypergraph.degree`. -/
theorem degree_def (v : V) : G.degree v = ∑ e ∈ G.edges with v ∈ e, G.edgeScale e := rfl

/-- Every vertex degree is nonnegative. -/
theorem degree_nonneg (v : V) : 0 ≤ G.degree v :=
  Finset.sum_nonneg fun e _ ↦ G.edgeScale_nonneg e

/-- Maximum degree-to-vertex-weight ratio `τ = sup_{v ∈ V} (d_v / μ_v)` (`0` on empty types). -/
def maxDegRatio : ℝ := sSup (Set.range fun v : V ↦ G.degree v / G.mu v)

/-- Definitional formula for `SubmodularHypergraph.maxDegRatio`. -/
theorem maxDegRatio_def : G.maxDegRatio = sSup (Set.range fun v : V ↦ G.degree v / G.mu v) := rfl

/-- Pointwise bound `d_v / μ_v ≤ τ` for every vertex `v : V`. -/
theorem div_mu_le_maxDegRatio (v : V) : G.degree v / G.mu v ≤ G.maxDegRatio :=
  le_csSup (Set.finite_range _).bddAbove ⟨v, rfl⟩

/-- Nonnegativity `0 ≤ τ` of `G.maxDegRatio`. -/
theorem maxDegRatio_nonneg : 0 ≤ G.maxDegRatio := by
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    exact (div_nonneg (G.degree_nonneg v) (G.mu_nonneg v)).trans (G.div_mu_le_maxDegRatio v)
  · have hemp : (Set.range fun v : V ↦ G.degree v / G.mu v) = ∅ := by
      ext x; simp [not_nonempty_iff.mp hV]
    rw [maxDegRatio_def, hemp, Real.sSup_empty]

/-- Pointwise bound `d_v ≤ τ * μ_v` for every vertex `v : V`. -/
theorem degree_le_maxDegRatio_mul_mu (v : V) : G.degree v ≤ G.maxDegRatio * G.mu v :=
  (div_le_iff₀ (G.mu_pos v)).mp (G.div_mu_le_maxDegRatio v)

/-- Maximum hyperedge cardinality `ζ(E) = max_{e ∈ E} |e|` (`0` when `G.edges = ∅`). -/
def maxEdgeCard : ℕ := G.edges.sup Finset.card

/-- Definitional formula for `SubmodularHypergraph.maxEdgeCard`. -/
theorem maxEdgeCard_def : G.maxEdgeCard = G.edges.sup Finset.card := rfl

/-- Every active hyperedge `e ∈ G.edges` satisfies `e.card ≤ G.maxEdgeCard`. -/
theorem card_le_maxEdgeCard {e : Finset V} (he : e ∈ G.edges) : e.card ≤ G.maxEdgeCard :=
  Finset.le_sup (f := Finset.card) he

/-- Vertex volume `vol(S) = ∑_{v ∈ S} μ_v` of a vertex subset `S : Finset V`. -/
def vol (S : Finset V) : ℝ := ∑ v ∈ S, G.mu v

/-- Definitional formula for `SubmodularHypergraph.vol`. -/
theorem vol_def (S : Finset V) : G.vol S = ∑ v ∈ S, G.mu v := rfl

/-- Volume of the empty set is `0`. -/
@[simp]
theorem vol_empty : G.vol ∅ = 0 := Finset.sum_empty

/-- Volume of any subset `S : Finset V` is nonnegative. -/
theorem vol_nonneg (S : Finset V) : 0 ≤ G.vol S :=
  Finset.sum_nonneg fun v _ ↦ G.mu_nonneg v

/-- Volume of any nonempty subset `S : Finset V` is strictly positive. -/
theorem vol_pos_of_nonempty {S : Finset V} (hS : S.Nonempty) : 0 < G.vol S :=
  Finset.sum_pos (fun v _ ↦ G.mu_pos v) hS

/-- Monotonicity of vertex volume with respect to inclusion. -/
theorem vol_mono {S T : Finset V} (hST : S ⊆ T) : G.vol S ≤ G.vol T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ ↦ G.mu_nonneg v

/-- Additivity of vertex volume over disjoint subsets. -/
theorem vol_union_disjoint {S T : Finset V} (hST : Disjoint S T) :
    G.vol (S ∪ T) = G.vol S + G.vol T :=
  Finset.sum_union hST

/-- Complement identity `vol(S) + vol(Sᶜ) = vol(univ)`. -/
theorem vol_add_vol_compl (S : Finset V) : G.vol S + G.vol Sᶜ = G.vol Finset.univ :=
  Finset.sum_add_sum_compl S G.mu

/-- Cut boundary `∂S = {e ∈ E | e ∩ S ≠ ∅ ∧ e ∩ Sᶜ ≠ ∅}` of a vertex subset `S : Finset V`. -/
def boundary (S : Finset V) : Finset (Finset V) :=
  {e ∈ G.edges | (e ∩ S).Nonempty ∧ (e ∩ Sᶜ).Nonempty}

/-- Definitional formula for `SubmodularHypergraph.boundary`. -/
theorem boundary_def (S : Finset V) :
    G.boundary S = {e ∈ G.edges | (e ∩ S).Nonempty ∧ (e ∩ Sᶜ).Nonempty} := rfl

/-- Boundary volume `vol(∂S) = ∑_{e ∈ E} ϑ_e w_e(S)` of a cut `S : Finset V`. -/
def cutVol (S : Finset V) : ℝ := ∑ e ∈ G.edges, G.edgeScale e * G.edgeCut e S

/-- Definitional formula for `SubmodularHypergraph.cutVol`. -/
theorem cutVol_def (S : Finset V) :
    G.cutVol S = ∑ e ∈ G.edges, G.edgeScale e * G.edgeCut e S := rfl

/-- Equivalence between summing over `G.boundary S` and summing over all `G.edges`. -/
theorem cutVol_eq_sum_boundary (S : Finset V) :
    G.cutVol S = ∑ e ∈ G.boundary S, G.edgeScale e * G.edgeCut e S := by
  rw [cutVol_def, boundary_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty,
      Finset.not_nonempty_iff_eq_empty] at h
    rcases h with h1 | h2
    · have hd : Disjoint S e := Finset.disjoint_iff_inter_eq_empty.mpr (by rwa [Finset.inter_comm])
      rw [G.edgeCut_eq_zero_of_disjoint hd, mul_zero]
    · have hsub : e ⊆ S := by
        intro x hx; by_contra hxS
        exact Finset.notMem_empty x (h2 ▸ Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr hxS⟩)
      rw [G.edgeCut_eq_zero_of_subset hsub, mul_zero]

/-- Cut volume of `∅` is `0`. -/
@[simp]
theorem cutVol_empty : G.cutVol ∅ = 0 := by simp [cutVol_def, G.edgeCut_empty]

/-- Cut volume of `Finset.univ` is `0`. -/
@[simp]
theorem cutVol_univ : G.cutVol Finset.univ = 0 := by simp [cutVol_def]

/-- Cut volume is complement-symmetric: `vol(∂Sᶜ) = vol(∂S)`. -/
@[simp]
theorem cutVol_compl (S : Finset V) : G.cutVol Sᶜ = G.cutVol S := by simp [cutVol_def]

/-- Cut volume is nonnegative on every subset `S : Finset V`. -/
theorem cutVol_nonneg (S : Finset V) : 0 ≤ G.cutVol S :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (G.edgeScale_nonneg e) (G.edgeCut_nonneg e S)

/-- Total cut volume `G.cutVol` is a symmetric submodular set function on `Finset V`. -/
theorem isSymmSubmodular_cutVol : TauCeti.IsSymmSubmodular G.cutVol := by
  refine ⟨G.cutVol_compl, (TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_⟩
  simp only [cutVol_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hsub := (G.isSubmodular_edgeCut e).apply A B
  change G.edgeCut e (A ∪ B) + G.edgeCut e (A ∩ B) ≤ G.edgeCut e A + G.edgeCut e B at hsub
  nlinarith [G.edgeScale_nonneg e]

/-- Subadditivity of `G.cutVol` on binary unions: `cutVol (A ∪ B) ≤ cutVol A + cutVol B`. -/
theorem cutVol_union_le_add (A B : Finset V) :
    G.cutVol (A ∪ B) ≤ G.cutVol A + G.cutVol B := by
  have h := G.isSymmSubmodular_cutVol.submodular.apply A B
  change G.cutVol (A ∪ B) + G.cutVol (A ∩ B) ≤ G.cutVol A + G.cutVol B at h
  linarith [G.cutVol_nonneg (A ∩ B)]

/-- Subadditivity of `G.cutVol` over arbitrary indexed `Finset.biUnion`. -/
theorem cutVol_biUnion_le_sum {ι : Type*} (I : Finset ι) (S : ι → Finset V) :
    G.cutVol (I.biUnion S) ≤ ∑ i ∈ I, G.cutVol (S i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [G.cutVol_union_le_add (S a) (I.biUnion S), ih]

/-- Degree upper bound `vol(∂S) ≤ ∑_{v ∈ S} d_v` for every subset `S : Finset V`. -/
theorem cutVol_le_sum_degree (S : Finset V) : G.cutVol S ≤ ∑ v ∈ S, G.degree v := by
  rw [G.cutVol_eq_sum_boundary]
  have h1 : ∑ e ∈ G.boundary S, G.edgeScale e * G.edgeCut e S ≤
      ∑ e ∈ G.boundary S, ∑ v ∈ S, if v ∈ e then G.edgeScale e else 0 := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨u, hu⟩ := ((Finset.mem_filter.mp he).2).1
    have hmul : G.edgeScale e * G.edgeCut e S ≤ G.edgeScale e :=
      mul_le_of_le_one_right (G.edgeScale_nonneg e) (G.edgeCut_le_one e S)
    have hle_sum : G.edgeScale e ≤ ∑ v ∈ S, if v ∈ e then G.edgeScale e else 0 := by
      refine (Finset.single_le_sum
        (fun v _ ↦ by by_cases hv : v ∈ e <;> simp [hv, G.edgeScale_nonneg e])
        (Finset.mem_inter.mp hu).2).trans_eq' ?_
      simp [(Finset.mem_inter.mp hu).1]
    exact hmul.trans hle_sum
  refine h1.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [degree_def, Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ by
    by_cases hv : v ∈ e <;> simp [hv, G.edgeScale_nonneg e]

/-- Unbalanced boundary-to-volume expansion `vol(∂S) / vol(S)`. -/
def expansion (S : Finset V) : ℝ := G.cutVol S / G.vol S

/-- Definitional formula for `SubmodularHypergraph.expansion`. -/
theorem expansion_def (S : Finset V) : G.expansion S = G.cutVol S / G.vol S := rfl

/-- Symmetric cut conductance `c(S) = vol(∂S) / min(vol(S), vol(Sᶜ))`. -/
def conductance (S : Finset V) : ℝ := G.cutVol S / min (G.vol S) (G.vol Sᶜ)

/-- Definitional formula for `SubmodularHypergraph.conductance`. -/
theorem conductance_def (S : Finset V) :
    G.conductance S = G.cutVol S / min (G.vol S) (G.vol Sᶜ) := rfl

/-- Conductance is complement-symmetric: `c(Sᶜ) = c(S)`. -/
@[simp]
theorem conductance_compl (S : Finset V) : G.conductance Sᶜ = G.conductance S := by
  rw [conductance_def, conductance_def, G.cutVol_compl, compl_compl, min_comm]

/-- Conductance of `∅` is `0`. -/
@[simp]
theorem conductance_empty : G.conductance ∅ = 0 := by simp [conductance_def]

/-- Conductance of `Finset.univ` is `0`. -/
@[simp]
theorem conductance_univ : G.conductance Finset.univ = 0 := by simp [conductance_def]

/-- Conductance is nonnegative for every subset `S : Finset V`. -/
theorem conductance_nonneg (S : Finset V) : 0 ≤ G.conductance S :=
  div_nonneg (G.cutVol_nonneg S) (le_min (G.vol_nonneg S) (G.vol_nonneg Sᶜ))

/-- When `vol(S) ≤ vol(Sᶜ)`, conductance coincides with expansion `vol(∂S) / vol(S)`. -/
theorem conductance_eq_expansion_of_vol_le {S : Finset V} (h : G.vol S ≤ G.vol Sᶜ) :
    G.conductance S = G.expansion S := by
  rw [conductance_def, expansion_def, min_eq_left h]

/-- For every nonempty proper subset `S`, `expansion S ≤ conductance S`. -/
theorem expansion_le_conductance {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    G.expansion S ≤ G.conductance S := by
  rw [expansion_def, conductance_def]
  exact div_le_div_of_nonneg_left (G.cutVol_nonneg S)
    (lt_min (G.vol_pos_of_nonempty hS) (G.vol_pos_of_nonempty hSc)) (min_le_left _ _)

/-- Conductance of every subset `S : Finset V` is bounded above by `G.maxDegRatio`. -/
private theorem conductance_le_maxDegRatio_of_vol_le {S : Finset V}
    (hle : G.vol S ≤ G.vol Sᶜ) : G.conductance S ≤ G.maxDegRatio := by
  by_cases h0 : G.vol S = 0
  · rw [G.conductance_eq_expansion_of_vol_le hle, expansion_def, h0, div_zero]
    exact G.maxDegRatio_nonneg
  · have hpos : 0 < G.vol S := lt_of_le_of_ne (G.vol_nonneg S) (Ne.symm h0)
    rw [G.conductance_eq_expansion_of_vol_le hle, expansion_def, div_le_iff₀ hpos]
    calc G.cutVol S
      _ ≤ ∑ v ∈ S, G.degree v := G.cutVol_le_sum_degree S
      _ ≤ ∑ v ∈ S, G.maxDegRatio * G.mu v :=
        Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegRatio_mul_mu v
      _ = G.maxDegRatio * G.vol S := by rw [← Finset.mul_sum, vol_def]

/-- Conductance of every subset `S : Finset V` is bounded above by `G.maxDegRatio`. -/
theorem conductance_le_maxDegRatio (S : Finset V) : G.conductance S ≤ G.maxDegRatio := by
  rcases le_total (G.vol S) (G.vol Sᶜ) with hle | hle
  · exact G.conductance_le_maxDegRatio_of_vol_le hle
  · rw [← G.conductance_compl]
    exact G.conductance_le_maxDegRatio_of_vol_le (by rwa [compl_compl])

/-- The family `P_k` of `k`-way pairwise-disjoint nonempty vertex subsets `(S₁, …, S_k)`. -/
def kWayPartitions (V : Type*) (k : ℕ) :
    Set (Fin k → Finset V) :=
  {P | (∀ i : Fin k, (P i).Nonempty) ∧ Pairwise (Function.onFun Disjoint P)}

/-- Definitional formula for `SubmodularHypergraph.kWayPartitions`. -/
theorem kWayPartitions_def {V : Type*} (k : ℕ) :
    kWayPartitions V k =
      {P | (∀ i : Fin k, (P i).Nonempty) ∧ Pairwise (Function.onFun Disjoint P)} := rfl

/-- `kWayPartitions W k` is nonempty whenever `k ≤ Fintype.card W`. -/
theorem nonempty_kWayPartitions {W : Type*} [Fintype W] {k : ℕ} (hkV : k ≤ Fintype.card W) :
    (kWayPartitions W k).Nonempty := by
  let emb : Fin k ↪ W :=
    (Fin.castLEEmb hkV).trans (Fintype.equivFin W).symm.toEmbedding
  refine ⟨fun i ↦ {emb i}, fun _ ↦ Finset.singleton_nonempty _, fun _ _ hij ↦ ?_⟩
  exact Finset.disjoint_singleton.mpr (emb.injective.ne hij)

/-- Maximum block conductance `max_{i ∈ [k]} c(P i)` of a tuple `P : Fin k → Finset V`. -/
def maxBlockConductance {k : ℕ} (P : Fin k → Finset V) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup'
      ((Finset.singleton_nonempty (⟨0, hk⟩ : Fin k)).mono (Finset.subset_univ _))
      (fun i ↦ G.conductance (P i))
  else 0

/-- Definitional formula for `SubmodularHypergraph.maxBlockConductance`. -/
theorem maxBlockConductance_def {k : ℕ} (P : Fin k → Finset V) :
    G.maxBlockConductance P =
      if hk : 0 < k then
        Finset.univ.sup'
          ((Finset.singleton_nonempty (⟨0, hk⟩ : Fin k)).mono (Finset.subset_univ _))
          (fun i ↦ G.conductance (P i))
      else 0 := rfl

/-- Pointwise bound `c(P i) ≤ G.maxBlockConductance P` for every `i : Fin k`. -/
theorem conductance_le_maxBlockConductance {k : ℕ} (P : Fin k → Finset V) (i : Fin k) :
    G.conductance (P i) ≤ G.maxBlockConductance P := by
  have hk : 0 < k := i.pos
  rw [maxBlockConductance_def, dite_eq_left_of_eq_true (eq_true hk)]
  exact Finset.le_sup' (fun j ↦ G.conductance (P j)) (Finset.mem_univ i)

/-- Least upper bound characterization of `G.maxBlockConductance` when `1 ≤ k`. -/
theorem maxBlockConductance_le_iff {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Finset V) (b : ℝ) :
    G.maxBlockConductance P ≤ b ↔ ∀ i : Fin k, G.conductance (P i) ≤ b := by
  have hk0 : 0 < k := hk
  rw [maxBlockConductance_def, dite_eq_left_of_eq_true (eq_true hk0), Finset.sup'_le_iff]
  simp

/-- The `$k$-way Cheeger constant` `h_k = inf_{P ∈ P_k} max_{i ∈ [k]} c(P_i)`. -/
def cheegerConstant (k : ℕ) : ℝ :=
  sInf (G.maxBlockConductance '' kWayPartitions V k)

/-- Definitional formula for `SubmodularHypergraph.cheegerConstant`. -/
theorem cheegerConstant_def (k : ℕ) :
    G.cheegerConstant k = sInf (G.maxBlockConductance '' kWayPartitions V k) := rfl

/-- Nonnegativity `0 ≤ h_k` for every `k : ℕ`. -/
theorem cheegerConstant_nonneg (k : ℕ) : 0 ≤ G.cheegerConstant k := by
  rw [cheegerConstant_def]
  apply Real.sInf_nonneg
  rintro _ ⟨P, _, rfl⟩
  by_cases hk : 0 < k
  · exact (G.conductance_nonneg (P ⟨0, hk⟩)).trans
      (G.conductance_le_maxBlockConductance P ⟨0, hk⟩)
  · simp [maxBlockConductance_def, hk]

/-- Every `k`-way subpartition `P ∈ kWayPartitions V k` upper-bounds `G.cheegerConstant k`. -/
theorem cheegerConstant_le_of_mem {k : ℕ} {P : Fin k → Finset V} (hP : P ∈ kWayPartitions V k) :
    G.cheegerConstant k ≤ G.maxBlockConductance P := by
  rw [cheegerConstant_def]
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨Q, _, rfl⟩
  by_cases hk : 0 < k
  · exact (G.conductance_nonneg (Q ⟨0, hk⟩)).trans
      (G.conductance_le_maxBlockConductance Q ⟨0, hk⟩)
  · simp [maxBlockConductance_def, hk]

/-- Finite attainment: for `k ≤ Fintype.card V`, there exists an optimal `P ∈ P_k` attaining
`G.maxBlockConductance P = G.cheegerConstant k`. -/
theorem exists_mem_kWayPartitions_eq_cheegerConstant {k : ℕ} (hkV : k ≤ Fintype.card V) :
    ∃ P ∈ kWayPartitions V k, G.maxBlockConductance P = G.cheegerConstant k := by
  have hne := (nonempty_kWayPartitions (W := V) hkV).image G.maxBlockConductance
  have hfin : (G.maxBlockConductance '' kWayPartitions V k).Finite :=
    (Set.toFinite (kWayPartitions V k)).image _
  obtain ⟨P, hP, hmin⟩ := (Set.mem_image _ _ _).mp (hfin.isCompact.sInf_mem hne)
  exact ⟨P, hP, hmin⟩

/-- For `[Nonempty V]`, the `1`-way Cheeger constant `h_1` vanishes (`P = (univ)` has `c = 0`). -/
@[simp]
theorem cheegerConstant_one [Nonempty V] : G.cheegerConstant 1 = 0 := by
  refine le_antisymm ?_ (G.cheegerConstant_nonneg 1)
  have hmem : (fun _ : Fin 1 ↦ (Finset.univ : Finset V)) ∈ kWayPartitions V 1 :=
    ⟨fun _ ↦ Finset.univ_nonempty, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  calc G.cheegerConstant 1
    _ ≤ G.maxBlockConductance (fun _ : Fin 1 ↦ Finset.univ) := G.cheegerConstant_le_of_mem hmem
    _ ≤ 0 := (G.maxBlockConductance_le_iff le_rfl _ 0).mpr fun _ ↦ by simp

/-- For `[Nontrivial V]`, the `2`-way Cheeger constant `h_2` equals the minimum cut conductance
over all nonempty proper vertex subsets `∅ ⊂ S ⊂ V`. -/
theorem cheegerConstant_two_eq_sInf [Nontrivial V] :
    G.cheegerConstant 2 =
      sInf (G.conductance '' {S : Finset V | S.Nonempty ∧ S ≠ Finset.univ}) := by
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  have hS_ne : ({S : Finset V | S.Nonempty ∧ S ≠ Finset.univ}).Nonempty :=
    ⟨{u₀}, Finset.singleton_nonempty u₀, fun h ↦ by
      have hv : v₀ ∈ ({u₀} : Finset V) := h ▸ Finset.mem_univ v₀
      exact huv₀ (Finset.mem_singleton.mp hv).symm⟩
  have hP_ne := nonempty_kWayPartitions (W := V) Fintype.one_lt_card
  apply le_antisymm
  · refine le_csInf (hS_ne.image G.conductance) ?_
    rintro _ ⟨S, ⟨hSne, hSuniv⟩, rfl⟩
    have hSc : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; exact hSuniv (by rw [← compl_compl S, h, Finset.compl_empty])
    let P : Fin 2 → Finset V := ![S, Sᶜ]
    have hP : P ∈ kWayPartitions V 2 := by
      refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hij
    refine (G.cheegerConstant_le_of_mem hP).trans ?_
    rw [G.maxBlockConductance_le_iff (by omega)]
    intro i; fin_cases i <;> simp [P]
  · rw [cheegerConstant_def]
    refine le_csInf (hP_ne.image G.maxBlockConductance) ?_
    rintro _ ⟨P, ⟨hPne, hPdisj⟩, rfl⟩
    have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have h0ne : P 0 ≠ Finset.univ := by
      intro hu; obtain ⟨x, hx⟩ := hPne 1
      exact Finset.disjoint_left.mp (hPdisj h01) (hu ▸ Finset.mem_univ x) hx
    calc sInf (G.conductance '' {S : Finset V | S.Nonempty ∧ S ≠ Finset.univ})
      _ ≤ G.conductance (P 0) :=
        csInf_le ⟨0, by rintro _ ⟨S, _, rfl⟩; exact G.conductance_nonneg S⟩
          ⟨P 0, ⟨hPne 0, h0ne⟩, rfl⟩
      _ ≤ G.maxBlockConductance P := G.conductance_le_maxBlockConductance P 0

end Invariants

end SubmodularHypergraph

end
