/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Metric

import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Combinatorics.Expander.Perm
import CslibFrontier.Foundations.Combinatorics.Expander.Random
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Edge Expanders of Arbitrary Order and Vertex-to-Set Exit Distances

This module formalizes undirected regular edge expanders (`PaperLib.SimpleGraph.IsEdgeExpander`)
under standard Lean axioms, proves their isomorphism invariance and connectedness, derives the
unconditional existence of constant-degree even-regular simple-graph edge expanders on every
sufficiently large finite vertex type (`PaperLib.SimpleGraph.exists_isEdgeExpander_all_orders`) by
combining a bipartite clique-cloud replacement of `Cslib.RotationMap.expander` with greedy
subdivision of pairwise edge-disjoint matchings, and develops vertex-to-set graph distances
(`PaperLib.SimpleGraph.vertexSetDist`) together with the linear exit-distance bound
`PaperLib.SimpleGraph.IsEdgeExpander.sum_vertexSetDist_compl_le`.

## Main definitions

* `PaperLib.SimpleGraph.IsEdgeExpander`: undirected regular `(d, α)`-edge expander predicate on a
  finite simple graph.
* `PaperLib.SimpleGraph.vertexSetDist`: shortest-walk distance from a vertex `x` to a finite
  vertex subset `S` (defaulting to `0` when `S = ∅`).

## Main results

* `PaperLib.SimpleGraph.isEdgeExpander_iff_of_iso`: graph isomorphisms preserve and reflect
  `IsEdgeExpander`.
* `PaperLib.SimpleGraph.IsEdgeExpander.connected`: every `(d, α)`-edge expander on a nonempty
  finite vertex type is connected.
* `PaperLib.SimpleGraph.sum_degree_eq_two_mul_card_edgeFinset_induce_add_interedges_compl`:
  partition of the degree sum over `S` into twice the induced edge count plus crossing edges.
* `PaperLib.SimpleGraph.exists_isEdgeExpander_all_orders`: unconditional existence of an even
  degree `d ≥ 1`, constant `α ∈ (0, 1)`, and threshold `N₀` such that every finite vertex type `V`
  with `N₀ ≤ Fintype.card V` admits a simple-graph `(d, α)`-edge expander.
* `PaperLib.SimpleGraph.IsEdgeExpander.sum_vertexSetDist_compl_le`: in a `(d, α)`-edge expander
  `G`, every subset `U` with `2 * #U ≤ Fintype.card V` satisfies
  `∑ x ∈ U, (vertexSetDist G x (Finset.univ \ U) : ℝ) ≤ (1 / α) * #U`.

## References

* S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bull. Amer.
  Math. Soc. (N.S.) **43** (2006), no. 4, 439–561, `doi:10.1090/S0273-0979-06-01126-8`.
* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Ann. of Math. (2) **155** (2002), no. 1, 157–223,
  `doi:10.2307/3062153`.

## Tags

expander graph, edge expansion, rotation map, graph distance, exit distance
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph

private lemma isRegularOfDegree_congr_loc {V : Type*} {G : _root_.SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @_root_.SimpleGraph.IsRegularOfDegree V G l₁ d ↔
      @_root_.SimpleGraph.IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl
  rfl

private lemma interedges_compl_card_congr {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) (S : Finset V) :
    #(@Rel.interedges V V G.Adj (fun a ↦ r₁ a) S
        (@SDiff.sdiff (Finset V) (@Finset.instSDiff V d₁) Finset.univ S)) =
      #(@Rel.interedges V V G.Adj (fun a ↦ r₂ a) S
        (@SDiff.sdiff (Finset V) (@Finset.instSDiff V d₂) Finset.univ S)) := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr
  rfl

private lemma card_interedges_univ_right {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    #(Rel.interedges G.Adj S Finset.univ) = ∑ u ∈ S, G.degree u := by
  rw [Rel.interedges, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [← Finset.card_filter, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

private lemma card_interedges_univ_right_of_regular {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) :
    #(Rel.interedges G.Adj S Finset.univ) = d * #S := by
  rw [card_interedges_univ_right, Finset.sum_congr rfl fun u _ ↦ hreg.degree_eq u,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 1. Undirected Regular Edge Expanders and Basic API -/

section IsEdgeExpanderAPI

/-- A finite simple graph `G` on `V` is a `(d, α)`-edge expander if `1 ≤ d`, `0 < α < 1`, `G` is
`d`-regular, and every vertex subset `S : Finset V` of size `2 * #S ≤ Fintype.card V` sends at
least `α * d * #S` ordered edges to its complement `Finset.univ \ S`. -/
def IsEdgeExpander {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (d : ℕ) (α : ℝ) : Prop := by
  classical
  exact 1 ≤ d ∧ 0 < α ∧ α < 1 ∧ G.IsRegularOfDegree d ∧
    ∀ S : Finset V, 2 * #S ≤ Fintype.card V →
      α * (d : ℝ) * (#S : ℝ) ≤ (#(Rel.interedges G.Adj S (Finset.univ \ S)) : ℝ)

/-- Characterization of `PaperLib.SimpleGraph.IsEdgeExpander` with explicit decidability
instances. -/
theorem isEdgeExpander_iff {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (α : ℝ) :
    IsEdgeExpander G d α ↔
      1 ≤ d ∧ 0 < α ∧ α < 1 ∧ G.IsRegularOfDegree d ∧
        ∀ S : Finset V, 2 * #S ≤ Fintype.card V →
          α * (d : ℝ) * (#S : ℝ) ≤ (#(Rel.interedges G.Adj S (Finset.univ \ S)) : ℝ) := by
  classical
  simp only [IsEdgeExpander, isRegularOfDegree_congr_loc inferInstance _,
    interedges_compl_card_congr inferInstance _ inferInstance _]

section Accessors

variable {V : Type*} [Fintype V] {G : _root_.SimpleGraph V} {d : ℕ} {α : ℝ}

/-- The degree `d` of a `(d, α)`-edge expander satisfies `1 ≤ d`. -/
theorem IsEdgeExpander.one_le_degree (h : IsEdgeExpander G d α) : 1 ≤ d := by
  classical exact ((isEdgeExpander_iff G d α).mp h).1

/-- The edge-expansion parameter `α` of a `(d, α)`-edge expander is strictly positive. -/
theorem IsEdgeExpander.alpha_pos (h : IsEdgeExpander G d α) : 0 < α := by
  classical exact ((isEdgeExpander_iff G d α).mp h).2.1

/-- The edge-expansion parameter `α` of a `(d, α)`-edge expander satisfies `α < 1`. -/
theorem IsEdgeExpander.alpha_lt_one (h : IsEdgeExpander G d α) : α < 1 := by
  classical exact ((isEdgeExpander_iff G d α).mp h).2.2.1

/-- A `(d, α)`-edge expander is `d`-regular. -/
theorem IsEdgeExpander.isRegularOfDegree [G.LocallyFinite] (h : IsEdgeExpander G d α) :
    G.IsRegularOfDegree d := by
  classical
  exact (isRegularOfDegree_congr_loc _ _ d).mpr (((isEdgeExpander_iff G d α).mp h).2.2.2.1)

/-- Every vertex subset `S` of size `2 * #S ≤ Fintype.card V` in a `(d, α)`-edge expander sends at
least `α * d * #S` ordered edges to `Finset.univ \ S`. -/
theorem IsEdgeExpander.interedges_compl_ge [DecidableEq V] [DecidableRel G.Adj]
    (h : IsEdgeExpander G d α) {S : Finset V} (hS : 2 * #S ≤ Fintype.card V) :
    α * (d : ℝ) * (#S : ℝ) ≤ (#(Rel.interedges G.Adj S (Finset.univ \ S)) : ℝ) :=
  ((isEdgeExpander_iff G d α).mp h).2.2.2.2 S hS

/-- Monotonicity of `PaperLib.SimpleGraph.IsEdgeExpander` under lowering `α` to `α' ∈ (0, α]`. -/
theorem IsEdgeExpander.mono {α' : ℝ} (h : IsEdgeExpander G d α) (hα'0 : 0 < α') (hle : α' ≤ α) :
    IsEdgeExpander G d α' := by
  classical
  rw [isEdgeExpander_iff]
  refine ⟨h.one_le_degree, hα'0, hle.trans_lt h.alpha_lt_one, h.isRegularOfDegree, fun S hS ↦ ?_⟩
  have hdS : 0 ≤ (d : ℝ) * (#S : ℝ) := by positivity
  exact (by nlinarith : α' * (d : ℝ) * (#S : ℝ) ≤ α * (d : ℝ) * (#S : ℝ)).trans
    (h.interedges_compl_ge hS)

end Accessors

private lemma isEdgeExpander_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) {d : ℕ} {α : ℝ}
    (h : IsEdgeExpander G d α) : IsEdgeExpander H d α := by
  classical
  rw [isEdgeExpander_iff]
  have hreg : H.IsRegularOfDegree d := fun w ↦ by
    rw [← e.apply_symm_apply w, e.degree_eq]
    exact h.isRegularOfDegree (e.symm w)
  refine ⟨h.one_le_degree, h.alpha_pos, h.alpha_lt_one, hreg, fun T hT ↦ ?_⟩
  let S : Finset V := T.map e.symm.toEquiv.toEmbedding
  have hS_le : 2 * #S ≤ Fintype.card V := by
    rwa [Finset.card_map, Fintype.card_congr e.toEquiv]
  have hinter : #(Rel.interedges G.Adj S (Finset.univ \ S)) =
      #(Rel.interedges H.Adj T (Finset.univ \ T)) := by
    refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) (fun ⟨u, v⟩ hp ↦ ?_)
      (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq ↦
        Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq)))
      (fun ⟨x, y⟩ hp ↦ ?_)
    · rw [Rel.mk_mem_interedges_iff] at hp ⊢
      rcases Finset.mem_map.mp hp.1 with ⟨x, hxT, rfl⟩
      refine ⟨by simpa using hxT,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hev ↦
          (Finset.mem_sdiff.mp hp.2.1).2 (Finset.mem_map.mpr ⟨e v, hev, by simp⟩)⟩,
        e.map_rel_iff.mpr hp.2.2⟩
    · rw [Rel.mk_mem_interedges_iff] at hp
      refine ⟨(e.symm x, e.symm y), Rel.mk_mem_interedges_iff.mpr
        ⟨Finset.mem_map.mpr ⟨x, hp.1, rfl⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩,
          e.symm.map_rel_iff.mpr hp.2.2⟩, by simp⟩
      rcases Finset.mem_map.mp hm with ⟨z, hzT, hzeq⟩
      exact (Finset.mem_sdiff.mp hp.2.1).2 (e.symm.injective hzeq ▸ hzT)
  rw [← Finset.card_map e.symm.toEquiv.toEmbedding, ← hinter]
  exact h.interedges_compl_ge hS_le

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsEdgeExpander`. -/
theorem isEdgeExpander_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) {d : ℕ} {α : ℝ} :
    IsEdgeExpander G d α ↔ IsEdgeExpander H d α :=
  ⟨isEdgeExpander_of_iso e, isEdgeExpander_of_iso e.symm⟩

/-- Every `(d, α)`-edge expander on a nonempty finite vertex type is connected. -/
theorem IsEdgeExpander.connected {V : Type*} [Fintype V] [Nonempty V] {G : _root_.SimpleGraph V}
    {d : ℕ} {α : ℝ} (hG : IsEdgeExpander G d α) : G.Connected := by
  classical
  refine ⟨fun u₀ v₀ ↦ ?_⟩
  by_contra hnr
  let C : Finset V := Finset.univ.filter fun v ↦ G.Reachable u₀ v
  have hu₀ : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl u₀⟩
  have hv₀ : v₀ ∈ Finset.univ \ C :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hnr (Finset.mem_filter.mp h).2⟩
  have hsum_card : #C + #(Finset.univ \ C) = Fintype.card V := Finset.card_add_card_compl C
  let S : Finset V := if 2 * #C ≤ Fintype.card V then C else Finset.univ \ C
  have hS_pos : 0 < #S := by
    dsimp only [S]
    split_ifs
    · exact card_pos.mpr ⟨u₀, hu₀⟩
    · exact card_pos.mpr ⟨v₀, hv₀⟩
  have hS_le : 2 * #S ≤ Fintype.card V := by
    dsimp only [S]
    split_ifs <;> omega
  have hinter_S : Rel.interedges G.Adj S (Finset.univ \ S) = ∅ := by
    ext ⟨x, y⟩
    dsimp only [S]
    split_ifs <;>
      simp only [Rel.mk_mem_interedges_iff, notMem_empty, iff_false, mem_sdiff, mem_univ, true_and,
        not_not, C, mem_filter]
    exacts [fun ⟨hx, hy, hadj⟩ ↦ hy (hx.trans hadj.reachable),
      fun ⟨hx, hy, hadj⟩ ↦ hx (hy.trans hadj.symm.reachable)]
  have hbd := hG.interedges_compl_ge hS_le
  rw [hinter_S, Finset.card_empty, Nat.cast_zero] at hbd
  linarith [mul_pos (mul_pos hG.alpha_pos (Nat.cast_pos.mpr hG.one_le_degree))
    (Nat.cast_pos.mpr hS_pos)]

/-- For any finite simple graph `G` and subset `S : Finset V`, the sum of degrees in `G` over `S`
equals twice the number of induced edges inside `S` plus the number of ordered edges crossing from
`S` to `Finset.univ \ S`. -/
theorem sum_degree_eq_two_mul_card_edgeFinset_induce_add_interedges_compl {V : Type*} [Fintype V]
    [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ u ∈ S, G.degree u =
      2 * #(G.induce (S : Set V)).edgeFinset + #(Rel.interedges G.Adj S (Finset.univ \ S)) := by
  have hpart : Rel.interedges G.Adj S Finset.univ =
      Rel.interedges G.Adj S S ∪ Rel.interedges G.Adj S (Finset.univ \ S) := by
    ext ⟨u, v⟩
    simp only [mem_union, Rel.mk_mem_interedges_iff, mem_sdiff, mem_univ, true_and]
    tauto
  have hself : #(Rel.interedges G.Adj S S) = 2 * #(G.induce (S : Set V)).edgeFinset := by
    have hbij : #(Rel.interedges G.Adj S S) =
        #(Rel.interedges (G.induce (S : Set V)).Adj Finset.univ Finset.univ) := by
      refine Finset.card_bij (fun p hp ↦
          let hm := Rel.mk_mem_interedges_iff.mp hp
          (⟨p.1, hm.1⟩, ⟨p.2, hm.2.1⟩))
        (fun p hp ↦ by
          have hm := Rel.mk_mem_interedges_iff.mp hp
          exact Rel.mk_mem_interedges_iff.mpr ⟨mem_univ _, mem_univ _, hm.2.2⟩)
        (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h ↦ by
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
          exact Prod.ext h.1 h.2)
        (fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp ↦
          ⟨(u, v), Rel.mk_mem_interedges_iff.mpr
            ⟨hu, hv, (Rel.mk_mem_interedges_iff.mp hp).2.2⟩, rfl⟩)
    rw [hbij, card_interedges_univ_right, (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
  rw [← card_interedges_univ_right G S, hpart,
    Finset.card_union_of_disjoint (Rel.interedges_disjoint_right G.Adj S disjoint_sdiff_self_right),
    hself]

end IsEdgeExpanderAPI

/-! ### 2. Bipartite Clique-Cloud Replacement, Subdivision, and All-Order Edge Expanders -/

section AllOrderEdgeExpanders

private abbrev CloudV (m : ℕ) := (Fin m × Bool) × Fin 120

private def bipartiteCloudGraph {m : ℕ} (R : Cslib.RotationMap (Fin m) (Fin 120)) :
    _root_.SimpleGraph (CloudV m) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1.2 = !q.1.2 ∧ R.rot (p.1.1, p.2) = (q.1.1, q.2))
  symm := ⟨fun p q h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) fun ⟨hb, hrot⟩ ↦
    Or.inr ⟨by rw [hb, Bool.not_not], by rw [← hrot, R.rot_rot]⟩⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, hne⟩ ↦ hne rfl) fun ⟨hb, _⟩ ↦
    by cases p.1.2 <;> simp at hb⟩

private lemma bipartiteCloudGraph_isRegular {m : ℕ} (R : Cslib.RotationMap (Fin m) (Fin 120))
    [(bipartiteCloudGraph R).LocallyFinite] :
    (bipartiteCloudGraph R).IsRegularOfDegree 120 := by
  classical
  have hcl : @_root_.SimpleGraph.IsRegularOfDegree (CloudV m) (bipartiteCloudGraph R)
      inferInstance 120 := fun ⟨⟨u, b⟩, i⟩ ↦ by
    let mp : CloudV m := (((R.rot (u, i)).1, !b), (R.rot (u, i)).2)
    let cl : Finset (CloudV m) := (univ.erase i).map
      ⟨fun j ↦ ((u, b), j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hnot : mp ∉ cl := by
      intro hmem
      rcases mem_map.mp hmem with ⟨_, -, heq⟩
      have hb : b = !b := congrArg Prod.snd (congrArg Prod.fst heq)
      cases b <;> simp at hb
    have hneigh : (bipartiteCloudGraph R).neighborFinset ((u, b), i) = insert mp cl := by
      ext ⟨⟨v, c⟩, j⟩
      rw [(bipartiteCloudGraph R).mem_neighborFinset]
      simp only [bipartiteCloudGraph, mem_insert, mem_map, mem_erase, mem_univ, and_true,
        mp, cl, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨rfl, rfl⟩, h2⟩ | ⟨hb, hrot⟩)
        · exact Or.inr ⟨j, h2.symm, rfl⟩
        · exact Or.inl ⟨⟨(congrArg Prod.fst hrot).symm, by rw [hb, Bool.not_not]⟩,
            (congrArg Prod.snd hrot).symm⟩
      · rintro (⟨⟨hv, hc⟩, hj⟩ | ⟨j', hj', ⟨rfl, rfl⟩, rfl⟩)
        · exact Or.inr ⟨by rw [hc, Bool.not_not], Prod.ext hv.symm hj.symm⟩
        · exact Or.inl ⟨⟨rfl, rfl⟩, hj'.symm⟩
    rw [← (bipartiteCloudGraph R).card_neighborFinset_eq_degree, hneigh,
      card_insert_of_notMem hnot, card_map, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]
  exact (isRegularOfDegree_congr_loc _ _ 120).mpr hcl

private lemma bipartiteCloudGraph_interedges_ge {m : ℕ} (hm : 1 ≤ m)
    {R : Cslib.RotationMap (Fin m) (Fin 120)}
    (hspec : R.spectralExpansion ≤ 1 - 1 / 360000)
    (hlazy : ∀ u : Fin m, 60 ≤ #(univ.filter fun i : Fin 120 ↦ R.rot (u, i) = (u, i)))
    [DecidableRel (bipartiteCloudGraph R).Adj] (S : Finset (CloudV m))
    (hS : #S ≤ 160 * m) :
    (#S : ℝ) ≤ 7000000 * (#(Rel.interedges (bipartiteCloudGraph R).Adj S (univ \ S)) : ℝ) := by
  classical
  let G := bipartiteCloudGraph R
  let E : Finset (CloudV m × CloudV m) := Rel.interedges G.Adj S (univ \ S)
  let s : Fin m × Bool → ℕ := fun ub ↦ #(univ.filter fun i : Fin 120 ↦ (ub, i) ∈ S)
  have hs_le : ∀ ub, s ub ≤ 120 := fun ub ↦
    (card_le_card (subset_univ _)).trans_eq (Fintype.card_fin 120)
  have hS_sum : #S = ∑ ub : Fin m × Bool, s ub := by
    have hbij : #S = #((univ : Finset (Fin m × Bool)).sigma
        fun ub ↦ univ.filter fun i : Fin 120 ↦ (ub, i) ∈ S) :=
      card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
        (fun p hp ↦ mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.injEq] at h
          rcases h with ⟨rfl, h2⟩
          exact Prod.ext rfl (eq_of_heq h2))
        (fun ⟨ub, i⟩ hp ↦ ⟨(ub, i), (mem_filter.mp (mem_sigma.mp hp).2).2, rfl⟩)
    rw [hbij, card_sigma]
  -- Partition `E` into internal cloud edges (`p.1 = q.1`) and cross-cloud matching edges.
  let Ecl : Finset (CloudV m × CloudV m) := E.filter fun e ↦ e.1.1 = e.2.1
  let Emt : Finset (CloudV m × CloudV m) := E.filter fun e ↦ e.1.1 ≠ e.2.1
  have hE_split : #Ecl + #Emt = #E := card_filter_add_card_filter_not _
  have hEcl_eq : #Ecl = ∑ ub : Fin m × Bool, s ub * (120 - s ub) := by
    have hfib : ∀ ub : Fin m × Bool,
        #(Ecl.filter fun e ↦ e.1.1 = ub) = s ub * (120 - s ub) := fun ub ↦ by
      let A := univ.filter fun i : Fin 120 ↦ (ub, i) ∈ S
      let B := univ.filter fun j : Fin 120 ↦ (ub, j) ∉ S
      have hcardB : #B = 120 - s ub := by
        have htot : #A + #B = 120 :=
          (card_filter_add_card_filter_not _).trans (by rw [card_univ, Fintype.card_fin])
        change s ub + #B = 120 at htot
        omega
      rw [← hcardB, ← card_product]
      refine card_bij (fun e _ ↦ (e.1.2, e.2.2)) (fun ⟨p, q⟩ he ↦ ?_)
        (fun ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ h ↦ ?_) (fun ⟨i, j⟩ hij ↦ ?_)
      · have h1 := mem_filter.mp he
        have h2 := mem_filter.mp h1.1
        have h3 := Rel.mk_mem_interedges_iff.mp h2.1
        have hp1 : p.1 = ub := h1.2
        have hq1 : q.1 = ub := h2.2.symm.trans hp1
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp1 ▸ h3.1⟩,
          mem_filter.mpr ⟨mem_univ _, hq1 ▸ (mem_sdiff.mp h3.2.1).2⟩⟩
      · have hp₁ : p₁.1 = ub := (mem_filter.mp h₁).2
        have hp₂ : p₂.1 = ub := (mem_filter.mp h₂).2
        have hq₁ : q₁.1 = ub := (mem_filter.mp (mem_filter.mp h₁).1).2.symm.trans hp₁
        have hq₂ : q₂.1 = ub := (mem_filter.mp (mem_filter.mp h₂).1).2.symm.trans hp₂
        rcases Prod.mk.inj h with ⟨hi, hj⟩
        exact Prod.ext (Prod.ext (hp₁.trans hp₂.symm) hi) (Prod.ext (hq₁.trans hq₂.symm) hj)
      · rcases mem_product.mp hij with ⟨hi, hj⟩
        have hiS := (mem_filter.mp hi).2
        have hjS := (mem_filter.mp hj).2
        have hij_ne : i ≠ j := fun h ↦ hjS (h ▸ hiS)
        refine ⟨((ub, i), (ub, j)), mem_filter.mpr ⟨mem_filter.mpr
          ⟨Rel.mk_mem_interedges_iff.mpr ⟨hiS, mem_sdiff.mpr ⟨mem_univ _, hjS⟩,
            Or.inl ⟨rfl, hij_ne⟩⟩, rfl⟩, rfl⟩, rfl⟩
    rw [← sum_congr rfl fun ub _ ↦ hfib ub, ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _]
  -- Heavy/light classification on `Fin m`.
  let H : Finset (Fin m) := univ.filter fun u ↦ 90 ≤ s (u, false) ∧ 90 ≤ s (u, true)
  let Mset : Finset (Fin m) := univ.filter fun u ↦
    (90 ≤ s (u, false) ∧ s (u, true) < 90) ∨ (s (u, false) < 90 ∧ 90 ≤ s (u, true))
  let Lset : Finset (Fin m × Bool) := univ.filter fun ub ↦ s ub < 90
  -- Bound 1: light clouds contribute directly to `#Ecl`.
  have hlight_le : ∑ ub ∈ Lset, s ub ≤ #E := by
    calc ∑ ub ∈ Lset, s ub
        ≤ ∑ ub ∈ Lset, s ub * (120 - s ub) := sum_le_sum fun ub hub ↦ by
          have hlt : s ub < 90 := (mem_filter.mp hub).2
          exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ ∑ ub : Fin m × Bool, s ub * (120 - s ub) :=
          sum_le_sum_of_subset (subset_univ Lset)
      _ = #Ecl := hEcl_eq.symm
      _ ≤ #E := by omega
  -- Bound 2: each asymmetric vertex `u ∈ Mset` yields either a positive light cloud or a lazy edge.
  have hasym_le : #Mset ≤ #E := by
    have hsplit_u : ∀ u ∈ Mset, 1 ≤ s (u, false) * (120 - s (u, false)) +
        s (u, true) * (120 - s (u, true)) +
        #(Emt.filter fun e ↦ e.1.1.1 = u) := fun u hu ↦ by
      have hcase : ∃ b : Bool, 90 ≤ s (u, b) ∧ s (u, !b) < 90 := by
        rcases (mem_filter.mp hu).2 with h1 | h2
        · exact ⟨false, h1.1, h1.2⟩
        · exact ⟨true, h2.2, h2.1⟩
      rcases hcase with ⟨b, hb_hi, hb_lo⟩
      by_cases hpos : 1 ≤ s (u, !b)
      · have hprod : 1 ≤ s (u, !b) * (120 - s (u, !b)) := Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (by omega) (by omega))
        cases b <;> simp only [Bool.not_false, Bool.not_true] at hprod <;> omega
      · have hzero : s (u, !b) = 0 := by omega
        let Lz := univ.filter fun i : Fin 120 ↦ R.rot (u, i) = (u, i)
        let Sb := univ.filter fun i : Fin 120 ↦ ((u, b), i) ∈ S
        have hLz : 60 ≤ #Lz := hlazy u
        have hSb : 90 ≤ #Sb := hb_hi
        have hinter_pos : 0 < #(Lz ∩ Sb) := by
          have hu_le : #(Lz ∪ Sb) ≤ 120 :=
            (card_le_card (subset_univ _)).trans_eq (Fintype.card_fin 120)
          have hadd := card_union_add_card_inter Lz Sb
          omega
        obtain ⟨i₀, hi₀⟩ := card_pos.mp hinter_pos
        have hrot₀ : R.rot (u, i₀) = (u, i₀) := (mem_filter.mp (mem_inter.mp hi₀).1).2
        have hinS : ((u, b), i₀) ∈ S := (mem_filter.mp (mem_inter.mp hi₀).2).2
        have hnotS : ((u, !b), i₀) ∉ S := fun hc ↦ by
          have : 0 < s (u, !b) := card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
          omega
        have hmemE : (((u, b), i₀), ((u, !b), i₀)) ∈ Emt.filter fun e ↦ e.1.1.1 = u := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨Rel.mk_mem_interedges_iff.mpr
            ⟨hinS, mem_sdiff.mpr ⟨mem_univ _, hnotS⟩,
              Or.inr ⟨by rw [Bool.not_not], hrot₀⟩⟩, ?_⟩, rfl⟩
          intro heq
          have hbne : b = !b := congrArg Prod.snd heq
          cases b <;> simp at hbne
        have hmt_pos : 1 ≤ #(Emt.filter fun e ↦ e.1.1.1 = u) := card_pos.mpr ⟨_, hmemE⟩
        omega
    calc #Mset = ∑ _u ∈ Mset, 1 := by simp
      _ ≤ ∑ u ∈ Mset, (s (u, false) * (120 - s (u, false)) +
            s (u, true) * (120 - s (u, true)) + #(Emt.filter fun e ↦ e.1.1.1 = u)) :=
          sum_le_sum hsplit_u
      _ ≤ ∑ u : Fin m, (s (u, false) * (120 - s (u, false)) +
            s (u, true) * (120 - s (u, true)) + #(Emt.filter fun e ↦ e.1.1.1 = u)) :=
          sum_le_sum_of_subset (subset_univ Mset)
      _ = #Ecl + #Emt := by
          rw [sum_add_distrib, hEcl_eq, Fintype.sum_prod_type]
          congr 1
          · refine sum_congr rfl fun u _ ↦ ?_
            rw [Fintype.sum_bool, add_comm]
          · exact (card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _).symm
      _ = #E := hE_split
  -- Bound 3: crossing darts of `R` from `H` to `Hᶜ` bound `#H` by `27000 * #E`.
  have hH_card : 180 * #H ≤ 160 * m := by
    have h1 : 180 * #H ≤ #S := by
      rw [hS_sum, Fintype.sum_prod_type]
      calc 180 * #H = ∑ _u ∈ H, 180 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ H, ∑ b : Bool, s (u, b) := sum_le_sum fun u hu ↦ by
            rw [Fintype.sum_bool]
            have hh := (mem_filter.mp hu).2
            omega
        _ ≤ ∑ u : Fin m, ∑ b : Bool, s (u, b) := sum_le_sum_of_subset (subset_univ H)
    exact h1.trans hS
  have hcut_le_E : #(R.interedges H Hᶜ) ≤ #E := by
    let badA : Finset (CloudV m) := univ.filter fun p ↦ p.1.1 ∈ H ∧ p ∉ S
    let badB : Finset (CloudV m) := univ.filter fun q ↦ s q.1 < 90 ∧ q ∈ S
    have hbad_sum : #badA + #badB ≤ #Ecl := by
      rw [hEcl_eq]
      have hA : #badA = ∑ ub : Fin m × Bool, if ub.1 ∈ H then 120 - s ub else 0 := by
        have hf : ∀ ub : Fin m × Bool,
            #(badA.filter fun p ↦ p.1 = ub) = if ub.1 ∈ H then 120 - s ub else 0 := fun ub ↦ by
          by_cases hub : ub.1 ∈ H
          · simp only [hub, ↓reduceIte]
            have htot : s ub + #(univ.filter fun i : Fin 120 ↦ (ub, i) ∉ S) = 120 :=
              (card_filter_add_card_filter_not _).trans (by rw [card_univ, Fintype.card_fin])
            have heq : #(badA.filter fun p ↦ p.1 = ub) =
                #(univ.filter fun i : Fin 120 ↦ (ub, i) ∉ S) :=
              card_bij (fun p _ ↦ p.2)
                (fun p hp ↦ by
                  have h1 := mem_filter.mp hp
                  have h2 := (mem_filter.mp h1.1).2
                  exact mem_filter.mpr ⟨mem_univ _, h1.2 ▸ h2.2⟩)
                (fun p₁ h₁ p₂ h₂ h ↦
                  Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
                (fun i hi ↦ ⟨(ub, i), mem_filter.mpr ⟨mem_filter.mpr
                  ⟨mem_univ _, hub, (mem_filter.mp hi).2⟩, rfl⟩, rfl⟩)
            omega
          · simp only [hub, ↓reduceIte, card_eq_zero, filter_eq_empty_iff]
            intro p hp heq
            exact hub (heq ▸ (mem_filter.mp hp).2.1)
        rw [← sum_congr rfl fun ub _ ↦ hf ub, ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _]
      have hB : #badB = ∑ ub : Fin m × Bool, if s ub < 90 then s ub else 0 := by
        have hf : ∀ ub : Fin m × Bool,
            #(badB.filter fun q ↦ q.1 = ub) = if s ub < 90 then s ub else 0 := fun ub ↦ by
          by_cases hub : s ub < 90
          · simp only [hub, ↓reduceIte]
            exact card_bij (fun q _ ↦ q.2)
              (fun q hq ↦ mem_filter.mpr
                ⟨mem_univ _, (mem_filter.mp hq).2 ▸ (mem_filter.mp (mem_filter.mp hq).1).2.2⟩)
              (fun q₁ h₁ q₂ h₂ h ↦
                Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
              (fun i hi ↦ ⟨(ub, i), mem_filter.mpr ⟨mem_filter.mpr
                ⟨mem_univ _, hub, (mem_filter.mp hi).2⟩, rfl⟩, rfl⟩)
          · simp only [hub, ↓reduceIte, card_eq_zero, filter_eq_empty_iff]
            intro q hq heq
            exact hub (heq ▸ (mem_filter.mp hq).2.1)
        rw [← sum_congr rfl fun ub _ ↦ hf ub, ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _]
      rw [hA, hB, ← sum_add_distrib]
      refine sum_le_sum fun ub _ ↦ ?_
      by_cases h1 : ub.1 ∈ H
      · have h90 : 90 ≤ s ub := by
          rcases ub with ⟨u, _ | _⟩
          · exact (mem_filter.mp h1).2.1
          · exact (mem_filter.mp h1).2.2
        have hnlt : ¬s ub < 90 := by omega
        simp only [h1, hnlt, ↓reduceIte, add_zero]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · simp only [h1, ↓reduceIte, zero_add]
        split_ifs with h2
        · exact Nat.le_mul_of_pos_right _ (by omega)
        · exact Nat.zero_le _
    -- Map each crossing dart `(u, i) ∈ R.interedges H Hᶜ` injectively into `(badA ⊕ badB) ⊕ Emt`.
    let pickB (v : Fin m) : Bool := if s (v, true) < 90 then false else true
    have hpickB : ∀ v ∈ Hᶜ, s (v, !(pickB v)) < 90 := fun v hv ↦ by
      have hnot : ¬(90 ≤ s (v, false) ∧ 90 ≤ s (v, true)) := by
        intro hh
        exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _, hh⟩)
      dsimp only [pickB]
      split_ifs with ht
      · exact ht
      · simp only [Bool.not_true]
        omega
    let target : Finset ((CloudV m ⊕ CloudV m) ⊕ (CloudV m × CloudV m)) :=
      (badA.disjSum badB).disjSum Emt
    have hcard_t : #target ≤ #E := by
      simp only [target, card_disjSum]
      omega
    refine le_trans ?_ hcard_t
    let ψ : Fin m × Fin 120 → (CloudV m ⊕ CloudV m) ⊕ (CloudV m × CloudV m) := fun ui ↦
      let vj := R.rot ui
      let b := pickB vj.1
      let p : CloudV m := ((ui.1, b), ui.2)
      let q : CloudV m := ((vj.1, !b), vj.2)
      if p ∉ S then Sum.inl (Sum.inl p)
      else if q ∈ S then Sum.inl (Sum.inr q)
      else Sum.inr (p, q)
    refine card_le_card_of_injOn ψ (fun ui hui ↦ ?_) (fun ui₁ _ ui₂ _ heq ↦ ?_)
    · have hm_ui := Cslib.RotationMap.mem_interedges.mp (mem_coe.mp hui)
      have huH : ui.1 ∈ H := hm_ui.1
      have hvHc : (R.rot ui).1 ∈ Hᶜ := hm_ui.2
      rw [mem_coe]
      dsimp only [ψ, target]
      by_cases hpS : ((ui.1, pickB (R.rot ui).1), ui.2) ∈ S
      · simp only [hpS, not_true_eq_false, ↓reduceIte]
        by_cases hqS : (((R.rot ui).1, !(pickB (R.rot ui).1)), (R.rot ui).2) ∈ S
        · simp only [hqS, ↓reduceIte]
          exact inl_mem_disjSum.mpr (inr_mem_disjSum.mpr
            (mem_filter.mpr ⟨mem_univ _, hpickB _ hvHc, hqS⟩))
        · simp only [hqS, ↓reduceIte]
          refine inr_mem_disjSum.mpr (mem_filter.mpr
            ⟨Rel.mk_mem_interedges_iff.mpr ⟨hpS, mem_sdiff.mpr ⟨mem_univ _, hqS⟩,
              Or.inr ⟨by rw [Bool.not_not], rfl⟩⟩, ?_⟩)
          intro h1
          have hbne : pickB (R.rot ui).1 = !(pickB (R.rot ui).1) := congrArg Prod.snd h1
          cases pickB (R.rot ui).1 <;> simp at hbne
      · simp only [hpS, not_false_eq_true, ↓reduceIte]
        exact inl_mem_disjSum.mpr (inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, huH, hpS⟩))
    · dsimp only [ψ] at heq
      by_cases h1p : ((ui₁.1, pickB (R.rot ui₁).1), ui₁.2) ∈ S <;>
        by_cases h1q : (((R.rot ui₁).1, !(pickB (R.rot ui₁).1)), (R.rot ui₁).2) ∈ S <;>
        by_cases h2p : ((ui₂.1, pickB (R.rot ui₂).1), ui₂.2) ∈ S <;>
        by_cases h2q : (((R.rot ui₂).1, !(pickB (R.rot ui₂).1)), (R.rot ui₂).2) ∈ S <;>
        simp only [h1p, h1q, h2p, h2q, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at heq
      all_goals first
        | exact Prod.ext heq.1.1 heq.2
        | exact R.rot_involutive.injective (Prod.ext heq.1.1 heq.2)
        | exact Prod.ext heq.1.1.1 heq.1.2
  have hH_le : (#H : ℝ) ≤ 27000 * (#E : ℝ) := by
    have hch := R.le_card_interedges_compl H
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hch
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hHc_card : (#Hᶜ : ℝ) = (m : ℝ) - (#H : ℝ) := by
      have htot : #H + #Hᶜ = m := by rw [add_comm, card_compl_add_card, Fintype.card_fin]
      have htot_r : (#H : ℝ) + (#Hᶜ : ℝ) = (m : ℝ) := by exact_mod_cast htot
      linarith
    have hHc_ge : (m : ℝ) / 9 ≤ (#Hᶜ : ℝ) := by
      have hHr : 180 * (#H : ℝ) ≤ 160 * (m : ℝ) := by exact_mod_cast hH_card
      linarith
    have hgap : (1 : ℝ) / 360000 ≤ 1 - R.spectralExpansion := by linarith
    have h1 : (#H : ℝ) / 27000 ≤
        (1 - R.spectralExpansion) * 120 * (#H : ℝ) * (#Hᶜ : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      calc (#H : ℝ) / 27000 * (m : ℝ)
          = (1 / 360000 : ℝ) * 120 * (#H : ℝ) * ((m : ℝ) / 9) := by ring
        _ ≤ (1 - R.spectralExpansion) * 120 * (#H : ℝ) * (#Hᶜ : ℝ) := by
            have : 0 ≤ (1 / 360000 : ℝ) * 120 * (#H : ℝ) := by positivity
            have hstep1 : (1 / 360000 : ℝ) * 120 * (#H : ℝ) ≤
                (1 - R.spectralExpansion) * 120 * (#H : ℝ) := by nlinarith
            exact mul_le_mul hstep1 hHc_ge (by positivity) (by nlinarith)
    have h2 : (#H : ℝ) / 27000 ≤ (#E : ℝ) :=
      h1.trans (hch.trans (Nat.cast_le.mpr hcut_le_E))
    linarith
  -- Combine heavy, asymmetric, and light contributions to `#S`.
  have hS_decomp : #S ≤ 240 * #H + 120 * #Mset + ∑ ub ∈ Lset, s ub := by
    rw [hS_sum, Fintype.sum_prod_type]
    have hL_split : ∑ ub ∈ Lset, s ub =
        ∑ u : Fin m, ((if s (u, false) < 90 then s (u, false) else 0) +
          if s (u, true) < 90 then s (u, true) else 0) := by
      have h1 : ∑ ub ∈ Lset, s ub =
          ∑ ub : Fin m × Bool, if s ub < 90 then s ub else 0 := by
        rw [← sum_filter]
      rw [h1, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
    have hH_sum : 240 * #H = ∑ u : Fin m, if u ∈ H then 240 else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    have hM_sum : 120 * #Mset = ∑ u : Fin m, if u ∈ Mset then 120 else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    rw [hH_sum, hM_sum, hL_split, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ ↦ ?_
    rw [Fintype.sum_bool]
    have hf120 := hs_le (u, false)
    have ht120 := hs_le (u, true)
    by_cases hf : 90 ≤ s (u, false) <;> by_cases ht : 90 ≤ s (u, true)
    · have huH : u ∈ H := mem_filter.mpr ⟨mem_univ _, hf, ht⟩
      simp only [huH, ↓reduceIte]
      omega
    · have huM : u ∈ Mset := mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hf, by omega⟩⟩
      have hlt : s (u, true) < 90 := by omega
      simp only [huM, hlt, ↓reduceIte]
      omega
    · have huM : u ∈ Mset := mem_filter.mpr ⟨mem_univ _, Or.inr ⟨by omega, ht⟩⟩
      have hlt : s (u, false) < 90 := by omega
      simp only [huM, hlt, ↓reduceIte]
      omega
    · have hlf : s (u, false) < 90 := by omega
      have hlt : s (u, true) < 90 := by omega
      simp only [hlf, hlt, ↓reduceIte]
      omega
  have hS_r : (#S : ℝ) ≤ 240 * (#H : ℝ) + 120 * (#Mset : ℝ) + ((∑ ub ∈ Lset, s ub : ℕ) : ℝ) := by
    exact_mod_cast hS_decomp
  have hM_r : (#Mset : ℝ) ≤ (#E : ℝ) := Nat.cast_le.mpr hasym_le
  have hL_r : ((∑ ub ∈ Lset, s ub : ℕ) : ℝ) ≤ (#E : ℝ) := Nat.cast_le.mpr hlight_le
  linarith

private lemma exists_lazy_expander (m : ℕ) :
    ∃ R : Cslib.RotationMap (Fin m) (Fin 120),
      R.spectralExpansion ≤ 1 - 1 / 360000 ∧
      ∀ u : Fin m, 60 ≤ #(univ.filter fun i : Fin 120 ↦ R.rot (u, i) = (u, i)) := by
  classical
  obtain ⟨σ, hσ⟩ := Cslib.exists_perms_card_le_mul_card_filter_notMem (Fin m)
  let D := (Fin 30 × Bool) ⊕ (Fin 30 × Bool)
  have hcard : Fintype.card D = 120 := by simp [D]
  let e : D ≃ Fin 120 := Fintype.equivFinOfCardEq hcard
  let R₀ := (Cslib.RotationMap.ofPerms σ).lazy
  let R : Cslib.RotationMap (Fin m) (Fin 120) := R₀.relabel e
  refine ⟨R, ?_, fun u ↦ ?_⟩
  · rw [Cslib.RotationMap.spectralExpansion_relabel]
    rcases subsingleton_or_nontrivial (Fin m) with hV | hV
    · rw [Cslib.RotationMap.spectralExpansion_eq_zero_of_subsingleton]
      norm_num
    refine ((Cslib.RotationMap.ofPerms σ
      ).spectralExpansion_lazy_le_of_mul_card_le_card_interedges_compl
      (c := 1 / 5) (by norm_num) fun S hS ↦ ?_).trans (le_of_eq ?_)
    · obtain ⟨i, hi⟩ := hσ S hS
      have hle : #{v ∈ S | σ i v ∉ S} ≤ ∑ j, #{v ∈ S | σ j v ∉ S} :=
        single_le_sum (f := fun j ↦ #{v ∈ S | σ j v ∉ S}) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      have hreal : (#S : ℝ) ≤ 10 * ((∑ j, #{v ∈ S | σ j v ∉ S} : ℕ) : ℝ) := by
        exact_mod_cast hi.trans (Nat.mul_le_mul_left 10 hle)
      rw [Cslib.RotationMap.card_interedges_compl_ofPerms, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      norm_num
  · let loops : Finset (Fin 120) := (univ : Finset (Fin 30 × Bool)).map
      ⟨fun x ↦ e (Sum.inr x), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩
    have hcard_l : #loops = 60 := by simp [loops]
    have hsub : loops ⊆ univ.filter fun i : Fin 120 ↦ R.rot (u, i) = (u, i) := by
      intro i hi
      rcases mem_map.mp hi with ⟨x, -, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change R.rot (u, e (Sum.inr x)) = (u, e (Sum.inr x))
      simp [R, R₀, Cslib.RotationMap.relabel, Cslib.RotationMap.lazy, Cslib.RotationMap.addLoops,
        Cslib.RotationMap.union, Cslib.RotationMap.loops]
    exact hcard_l ▸ card_le_card hsub

private def flipEnd {k : ℕ} (ib : Fin k × Bool) : Fin k × Bool := (ib.1, !ib.2)

private lemma flipEnd_involutive {k : ℕ} : Function.Involutive (flipEnd (k := k)) :=
  fun ⟨_, b⟩ ↦ Prod.ext rfl (Bool.not_not b)

private lemma exists_matching_of_sum_degree_gt {W : Type*} [Fintype W]
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj] {Δ : ℕ} (hdeg : ∀ w : W, H.degree w ≤ Δ) :
    ∀ k : ℕ, (∀ t < k, 4 * t * Δ < ∑ w : W, H.degree w) →
      ∃ f : Fin k × Bool → W,
        Function.Injective f ∧ ∀ ib : Fin k × Bool, H.Adj (f ib) (f (flipEnd ib))
  | 0, _ => ⟨fun p ↦ Fin.elim0 p.1, fun p ↦ Fin.elim0 p.1, fun p ↦ Fin.elim0 p.1⟩
  | m + 1, hsum => by
      classical
      obtain ⟨f₀, hf₀_inj, hf₀_adj⟩ :=
        exists_matching_of_sum_degree_gt H hdeg m (fun t ht ↦ hsum t (Nat.lt_succ_of_lt ht))
      let U : Finset W := Finset.univ.image f₀
      have hU_card : #U = 2 * m := by
        rw [card_image_of_injective _ hf₀_inj, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, mul_comm]
      have hU_left : #(Rel.interedges H.Adj U Finset.univ) ≤ 2 * m * Δ := calc
        #(Rel.interedges H.Adj U Finset.univ) = ∑ w ∈ U, H.degree w :=
          card_interedges_univ_right H U
        _ ≤ ∑ _w ∈ U, Δ := Finset.sum_le_sum fun w _ ↦ hdeg w
        _ = 2 * m * Δ := by rw [Finset.sum_const, hU_card, smul_eq_mul]
      have hU_right : #(Rel.interedges H.Adj Finset.univ U) ≤ 2 * m * Δ := by
        have := H.symm
        rwa [Rel.card_interedges_comm]
      have hcov : Rel.interedges H.Adj Finset.univ Finset.univ ⊆
          (Rel.interedges H.Adj U Finset.univ ∪ Rel.interedges H.Adj Finset.univ U) ∪
            Rel.interedges H.Adj (Finset.univ \ U) (Finset.univ \ U) := by
        intro ⟨x, y⟩ hp
        rw [Rel.mk_mem_interedges_iff] at hp
        simp only [mem_union, Rel.mk_mem_interedges_iff, mem_sdiff, mem_univ, true_and]
        exact if hx : x ∈ U then Or.inl (Or.inl ⟨hx, hp.2.2⟩)
          else if hy : y ∈ U then Or.inl (Or.inr ⟨hy, hp.2.2⟩) else Or.inr ⟨hx, hy, hp.2.2⟩
      have hrem_pos : 0 < #(Rel.interedges H.Adj (Finset.univ \ U) (Finset.univ \ U)) := by
        have hle := (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        rw [card_interedges_univ_right H Finset.univ] at hle
        have hm := hsum m (Nat.lt_succ_self m)
        nlinarith
      obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := Finset.card_pos.mp hrem_pos
      rw [Rel.mk_mem_interedges_iff, Finset.mem_sdiff, Finset.mem_sdiff] at hxy₀
      rcases hxy₀ with ⟨⟨-, hx₀U⟩, ⟨-, hy₀U⟩, hadj₀⟩
      have hne₀ : x₀ ≠ y₀ := H.ne_of_adj hadj₀
      let f : Fin (m + 1) × Bool → W := fun ⟨i, b⟩ ↦
        Fin.lastCases (if b then y₀ else x₀) (fun j ↦ f₀ (j, b)) i
      have hf_inj : Function.Injective f := by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
        refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;>
          refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;> intro heq
        · cases b₁ <;> cases b₂ <;>
            simp only [f, Fin.lastCases_last, ↓reduceIte, Bool.false_eq_true] at heq
          exacts [rfl, absurd heq hne₀, absurd heq.symm hne₀, rfl]
        · have hm : f₀ (j₂, b₂) ∈ U := Finset.mem_image_of_mem f₀ (Finset.mem_univ _)
          cases b₁ <;> simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte,
            Bool.false_eq_true] at heq
          exacts [absurd (heq ▸ hm) hx₀U, absurd (heq ▸ hm) hy₀U]
        · have hm : f₀ (j₁, b₁) ∈ U := Finset.mem_image_of_mem f₀ (Finset.mem_univ _)
          cases b₂ <;> simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte,
            Bool.false_eq_true] at heq
          exacts [absurd (heq.symm ▸ hm) hx₀U, absurd (heq.symm ▸ hm) hy₀U]
        · simp only [f, Fin.lastCases_castSucc] at heq
          rcases Prod.mk.inj (hf₀_inj heq) with ⟨rfl, rfl⟩
          rfl
      have hf_adj : ∀ ib : Fin (m + 1) × Bool, H.Adj (f ib) (f (flipEnd ib)) := by
        rintro ⟨i, b⟩
        refine Fin.lastCases ?_ (fun j ↦ by
          simpa only [f, flipEnd, Fin.lastCases_castSucc] using hf₀_adj (j, b)) i
        cases b
        · simpa only [f, flipEnd, Fin.lastCases_last, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false] using hadj₀
        · simpa only [f, flipEnd, Fin.lastCases_last, ↓reduceIte, Bool.not_true,
            Bool.false_eq_true] using hadj₀.symm
      exact ⟨f, hf_inj, hf_adj⟩

private def deleteMatching {W : Type*} (H : _root_.SimpleGraph W) {k : ℕ}
    (f : Fin k × Bool → W) : _root_.SimpleGraph W where
  Adj x y := H.Adj x y ∧ ¬ ∃ ib : Fin k × Bool, f ib = x ∧ f (flipEnd ib) = y
  symm := ⟨fun _ _ ⟨hadj, hno⟩ ↦ ⟨hadj.symm, fun ⟨ib, hx, hy⟩ ↦
    hno ⟨flipEnd ib, hy, by rw [flipEnd_involutive ib]; exact hx⟩⟩⟩
  loopless := ⟨fun x ⟨hadj, _⟩ ↦ H.loopless.irrefl x hadj⟩

private lemma sum_degree_deleteMatching {W : Type*} [Fintype W]
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (f : Fin k × Bool → W)
    (hf_inj : Function.Injective f) (hf_adj : ∀ ib : Fin k × Bool, H.Adj (f ib) (f (flipEnd ib)))
    [DecidableRel (deleteMatching H f).Adj] :
    ∑ w : W, (deleteMatching H f).degree w + 2 * k = ∑ w : W, H.degree w := by
  classical
  let D : Finset (W × W) := Finset.univ.image fun ib : Fin k × Bool ↦ (f ib, f (flipEnd ib))
  have hD_inj : Function.Injective (fun ib : Fin k × Bool ↦ (f ib, f (flipEnd ib))) :=
    fun _ _ heq ↦ hf_inj (congrArg Prod.fst heq)
  have hD_card : #D = 2 * k := by
    rw [card_image_of_injective _ hD_inj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm]
  have hpart : Rel.interedges (deleteMatching H f).Adj Finset.univ Finset.univ ∪ D =
      Rel.interedges H.Adj Finset.univ Finset.univ := by
    ext ⟨x, y⟩
    rw [Finset.mem_union, Rel.mk_mem_interedges_iff, Rel.mk_mem_interedges_iff]
    simp only [D, Finset.mem_univ, true_and, deleteMatching, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun ⟨ib, hx, hy⟩ ↦ hx ▸ hy ▸ hf_adj ib),
      fun hadj ↦ if h : ∃ ib, f ib = x ∧ f (flipEnd ib) = y then Or.inr h else Or.inl ⟨hadj, h⟩⟩
  have hdisj : Disjoint (Rel.interedges (deleteMatching H f).Adj Finset.univ Finset.univ) D := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h2 with ⟨ib, -, rfl⟩
    rw [Rel.mk_mem_interedges_iff] at h1
    exact h1.2.2.2 ⟨ib, rfl, rfl⟩
  rw [← card_interedges_univ_right (deleteMatching H f) Finset.univ,
    ← card_interedges_univ_right H Finset.univ, ← hD_card,
    ← Finset.card_union_of_disjoint hdisj, hpart]

private lemma exists_edgeDisjoint_matchings_aux {W : Type*} [Fintype W] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r : ℕ) (H : _root_.SimpleGraph W) [DecidableRel H.Adj],
      (∀ w : W, H.degree w ≤ 2 * k) → 2 * k * (4 * k + r) ≤ ∑ w : W, H.degree w →
      ∃ v : Fin r → Fin k × Bool → W,
        (∀ j : Fin r, Function.Injective (v j)) ∧
        (∀ (j : Fin r) (ib : Fin k × Bool), H.Adj (v j ib) (v j (flipEnd ib))) ∧
        Function.Injective (fun jib : Fin r × (Fin k × Bool) ↦
          (v jib.1 jib.2, v jib.1 (flipEnd jib.2)))
  | 0, _, _, _, _ =>
      ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun p ↦ Fin.elim0 p.1⟩
  | r + 1, H, _, hdeg, hsum => by
      classical
      have hthresh : ∀ t < k, 4 * t * (2 * k) < ∑ w : W, H.degree w := fun t ht ↦
        lt_of_lt_of_le (by nlinarith : 4 * t * (2 * k) < 2 * k * (4 * k))
          ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hsum)
      obtain ⟨f₀, hf₀_inj, hf₀_adj⟩ := exists_matching_of_sum_degree_gt H hdeg k hthresh
      have hle : deleteMatching H f₀ ≤ H := fun _ _ h ↦ h.1
      have hdeg' : ∀ w : W, (deleteMatching H f₀).degree w ≤ 2 * k := fun w ↦
        (_root_.SimpleGraph.degree_le_of_le hle).trans (hdeg w)
      have hsum_eq := sum_degree_deleteMatching H f₀ hf₀_inj hf₀_adj
      obtain ⟨v', hv'_inj, hv'_adj, hv'_disj⟩ :=
        exists_edgeDisjoint_matchings_aux hk r (deleteMatching H f₀) hdeg' (by nlinarith)
      let v : Fin (r + 1) → Fin k × Bool → W := Fin.cons f₀ v'
      refine ⟨v, Fin.cases hf₀_inj hv'_inj, Fin.cases hf₀_adj fun j ib ↦ hle (hv'_adj j ib), ?_⟩
      rintro ⟨j₁, ib₁⟩ ⟨j₂, ib₂⟩
      refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' ↦ ?_) j₂ <;> intro heq
      · simp only [v, Fin.cons_zero] at heq
        exact Prod.ext rfl (hf₀_inj (congrArg Prod.fst heq))
      · simp only [v, Fin.cons_zero, Fin.cons_succ] at heq
        exact False.elim ((hv'_adj j₂' ib₂).2 ⟨ib₁, congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
      · simp only [v, Fin.cons_zero, Fin.cons_succ] at heq
        exact False.elim ((hv'_adj j₁' ib₁).2
          ⟨ib₂, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩)
      · simp only [v, Fin.cons_succ] at heq
        rcases Prod.mk.inj (hv'_disj heq) with ⟨rfl, rfl⟩
        rfl

private def subdivideGraph {W : Type*} (G₀ : _root_.SimpleGraph W) {r k : ℕ}
    (v : Fin r → Fin k × Bool → W) : _root_.SimpleGraph (W ⊕ Fin r) where
  Adj p q :=
    match p, q with
    | Sum.inl x, Sum.inl y => G₀.Adj x y ∧
        ¬ ∃ jib : Fin r × (Fin k × Bool), v jib.1 jib.2 = x ∧ v jib.1 (flipEnd jib.2) = y
    | Sum.inl x, Sum.inr j => ∃ ib : Fin k × Bool, v j ib = x
    | Sum.inr j, Sum.inl x => ∃ ib : Fin k × Bool, v j ib = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x | j₁) (y | j₂) h
    · exact ⟨h.1.symm, fun ⟨⟨j, ib⟩, hx, hy⟩ ↦
        h.2 ⟨(j, flipEnd ib), hy, by rw [flipEnd_involutive]; exact hx⟩⟩
    all_goals exact h⟩
  loopless := ⟨by rintro (x | _) h; exacts [G₀.loopless.irrefl x h.1, h]⟩

private lemma subdivideGraph_isRegularOfDegree {W : Type*} [Fintype W]
    {G₀ : _root_.SimpleGraph W} [DecidableRel G₀.Adj] {r k : ℕ}
    (hreg₀ : G₀.IsRegularOfDegree (2 * k))
    (v : Fin r → Fin k × Bool → W) (hv_inj : ∀ j : Fin r, Function.Injective (v j))
    (hv_adj : ∀ (j : Fin r) (ib : Fin k × Bool), G₀.Adj (v j ib) (v j (flipEnd ib)))
    (hv_disj : Function.Injective (fun jib : Fin r × (Fin k × Bool) ↦
      (v jib.1 jib.2, v jib.1 (flipEnd jib.2))))
    [(subdivideGraph G₀ v).LocallyFinite] :
    (subdivideGraph G₀ v).IsRegularOfDegree (2 * k) := by
  classical
  have hreg_cl : @_root_.SimpleGraph.IsRegularOfDegree (W ⊕ Fin r)
      (subdivideGraph G₀ v) inferInstance (2 * k) := by
    rintro (x | j)
    · let Ix : Finset (Fin r × (Fin k × Bool)) := Finset.univ.filter fun jib ↦ v jib.1 jib.2 = x
      let opp : Fin r × (Fin k × Bool) → W := fun jib ↦ v jib.1 (flipEnd jib.2)
      have hopp_inj : Set.InjOn opp (Ix : Set (Fin r × (Fin k × Bool))) := fun a ha b hb heq ↦
        hv_disj (Prod.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.symm) heq)
      have hopp_sub : Ix.image opp ⊆ G₀.neighborFinset x := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨jib, hjib, rfl⟩
        rw [G₀.mem_neighborFinset, ← (Finset.mem_filter.mp hjib).2]
        exact hv_adj jib.1 jib.2
      have hfst_inj : Set.InjOn Prod.fst (Ix : Set (Fin r × (Fin k × Bool))) :=
        fun ⟨j₁, ib₁⟩ h₁ ⟨j₂, ib₂⟩ h₂ hj ↦ by
          dsimp only at hj
          subst hj
          exact Prod.ext rfl (hv_inj j₁
            ((mem_filter.mp (mem_coe.mp h₁)).2.trans (mem_filter.mp (mem_coe.mp h₂)).2.symm))
      have hneigh : (subdivideGraph G₀ v).neighborFinset (Sum.inl x) =
          (G₀.neighborFinset x \ Ix.image opp).disjSum (Ix.image Prod.fst) := by
        ext (y | j') <;> rw [(subdivideGraph G₀ v).mem_neighborFinset] <;>
          simp [subdivideGraph, G₀.mem_neighborFinset, Ix, opp]
      have hIx_le : #Ix ≤ 2 * k := by
        have hle := card_le_card hopp_sub
        rwa [card_image_of_injOn hopp_inj, G₀.card_neighborFinset_eq_degree, hreg₀ x] at hle
      rw [← (subdivideGraph G₀ v).card_neighborFinset_eq_degree, hneigh, Finset.card_disjSum,
        card_sdiff_of_subset hopp_sub, G₀.card_neighborFinset_eq_degree, hreg₀.degree_eq x,
        card_image_of_injOn hopp_inj, card_image_of_injOn hfst_inj]
      omega
    · have hneigh : (subdivideGraph G₀ v).neighborFinset (Sum.inr j) =
          univ.image fun ib : Fin k × Bool ↦ (Sum.inl (v j ib) : W ⊕ Fin r) := by
        ext (x | j') <;> rw [(subdivideGraph G₀ v).mem_neighborFinset] <;> simp [subdivideGraph]
      have hinj : Function.Injective fun ib : Fin k × Bool ↦ (Sum.inl (v j ib) : W ⊕ Fin r) :=
        fun _ _ h ↦ hv_inj j (Sum.inl.inj h)
      rw [← (subdivideGraph G₀ v).card_neighborFinset_eq_degree, hneigh,
        card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, mul_comm]
  exact (isRegularOfDegree_congr_loc _ _ (2 * k)).mpr hreg_cl

private lemma subdivideGraph_interedges_ge_left {W : Type*} [Fintype W] [DecidableEq W]
    {G₀ : _root_.SimpleGraph W} [DecidableRel G₀.Adj] {r k : ℕ}
    (v : Fin r → Fin k × Bool → W) (hv_inj : ∀ j : Fin r, Function.Injective (v j))
    [DecidableRel (subdivideGraph G₀ v).Adj] (S : Finset (W ⊕ Fin r)) :
    let S₀ : Finset W := Finset.univ.filter fun x ↦ Sum.inl x ∈ S
    #(Rel.interedges G₀.Adj S₀ (Finset.univ \ S₀)) ≤
      #(Rel.interedges (subdivideGraph G₀ v).Adj S (Finset.univ \ S)) := by
  classical
  intro S₀
  let φ : W × W → (W ⊕ Fin r) × (W ⊕ Fin r) := fun ⟨x, y⟩ ↦
    if h : ∃ jib : Fin r × (Fin k × Bool),
        v jib.1 jib.2 = x ∧ v jib.1 (flipEnd jib.2) = y then
      let j := (Classical.choose h).1
      if Sum.inr j ∈ S then (Sum.inr j, Sum.inl y) else (Sum.inl x, Sum.inr j)
    else (Sum.inl x, Sum.inl y)
  refine Finset.card_le_card_of_injOn φ (fun ⟨x, y⟩ hp ↦ ?_) (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq ↦ ?_)
  · have hp' := Rel.mk_mem_interedges_iff.mp (Finset.mem_coe.mp hp)
    have hxS : Sum.inl x ∈ S := (Finset.mem_filter.mp hp'.1).2
    have hyS : Sum.inl y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hy ↦ (Finset.mem_sdiff.mp hp'.2.1).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩
    rw [Finset.mem_coe]
    dsimp only [φ]
    split_ifs with hsub hjS
    · exact Rel.mk_mem_interedges_iff.mpr
        ⟨hjS, hyS, flipEnd (Classical.choose hsub).2, (Classical.choose_spec hsub).2⟩
    · exact Rel.mk_mem_interedges_iff.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩,
        (Classical.choose hsub).2, (Classical.choose_spec hsub).1⟩
    · exact Rel.mk_mem_interedges_iff.mpr ⟨hxS, hyS, hp'.2.2, hsub⟩
  · dsimp only [φ] at heq
    split_ifs at heq with h₁ hj₁ h₂ hj₂ h₂ hj₂ <;>
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
        and_false] at heq
    · rcases heq with ⟨hj, hy⟩
      let jib₁ := Classical.choose h₁
      let jib₂ := Classical.choose h₂
      have hs₁ := Classical.choose_spec h₁
      have hs₂ := Classical.choose_spec h₂
      have hib : jib₁.2 = jib₂.2 :=
        flipEnd_involutive.injective (hv_inj jib₁.1 (by rw [hs₁.2, hy, hj, hs₂.2]))
      exact Prod.ext (by rw [← hs₁.1, hj, hib, hs₂.1]) hy
    · rcases heq with ⟨hx, hj⟩
      let jib₁ := Classical.choose h₁
      let jib₂ := Classical.choose h₂
      have hs₁ := Classical.choose_spec h₁
      have hs₂ := Classical.choose_spec h₂
      have hib : jib₁.2 = jib₂.2 := hv_inj jib₁.1 (by rw [hs₁.1, hx, hj, hs₂.1])
      exact Prod.ext hx (by rw [← hs₁.2, hj, hib, hs₂.2])
    · exact Prod.ext heq.1 heq.2

private lemma subdivideGraph_interedges_ge_right {W : Type*} [Fintype W] [DecidableEq W]
    {G₀ : _root_.SimpleGraph W} {r d k : ℕ} (v : Fin r → Fin k × Bool → W)
    [DecidableRel (subdivideGraph G₀ v).Adj]
    (hreg : (subdivideGraph G₀ v).IsRegularOfDegree d) (S : Finset (W ⊕ Fin r)) :
    let S₀ : Finset W := Finset.univ.filter fun x ↦ Sum.inl x ∈ S
    let S₁ : Finset (Fin r) := Finset.univ.filter fun j ↦ Sum.inr j ∈ S
    d * #S₁ ≤ d * #S₀ + #(Rel.interedges (subdivideGraph G₀ v).Adj S (Finset.univ \ S)) := by
  intro S₀ S₁
  let G := subdivideGraph G₀ v
  have : Std.Symm G.Adj := G.symm
  let A : Finset (W ⊕ Fin r) := S₁.map ⟨Sum.inr, Sum.inr_injective⟩
  let B : Finset (W ⊕ Fin r) := S₀.map ⟨Sum.inl, Sum.inl_injective⟩
  have hAS : A ⊆ S := fun u hu ↦ by
    rcases Finset.mem_map.mp hu with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  have hAB_le : #(Rel.interedges G.Adj A B) ≤ d * #S₀ := calc
    #(Rel.interedges G.Adj A B) ≤ #(Rel.interedges G.Adj Finset.univ B) :=
      Finset.card_le_card (Rel.interedges_mono (Finset.subset_univ A) (Finset.Subset.refl B))
    _ = #(Rel.interedges G.Adj B Finset.univ) := Rel.card_interedges_comm _ _
    _ = d * #S₀ := by rw [card_interedges_univ_right_of_regular hreg B, Finset.card_map]
  have hA_cov : Rel.interedges G.Adj A Finset.univ ⊆
      Rel.interedges G.Adj A B ∪ Rel.interedges G.Adj S (Finset.univ \ S) := by
    intro ⟨u, w⟩ hp
    rw [Rel.mk_mem_interedges_iff] at hp
    rcases Finset.mem_map.mp hp.1 with ⟨j, hj, rfl⟩
    cases w with
    | inl x =>
        exact if hxS : Sum.inl x ∈ S then mem_union_left _ (Rel.mk_mem_interedges_iff.mpr
            ⟨hp.1, mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxS⟩, rfl⟩, hp.2.2⟩)
        else mem_union_right _ (Rel.mk_mem_interedges_iff.mpr
            ⟨hAS hp.1, mem_sdiff.mpr ⟨mem_univ _, hxS⟩, hp.2.2⟩)
    | inr _ => exact False.elim hp.2.2
  calc d * #S₁ = #(Rel.interedges G.Adj A Finset.univ) := by
        rw [card_interedges_univ_right_of_regular hreg A, Finset.card_map]
    _ ≤ #(Rel.interedges G.Adj A B) + #(Rel.interedges G.Adj S (Finset.univ \ S)) :=
        (Finset.card_le_card hA_cov).trans (Finset.card_union_le _ _)
    _ ≤ d * #S₀ + #(Rel.interedges G.Adj S (Finset.univ \ S)) := Nat.add_le_add_right hAB_le _

/-- Unconditional existence of constant-degree regular edge expanders of arbitrary sufficiently
large order: there exist an even degree `d ≥ 1`, an expansion constant `α ∈ (0, 1)`, and a threshold
`N₀` such that every finite type `V` with `N₀ ≤ Fintype.card V` admits a `(d, α)`-edge expander. -/
theorem exists_isEdgeExpander_all_orders :
    ∃ (d : ℕ) (α : ℝ) (N₀ : ℕ),
      1 ≤ d ∧ Even d ∧ 0 < α ∧ α < 1 ∧
      ∀ (V : Type*) [Fintype V], N₀ ≤ Fintype.card V →
        ∃ G : _root_.SimpleGraph V, IsEdgeExpander G d α := by
  let α : ℝ := 1 / (4 * 7000000 * 120)
  refine ⟨120, α, 720, by decide, ⟨60, rfl⟩, by positivity, by norm_num [α], fun V _ hV ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  let m : ℕ := n / 240
  let n₀ : ℕ := 240 * m
  let r : ℕ := n - n₀
  have hm : 3 ≤ m := by omega
  have hnr : n₀ + r = n := Nat.add_sub_of_le (Nat.mul_div_le n 240)
  have hr_lt : r < 240 := by omega
  have hmatch : 4 * 60 + r ≤ n₀ := by omega
  obtain ⟨R, hspec, hlazy⟩ := exists_lazy_expander m
  let G₀ := bipartiteCloudGraph R
  have hreg₀ : G₀.IsRegularOfDegree (2 * 60) := bipartiteCloudGraph_isRegular R
  have hcardW : Fintype.card (CloudV m) = n₀ := by
    simp only [CloudV, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, n₀]
    ring
  have hsum_deg₀ : 2 * 60 * (4 * 60 + r) ≤ ∑ w : CloudV m, G₀.degree w := by
    have hsum : ∑ w : CloudV m, G₀.degree w = 2 * 60 * n₀ := by
      simp [hreg₀.degree_eq, hcardW, mul_comm]
    exact hsum ▸ Nat.mul_le_mul_left _ hmatch
  obtain ⟨v, hv_inj, hv_adj, hv_disj⟩ := exists_edgeDisjoint_matchings_aux (k := 60) (by decide)
    r G₀ (fun w ↦ (hreg₀.degree_eq w).le) hsum_deg₀
  let G_sum := subdivideGraph G₀ v
  have hreg_sum : G_sum.IsRegularOfDegree 120 :=
    subdivideGraph_isRegularOfDegree hreg₀ v hv_inj hv_adj hv_disj
  have hcard_sum : Fintype.card (CloudV m ⊕ Fin r) = n := by
    rw [Fintype.card_sum, hcardW, Fintype.card_fin, hnr]
  have hG_sum_exp : IsEdgeExpander G_sum 120 α := by
    rw [isEdgeExpander_iff]
    refine ⟨by decide, by positivity, by norm_num [α], hreg_sum, fun S hS ↦ ?_⟩
    rw [hcard_sum] at hS
    let S₀ : Finset (CloudV m) := univ.filter fun x ↦ Sum.inl x ∈ S
    let S₁ : Finset (Fin r) := univ.filter fun j ↦ Sum.inr j ∈ S
    have hS_eq : S = S₀.disjSum S₁ := by ext (x | j) <;> simp [S₀, S₁]
    have hS_part : #S = #S₀ + #S₁ := by rw [hS_eq, card_disjSum]
    by_cases hcase : #S ≤ 4 * #S₀
    · have hS₀_le : #S₀ ≤ 160 * m := by omega
      have hcut₀ := bipartiteCloudGraph_interedges_ge (by omega) hspec hlazy S₀ hS₀_le
      have hleft : (#(Rel.interedges G₀.Adj S₀ (univ \ S₀)) : ℝ) ≤
          (#(Rel.interedges G_sum.Adj S (univ \ S)) : ℝ) :=
        Nat.cast_le.mpr (subdivideGraph_interedges_ge_left v hv_inj S)
      have hcase_r : (#S : ℝ) ≤ 4 * (#S₀ : ℝ) := by exact_mod_cast hcase
      dsimp only [α]
      linarith
    · have hright : (120 : ℝ) * (#S₁ : ℝ) ≤
          (120 : ℝ) * (#S₀ : ℝ) + (#(Rel.interedges G_sum.Adj S (univ \ S)) : ℝ) := by
        exact_mod_cast subdivideGraph_interedges_ge_right v hreg_sum S
      have hpart_r : (#S : ℝ) = (#S₀ : ℝ) + (#S₁ : ℝ) := by exact_mod_cast hS_part
      have hcase_r : 4 * (#S₀ : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (by omega : 4 * #S₀ ≤ #S)
      dsimp only [α]
      linarith
  let eV : (CloudV m ⊕ Fin r) ≃ V := Fintype.equivOfCardEq hcard_sum
  have hiso : G_sum ≃g G_sum.map eV.toEmbedding :=
    { toEquiv := eV
      map_rel_iff' := fun {u w} ↦ by
        change (G_sum.map eV.toEmbedding).Adj (eV.toEmbedding u) (eV.toEmbedding w) ↔ G_sum.Adj u w
        rw [_root_.SimpleGraph.map_adj]
        exact ⟨fun ⟨_, _, huw', hu', hw'⟩ ↦
          eV.toEmbedding.injective hu' ▸ eV.toEmbedding.injective hw' ▸ huw',
          fun huw ↦ ⟨u, w, huw, rfl, rfl⟩⟩ }
  exact ⟨G_sum.map eV.toEmbedding, (isEdgeExpander_iff_of_iso hiso).mp hG_sum_exp⟩

end AllOrderEdgeExpanders

/-! ### 3. Vertex-to-Set Distance and Average Exit-Distance Bound -/

section VertexSetDist

/-- Shortest-walk distance from a vertex `x` to a finite vertex subset `S` in `G`, defined as the
minimum of `G.dist x y` over `y ∈ S` when `S` is nonempty, and `0` when `S = ∅`. -/
noncomputable def vertexSetDist {V : Type*} (G : _root_.SimpleGraph V) (x : V) (S : Finset V) : ℕ :=
  if hS : S.Nonempty then S.inf' hS (G.dist x) else 0

/-- The vertex-to-set distance to the empty set is `0`. -/
@[simp]
theorem vertexSetDist_empty {V : Type*} (G : _root_.SimpleGraph V) (x : V) :
    vertexSetDist G x ∅ = 0 := by simp [vertexSetDist]

/-- On a nonempty finite vertex set `S`, `vertexSetDist G x S` equals `S.inf' hS (G.dist x)`. -/
theorem vertexSetDist_eq_inf' {V : Type*} (G : _root_.SimpleGraph V) (x : V) {S : Finset V}
    (hS : S.Nonempty) : vertexSetDist G x S = S.inf' hS (G.dist x) := by
  simp [vertexSetDist, hS]

/-- For any `y ∈ S`, `vertexSetDist G x S ≤ G.dist x y`. -/
theorem vertexSetDist_le_dist {V : Type*} (G : _root_.SimpleGraph V) (x : V) {S : Finset V} {y : V}
    (hy : y ∈ S) : vertexSetDist G x S ≤ G.dist x y := by
  rw [vertexSetDist_eq_inf' G x ⟨y, hy⟩]
  exact Finset.inf'_le _ hy

/-- Every nonempty finite vertex set `S` contains a vertex `y ∈ S` attaining
`vertexSetDist G x S`. -/
theorem exists_mem_dist_eq_vertexSetDist {V : Type*} (G : _root_.SimpleGraph V) (x : V)
    {S : Finset V} (hS : S.Nonempty) : ∃ y ∈ S, G.dist x y = vertexSetDist G x S := by
  rw [vertexSetDist_eq_inf' G x hS]
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hS (G.dist x)
  exact ⟨y, hy, heq.symm⟩

/-- Every vertex belonging to `S` has zero distance to `S`. -/
@[simp]
theorem vertexSetDist_eq_zero_of_mem {V : Type*} (G : _root_.SimpleGraph V) {x : V}
    {S : Finset V} (hx : x ∈ S) : vertexSetDist G x S = 0 :=
  Nat.eq_zero_of_le_zero ((vertexSetDist_le_dist G x hx).trans_eq G.dist_self)

/-- In a connected graph `G`, if `S` is nonempty and `x ∉ S`, then `0 < vertexSetDist G x S`. -/
theorem vertexSetDist_pos_of_notMem {V : Type*} {G : _root_.SimpleGraph V} (hG : G.Connected)
    {x : V} {S : Finset V} (hS : S.Nonempty) (hx : x ∉ S) : 0 < vertexSetDist G x S := by
  obtain ⟨y, hy, heq⟩ := exists_mem_dist_eq_vertexSetDist G x hS
  exact heq ▸ hG.pos_dist_of_ne fun hxy ↦ hx (hxy ▸ hy)

/-- Triangle inequality for vertex-to-set distance in a connected graph:
`vertexSetDist G x S ≤ vertexSetDist G y S + G.dist x y`. -/
theorem vertexSetDist_le_vertexSetDist_add_dist {V : Type*} {G : _root_.SimpleGraph V}
    (hG : G.Connected) (x y : V) (S : Finset V) :
    vertexSetDist G x S ≤ vertexSetDist G y S + G.dist x y := by
  by_cases hS : S.Nonempty
  · obtain ⟨z, hz, heq⟩ := exists_mem_dist_eq_vertexSetDist G y hS
    exact (vertexSetDist_le_dist G x hz).trans (hG.dist_triangle.trans_eq (by rw [heq, add_comm]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, vertexSetDist_empty, vertexSetDist_empty, zero_add]
    exact Nat.zero_le _

/-- Antitonicity of `PaperLib.SimpleGraph.vertexSetDist` under graph inclusion: adding edges to a
connected graph `G₁` does not increase vertex-to-set distances. -/
@[gcongr]
theorem vertexSetDist_anti_of_le {V : Type*} {G₁ G₂ : _root_.SimpleGraph V} (hle : G₁ ≤ G₂)
    (hconn : G₁.Connected) (x : V) (S : Finset V) :
    vertexSetDist G₂ x S ≤ vertexSetDist G₁ x S := by
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, heq⟩ := exists_mem_dist_eq_vertexSetDist G₁ x hS
    exact (vertexSetDist_le_dist G₂ x hy).trans (((hconn x y).dist_anti hle).trans_eq heq)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, vertexSetDist_empty, vertexSetDist_empty]

/-- Average exit-distance bound for edge expanders: in a `(d, α)`-edge expander `G`, for every
vertex subset `U : Finset V` with `2 * #U ≤ Fintype.card V`, the sum of distances from `x ∈ U` to
`Finset.univ \ U` is at most `(1 / α) * #U`. -/
theorem IsEdgeExpander.sum_vertexSetDist_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {d : ℕ} {α : ℝ} (hG : IsEdgeExpander G d α) {U : Finset V}
    (hU : 2 * #U ≤ Fintype.card V) :
    (∑ x ∈ U, (vertexSetDist G x (Finset.univ \ U) : ℝ)) ≤ (1 / α) * (#U : ℝ) := by
  classical
  have hα_pos : 0 < α := hG.alpha_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hG.one_le_degree
  by_cases hU_ne : U.Nonempty
  · have : Nonempty V := Fintype.card_pos_iff.mp (by have := hU_ne.card_pos; omega)
    have hconn : G.Connected := hG.connected
    let W : Finset V := Finset.univ \ U
    have hW_ne : W.Nonempty := by
      have hsum : #U + #W = Fintype.card V := Finset.card_add_card_compl U
      have hU_pos := hU_ne.card_pos
      exact Finset.card_pos.mp (by omega)
    let L : ℕ → Finset V := fun t ↦ U.filter fun x ↦ t + 1 ≤ vertexSetDist G x W
    have hL_zero : L 0 = U := by
      ext x
      simp only [L, Finset.mem_filter, zero_add, and_iff_left_iff_imp]
      exact fun hxU ↦ vertexSetDist_pos_of_notMem hconn hW_ne
        fun h ↦ (Finset.mem_sdiff.mp h).2 hxU
    have hL_anti : ∀ t : ℕ, L (t + 1) ⊆ L t := fun t x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
    let M : ℕ := U.sup fun x ↦ vertexSetDist G x W
    have hL_M : L M = ∅ := by
      ext x
      simp only [L, Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun ⟨hxU, hle⟩ ↦
        absurd (Finset.le_sup (f := fun y ↦ vertexSetDist G y W) hxU) (by omega)
    have hlayer : ∑ x ∈ U, vertexSetDist G x W = ∑ t ∈ Finset.range M, #(L t) := by
      have hterm : ∀ x ∈ U, vertexSetDist G x W =
          ∑ t ∈ Finset.range M, if t + 1 ≤ vertexSetDist G x W then 1 else 0 := fun x hxU ↦ by
        rw [← Finset.card_filter]
        have hsup : vertexSetDist G x W ≤ M :=
          Finset.le_sup (f := fun y ↦ vertexSetDist G y W) hxU
        have hfilt : (Finset.range M).filter (fun t ↦ t + 1 ≤ vertexSetDist G x W) =
            Finset.range (vertexSetDist G x W) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt, Finset.card_range]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.card_filter _ _).symm
    have hstep : ∀ t : ℕ, α * (#(L t) : ℝ) ≤ (#(L t) : ℝ) - (#(L (t + 1)) : ℝ) := fun t ↦ by
      have hexp := hG.interedges_compl_ge
        ((Nat.mul_le_mul_left 2 (Finset.card_le_card
          (Finset.filter_subset (fun x ↦ t + 1 ≤ vertexSetDist G x W) U))).trans hU)
      have hcut_sub : Rel.interedges G.Adj (L t) (Finset.univ \ L t) ⊆
          Rel.interedges G.Adj (L t \ L (t + 1)) Finset.univ := by
        intro ⟨u, v⟩ hp
        rw [Rel.mk_mem_interedges_iff] at hp ⊢
        refine ⟨Finset.mem_sdiff.mpr ⟨hp.1, fun hu1 ↦ ?_⟩, Finset.mem_univ v, hp.2.2⟩
        have hu_dist : t + 2 ≤ vertexSetDist G u W := (Finset.mem_filter.mp hu1).2
        have hv_not : v ∉ L t := (Finset.mem_sdiff.mp hp.2.1).2
        have hv_dist : vertexSetDist G v W ≤ t := by
          by_cases hvU : v ∈ U
          · have hn : ¬(t + 1 ≤ vertexSetDist G v W) :=
              fun h ↦ hv_not (Finset.mem_filter.mpr ⟨hvU, h⟩)
            omega
          · rw [vertexSetDist_eq_zero_of_mem G (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩)]
            exact Nat.zero_le t
        have htri := vertexSetDist_le_vertexSetDist_add_dist hconn u v W
        rw [G.dist_eq_one_iff_adj.mpr hp.2.2] at htri
        omega
      have hnat : #(Rel.interedges G.Adj (L t) (Finset.univ \ L t)) ≤
          d * (#(L t) - #(L (t + 1))) := (Finset.card_le_card hcut_sub).trans_eq (by
        rw [card_interedges_univ_right_of_regular hG.isRegularOfDegree,
          Finset.card_sdiff_of_subset (hL_anti t)])
      have hcut_le : (#(Rel.interedges G.Adj (L t) (Finset.univ \ L t)) : ℝ) ≤
          (d : ℝ) * ((#(L t) : ℝ) - (#(L (t + 1)) : ℝ)) := by
        have hcast : ((d * (#(L t) - #(L (t + 1))) : ℕ) : ℝ) =
            (d : ℝ) * ((#(L t) : ℝ) - (#(L (t + 1)) : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (Finset.card_le_card (hL_anti t))]
        exact hcast ▸ Nat.cast_le.mpr hnat
      exact le_of_mul_le_mul_left (by linarith [hexp.trans hcut_le] :
        (d : ℝ) * (α * (#(L t) : ℝ)) ≤ (d : ℝ) * ((#(L t) : ℝ) - (#(L (t + 1)) : ℝ))) hd_pos
    have hsum_bd : α * ∑ t ∈ Finset.range M, (#(L t) : ℝ) ≤ (#U : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ t ∈ Finset.range M, α * (#(L t) : ℝ)
          ≤ ∑ t ∈ Finset.range M, ((#(L t) : ℝ) - (#(L (t + 1)) : ℝ)) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
        _ = (#(L 0) : ℝ) - (#(L M) : ℝ) := Finset.sum_range_sub' (fun t ↦ (#(L t) : ℝ)) M
        _ = (#U : ℝ) := by rw [hL_zero, hL_M, Finset.card_empty, Nat.cast_zero, sub_zero]
    have hlayer_real :
        (∑ x ∈ U, (vertexSetDist G x W : ℝ)) = ∑ t ∈ Finset.range M, (#(L t) : ℝ) := by
      exact_mod_cast hlayer
    rw [hlayer_real, one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU_ne]
    simp

end VertexSetDist

/-! ### 4. Private Concrete Sharpness Benchmarks on `Fin 4` -/

private theorem isEdgeExpander_top_fin_four :
    IsEdgeExpander (⊤ : _root_.SimpleGraph (Fin 4)) 3 (1 / 2) := by
  rw [isEdgeExpander_iff]
  have hreg : (⊤ : _root_.SimpleGraph (Fin 4)).IsRegularOfDegree 3 :=
    fun v ↦ by fin_cases v <;> decide
  refine ⟨by decide, by norm_num, by norm_num, hreg, fun S hS ↦ ?_⟩
  rw [Fintype.card_fin] at hS
  have hinter : Rel.interedges (⊤ : _root_.SimpleGraph (Fin 4)).Adj S (Finset.univ \ S) =
      S ×ˢ (Finset.univ \ S) := by
    ext ⟨u, v⟩
    simp only [Rel.mk_mem_interedges_iff, mem_product, mem_sdiff, mem_univ, true_and,
      _root_.SimpleGraph.top_adj, ne_eq]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun huv ↦ hv (huv ▸ hu)⟩⟩
  have hcard : #(Rel.interedges (⊤ : _root_.SimpleGraph (Fin 4)).Adj S (Finset.univ \ S)) =
      #S * (4 - #S) := by
    rw [hinter, card_product, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  have hle4 : #S ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
  have hnat : 2 * #S ≤ #S * (4 - #S) :=
    Nat.mul_comm 2 #S ▸ Nat.mul_le_mul_left #S (by omega : 2 ≤ 4 - #S)
  have hreal : (2 : ℝ) * (#S : ℝ) ≤
      (#(Rel.interedges (⊤ : _root_.SimpleGraph (Fin 4)).Adj S (Finset.univ \ S)) : ℝ) := by
    rw [hcard]
    exact_mod_cast hnat
  linarith

private theorem not_isEdgeExpander_bot_fin_four :
    ¬IsEdgeExpander (⊥ : _root_.SimpleGraph (Fin 4)) 3 (1 / 2) := by
  intro h
  have hdeg := h.isRegularOfDegree (0 : Fin 4)
  simp at hdeg

private theorem not_isEdgeExpander_top_fin_four_three_quarters :
    ¬IsEdgeExpander (⊤ : _root_.SimpleGraph (Fin 4)) 3 (3 / 4) := by
  intro h
  let S : Finset (Fin 4) := {0, 1}
  have hbd := h.interedges_compl_ge (S := S) (by decide)
  have hcardS : #S = 2 := by decide
  have hcut :
      #(Rel.interedges (⊤ : _root_.SimpleGraph (Fin 4)).Adj S (Finset.univ \ S)) = 4 := by decide
  rw [hcardS, hcut] at hbd
  norm_num at hbd

end PaperLib.SimpleGraph
