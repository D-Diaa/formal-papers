/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.TaitSpanningTree
public import TauCeti.KnotTheory.BraidWord.PDCode

import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.MultigraphMatrixTree
import PaperLib.KnotTheory.PDCode.Alternating
import PaperLib.KnotTheory.PDCode.RegularIsotopy
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.Alexander.Ideal
import TauCeti.KnotTheory.Burau.Alexander
import TauCeti.KnotTheory.Burau.Basic
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.Trefoil

/-!
# Whitney `2`-Switch Invariance and Alternating Tait-Graph Computations

Building on `TaitSpanningTree`, this module develops the graph-theoretic Whitney `2`-switch
construction (`IsTwoSeparation`, `IsTwoSeparation.IsNontrivial`, `whitneyTwoSwitch`) and proves
that Whitney `2`-switches preserve the spanning-tree set `spanningTreeSets`, spanning-tree count
`spanningTreeCount`, and (for connected planar alternating diagrams with `1 ≤ n`) the Fox
determinant `foxDeterminant` under nontrivial Tait-graph Whitney `2`-switches
(`IsTaitGraphWhitneyTwoSwitch`), all under standard Lean axioms. It also computes the
checkerboard Tait spanning-tree counts, Fox determinants, Alexander polynomials, and loop/bridge
properties on `rightHandedTrefoilPDCode`, `figureEightDiagram`, and `PDCode.kink`.
-/

public section

open scoped Graph LaurentPolynomial

namespace PaperLib.KnotTheory.Alternating

open KnotTheory.AlternatingKauffmanAlex Set Matrix TauCeti TauCeti.PDCode

/-! ### 1. Whitney `2`-Switch and Tait-Graph `2`-Switch Invariance -/

section WhitneySwitchAndFlype

/-- A `2`-separation `(V₁, V₂, E₁, E₂)` of a multigraph `G` across vertices `u, v ∈ V(G)`. -/
@[ext]
structure IsTwoSeparation {α β : Type*} (G : Graph α β) (u v : α) where
  /-- Left vertex part containing `u, v`. -/
  V₁ : Set α
  /-- Right vertex part containing `u, v`. -/
  V₂ : Set α
  /-- Left edge part. -/
  E₁ : Set β
  /-- Right edge part. -/
  E₂ : Set β
  /-- `u` lies in `V(G)`. -/
  hu : u ∈ V(G)
  /-- `v` lies in `V(G)`. -/
  hv : v ∈ V(G)
  /-- Vertex partition union `V₁ ∪ V₂ = V(G)`. -/
  union_V : V₁ ∪ V₂ = V(G)
  /-- Separating intersection `V₁ ∩ V₂ = {u, v}`. -/
  inter_V : V₁ ∩ V₂ = {u, v}
  /-- Edge partition union `E₁ ∪ E₂ = E(G)`. -/
  union_E : E₁ ∪ E₂ = E(G)
  /-- Disjoint edge parts. -/
  disjoint_E : Disjoint E₁ E₂
  /-- Every edge in `E₁` has both endpoints in `V₁`. -/
  ends_E₁ : ∀ ⦃e x y⦄, e ∈ E₁ → G.IsLink e x y → x ∈ V₁ ∧ y ∈ V₁
  /-- Every edge in `E₂` has both endpoints in `V₂`. -/
  ends_E₂ : ∀ ⦃e x y⦄, e ∈ E₂ → G.IsLink e x y → x ∈ V₂ ∧ y ∈ V₂

/-- A `2`-separation `sep : IsTwoSeparation G u v` is **nontrivial** when the separating vertices
`u` and `v` are distinct and both edge parts `sep.E₁` and `sep.E₂` are nonempty. -/
@[expose] def IsTwoSeparation.IsNontrivial {α β : Type*} {G : Graph α β} {u v : α}
    (sep : IsTwoSeparation G u v) : Prop :=
  u ≠ v ∧ sep.E₁.Nonempty ∧ sep.E₂.Nonempty

/-- Unfolding characterization of `IsTwoSeparation.IsNontrivial`. -/
theorem IsTwoSeparation.isNontrivial_iff {α β : Type*} {G : Graph α β} {u v : α}
    (sep : IsTwoSeparation G u v) :
    sep.IsNontrivial ↔ u ≠ v ∧ sep.E₁.Nonempty ∧ sep.E₂.Nonempty := Iff.rfl

private def swapPair {α : Type*} [DecidableEq α] (u v x : α) : α :=
  if x = u then v else if x = v then u else x

private lemma swapPair_involutive {α : Type*} [DecidableEq α] (u v : α) :
    Function.Involutive (swapPair u v) := fun x ↦ by
  dsimp [swapPair]; by_cases h1 : x = u
  · rw [h1]; by_cases h2 : u = v <;> simp [h2]
  · by_cases h2 : x = v <;> simp [h1, h2]

private lemma swapPair_mem_of_mem_V₂ {α β : Type*} [DecidableEq α] {G : Graph α β} {u v : α}
    (sep : IsTwoSeparation G u v) {x : α} (hx : x ∈ sep.V₂) : swapPair u v x ∈ sep.V₂ := by
  have huV₂ : u ∈ sep.V₂ := (sep.inter_V ▸ (by simp : u ∈ ({u, v} : Set α))).2
  have hvV₂ : v ∈ sep.V₂ := (sep.inter_V ▸ (by simp : v ∈ ({u, v} : Set α))).2
  dsimp [swapPair]; split_ifs <;> assumption

private lemma swapPair_eq_self_of_not_uv {α : Type*} [DecidableEq α] {u v x : α}
    (hxu : x ≠ u) (hxv : x ≠ v) : swapPair u v x = x := by simp [swapPair, hxu, hxv]

/-- **Whitney `2`-switch** of `G` along a `2`-separation `sep : IsTwoSeparation G u v`, obtained by
swapping `u ↔ v` on the endpoints of all edges in `sep.E₂`. -/
@[expose] def whitneyTwoSwitch {α β : Type*} [DecidableEq α] (G : Graph α β) {u v : α}
    (sep : IsTwoSeparation G u v) : Graph α β where
  vertexSet := V(G)
  edgeSet := E(G)
  IsLink e x y :=
    (e ∈ sep.E₂ ∧ G.IsLink e (if x = u then v else if x = v then u else x)
        (if y = u then v else if y = v then u else y)) ∨
      (e ∉ sep.E₂ ∧ G.IsLink e x y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨he, hl⟩ ↦ Or.inl ⟨he, hl.symm⟩)
    fun ⟨he, hl⟩ ↦ Or.inr ⟨he, hl.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨he2, h1⟩ | ⟨he2, h1⟩ <;> rcases h2 with ⟨he2', h2⟩ | ⟨he2', h2⟩
    · rcases h1.left_eq_or_eq h2 with h | h
      · exact Or.inl ((swapPair_involutive u v).injective h)
      · exact Or.inr ((swapPair_involutive u v).injective h)
    · exact (he2' he2).elim
    · exact (he2 he2').elim
    · exact h1.left_eq_or_eq h2
  edge_mem_iff_exists_isLink e := ⟨fun he ↦ by
    obtain ⟨x, y, hlk⟩ := (G.edge_mem_iff_exists_isLink e).mp he
    by_cases he2 : e ∈ sep.E₂
    · refine ⟨swapPair u v x, swapPair u v y, Or.inl ⟨he2, ?_⟩⟩
      change G.IsLink e (swapPair u v (swapPair u v x)) (swapPair u v (swapPair u v y))
      rw [swapPair_involutive u v x, swapPair_involutive u v y]; exact hlk
    · exact ⟨x, y, Or.inr ⟨he2, hlk⟩⟩,
    fun ⟨_, _, h⟩ ↦ h.elim (fun p ↦ p.2.edge_mem) fun p ↦ p.2.edge_mem⟩
  left_mem_of_isLink e x y h := by
    rcases h with ⟨he2, h⟩ | ⟨_, h⟩
    · have hx2 : swapPair u v x ∈ sep.V₂ := (sep.ends_E₂ he2 h).1
      rw [← swapPair_involutive u v x]
      exact sep.union_V ▸ Or.inr (swapPair_mem_of_mem_V₂ sep hx2)
    · exact h.left_mem

/-- The vertex set of `whitneyTwoSwitch G sep` equals `V(G)`. -/
@[simp] theorem whitneyTwoSwitch_vertexSet {α β : Type*} [DecidableEq α] (G : Graph α β)
    {u v : α} (sep : IsTwoSeparation G u v) : V(whitneyTwoSwitch G sep) = V(G) := rfl

/-- The edge set of `whitneyTwoSwitch G sep` equals `E(G)`. -/
@[simp] theorem whitneyTwoSwitch_edgeSet {α β : Type*} [DecidableEq α] (G : Graph α β)
    {u v : α} (sep : IsTwoSeparation G u v) : E(whitneyTwoSwitch G sep) = E(G) := rfl

/-- Link incidence characterization for `whitneyTwoSwitch G sep`. -/
theorem whitneyTwoSwitch_isLink_iff {α β : Type*} [DecidableEq α] (G : Graph α β)
    {u v : α} (sep : IsTwoSeparation G u v) (e : β) (x y : α) :
    (whitneyTwoSwitch G sep).IsLink e x y ↔
      (e ∈ sep.E₂ ∧ G.IsLink e (if x = u then v else if x = v then u else x)
        (if y = u then v else if y = v then u else y)) ∨
      (e ∉ sep.E₂ ∧ G.IsLink e x y) := Iff.rfl

/-- The induced `2`-separation of `whitneyTwoSwitch G sep` across `{u, v}` with the same vertex
and edge parts. -/
def IsTwoSeparation.switch {α β : Type*} [DecidableEq α] {G : Graph α β} {u v : α}
    (sep : IsTwoSeparation G u v) : IsTwoSeparation (whitneyTwoSwitch G sep) u v where
  V₁ := sep.V₁
  V₂ := sep.V₂
  E₁ := sep.E₁
  E₂ := sep.E₂
  hu := sep.hu
  hv := sep.hv
  union_V := sep.union_V
  inter_V := sep.inter_V
  union_E := sep.union_E
  disjoint_E := sep.disjoint_E
  ends_E₁ e x y he hlk := by
    rw [whitneyTwoSwitch_isLink_iff] at hlk
    exact hlk.elim (fun ⟨he2, _⟩ ↦ (sep.disjoint_E.notMem_of_mem_left he he2).elim)
      fun ⟨_, h⟩ ↦ sep.ends_E₁ he h
  ends_E₂ e x y he hlk := by
    rw [whitneyTwoSwitch_isLink_iff] at hlk
    rcases hlk with ⟨_, hlk⟩ | ⟨he2, _⟩
    · have hsw := sep.ends_E₂ he hlk
      have h1 : swapPair u v (swapPair u v x) ∈ sep.V₂ := swapPair_mem_of_mem_V₂ sep hsw.1
      have h2 : swapPair u v (swapPair u v y) ∈ sep.V₂ := swapPair_mem_of_mem_V₂ sep hsw.2
      rw [swapPair_involutive] at h1 h2
      exact ⟨h1, h2⟩
    · exact (he2 he).elim

/-- The switched `2`-separation `sep.switch` is nontrivial iff `sep` is nontrivial. -/
@[simp] theorem IsTwoSeparation.switch_isNontrivial {α β : Type*} [DecidableEq α] {G : Graph α β}
    {u v : α} (sep : IsTwoSeparation G u v) : sep.switch.IsNontrivial ↔ sep.IsNontrivial :=
  Iff.rfl

/-- Performing the same Whitney `2`-switch twice recovers the original multigraph `G`. -/
theorem whitneyTwoSwitch_involutive {α β : Type*} [DecidableEq α] (G : Graph α β)
    {u v : α} (sep : IsTwoSeparation G u v) :
    whitneyTwoSwitch (whitneyTwoSwitch G sep) sep.switch = G := by
  refine Graph.ext
    ((whitneyTwoSwitch_vertexSet (whitneyTwoSwitch G sep) sep.switch).trans
      (whitneyTwoSwitch_vertexSet G sep))
    fun e x y ↦ ?_
  rw [whitneyTwoSwitch_isLink_iff, whitneyTwoSwitch_isLink_iff]
  change (e ∈ sep.E₂ ∧ (e ∈ sep.E₂ ∧
    G.IsLink e (swapPair u v (swapPair u v x)) (swapPair u v (swapPair u v y)) ∨
      e ∉ sep.E₂ ∧ G.IsLink e (swapPair u v x) (swapPair u v y))) ∨
    (e ∉ sep.E₂ ∧ (e ∈ sep.E₂ ∧ G.IsLink e (swapPair u v x) (swapPair u v y) ∨
      e ∉ sep.E₂ ∧ G.IsLink e x y)) ↔ G.IsLink e x y
  rw [swapPair_involutive u v x, swapPair_involutive u v y]
  by_cases he2 : e ∈ sep.E₂ <;> simp [he2]

private lemma whitneyTwoSwitch_path_in_part {α β : Type*} {G : Graph α β} {u v : α}
    (Va Vb : Set α) (Ea Eb : Set β) (hUV : Va ∪ Vb = V(G)) (hIV : Va ∩ Vb = {u, v})
    (hUE : Ea ∪ Eb = E(G)) (hEa : ∀ ⦃e x y⦄, e ∈ Ea → G.IsLink e x y → x ∈ Va ∧ y ∈ Va)
    (hEb : ∀ ⦃e x y⦄, e ∈ Eb → G.IsLink e x y → x ∈ Vb ∧ y ∈ Vb) (T : Set β)
    ⦃a b : α⦄ (q : (G.restrict T).Walk a b) (hq : q.IsPath) (ha : a ∈ Va)
    (ha_n : a ∉ ({u, v} : Set α))
    (hav : ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ ({u, v} : Set α)) :
    ((G.restrict T).deleteEdges Eb).Reachable a b := by
  have hVdel : V((G.restrict T).deleteEdges Eb) = V(G) := by
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_restrict]
  induction q with
  | nil => exact Graph.Reachable.refl (hVdel ▸ hUV ▸ Or.inl ha)
  | @cons x z y e he r ih =>
    have he_b : e ∉ Eb := fun h ↦ ha_n (hIV ▸ ⟨ha, (hEb h he.2).1⟩)
    have hz_a : z ∈ Va := (hEa ((hUE ▸ he.2.edge_mem).resolve_right he_b) he.2).2
    have hlk_del : ((G.restrict T).deleteEdges Eb).IsLink e x z := ⟨he, he_b⟩
    obtain ⟨hr, hxs⟩ := (Graph.Walk.isPath_cons e he r).mp hq
    by_cases hzy : z = y
    · subst hzy; exact hlk_del.reachable
    · exact hlk_del.reachable.trans (ih hr hz_a
        (hav z (by simp [Graph.Walk.start_mem_support]) (fun h ↦ hxs (h ▸ r.start_mem_support)) hzy)
        fun w hw _ hwy ↦ hav w (by simp [hw]) (fun h ↦ hxs (h ▸ hw)) hwy)

private lemma whitneyTwoSwitch_reach_part {α β : Type*} {G : Graph α β} {u v : α}
    (Va Vb : Set α) (Ea Eb : Set β) (hUV : Va ∪ Vb = V(G)) (hIV : Va ∩ Vb = {u, v})
    (hUE : Ea ∪ Eb = E(G)) (hEa : ∀ ⦃e x y⦄, e ∈ Ea → G.IsLink e x y → x ∈ Va ∧ y ∈ Va)
    (hEb : ∀ ⦃e x y⦄, e ∈ Eb → G.IsLink e x y → x ∈ Vb ∧ y ∈ Vb) (T : Set β)
    (hConn : (G.restrict T).Connected) (huV : u ∈ V(G.restrict T))
    {x : α} (hx : x ∈ Va) (hxu : x ≠ u) (hxv : x ≠ v) :
    ((G.restrict T).deleteEdges Eb).Reachable x u ∨
      ((G.restrict T).deleteEdges Eb).Reachable x v := by
  obtain ⟨p, hp⟩ := (hConn.reachable (by rw [Graph.vertexSet_restrict, ← hUV]; exact Or.inl hx)
    huV).exists_isPath
  obtain ⟨z, q, hq, hzuv, hqavoid, _, _⟩ :=
    hp.exists_initialSegment_to_set (S := ({u, v} : Set α)) (Set.mem_insert u {v})
  have hxz := whitneyTwoSwitch_path_in_part Va Vb Ea Eb hUV hIV hUE hEa hEb T q hq hx
    (by simp [hxu, hxv]) hqavoid
  rcases hzuv with hzu | hzv
  · exact Or.inl (hzu ▸ hxz)
  · exact Or.inr (hzv ▸ hxz)

private lemma whitneyTwoSwitch_connected_aux {α β : Type*} [DecidableEq α] {G : Graph α β}
    {u v : α} (sep : IsTwoSeparation G u v) {T : Set β} (hConn : (G.restrict T).Connected) :
    ((whitneyTwoSwitch G sep).restrict T).Connected := by
  let H := G.restrict T; let H' := (whitneyTwoSwitch G sep).restrict T
  let H₁ := H.deleteEdges sep.E₂; let H₂ := H.deleteEdges sep.E₁
  have hVH : V(H) = V(G) := Graph.vertexSet_restrict G T
  have hVH' : V(H') = V(G) := by rw [Graph.vertexSet_restrict, whitneyTwoSwitch_vertexSet]
  have hVH1 : V(H₁) = V(G) := by rw [Graph.vertexSet_deleteEdges, hVH]
  have hVH2 : V(H₂) = V(G) := by rw [Graph.vertexSet_deleteEdges, hVH]
  have hlift1 : ∀ {a b : α}, H₁.Reachable a b → H'.Reachable a b := fun hr ↦ by
    obtain ⟨ha, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr; induction p with
    | nil => exact Graph.Reachable.refl (by rw [hVH']; exact hVH1 ▸ ha)
    | @cons x z y e he _ ih =>
      exact (show H'.IsLink e x z from ⟨he.1.1, Or.inr ⟨he.2, he.1.2⟩⟩).reachable.trans
        (ih (by rw [hVH1]; exact he.1.2.right_mem))
  have hlift2 : ∀ {a b : α}, H₂.Reachable a b → H'.Reachable (swapPair u v a) (swapPair u v b) :=
    fun hr ↦ by
    obtain ⟨ha, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    have hu2 : u ∈ sep.V₂ := (sep.inter_V ▸ (by simp : u ∈ ({u, v} : Set α))).2
    have hv2 : v ∈ sep.V₂ := (sep.inter_V ▸ (by simp : v ∈ ({u, v} : Set α))).2
    have hVswap : ∀ c ∈ V(G), swapPair u v c ∈ V(H') := fun c hc ↦ by
      rw [hVH']; by_cases hc2 : c ∈ sep.V₂
      · exact sep.union_V ▸ Or.inr (swapPair_mem_of_mem_V₂ sep hc2)
      · rw [swapPair_eq_self_of_not_uv (fun h ↦ hc2 (by rw [h]; exact hu2))
          (fun h ↦ hc2 (by rw [h]; exact hv2))]; exact hc
    induction p with
    | nil => exact Graph.Reachable.refl (hVswap _ (hVH2 ▸ ha))
    | @cons x z y e he _ ih =>
      have he2 : e ∈ sep.E₂ := (sep.union_E ▸ he.1.2.edge_mem).resolve_left he.2
      have hlkG : G.IsLink e (swapPair u v (swapPair u v x)) (swapPair u v (swapPair u v z)) := by
        rw [swapPair_involutive u v x, swapPair_involutive u v z]; exact he.1.2
      exact (show H'.IsLink e (swapPair u v x) (swapPair u v z) from
        ⟨he.1.1, Or.inl ⟨he2, hlkG⟩⟩).reachable.trans (ih (by rw [hVH2]; exact he.1.2.right_mem))
  have huV : u ∈ V(H) := hVH ▸ sep.hu; have hvV : v ∈ V(H) := hVH ▸ sep.hv
  have huv_H' : H'.Reachable u v := by
    by_cases huv : u = v
    · subst huv; exact Graph.Reachable.refl (hVH' ▸ sep.hu)
    · obtain ⟨p, hp⟩ := (hConn.reachable huV hvV).exists_isPath
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ c _ e he r =>
        obtain ⟨hr, husr⟩ := (Graph.Walk.isPath_cons e he r).mp hp
        obtain ⟨z, q, hq, hzuv, hqavoid, hqsupp, _⟩ :=
          hr.exists_initialSegment_to_set (S := ({u, v} : Set α)) (Set.mem_insert_of_mem u rfl)
        have hzv : z = v := hzuv.resolve_left fun h ↦ husr (hqsupp (h ▸ q.end_mem_support))
        subst hzv
        by_cases hcv : c = z
        · subst hcv; rcases (sep.union_E ▸ he.2.edge_mem) with he1 | he2
          · exact hlift1 (show H₁.IsLink e u c from
              ⟨he, sep.disjoint_E.notMem_of_mem_left he1⟩).reachable
          · have hsw := hlift2 (show H₂.IsLink e u c from
              ⟨he, sep.disjoint_E.notMem_of_mem_right he2⟩).reachable
            simpa [swapPair, Ne.symm huv] using hsw.symm
        · have hcu : c ≠ u := fun h ↦ husr (h ▸ r.start_mem_support)
          have hc_n : c ∉ ({u, z} : Set α) := by simp [hcu, hcv]
          rcases (sep.union_V ▸ (hVH ▸ he.2.right_mem)) with hc1 | hc2
          · have he2 : e ∉ sep.E₂ := fun h ↦ hc_n (sep.inter_V ▸ ⟨hc1, (sep.ends_E₂ h he.2).2⟩)
            exact hlift1 ((show H₁.IsLink e u c from ⟨he, he2⟩).reachable.trans
              (whitneyTwoSwitch_path_in_part sep.V₁ sep.V₂ sep.E₁ sep.E₂ sep.union_V sep.inter_V
                sep.union_E sep.ends_E₁ sep.ends_E₂ T q hq hc1 hc_n hqavoid))
          · have he1 : e ∉ sep.E₁ := fun h ↦ hc_n (sep.inter_V ▸ ⟨(sep.ends_E₁ h he.2).2, hc2⟩)
            have hsw := hlift2 ((show H₂.IsLink e u c from ⟨he, he1⟩).reachable.trans
              (whitneyTwoSwitch_path_in_part sep.V₂ sep.V₁ sep.E₂ sep.E₁
                (Set.union_comm _ _ ▸ sep.union_V) (Set.inter_comm _ _ ▸ sep.inter_V)
                (Set.union_comm _ _ ▸ sep.union_E) sep.ends_E₂ sep.ends_E₁ T q hq hc2 hc_n
                hqavoid))
            simpa [swapPair, Ne.symm huv] using hsw.symm
  have hreach_V1 : ∀ x ∈ sep.V₁, H'.Reachable x u := fun x hx1 ↦ by
    by_cases hxu : x = u; · subst hxu; exact Graph.Reachable.refl (hVH' ▸ sep.hu)
    by_cases hxv : x = v; · subst hxv; exact huv_H'.symm
    rcases whitneyTwoSwitch_reach_part sep.V₁ sep.V₂ sep.E₁ sep.E₂ sep.union_V sep.inter_V
        sep.union_E sep.ends_E₁ sep.ends_E₂ T hConn huV hx1 hxu hxv with h | h
    · exact hlift1 h
    · exact (hlift1 h).trans huv_H'.symm
  have hreach_V2 : ∀ x ∈ sep.V₂, H'.Reachable x u := fun x hx2 ↦ by
    let y := swapPair u v x
    have hy2 : y ∈ sep.V₂ := swapPair_mem_of_mem_V₂ sep hx2
    have hy_eq : swapPair u v y = x := swapPair_involutive u v x
    have hsu : swapPair u v u = v := by simp [swapPair]
    have hsv : swapPair u v v = u := by dsimp [swapPair]; by_cases hvu : v = u <;> simp [hvu]
    by_cases hyu : y = u
    · rw [← hy_eq, hyu, hsu]; exact huv_H'.symm
    · by_cases hyv : y = v
      · have hxv : x = u := by rw [← hy_eq, hyv, hsv]
        subst hxv; exact Graph.Reachable.refl (hVH' ▸ sep.hu)
      · rcases whitneyTwoSwitch_reach_part sep.V₂ sep.V₁ sep.E₂ sep.E₁
            (Set.union_comm _ _ ▸ sep.union_V) (Set.inter_comm _ _ ▸ sep.inter_V)
            (Set.union_comm _ _ ▸ sep.union_E) sep.ends_E₂ sep.ends_E₁ T hConn huV hy2 hyu hyv
            with h | h
        · have hyz := hlift2 h; rw [hy_eq, hsu] at hyz; exact hyz.trans huv_H'.symm
        · have hyz := hlift2 h; rwa [hy_eq, hsv] at hyz
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨u, hVH' ▸ sep.hu⟩, fun a b ha hb ↦ ?_⟩
  exact ((sep.union_V ▸ (hVH' ▸ ha)).elim (hreach_V1 a) (hreach_V2 a)).trans
    ((sep.union_V ▸ (hVH' ▸ hb)).elim (hreach_V1 b) (hreach_V2 b)).symm

/-- A Whitney `2`-switch preserves the exact set of spanning-tree edge sets. -/
theorem whitneyTwoSwitch_spanningTreeSets_eq {α β : Type*} [DecidableEq α] (G : Graph α β)
    {u v : α} (sep : IsTwoSeparation G u v) :
    spanningTreeSets (whitneyTwoSwitch G sep) = spanningTreeSets G := by
  ext T
  simp only [mem_spanningTreeSets_iff, whitneyTwoSwitch_vertexSet, whitneyTwoSwitch_edgeSet]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hConn' ↦ ?_, fun hConn ↦ ?_⟩
  · have h := whitneyTwoSwitch_connected_aux sep.switch hConn'
    rwa [whitneyTwoSwitch_involutive G sep] at h
  · exact whitneyTwoSwitch_connected_aux sep hConn

/-- A Whitney `2`-switch preserves the spanning-tree count `τ(G)`. -/
theorem whitneyTwoSwitch_spanningTreeCount_eq {α β : Type*} [DecidableEq α] (G : Graph α β)
    {u v : α} (sep : IsTwoSeparation G u v) :
    spanningTreeCount (whitneyTwoSwitch G sep) = spanningTreeCount G := by
  rw [spanningTreeCount_def, spanningTreeCount_def, whitneyTwoSwitch_spanningTreeSets_eq G sep]

/-- Two alternating diagrams `D₁, D₂ : PDCode n` are related by a **nontrivial Tait-graph
Whitney `2`-switch** when `blackTaitMultigraph D₂ h₂` is isomorphic to a Whitney `2`-switch of
`blackTaitMultigraph D₁ h₁` along a nontrivial `2`-separation (`u ≠ v`, `sep.E₁.Nonempty`,
`sep.E₂.Nonempty`). -/
@[expose] def IsTaitGraphWhitneyTwoSwitch {n : ℕ} (D₁ D₂ : PDCode n) (h₁ : D₁.IsAlternating)
    (h₂ : D₂.IsAlternating) : Prop :=
  ∃ (u v : BlackFace D₁ h₁) (sep : IsTwoSeparation (blackTaitMultigraph D₁ h₁) u v),
    sep.IsNontrivial ∧
      Nonempty (Graph.Iso (whitneyTwoSwitch (blackTaitMultigraph D₁ h₁) sep)
        (blackTaitMultigraph D₂ h₂))

/-- Definitional unfolding of `IsTaitGraphWhitneyTwoSwitch`. -/
theorem isTaitGraphWhitneyTwoSwitch_def {n : ℕ} (D₁ D₂ : PDCode n) (h₁ : D₁.IsAlternating)
    (h₂ : D₂.IsAlternating) :
    IsTaitGraphWhitneyTwoSwitch D₁ D₂ h₁ h₂ =
      (∃ (u v : BlackFace D₁ h₁) (sep : IsTwoSeparation (blackTaitMultigraph D₁ h₁) u v),
        sep.IsNontrivial ∧
          Nonempty (Graph.Iso (whitneyTwoSwitch (blackTaitMultigraph D₁ h₁) sep)
            (blackTaitMultigraph D₂ h₂))) := rfl

private lemma swapPair_comm_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (u v x : α) :
    e (swapPair u v x) = swapPair (e u) (e v) (e x) := by
  dsimp [swapPair]
  by_cases h1 : x = u
  · simp [h1]
  · by_cases h2 : x = v
    · have hvu : v ≠ u := fun h ↦ h1 (h2.trans h)
      simp [h2, hvu, e.injective.eq_iff]
    · simp [h1, h2, e.injective.eq_iff]

/-- Being related by a nontrivial Tait-graph Whitney `2`-switch is symmetric. -/
theorem IsTaitGraphWhitneyTwoSwitch.symm {n : ℕ} {D₁ D₂ : PDCode n} {h₁ : D₁.IsAlternating}
    {h₂ : D₂.IsAlternating} (hF : IsTaitGraphWhitneyTwoSwitch D₁ D₂ h₁ h₂) :
    IsTaitGraphWhitneyTwoSwitch D₂ D₁ h₂ h₁ := by
  rcases hF with ⟨u, v, sep, hnt, ⟨iso⟩⟩
  let G₁ := blackTaitMultigraph D₁ h₁
  let G₂ := blackTaitMultigraph D₂ h₂
  let G₁' := whitneyTwoSwitch G₁ sep
  have hVG₁' : V(G₁') = Set.univ :=
    (whitneyTwoSwitch_vertexSet G₁ sep).trans (blackTaitMultigraph_vertexSet D₁ h₁)
  have hEG₁' : E(G₁') = Set.univ :=
    (whitneyTwoSwitch_edgeSet G₁ sep).trans (blackTaitMultigraph_edgeSet D₁ h₁)
  have hVG₂ : V(G₂) = Set.univ := blackTaitMultigraph_vertexSet D₂ h₂
  have hEG₂ : E(G₂) = Set.univ := blackTaitMultigraph_edgeSet D₂ h₂
  let eV : BlackFace D₁ h₁ ≃ BlackFace D₂ h₂ :=
    { toFun := fun x ↦ (iso.vertexEquiv ⟨x, hVG₁' ▸ Set.mem_univ x⟩).1
      invFun := fun y ↦ (iso.vertexEquiv.symm ⟨y, hVG₂ ▸ Set.mem_univ y⟩).1
      left_inv := fun x ↦ by
        have h := iso.vertexEquiv.left_inv ⟨x, hVG₁' ▸ Set.mem_univ x⟩
        exact congrArg Subtype.val h
      right_inv := fun y ↦ by
        have h := iso.vertexEquiv.right_inv ⟨y, hVG₂ ▸ Set.mem_univ y⟩
        exact congrArg Subtype.val h }
  let eE : Fin n ≃ Fin n :=
    { toFun := fun e ↦ (iso.edgeEquiv ⟨e, hEG₁' ▸ Set.mem_univ e⟩).1
      invFun := fun e ↦ (iso.edgeEquiv.symm ⟨e, hEG₂ ▸ Set.mem_univ e⟩).1
      left_inv := fun e ↦ by
        have h := iso.edgeEquiv.left_inv ⟨e, hEG₁' ▸ Set.mem_univ e⟩
        exact congrArg Subtype.val h
      right_inv := fun e ↦ by
        have h := iso.edgeEquiv.right_inv ⟨e, hEG₂ ▸ Set.mem_univ e⟩
        exact congrArg Subtype.val h }
  have hlink : ∀ e x y, G₁'.IsLink e x y ↔ G₂.IsLink (eE e) (eV x) (eV y) := fun e x y ↦
    (iso.map_isLink_iff ⟨e, hEG₁' ▸ Set.mem_univ e⟩ ⟨x, hVG₁' ▸ Set.mem_univ x⟩
      ⟨y, hVG₁' ▸ Set.mem_univ y⟩).symm
  let sep' := sep.switch
  let sep₂ : IsTwoSeparation G₂ (eV u) (eV v) :=
    { V₁ := eV '' sep'.V₁
      V₂ := eV '' sep'.V₂
      E₁ := eE '' sep'.E₁
      E₂ := eE '' sep'.E₂
      hu := hVG₂ ▸ Set.mem_univ _
      hv := hVG₂ ▸ Set.mem_univ _
      union_V := by
        rw [← Set.image_union, sep'.union_V, hVG₁', Set.image_univ_of_surjective eV.surjective,
          hVG₂]
      inter_V := by
        rw [← Set.image_inter eV.injective, sep'.inter_V, Set.image_insert_eq,
          Set.image_singleton]
      union_E := by
        rw [← Set.image_union, sep'.union_E, hEG₁', Set.image_univ_of_surjective eE.surjective,
          hEG₂]
      disjoint_E := Set.disjoint_image_iff eE.injective |>.mpr sep'.disjoint_E
      ends_E₁ := fun e x y he hlk ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hlk' : G₁'.IsLink e₀ (eV.symm x) (eV.symm y) := by
          rw [hlink]; simpa [eV.apply_symm_apply] using hlk
        have hxy := sep'.ends_E₁ he₀ hlk'
        exact ⟨⟨eV.symm x, hxy.1, eV.apply_symm_apply x⟩,
          ⟨eV.symm y, hxy.2, eV.apply_symm_apply y⟩⟩
      ends_E₂ := fun e x y he hlk ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hlk' : G₁'.IsLink e₀ (eV.symm x) (eV.symm y) := by
          rw [hlink]; simpa [eV.apply_symm_apply] using hlk
        have hxy := sep'.ends_E₂ he₀ hlk'
        exact ⟨⟨eV.symm x, hxy.1, eV.apply_symm_apply x⟩,
          ⟨eV.symm y, hxy.2, eV.apply_symm_apply y⟩⟩ }
  have hnt₂ : sep₂.IsNontrivial :=
    ⟨fun h ↦ hnt.1 (eV.injective h), hnt.2.1.image eE, hnt.2.2.image eE⟩
  have hinv : whitneyTwoSwitch G₁' sep' = G₁ := whitneyTwoSwitch_involutive G₁ sep
  have hG₁_lk : ∀ e x y, G₁.IsLink e x y ↔ (whitneyTwoSwitch G₁' sep').IsLink e x y :=
    fun e x y ↦ by rw [hinv]
  let iso₂ : Graph.Iso (whitneyTwoSwitch G₂ sep₂) G₁ :=
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨eV.symm x.1,
            (blackTaitMultigraph_vertexSet D₁ h₁) ▸ Set.mem_univ _⟩
          invFun := fun y ↦ ⟨eV y.1,
            (whitneyTwoSwitch_vertexSet G₂ sep₂) ▸ hVG₂ ▸ Set.mem_univ _⟩
          left_inv := fun x ↦ Subtype.ext (eV.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (eV.symm_apply_apply y.1) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨eE.symm e.1,
            (blackTaitMultigraph_edgeSet D₁ h₁) ▸ Set.mem_univ _⟩
          invFun := fun e ↦ ⟨eE e.1,
            (whitneyTwoSwitch_edgeSet G₂ sep₂) ▸ hEG₂ ▸ Set.mem_univ _⟩
          left_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1)
          right_inv := fun e ↦ Subtype.ext (eE.symm_apply_apply e.1) }
      map_isLink_iff := fun e x y ↦ by
        change G₁.IsLink (eE.symm e.1) (eV.symm x.1) (eV.symm y.1) ↔
          (whitneyTwoSwitch G₂ sep₂).IsLink e.1 x.1 y.1
        rw [hG₁_lk, whitneyTwoSwitch_isLink_iff, whitneyTwoSwitch_isLink_iff]
        have hemem : e.1 ∈ sep₂.E₂ ↔ eE.symm e.1 ∈ sep'.E₂ := by
          change e.1 ∈ eE '' sep'.E₂ ↔ eE.symm e.1 ∈ sep'.E₂
          exact Set.mem_image_equiv
        have hswx : swapPair u v (eV.symm x.1) = eV.symm (swapPair (eV u) (eV v) x.1) := by
          apply eV.injective
          rw [eV.apply_symm_apply, swapPair_comm_equiv, eV.apply_symm_apply]
        have hswy : swapPair u v (eV.symm y.1) = eV.symm (swapPair (eV u) (eV v) y.1) := by
          apply eV.injective
          rw [eV.apply_symm_apply, swapPair_comm_equiv, eV.apply_symm_apply]
        change (eE.symm e.1 ∈ sep'.E₂ ∧ G₁'.IsLink (eE.symm e.1) (swapPair u v (eV.symm x.1))
            (swapPair u v (eV.symm y.1)) ∨
          eE.symm e.1 ∉ sep'.E₂ ∧ G₁'.IsLink (eE.symm e.1) (eV.symm x.1) (eV.symm y.1)) ↔
          (e.1 ∈ sep₂.E₂ ∧ G₂.IsLink e.1 (swapPair (eV u) (eV v) x.1)
            (swapPair (eV u) (eV v) y.1) ∨
          e.1 ∉ sep₂.E₂ ∧ G₂.IsLink e.1 x.1 y.1)
        rw [hemem, hswx, hswy,
          hlink (eE.symm e.1) (eV.symm (swapPair (eV u) (eV v) x.1))
            (eV.symm (swapPair (eV u) (eV v) y.1)),
          hlink (eE.symm e.1) (eV.symm x.1) (eV.symm y.1)]
        simp only [eE.apply_symm_apply, eV.apply_symm_apply] }
  exact ⟨eV u, eV v, sep₂, hnt₂, ⟨iso₂⟩⟩

/-- Nontrivial Tait-graph Whitney `2`-switches preserve the spanning-tree count `τ(G_B)`. -/
theorem IsTaitGraphWhitneyTwoSwitch.spanningTreeCount_eq {n : ℕ} {D₁ D₂ : PDCode n}
    {h₁ : D₁.IsAlternating} {h₂ : D₂.IsAlternating}
    (hF : IsTaitGraphWhitneyTwoSwitch D₁ D₂ h₁ h₂) :
    spanningTreeCount (blackTaitMultigraph D₁ h₁) =
      spanningTreeCount (blackTaitMultigraph D₂ h₂) := by
  rcases hF with ⟨u, v, sep, _, ⟨iso⟩⟩
  have hiso := spanningTreeCount_eq_of_iso iso
  rwa [whitneyTwoSwitch_spanningTreeCount_eq] at hiso

/-- Nontrivial Tait-graph Whitney `2`-switches preserve `foxDeterminant` for connected planar
alternating diagrams with `1 ≤ n`. -/
theorem IsTaitGraphWhitneyTwoSwitch.foxDeterminant_eq {n : ℕ} {D₁ D₂ : PDCode n}
    {h₁ : D₁.IsAlternating} {h₂ : D₂.IsAlternating}
    (hF : IsTaitGraphWhitneyTwoSwitch D₁ D₂ h₁ h₂)
    (hPlan₁ : D₁.IsPlanar) (hConn₁ : D₁.toPermutationTriple.IsConnected)
    (hPlan₂ : D₂.IsPlanar) (hConn₂ : D₂.toPermutationTriple.IsConnected) (hn : 1 ≤ n) :
    foxDeterminant D₁ = foxDeterminant D₂ := by
  rw [← spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant D₁ h₁ hPlan₁ hConn₁ hn,
    ← spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant D₂ h₂ hPlan₂ hConn₂ hn]
  exact hF.spanningTreeCount_eq

end WhitneySwitchAndFlype

/-! ### 2. Canonical Diagram Computations and Non-Vacuity Examples -/

section DiagramComputations

/-- The black Tait multigraph of `rightHandedTrefoilPDCode` has `3` spanning trees. -/
theorem spanningTreeCount_blackTaitMultigraph_rightHandedTrefoilPDCode :
    spanningTreeCount
      (blackTaitMultigraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode) = 3 := by
  exact (spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant
    rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
    isPlanar_rightHandedTrefoilPDCode isConnected_rightHandedTrefoilPDCode (by decide)).trans
    foxDeterminant_rightHandedTrefoilPDCode

/-- The white Tait multigraph of `rightHandedTrefoilPDCode` has `3` spanning trees. -/
theorem spanningTreeCount_whiteTaitMultigraph_rightHandedTrefoilPDCode :
    spanningTreeCount
      (whiteTaitMultigraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode) = 3 := by
  obtain ⟨hBW, _⟩ := taitCheckerboardGraph_spanningTree_knotDet
    rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
    isPlanar_rightHandedTrefoilPDCode isConnected_rightHandedTrefoilPDCode (by decide)
  exact hBW.symm.trans spanningTreeCount_blackTaitMultigraph_rightHandedTrefoilPDCode

/-- The normalized Alexander polynomial of `rightHandedTrefoilPDCode` evaluated at `-1` has
absolute value `3`. -/
theorem natAbs_evalNegOne_normalizedAlexanderPoly_rightHandedTrefoilPDCode :
    (laurentEval (-1 : ℤˣ) (normalizedAlexanderPoly rightHandedTrefoilPDCode)).natAbs = 3 := by
  obtain ⟨_, _, hAlex⟩ := taitCheckerboardGraph_spanningTree_knotDet
    rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
    isPlanar_rightHandedTrefoilPDCode isConnected_rightHandedTrefoilPDCode (by decide)
  exact (hAlex rightHandedTrefoilPDCode rfl rightHandedTrefoilPDCode_componentCount).symm.trans
    spanningTreeCount_blackTaitMultigraph_rightHandedTrefoilPDCode

/-- No crossing of `rightHandedTrefoilPDCode` is a self-loop in `blackTaitMultigraph`. -/
theorem not_isLoop_blackTaitMultigraph_rightHandedTrefoilPDCode (i : Fin 3) :
    ¬ IsLoop
      (blackTaitMultigraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode) i :=
  ((isReducedAlternating_noIsthmusNoLoop_iff rightHandedTrefoilPDCode.toPDCode
    PDCode.isAlternating_rightHandedTrefoilPDCode isPlanar_rightHandedTrefoilPDCode
    isConnected_rightHandedTrefoilPDCode (by decide)).mp
    PDCode.isReduced_rightHandedTrefoilPDCode i).1

/-- No crossing of `rightHandedTrefoilPDCode` is a bridge in `blackTaitMultigraph`. -/
theorem not_isBridge_blackTaitMultigraph_rightHandedTrefoilPDCode (i : Fin 3) :
    ¬ (blackTaitMultigraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode).IsBridge i :=
  ((isReducedAlternating_noIsthmusNoLoop_iff rightHandedTrefoilPDCode.toPDCode
    PDCode.isAlternating_rightHandedTrefoilPDCode isPlanar_rightHandedTrefoilPDCode
    isConnected_rightHandedTrefoilPDCode (by decide)).mp
    PDCode.isReduced_rightHandedTrefoilPDCode i).2

private abbrev fig8BraidWord : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- Canonical `4`-crossing oriented PD-code of the figure-eight knot via braid closure of
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ ∈ B₃`. -/
noncomputable def figureEightDiagram : OrientedPDCode 4 :=
  BraidWord.closure ([(0, 1), (1, -1), (0, 1), (1, -1)] : BraidWord 3)

/-- Definitional unfolding of `figureEightDiagram`. -/
theorem figureEightDiagram_def :
    figureEightDiagram = BraidWord.closure ([(0, 1), (1, -1), (0, 1), (1, -1)] : BraidWord 3) :=
  by rfl

/-- Crossing slot assignment of `figureEightDiagram`. -/
theorem figureEightDiagram_crossing (c s : Fin 4) :
    figureEightDiagram.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) :=
  fig8BraidWord.crossing_closure c s

/-- Over-strand pair indicator of `figureEightDiagram` (`true` at even crossings). -/
theorem figureEightDiagram_overPair (c : Fin 4) :
    figureEightDiagram.overPair c = decide (c.val % 2 = 0) := by
  change fig8BraidWord.closure.overPair c = _
  rw [BraidWord.overPair_closure]; fin_cases c <;> decide

private def fig8MatchMap : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (3, 2) | (0, 1) => (1, 3) | (0, 2) => (2, 3) | (0, 3) => (2, 2)
  | (1, 0) => (3, 1) | (1, 1) => (3, 0) | (1, 2) => (2, 0) | (1, 3) => (0, 1)
  | (2, 0) => (1, 2) | (2, 1) => (3, 3) | (2, 2) => (0, 3) | (2, 3) => (0, 2)
  | (3, 0) => (1, 1) | (3, 1) => (1, 0) | (3, 2) => (0, 0) | (3, 3) => (2, 1)

private def fig8MatchPerm : Equiv.Perm (Fin 4 × Fin 4) :=
  ⟨fig8MatchMap, fig8MatchMap, by decide, by decide⟩

private theorem fig8_crossingsAt :
    fig8BraidWord.crossingsAt 0 = [0, 2] ∧
    fig8BraidWord.crossingsAt 1 = [0, 1, 2, 3] ∧
    fig8BraidWord.crossingsAt 2 = [1, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
      BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff])

private theorem figureEightDiagram_edgePair_apply (c s : Fin 4) :
    figureEightDiagram.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (fig8MatchPerm (c, s)) := by
  obtain ⟨hcr0, hcr1, hcr2⟩ := fig8_crossingsAt
  have hep : figureEightDiagram.edgePair = PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk fig8MatchPerm (by decide) (by decide)) := by
    refine BraidWord.edgePair_closure_eq_of_outgoingSlot fig8BraidWord fun j p hj ↦ ?_
    have hlhs := fig8BraidWord.edgePair_closure_outgoingSlot hj
    simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
    change (PDCode.crossingSlotEquiv 4) ((fig8BraidWord.nextCrossing p) j,
        fig8BraidWord.incomingSlot ((fig8BraidWord.nextCrossing p) j) p) =
      (PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
        (PerfectMatching.mk fig8MatchPerm (by decide) (by decide))).val
        ((PDCode.crossingSlotEquiv 4) (j, fig8BraidWord.outgoingSlot j p))
    rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]
    have hs (k : Fin 4) (a : Fin 3) (hk : (fig8BraidWord[k.1].1 : ℕ) = a) :
        BraidGroup.strand fig8BraidWord[k.1].1 = a := Fin.ext (by simp [BraidGroup.val_strand, hk])
    have hss (k : Fin 4) (a : Fin 3) (hk : (fig8BraidWord[k.1].1 : ℕ) + 1 = a) :
        BraidGroup.strandSucc fig8BraidWord[k.1].1 = a :=
      Fin.ext (by simp [BraidGroup.val_strandSucc, hk])
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases fig8BraidWord.mem_crossingsAt.mp hj with rfl | rfl
    · rw [fig8BraidWord.outgoingSlot_strand]; rcases hjc with rfl | rfl | rfl | rfl
      · rw [hs 0 0 rfl, show fig8BraidWord.nextCrossing 0 0 = 2 by
          rw [BraidWord.nextCrossing_def, hcr0]; decide, ← hs 2 0 rfl,
          fig8BraidWord.incomingSlot_strand]; rfl
      · rw [hs 1 1 rfl, show fig8BraidWord.nextCrossing 1 1 = 2 by
          rw [BraidWord.nextCrossing_def, hcr1]; decide, ← hss 2 1 rfl,
          fig8BraidWord.incomingSlot_strandSucc]; rfl
      · rw [hs 2 0 rfl, show fig8BraidWord.nextCrossing 0 2 = 0 by
          rw [BraidWord.nextCrossing_def, hcr0]; decide, ← hs 0 0 rfl,
          fig8BraidWord.incomingSlot_strand]; rfl
      · rw [hs 3 1 rfl, show fig8BraidWord.nextCrossing 1 3 = 0 by
          rw [BraidWord.nextCrossing_def, hcr1]; decide, ← hss 0 1 rfl,
          fig8BraidWord.incomingSlot_strandSucc]; rfl
    · rw [fig8BraidWord.outgoingSlot_strandSucc]; rcases hjc with rfl | rfl | rfl | rfl
      · rw [hss 0 1 rfl, show fig8BraidWord.nextCrossing 1 0 = 1 by
          rw [BraidWord.nextCrossing_def, hcr1]; decide, ← hs 1 1 rfl,
          fig8BraidWord.incomingSlot_strand]; rfl
      · rw [hss 1 2 rfl, show fig8BraidWord.nextCrossing 2 1 = 3 by
          rw [BraidWord.nextCrossing_def, hcr2]; decide, ← hss 3 2 rfl,
          fig8BraidWord.incomingSlot_strandSucc]; rfl
      · rw [hss 2 1 rfl, show fig8BraidWord.nextCrossing 1 2 = 3 by
          rw [BraidWord.nextCrossing_def, hcr1]; decide, ← hs 3 1 rfl,
          fig8BraidWord.incomingSlot_strand]; rfl
      · rw [hss 3 2 rfl, show fig8BraidWord.nextCrossing 2 3 = 1 by
          rw [BraidWord.nextCrossing_def, hcr2]; decide, ← hss 1 2 rfl,
          fig8BraidWord.incomingSlot_strandSucc]; rfl
  change figureEightDiagram.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) = _
  rw [hep, PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]

/-- `figureEightDiagram` has `1` link component. -/
theorem componentCount_figureEightDiagram :
    figureEightDiagram.toPDCode.componentCount = 1 := by
  obtain ⟨h0, h1, h2⟩ := fig8_crossingsAt
  have hcl : figureEightDiagram.crossinglessComponentCount = 0 := by
    change fig8BraidWord.closure.crossinglessComponentCount = 0
    rw [BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _; fin_cases p <;> simp [h0, h1, h2]
  let fl : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((3, 3), (2, 3)), ((1, 0), (3, 3)), ((2, 0), (1, 0)), ((0, 3), (2, 0)), ((1, 3), (0, 3)),
     ((3, 0), (1, 3)), ((0, 0), (3, 0)), ((1, 2), (2, 2)), ((3, 1), (1, 2)), ((2, 1), (3, 1)),
     ((0, 2), (2, 1)), ((3, 2), (0, 2)), ((1, 1), (3, 2)), ((0, 1), (1, 1))]
  have hfor : fl.IsSwapForest := by simp [fl, Equiv.swap_apply_def]
  have hloc : Equiv.prodCongr (Equiv.refl (Fin 4)) PDCode.oppositeCrossingSlot * fig8MatchPerm =
      (fl.reverse.map (Function.uncurry Equiv.swap)).prod := by
    rw [PDCode.oppositeCrossingSlot_eq_swap_mul_swap]; refine Equiv.ext fun ⟨c, s⟩ ↦ ?_
    fin_cases c <;> fin_cases s <;> simp [fl, fig8MatchPerm, fig8MatchMap, Equiv.swap_apply_def]
  have hep : figureEightDiagram.toPDCode.edgePair.val =
      (PDCode.crossingSlotEquiv 4).permCongr fig8MatchPerm := Equiv.ext fun h ↦ by
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    simpa using figureEightDiagram_edgePair_apply c s
  have hhe : figureEightDiagram.toPDCode.halfEdge = 1 := by
    change fig8BraidWord.closure.halfEdge = 1; exact BraidWord.halfEdge_closure _
  have hturn : figureEightDiagram.toPDCode.crossingTurn = (PDCode.crossingSlotEquiv 4).permCongr
      (Equiv.prodCongr (Equiv.refl (Fin 4)) PDCode.oppositeCrossingSlot) :=
    Equiv.ext fun x ↦ by simp [PDCode.crossingTurn_def, hhe]
  have hcp : figureEightDiagram.toPDCode.componentPerm = (PDCode.crossingSlotEquiv 4).permCongr
      (fl.reverse.map (Function.uncurry Equiv.swap)).prod := by
    rw [PDCode.componentPerm_def, hturn, hep, ← Equiv.permCongr_mul, hloc]
  have hcount := hfor.orbitCount_add_length; have hlen : fl.length = 14 := rfl
  have hcard : Nat.card (Fin 4 × Fin 4) = 16 := by simp
  have horb : orbitCount figureEightDiagram.toPDCode.componentPerm = 2 := by
    rw [hcp, Equiv.orbitCount_permCongr]; omega
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def, horb, hcl]

private theorem figureEightDiagram_elemIdeal :
    figureEightDiagram.elementaryIdeal 1 =
      Ideal.span {(-LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹])} := by
  change fig8BraidWord.closure.elementaryIdeal 1 = _
  rw [BraidWord.elementaryIdeal_closure_one_eq_span_burauAlexander]
  set u : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := IsUnit.unit_spec _
  have hT1m1 : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hu_inv : ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) := by
    rw [← mul_one ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]), ← hT1m1, ← mul_assoc, ← hu, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
  let B0 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] := Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1 - LaurentPolynomial.T 1 | 0, 1 => LaurentPolynomial.T 1
    | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0
  let B1inv : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] := Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => LaurentPolynomial.T (-1)
    | 2, 2 => 1 - LaurentPolynomial.T (-1) | _, _ => 0
  have hB0 : (KnotTheory.burauGL (n := 3) u 0 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) = B0 := by
    ext a b; rw [KnotTheory.coe_burauGL, KnotTheory.burauMatrix_apply, hu]
    have hs0 : BraidGroup.strand (0 : Fin 2) = (0 : Fin 3) :=
      Fin.ext (by simp [BraidGroup.val_strand])
    have hss0 : BraidGroup.strandSucc (0 : Fin 2) = (1 : Fin 3) :=
      Fin.ext (by simp [BraidGroup.val_strandSucc])
    fin_cases a <;> fin_cases b <;>
      simp [B0, KnotTheory.burauCol_apply, KnotTheory.burauRow_apply, hs0, hss0]
  have hB1 : ((KnotTheory.burauGL (n := 3) u 1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]))⁻¹ = B1inv := by
    ext a b : 2; rw [KnotTheory.coe_burauGL, KnotTheory.inv_burauMatrix, hu, hu_inv]
    have hs1 : BraidGroup.strand (1 : Fin 2) = (1 : Fin 3) :=
      Fin.ext (by simp [BraidGroup.val_strand])
    have hss1 : BraidGroup.strandSucc (1 : Fin 2) = (2 : Fin 3) :=
      Fin.ext (by simp [BraidGroup.val_strandSucc])
    fin_cases a <;> fin_cases b <;>
      simp [B1inv, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        KnotTheory.burauCol_apply, KnotTheory.burauRow_apply, hs1, hss1, hT1m1,
        mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1)]
  have hmat : (KnotTheory.burau 3 u fig8BraidWord.toBraid :
      Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) = (B0 * B1inv) * (B0 * B1inv) := by
    simp only [fig8BraidWord, BraidWord.toBraid_cons, BraidWord.toBraid_nil, Units.val_one,
      Units.val_neg, zpow_one, _root_.zpow_neg_one, mul_one, map_mul, map_inv,
      KnotTheory.burau_sigma, Units.val_mul, Matrix.GeneralLinearGroup.coe_inv, hB0, hB1, mul_assoc]
  have hdet : (MarkovBraid.mk 2 fig8BraidWord.toBraid).burauAlexander u =
      LaurentPolynomial.T 1 * (-LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1)) := by
    rw [MarkovBraid.burauAlexander_def, hmat, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Matrix.sub_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
      Fin.reduceEq, ↓reduceIte, B0, B1inv]
    linear_combination LaurentPolynomial.T 1 * hT1m1
  rw [hdet]; exact Ideal.span_singleton_mul_left_unit (LaurentPolynomial.isUnit_T 1) _

private theorem figureEightDiagram_facePerm_eq :
    figureEightDiagram.toPDCode.facePerm = (PDCode.crossingSlotEquiv 4).permCongr
      (fig8MatchPerm * Equiv.prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by
  have hhe : figureEightDiagram.toPDCode.halfEdge = 1 := by
    change fig8BraidWord.closure.halfEdge = 1; exact BraidWord.halfEdge_closure _
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  have hr : figureEightDiagram.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (c, s + 1) := by
    simpa [hhe] using figureEightDiagram.toPDCode.crossingRotation_crossing c s
  rw [PDCode.facePerm_apply, hr, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply, finRotate_apply]
  exact figureEightDiagram_edgePair_apply c (s + 1)

/-- `figureEightDiagram` is alternating. -/
theorem isAlternating_figureEightDiagram : figureEightDiagram.toPDCode.IsAlternating := by
  have hcr := figureEightDiagram_crossing
  have hover := figureEightDiagram_overPair
  rw [PDCode.isAlternating_iff]; intro h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  rw [figureEightDiagram_edgePair_apply c s, ← hcr, ← hcr, PDCode.halfEdgeIsOver_crossing,
    PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def, PDCode.isOver_def, hover, hover]
  fin_cases c <;> fin_cases s <;> decide

/-- `figureEightDiagram` is reduced (has no nugatory crossings). -/
theorem isReduced_figureEightDiagram : figureEightDiagram.toPDCode.IsReduced := by
  have hcr := figureEightDiagram_crossing
  rw [PDCode.isReduced_iff]; intro c
  rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff, hcr, hcr,
    hcr, hcr, figureEightDiagram_facePerm_eq, Equiv.Perm.sameCycle_permCongr,
    Equiv.Perm.sameCycle_permCongr]
  revert c; decide

/-- `figureEightDiagram` has a connected crossing graph. -/
theorem isConnected_figureEightDiagram :
    figureEightDiagram.toPDCode.toPermutationTriple.IsConnected := by
  let D := figureEightDiagram.toPDCode
  have hhe : D.halfEdge = 1 := by
    change fig8BraidWord.closure.halfEdge = 1; exact BraidWord.halfEdge_closure _
  let r : D.toPermutationTriple.monodromyGroup :=
    ⟨D.crossingRotation, D.crossingRotation_mem_monodromyGroup⟩
  let e : D.toPermutationTriple.monodromyGroup := ⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩
  have hrot_apply (j t : Fin 4) :
      D.crossingRotation (PDCode.crossingSlotEquiv 4 (j, t)) =
        PDCode.crossingSlotEquiv 4 (j, t + 1) := by
    simpa [hhe] using D.crossingRotation_crossing j t
  have hep_apply (j t : Fin 4) :
      D.edgePair.val (PDCode.crossingSlotEquiv 4 (j, t)) =
        PDCode.crossingSlotEquiv 4 (fig8MatchPerm (j, t)) :=
    figureEightDiagram_edgePair_apply j t
  have hreach (p : Fin 4 × Fin 4) : PDCode.crossingSlotEquiv 4 p ∈
      MulAction.orbit D.toPermutationTriple.monodromyGroup
        (PDCode.crossingSlotEquiv 4 (0, 0)) := by
    rcases p with ⟨i, s⟩
    let g : D.toPermutationTriple.monodromyGroup :=
      if i = 0 then r ^ s.val else if i = 1 then r ^ (s.val + 1) * e * r
      else if i = 2 then r ^ (s.val + 1) * e * r ^ 2 else r ^ (s.val + 2) * e
    refine ⟨g, ?_⟩
    fin_cases i <;> fin_cases s <;>
      simp [g, r, e, Subgroup.mk_smul, Equiv.Perm.smul_def, pow_succ, Equiv.Perm.mul_apply,
        hrot_apply, hep_apply, fig8MatchPerm, fig8MatchMap]
  refine PermutationTriple.isConnected_iff.mpr ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective x
  obtain ⟨q, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective y
  exact MulAction.mem_orbit_trans (hreach q) (MulAction.mem_orbit_symm.mp (hreach p))

/-- `figureEightDiagram` is planar. -/
theorem isPlanar_figureEightDiagram : figureEightDiagram.toPDCode.IsPlanar := by
  let D := figureEightDiagram.toPDCode
  have hface : D.faceCount = 6 := by
    let fl : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
      [((0, 0), (1, 3)), ((0, 0), (3, 1)), ((0, 1), (2, 3)), ((0, 1), (1, 2)), ((0, 2), (2, 2)),
       ((0, 3), (3, 2)), ((0, 3), (2, 1)), ((1, 0), (3, 0)), ((1, 1), (2, 0)), ((1, 1), (3, 3))]
    have hfor : fl.IsSwapForest := by simp [fl, Equiv.swap_apply_def]
    have hloc : fig8MatchPerm * Equiv.prodCongrRight (fun _ : Fin 4 ↦ finRotate 4) =
        (fl.reverse.map (Function.uncurry Equiv.swap)).prod := by
      refine Equiv.ext fun ⟨c, s⟩ ↦ ?_; fin_cases c <;> fin_cases s <;>
        simp [fl, fig8MatchPerm, fig8MatchMap, finRotate_apply, Equiv.swap_apply_def]
    have hcount := hfor.orbitCount_add_length; have hlen : fl.length = 10 := rfl
    have hcard : Nat.card (Fin 4 × Fin 4) = 16 := by simp
    rw [PDCode.faceCount_def, figureEightDiagram_facePerm_eq, Equiv.orbitCount_permCongr, hloc]
    omega
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected isConnected_figureEightDiagram, hface]

/-- The Conway-normalized Alexander polynomial of `figureEightDiagram` is `-T + 3 - T⁻¹`. -/
theorem normalizedAlexanderPoly_figureEightDiagram :
    normalizedAlexanderPoly figureEightDiagram =
      -LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1) := by
  let P : ℤ[T;T⁻¹] := -LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1)
  have hPlan := isPlanar_figureEightDiagram
  have hspan : Ideal.span {normalizedAlexanderPoly figureEightDiagram} = Ideal.span {P} := by
    rw [span_singleton_normalizedAlexanderPoly figureEightDiagram hPlan
      componentCount_figureEightDiagram]
    exact figureEightDiagram_elemIdeal
  have hP_coeff (k : ℤ) : P.coeff k =
      -(if (1 : ℤ) = k then 1 else 0) + (if (0 : ℤ) = k then 3 else 0) -
        (if (-1 : ℤ) = k then 1 else 0) := by
    have h3 : (3 : ℤ[T;T⁻¹]).coeff k = if (0 : ℤ) = k then 3 else 0 := by
      rw [show (3 : ℤ[T;T⁻¹]) = LaurentPolynomial.C 3 * 1 by simp,
        LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_one]; simp [eq_comm]
    change -(LaurentPolynomial.T 1 : ℤ[T;T⁻¹]).coeff k + (3 : ℤ[T;T⁻¹]).coeff k -
      (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]).coeff k = _
    rw [LaurentPolynomial.T_apply, h3, LaurentPolynomial.T_apply]
  have hP_ne : P ≠ 0 := fun h ↦ by
    have := congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff 1) h; rw [hP_coeff] at this; norm_num at this
  have hmax : PaperLib.LaurentPolynomial.maxExp P = 1 :=
    (PaperLib.LaurentPolynomial.maxExp_eq_iff hP_ne 1).mpr
      ⟨by rw [hP_coeff]; norm_num, fun m hm ↦ by
        rw [hP_coeff]; simp [show (1 : ℤ) ≠ m by omega, show (0 : ℤ) ≠ m by omega,
          show (-1 : ℤ) ≠ m by omega]⟩
  have hmin : PaperLib.LaurentPolynomial.minExp P = -1 :=
    (PaperLib.LaurentPolynomial.minExp_eq_iff hP_ne (-1)).mpr
      ⟨by rw [hP_coeff]; norm_num, fun m hm ↦ by
        rw [hP_coeff]; simp [show (1 : ℤ) ≠ m by omega, show (0 : ℤ) ≠ m by omega,
          show (-1 : ℤ) ≠ m by omega]⟩
  have hev1 : laurentEval (1 : ℤˣ) P = 1 := by simp [P, map_sub, map_add, map_neg, map_ofNat]
  have heq := normalizeAlexanderLaurent_eq_of_span_singleton_eq hspan
    (.inl (evalOne_normalizedAlexanderPoly figureEightDiagram hPlan
      componentCount_figureEightDiagram))
  rwa [normalizeAlexanderLaurent_normalizedAlexanderPoly figureEightDiagram hPlan
    componentCount_figureEightDiagram,
    show normalizeAlexanderLaurent P =
      P by simp [normalizeAlexanderLaurent_def, hmin, hmax, hev1]] at heq

/-- The black Tait multigraph of `figureEightDiagram` has `5` spanning trees. -/
theorem spanningTreeCount_blackTaitMultigraph_figureEightDiagram :
    spanningTreeCount
      (blackTaitMultigraph figureEightDiagram.toPDCode isAlternating_figureEightDiagram) = 5 := by
  obtain ⟨_, _, hAlex⟩ := taitCheckerboardGraph_spanningTree_knotDet
    figureEightDiagram.toPDCode isAlternating_figureEightDiagram
    isPlanar_figureEightDiagram isConnected_figureEightDiagram (by decide)
  have hA5 : (laurentEval (-1 : ℤˣ) (normalizedAlexanderPoly figureEightDiagram)).natAbs = 5 := by
    rw [normalizedAlexanderPoly_figureEightDiagram,
      show laurentEval (-1 : ℤˣ) (-LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1)) = 5 by
        simp [map_sub, map_add, map_neg, map_ofNat]]
    rfl
  exact (hAlex figureEightDiagram rfl componentCount_figureEightDiagram).trans hA5

/-- The white Tait multigraph of `figureEightDiagram` has `5` spanning trees. -/
theorem spanningTreeCount_whiteTaitMultigraph_figureEightDiagram :
    spanningTreeCount
      (whiteTaitMultigraph figureEightDiagram.toPDCode isAlternating_figureEightDiagram) = 5 := by
  obtain ⟨hBW, _⟩ := taitCheckerboardGraph_spanningTree_knotDet
    figureEightDiagram.toPDCode isAlternating_figureEightDiagram
    isPlanar_figureEightDiagram isConnected_figureEightDiagram (by decide)
  exact hBW.symm.trans spanningTreeCount_blackTaitMultigraph_figureEightDiagram

/-- `figureEightDiagram` has Fox determinant `5`. -/
theorem foxDeterminant_figureEightDiagram :
    foxDeterminant figureEightDiagram.toPDCode = 5 := by
  exact (spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant
    figureEightDiagram.toPDCode isAlternating_figureEightDiagram
    isPlanar_figureEightDiagram isConnected_figureEightDiagram (by decide)).symm.trans
    spanningTreeCount_blackTaitMultigraph_figureEightDiagram

/-- No crossing of `figureEightDiagram` is a self-loop in `blackTaitMultigraph`. -/
theorem not_isLoop_blackTaitMultigraph_figureEightDiagram (i : Fin 4) :
    ¬ IsLoop
      (blackTaitMultigraph figureEightDiagram.toPDCode isAlternating_figureEightDiagram) i :=
  ((isReducedAlternating_noIsthmusNoLoop_iff figureEightDiagram.toPDCode
    isAlternating_figureEightDiagram isPlanar_figureEightDiagram
    isConnected_figureEightDiagram (by decide)).mp isReduced_figureEightDiagram i).1

/-- No crossing of `figureEightDiagram` is a bridge in `blackTaitMultigraph`. -/
theorem not_isBridge_blackTaitMultigraph_figureEightDiagram (i : Fin 4) :
    ¬ (blackTaitMultigraph figureEightDiagram.toPDCode
        isAlternating_figureEightDiagram).IsBridge i :=
  ((isReducedAlternating_noIsthmusNoLoop_iff figureEightDiagram.toPDCode
    isAlternating_figureEightDiagram isPlanar_figureEightDiagram
    isConnected_figureEightDiagram (by decide)).mp isReduced_figureEightDiagram i).2

/-- The black Tait multigraph of the positive kink `PDCode.kink` has `1` spanning tree. -/
theorem spanningTreeCount_blackTaitMultigraph_kink :
    spanningTreeCount (blackTaitMultigraph PDCode.kink PDCode.isAlternating_kink) = 1 :=
  (spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant PDCode.kink PDCode.isAlternating_kink
    PDCode.isPlanar_kink (PDCode.isConnected_toPermutationTriple_of_one_crossing PDCode.kink)
    (by decide)).trans foxDeterminant_kink

/-- Crossing `0` of `PDCode.kink` is a self-loop in `blackTaitMultigraph`. -/
theorem isLoop_blackTaitMultigraph_kink :
    IsLoop (blackTaitMultigraph PDCode.kink PDCode.isAlternating_kink) 0 := by
  rw [isLoop_blackTaitMultigraph_iff_isDiag, blackCrossingFaces_def]
  simp only [PDCode.kink_overPair, ↓reduceIte, Sym2.mk_isDiag_iff, Subtype.ext_iff,
    PDCode.face_eq_face_iff]
  have hcr (t : Fin 4) : PDCode.kink.crossing 0 t = PDCode.crossingSlotEquiv 1 (0, t) := by
    simp [PDCode.crossing_apply]
  have hrot : PDCode.kink.crossingRotation (PDCode.kink.crossing 0 3) =
      PDCode.kink.crossing 0 0 := by
    rw [PDCode.crossing_apply]; simpa [PDCode.crossing_apply] using
      PDCode.kink.crossingRotation_crossing 0 3
  refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
  rw [zpow_one, PDCode.facePerm_apply, hrot, hcr 0, PDCode.kink_edgePair_apply]
  simp [PDCode.slotSmoothing_true, PDCode.crossing_apply]; rfl

-- Non-vacuity check: nontrivial `4`-vertex, `6`-edge Whitney `2`-switch with `G' ≠ G`.
example :
    ∃ (G : Graph (Fin 4) (Fin 6)) (u v : Fin 4) (sep : IsTwoSeparation G u v),
      sep.IsNontrivial ∧ whitneyTwoSwitch G sep ≠ G ∧
      spanningTreeSets (whitneyTwoSwitch G sep) = spanningTreeSets G ∧
      spanningTreeCount (whitneyTwoSwitch G sep) = spanningTreeCount G ∧
      0 < spanningTreeCount G := by
  let ends : Fin 6 → Sym2 (Fin 4) := ![s(0, 2), s(0, 2), s(1, 2), s(0, 3), s(0, 3), s(1, 3)]
  let G := mkGraphOfSym2 ends
  have hdec : ∀ (e : Fin 6) (x y : Fin 4), ends e = s(x, y) →
      (e = 0 ∨ e = 1 ∨ e = 2 → (x = 0 ∨ x = 1 ∨ x = 2) ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∧
      (e = 3 ∨ e = 4 ∨ e = 5 → (x = 0 ∨ x = 1 ∨ x = 3) ∧ (y = 0 ∨ y = 1 ∨ y = 3)) := by decide
  let sep : IsTwoSeparation G 0 1 :=
    { V₁ := {0, 1, 2}, V₂ := {0, 1, 3}, E₁ := {0, 1, 2}, E₂ := {3, 4, 5},
      hu := mkGraphOfSym2_vertexSet ends ▸ Set.mem_univ 0,
      hv := mkGraphOfSym2_vertexSet ends ▸ Set.mem_univ 1,
      union_V := by rw [mkGraphOfSym2_vertexSet]; ext x; fin_cases x <;> simp,
      inter_V := by ext x; fin_cases x <;> simp,
      union_E := by rw [mkGraphOfSym2_edgeSet]; ext e; fin_cases e <;> simp,
      disjoint_E := Set.disjoint_left.mpr fun e h1 h2 ↦ by fin_cases e <;> simp at h1 h2,
      ends_E₁ := fun e x y he hlk ↦ by
        rw [mkGraphOfSym2_isLink_iff] at hlk
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (hdec e x y hlk).1 he,
      ends_E₂ := fun e x y he hlk ↦ by
        rw [mkGraphOfSym2_isLink_iff] at hlk
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (hdec e x y hlk).2 he }
  have hne : whitneyTwoSwitch G sep ≠ G := fun hEq ↦ by
    have h1 : (whitneyTwoSwitch G sep).IsLink 3 0 3 ↔ G.IsLink 3 0 3 := by rw [hEq]
    have hG'3 := h1.mpr ((mkGraphOfSym2_isLink_iff ends 3 0 3).mpr rfl)
    rw [whitneyTwoSwitch_isLink_iff] at hG'3
    rcases hG'3 with ⟨_, hlk⟩ | ⟨he2, _⟩
    · rw [mkGraphOfSym2_isLink_iff] at hlk; revert hlk; decide
    · exact he2 (by simp [sep])
  have hConn : G.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, mkGraphOfSym2_vertexSet ends ▸ Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
    have hx0 : ∀ z : Fin 4, G.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact Graph.Reachable.refl (mkGraphOfSym2_vertexSet ends ▸ Set.mem_univ 0)
      · exact ((mkGraphOfSym2_isLink_iff ends 0 0 2).mpr rfl).reachable.trans
          ((mkGraphOfSym2_isLink_iff ends 2 2 1).mpr (by simp [ends, Sym2.eq_swap])).reachable
      · exact ((mkGraphOfSym2_isLink_iff ends 0 0 2).mpr rfl).reachable
      · exact ((mkGraphOfSym2_isLink_iff ends 3 0 3).mpr rfl).reachable
    exact (hx0 x).symm.trans (hx0 y)
  have hfinV : Finite V(G) := by rw [mkGraphOfSym2_vertexSet]; infer_instance
  have hfinE : Finite E(G) := by rw [mkGraphOfSym2_edgeSet]; infer_instance
  exact ⟨G, 0, 1, sep, ⟨by decide, ⟨0, by simp [sep]⟩, ⟨3, by simp [sep]⟩⟩, hne,
    whitneyTwoSwitch_spanningTreeSets_eq G sep, whitneyTwoSwitch_spanningTreeCount_eq G sep,
    @spanningTreeCount_pos_of_connected _ _ G hfinV hfinE hConn⟩

private lemma trefoil_blackEnds :
    let D₁ := rightHandedTrefoilPDCode.toPDCode
    let h₁ := PDCode.isAlternating_rightHandedTrefoilPDCode
    ∃ u v w : BlackFace D₁ h₁, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      blackEnd₀ D₁ h₁ 0 = u ∧ blackEnd₁ D₁ h₁ 0 = v ∧
      blackEnd₀ D₁ h₁ 1 = v ∧ blackEnd₁ D₁ h₁ 1 = w ∧
      blackEnd₀ D₁ h₁ 2 = w ∧ blackEnd₁ D₁ h₁ 2 = u := by
  intro D₁ h₁
  have hover : ∀ i : Fin 3, D₁.overPair i = false := rightHandedTrefoilPDCode_overPair
  have hhe : D₁.halfEdge = 1 := rightHandedTrefoilPDCode_halfEdge
  have hcr (i : Fin 3) (s : Fin 4) : D₁.crossing i s = PDCode.crossingSlotEquiv 3 (i, s) := by
    simp [PDCode.crossing_apply, hhe]
  have hfp (i : Fin 3) (s : Fin 4) :
      D₁.facePerm (D₁.crossing i s) =
        PDCode.crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s + 1)) := by
    rw [PDCode.facePerm_apply, show D₁.crossingRotation (D₁.crossing i s) = D₁.crossing i (s + 1)
      from by rw [hcr]; simpa [hhe] using D₁.crossingRotation_crossing i s, hcr]
    exact rightHandedTrefoilPDCode_edgePair_apply i (s + 1)
  let b₀ : Fin 3 → BlackFace D₁ h₁ := fun c ↦
    ⟨D₁.face (D₁.crossing c 0), by rw [faceIsOver_crossing, PDCode.isOver_def, hover c]; rfl⟩
  let b₁ : Fin 3 → BlackFace D₁ h₁ := fun c ↦
    ⟨D₁.face (D₁.crossing c 2), by rw [faceIsOver_crossing, PDCode.isOver_def, hover c]; rfl⟩
  have hne02 : ∀ c : Fin 3, D₁.face (D₁.crossing c 0) ≠ D₁.face (D₁.crossing c 2) := fun c ↦ by
    have hr := (PDCode.isReduced_iff.mp PDCode.isReduced_rightHandedTrefoilPDCode) c
    rw [PDCode.isNugatoryCrossing_iff, not_or] at hr; exact hr.1
  have hb_end₀ : ∀ c : Fin 3, blackEnd₀ D₁ h₁ c = b₀ c := fun c ↦ by
    have hne' := hne02 c; simp only [PDCode.crossing_apply] at hne'
    have hinc : blackTaitIncidence D₁ h₁ c (b₀ c) = 1 := by
      rw [blackTaitIncidence_def, Matrix.of_apply]; simp [hover c, b₀, hne']
    rw [blackTaitIncidence_apply_ends] at hinc
    by_cases h0 : b₀ c = blackEnd₀ D₁ h₁ c
    · exact h0.symm
    · simp only [h0, ↓reduceIte, zero_sub] at hinc; split_ifs at hinc; omega
  have hb_end₁ : ∀ c : Fin 3, blackEnd₁ D₁ h₁ c = b₁ c := fun c ↦ by
    have hne' := hne02 c; simp only [PDCode.crossing_apply] at hne'
    have hinc : blackTaitIncidence D₁ h₁ c (b₁ c) = -1 := by
      rw [blackTaitIncidence_def, Matrix.of_apply]; simp [hover c, b₁, hne'.symm]
    rw [blackTaitIncidence_apply_ends] at hinc
    by_cases h1 : b₁ c = blackEnd₁ D₁ h₁ c
    · exact h1.symm
    · simp only [h1, ↓reduceIte, sub_zero] at hinc; split_ifs at hinc
  let u := b₀ 0; let v := b₁ 0; let w := b₁ 1
  have hb10 : blackEnd₀ D₁ h₁ 1 = v := (hb_end₀ 1).trans <| Subtype.ext <| by
    have h02 := hfp 0 2
    rw [show (2 + 1 : Fin 4) = 3 from rfl,
      rightHandedTrefoilArcPair_pairs.2.2.2.2.2.2.1, ← hcr 1 0] at h02
    change D₁.face (D₁.crossing 1 0) = D₁.face (D₁.crossing 0 2); rw [← h02, D₁.face_facePerm]
  have hb20 : blackEnd₀ D₁ h₁ 2 = w := (hb_end₀ 2).trans <| Subtype.ext <| by
    have h12 := hfp 1 2
    rw [show (2 + 1 : Fin 4) = 3 from rfl, rightHandedTrefoilArcPair_pairs.2.2.1,
      ← hcr 2 0] at h12
    change D₁.face (D₁.crossing 2 0) = D₁.face (D₁.crossing 1 2); rw [← h12, D₁.face_facePerm]
  have hb21 : blackEnd₁ D₁ h₁ 2 = u := (hb_end₁ 2).trans <| Subtype.ext <| by
    have h22 := hfp 2 2
    rw [show (2 + 1 : Fin 4) = 3 from rfl,
      rightHandedTrefoilArcPair_pairs.2.2.2.2.2.2.2.2.2.2.1, ← hcr 0 0] at h22
    change D₁.face (D₁.crossing 2 2) = D₁.face (D₁.crossing 0 0); rw [← h22, D₁.face_facePerm]
  refine ⟨u, v, w, fun hEq ↦ hne02 0 (congrArg Subtype.val hEq),
    fun hEq ↦ hne02 1 (congrArg Subtype.val ((hb_end₀ 1).symm.trans (hb10.trans hEq))),
    fun hEq ↦ hne02 2 (congrArg Subtype.val
      ((hb_end₀ 2).symm.trans ((hb20.trans hEq).trans (hb21.symm.trans (hb_end₁ 2))))),
    hb_end₀ 0, hb_end₁ 0, hb10, hb_end₁ 1, hb20, hb21⟩

-- Non-vacuity check: distinct connected planar alternating diagrams related by
-- `IsTaitGraphWhitneyTwoSwitch` (and Reidemeister equivalent).
example :
    ∃ (n : ℕ) (D₁ D₂ : PDCode n) (h₁ : D₁.IsAlternating) (h₂ : D₂.IsAlternating),
      1 ≤ n ∧ D₁ ≠ D₂ ∧ PDCode.ReidemeisterEquiv D₁ D₂ ∧
      D₁.IsPlanar ∧ D₁.toPermutationTriple.IsConnected ∧
      D₂.IsPlanar ∧ D₂.toPermutationTriple.IsConnected ∧
      IsTaitGraphWhitneyTwoSwitch D₁ D₂ h₁ h₂ := by
  let D₁ := rightHandedTrefoilPDCode.toPDCode
  let D₂ := D₁.rotateCrossing 0
  have h₁ : D₁.IsAlternating := PDCode.isAlternating_rightHandedTrefoilPDCode
  have h₂ : D₂.IsAlternating := (PDCode.isAlternating_rotateCrossing_iff D₁ 0).mpr h₁
  have hne : D₁ ≠ D₂ := fun hEq ↦ by
    have h0 := congrArg (fun D : PDCode 3 ↦ D.overPair 0) hEq
    rw [show D₂.overPair 0 = !D₁.overPair 0 from PDCode.rotateCrossing_overPair_self D₁ 0,
      rightHandedTrefoilPDCode_overPair 0] at h0
    exact Bool.false_ne_true h0
  have hPlan₁ : D₁.IsPlanar := isPlanar_rightHandedTrefoilPDCode
  have hConn₁ : D₁.toPermutationTriple.IsConnected := isConnected_rightHandedTrefoilPDCode
  have hPlan₂ : D₂.IsPlanar := (PDCode.isPlanar_rotateCrossing D₁ 0).mpr hPlan₁
  have hConn₂ : D₂.toPermutationTriple.IsConnected := by
    change (D₁.rotateCrossing 0).toPermutationTriple.IsConnected
    rw [PDCode.toPermutationTriple_rotateCrossing]; exact hConn₁
  have hReid : PDCode.ReidemeisterEquiv D₁ D₂ := PDCode.reidemeisterEquiv_rotateCrossing D₁ 0
  obtain ⟨u, v, w, huv, hvw, hwu, hb00, hb01, hb10, hb11, hb20, hb21⟩ := trefoil_blackEnds
  let G₁ := blackTaitMultigraph D₁ h₁
  have hG₁_lk (i : Fin 3) (x y : BlackFace D₁ h₁) :
      G₁.IsLink i x y ↔ s(blackEnd₀ D₁ h₁ i, blackEnd₁ D₁ h₁ i) = s(x, y) := by
    change (blackTaitMultigraph D₁ h₁).IsLink i x y ↔ _
    rw [blackTaitMultigraph_eq_mkEnds D₁ h₁, mkGraphOfSym2_isLink_iff]
  let sep : IsTwoSeparation G₁ u v :=
    { V₁ := {u, v}, V₂ := Set.univ, E₁ := {0}, E₂ := {1, 2},
      hu := blackTaitMultigraph_vertexSet D₁ h₁ ▸ Set.mem_univ u,
      hv := blackTaitMultigraph_vertexSet D₁ h₁ ▸ Set.mem_univ v,
      union_V := by rw [blackTaitMultigraph_vertexSet, Set.union_univ],
      inter_V := Set.inter_univ {u, v},
      union_E := by rw [blackTaitMultigraph_edgeSet]; ext e; fin_cases e <;> simp,
      disjoint_E := Set.disjoint_left.mpr fun e h1 h2 ↦ by fin_cases e <;> simp at h1 h2,
      ends_E₁ := fun e x y he hlk ↦ by
        have he0 : e = 0 := he
        subst he0
        rw [hG₁_lk 0 x y, hb00, hb01] at hlk
        rcases Sym2.eq_iff.mp hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
      ends_E₂ := fun _ _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩ }
  let σ : Equiv.Perm (BlackFace D₁ h₁) := Equiv.swap u v
  have hσ_def (z : BlackFace D₁ h₁) :
      (if z = u then v else if z = v then u else z) = σ z :=
    (Equiv.swap_apply_def u v z).symm
  let iso₁ : Graph.Iso (whitneyTwoSwitch G₁ sep) G₁ :=
    { vertexEquiv :=
        { toFun := fun q ↦ ⟨q.1, by rw [← whitneyTwoSwitch_vertexSet G₁ sep]; exact q.2⟩
          invFun := fun q ↦ ⟨q.1, by rw [whitneyTwoSwitch_vertexSet G₁ sep]; exact q.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨Equiv.swap (1 : Fin 3) 2 e.1, by
            change Equiv.swap (1 : Fin 3) 2 e.1 ∈ E(blackTaitMultigraph D₁ h₁)
            rw [blackTaitMultigraph_edgeSet]; exact Set.mem_univ _⟩
          invFun := fun e ↦ ⟨Equiv.swap (1 : Fin 3) 2 e.1, by
            rw [whitneyTwoSwitch_edgeSet]
            exact (Set.ext_iff.mp (blackTaitMultigraph_edgeSet D₁ h₁) _).mpr (Set.mem_univ _)⟩
          left_inv := fun e ↦ Subtype.ext (Equiv.swap_apply_self (1 : Fin 3) 2 e.1)
          right_inv := fun e ↦ Subtype.ext (Equiv.swap_apply_self (1 : Fin 3) 2 e.1) }
      map_isLink_iff := fun e x y ↦ by
        rw [whitneyTwoSwitch_isLink_iff]
        change G₁.IsLink (Equiv.swap (1 : Fin 3) 2 e.1) x.1 y.1 ↔ _
        simp_rw [hσ_def]
        have he : e.1 = 0 ∨ e.1 = 1 ∨ e.1 = 2 := by omega
        rcases he with h0 | h1 | h2
        · rw [h0]
          have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have hnot : (0 : Fin 3) ∉ sep.E₂ := by simp [sep]
          rw [hs0]; simp only [hnot, false_and, not_false_eq_true, true_and, false_or]
        · rw [h1]
          have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have hin : (1 : Fin 3) ∈ sep.E₂ := Or.inl rfl
          rw [hs1]
          simp only [hin, true_and, not_true_eq_false, false_and, or_false]
          rw [hG₁_lk 2 x.1 y.1, hG₁_lk 1 (σ x.1) (σ y.1), hb20, hb21, hb10, hb11]
          have hmap : Sym2.map σ s(v, w) = s(w, u) := by
            rw [Sym2.map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu hvw.symm,
              Sym2.eq_swap]
          exact ⟨fun h ↦ ((Sym2.map.injective σ.injective).eq_iff).mp (by
              rw [hmap, Sym2.map_mk, Equiv.swap_apply_self, Equiv.swap_apply_self]; exact h),
            fun h ↦ by
              have h' := ((Sym2.map.injective σ.injective).eq_iff).mpr h
              rwa [hmap, Sym2.map_mk, Equiv.swap_apply_self, Equiv.swap_apply_self] at h'⟩
        · rw [h2]
          have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          have hin : (2 : Fin 3) ∈ sep.E₂ := Or.inr rfl
          rw [hs2]
          simp only [hin, true_and, not_true_eq_false, false_and, or_false]
          rw [hG₁_lk 1 x.1 y.1, hG₁_lk 2 (σ x.1) (σ y.1), hb10, hb11, hb20, hb21]
          have hmap : Sym2.map σ s(w, u) = s(v, w) := by
            rw [Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hvw.symm,
              Sym2.eq_swap]
          exact ⟨fun h ↦ ((Sym2.map.injective σ.injective).eq_iff).mp (by
              rw [hmap, Sym2.map_mk, Equiv.swap_apply_self, Equiv.swap_apply_self]; exact h),
            fun h ↦ by
              have h' := ((Sym2.map.injective σ.injective).eq_iff).mpr h
              rwa [hmap, Sym2.map_mk, Equiv.swap_apply_self, Equiv.swap_apply_self] at h'⟩ }
  let iso : Graph.Iso (whitneyTwoSwitch G₁ sep) (blackTaitMultigraph D₂ h₂) :=
    iso₁.trans (rotateCrossingBlackTaitMultigraphIso D₁ h₁ 0)
  exact ⟨3, D₁, D₂, h₁, h₂, by decide, hne, hReid, hPlan₁, hConn₁, hPlan₂, hConn₂,
    u, v, sep, ⟨huv, ⟨0, rfl⟩, ⟨1, Or.inl rfl⟩⟩, ⟨iso⟩⟩

end DiagramComputations

end PaperLib.KnotTheory.Alternating
