module

public import PaperLib.AlgebraicGeometry.Moduli.BoundaryStrata
public import Mathlib.Algebra.DirectSum.Module

import TauCeti.Data.Fin.Rev

/-!
# Prestable Dual Graphs, Genus-Zero Trees, Decorated Strata Spaces, and Gluing

Prestable $n$-pointed dual graphs of arithmetic genus $g$ with $\kappa/\psi$-monomial decorations,
forming the free $\mathbb{Q}$-vector space $S_{g,n}$ graded by edge count, together with
genus-zero tree characterizations, half-edge isomorphisms, canonical rational trees, and
vertex-gluing operators.

## Main declarations

* `TauCeti.DualGraph`: `incidentHalfEdges`, `markingsAt`, `specialPointCount`,
  `specialPointCount_eq_componentType_snd`, `sum_specialPointCount`, `arithmeticGenus_eq_zero_iff`,
  `firstBetti_eq_zero_iff_card_edge_add_one`, `endpoint_ne_of_firstBetti_eq_zero`,
  `not_isLoop_of_firstBetti_eq_zero`, `exists_valence_eq_one_of_firstBetti_eq_zero`, `HalfEdgeIso`,
  `glueAtVertex`, `arithmeticGenus_glueAtVertex`, `glueAtVertexIsoRight`.
* `AlgebraicGeometry`: `FinDualGraph`, `MonomialDecoration`, `DecoratedPrestableGraph`,
  `DecoratedStratum`, `StrataSpace`, `stratumBasis`, `strataSubspaceByEdges`,
  `isInternal_strataSubspaceByEdges`, `trivialPrestableGraph`, `twoVertexTreeGraph`,
  `unstableLeafGraph`, `semistableBubbleGraph`, `glueAtVertex`, `glueAtVertex_codimension_add`,
  `glueAtVertexLinear`, `glueAtVertexLinear_trivialPrestableGraph`, `relationsGeneratedBy`,
  `instNontrivialStrataSpace`.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset Function

universe u u' u'' v

/-! ### 1. Special-point combinatorics and genus-zero tree characterization -/

section TreeCombinatorics
variable {ι : Type v}
/-- The type of half-edges `(e, i)` of `G` incident to a vertex `v`. -/
abbrev incidentHalfEdges (G : DualGraph.{u, v} ι) (v : G.Vertex) : Type u :=
  {h : G.Edge × Fin 2 // G.endpoint h.1 h.2 = v}

/-- The type of markings `a : ι` carried by a vertex `v`. -/
abbrev markingsAt (G : DualGraph.{u, v} ι) (v : G.Vertex) : Type v := {a : ι // G.marking a = v}

@[simp] theorem card_incidentHalfEdges (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    Fintype.card (incidentHalfEdges G v) = G.valence v := by rw [valence_def, Fintype.card_subtype]

@[simp] theorem card_markingsAt [Fintype ι] (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    Fintype.card (markingsAt G v) = G.numMarkings v := by
  rw [numMarkings_def, Fintype.card_subtype]

/-- Total number of special points (`valence + numMarkings`) on a vertex `v` of `G`. -/
def specialPointCount [Fintype ι] (G : DualGraph.{u, v} ι) (v : G.Vertex) : ℕ :=
  G.valence v + G.numMarkings v

/-- Unfolding equation for `specialPointCount`. -/
lemma specialPointCount_def [Fintype ι] (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    G.specialPointCount v = G.valence v + G.numMarkings v := rfl

@[simp, grind =] theorem specialPointCount_eq_componentType_snd [Fintype ι]
    (G : DualGraph.{u, v} ι) (v : G.Vertex) : G.specialPointCount v = (G.componentType v).2 := rfl

/-- Total number of incident half-edges plus markings equals `specialPointCount`. -/
theorem card_incidentHalfEdges_sum_markingsAt [Fintype ι]
    (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    Fintype.card (incidentHalfEdges G v ⊕ markingsAt G v) = G.specialPointCount v := by
  rw [Fintype.card_sum, card_incidentHalfEdges, card_markingsAt, specialPointCount_def]

/-- Total special-point handshake identity: `∑ v, G.specialPointCount v = 2 * |E(G)| + |ι|`. -/
theorem sum_specialPointCount [Fintype ι] (G : DualGraph.{u, v} ι) :
    ∑ v : G.Vertex, G.specialPointCount v = 2 * Fintype.card G.Edge + Fintype.card ι := by
  simp only [specialPointCount_def, Finset.sum_add_distrib, G.sum_valence, G.sum_numMarkings]

/-- A dual graph `G` has arithmetic genus `0` iff all vertex genera and `G.firstBetti` are `0`. -/
theorem arithmeticGenus_eq_zero_iff (G : DualGraph.{u, v} ι) :
    G.arithmeticGenus = 0 ↔ (∀ v : G.Vertex, G.genus v = 0) ∧ G.firstBetti = 0 := by
  rw [arithmeticGenus_def, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff]; simp

/-- A connected dual graph has `G.firstBetti = 0` iff `|E(G)| + 1 = |V(G)|`. -/
theorem firstBetti_eq_zero_iff_card_edge_add_one (G : DualGraph.{u, v} ι) :
    G.firstBetti = 0 ↔ Fintype.card G.Edge + 1 = Fintype.card G.Vertex := by
  have h := G.firstBetti_add_card_vertex; omega

/-- Every edge of a tree (`G.firstBetti = 0`) joins two distinct vertices. -/
theorem endpoint_ne_of_firstBetti_eq_zero {G : DualGraph.{u, v} ι} (hb : G.firstBetti = 0)
    (e : G.Edge) : G.endpoint e 0 ≠ G.endpoint e 1 := by
  intro heq
  have hcard := (firstBetti_eq_zero_iff_card_edge_add_one G).mp hb
  have hconn := G.toSimpleGraph_connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hconn
  let f : G.Edge → Sym2 G.Vertex := fun e' ↦ s(G.endpoint e' 0, G.endpoint e' 1)
  have hsub : G.toSimpleGraph.edgeSet ⊆ f '' {e' : G.Edge | e' ≠ e} := by
    intro s hs; induction s using Sym2.ind with | h v w =>
    obtain ⟨hne, hadj⟩ := G.toSimpleGraph_adj.mp (SimpleGraph.mem_edgeSet _ |>.mp hs)
    obtain ⟨e', ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩⟩ := adj_iff.mp hadj
    · refine ⟨e', fun h' ↦ hne ?_, by simp [f, he₀, he₁]⟩
      subst h'; rw [← he₀, ← he₁, heq]
    · refine ⟨e', fun h' ↦ hne ?_, by simp [f, he₀, he₁, Sym2.eq_swap]⟩
      subst h'; rw [← he₀, ← he₁, heq]
  have hle : Nat.card G.toSimpleGraph.edgeSet ≤ Fintype.card G.Edge - 1 :=
    (Nat.card_mono (Set.toFinite _) hsub).trans <| (Nat.card_image_le (Set.toFinite _)).trans <| by
      rw [Nat.card_eq_fintype_card]; change Fintype.card {e' : G.Edge // e' ≠ e} ≤ _
      rw [Fintype.card_subtype_compl]; simp
  have hpos : 0 < Fintype.card G.Edge := Fintype.card_pos_iff.mpr ⟨e⟩; omega

/-- A tree (`G.firstBetti = 0`) contains no self-loop edges. -/
theorem not_isLoop_of_firstBetti_eq_zero {G : DualGraph.{u, v} ι} (hb : G.firstBetti = 0)
    (e : G.Edge) : ¬ G.IsLoop e := by rw [isLoop_iff]; exact endpoint_ne_of_firstBetti_eq_zero hb e

/-- Every tree (`G.firstBetti = 0`) with at least one edge has a leaf vertex of valence `1`. -/
theorem exists_valence_eq_one_of_firstBetti_eq_zero {G : DualGraph.{u, v} ι}
    (hb : G.firstBetti = 0) (hE : 0 < Fintype.card G.Edge) : ∃ v : G.Vertex, G.valence v = 1 := by
  have hcard := (firstBetti_eq_zero_iff_card_edge_add_one G).mp hb
  have hpos : ∀ v : G.Vertex, 0 < G.valence v := fun v ↦ by
    by_contra hv0; have hz : G.valence v = 0 := Nat.eq_zero_of_not_pos hv0
    have hall : ∀ w : G.Vertex, w = v := G.eq_of_forall_endpoint_zero_eq_iff fun e ↦
      iff_of_false (G.valence_eq_zero_iff.mp hz e 0) (G.valence_eq_zero_iff.mp hz e 1)
    have hle1 : Fintype.card G.Vertex ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    omega
  by_contra hnone
  have hge2 : ∀ v : G.Vertex, 2 ≤ G.valence v := fun v ↦
    by have hv1 : G.valence v ≠ 1 := fun hv ↦ hnone ⟨v, hv⟩; have hv0 := hpos v; omega
  have hsum : 2 * Fintype.card G.Vertex ≤ ∑ v : G.Vertex, G.valence v :=
    (by simp [mul_comm] : 2 * Fintype.card G.Vertex = ∑ _v : G.Vertex, 2).trans_le
      (Finset.sum_le_sum fun v _ ↦ hge2 v)
  rw [G.sum_valence] at hsum; omega
end TreeCombinatorics

/-! ### 2. Half-edge isomorphisms between dual graphs -/
section HalfEdgeIsos
variable {ι : Type v}
/-- A **half-edge isomorphism** between dual graphs `G` and `H`: bijections of vertices and edges
with branch permutations `branchPerm e : Equiv.Perm (Fin 2)` preserving `endpoint`, `genus`, and
`marking`. -/
@[ext]
structure HalfEdgeIso (G : DualGraph.{u, v} ι) (H : DualGraph.{u', v} ι) where
  /-- Bijection on vertex sets. -/
  vertexEquiv : G.Vertex ≃ H.Vertex
  /-- Bijection on edge sets. -/
  edgeEquiv : G.Edge ≃ H.Edge
  /-- Orientation permutation on the two half-edges of each edge. -/
  branchPerm : G.Edge → Equiv.Perm (Fin 2)
  /-- Compatibility of `endpoint` with `edgeEquiv` and `branchPerm`. -/
  endpoint_edgeEquiv (e : G.Edge) (i : Fin 2) :
    H.endpoint (edgeEquiv e) (branchPerm e i) = vertexEquiv (G.endpoint e i)
  /-- Compatibility of `genus` with `vertexEquiv`. -/
  genus_vertexEquiv (v : G.Vertex) : H.genus (vertexEquiv v) = G.genus v
  /-- Compatibility of `marking` with `vertexEquiv`. -/
  vertexEquiv_marking (a : ι) : vertexEquiv (G.marking a) = H.marking a
attribute [simp] HalfEdgeIso.endpoint_edgeEquiv HalfEdgeIso.genus_vertexEquiv
  HalfEdgeIso.vertexEquiv_marking
namespace HalfEdgeIso
variable {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι} {K : DualGraph.{u'', v} ι}

/-- Identity half-edge isomorphism on `G`. -/
def refl (G : DualGraph.{u, v} ι) : HalfEdgeIso G G :=
  ⟨.refl _, .refl _, fun _ ↦ 1, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem refl_vertexEquiv (G : DualGraph.{u, v} ι) :
    (refl G).vertexEquiv = .refl _ := rfl

@[simp] theorem refl_edgeEquiv (G : DualGraph.{u, v} ι) :
    (refl G).edgeEquiv = .refl _ := rfl

@[simp] theorem refl_branchPerm (G : DualGraph.{u, v} ι) (e : G.Edge) :
    (refl G).branchPerm e = 1 := rfl

/-- Inverse of a half-edge isomorphism. -/
def symm (f : HalfEdgeIso G H) : HalfEdgeIso H G where
  vertexEquiv := f.vertexEquiv.symm; edgeEquiv := f.edgeEquiv.symm
  branchPerm e := (f.branchPerm (f.edgeEquiv.symm e))⁻¹
  endpoint_edgeEquiv e i := f.vertexEquiv.injective <| by
    simpa using (f.endpoint_edgeEquiv (f.edgeEquiv.symm e)
      ((f.branchPerm (f.edgeEquiv.symm e))⁻¹ i)).symm
  genus_vertexEquiv v := by simpa using (f.genus_vertexEquiv (f.vertexEquiv.symm v)).symm
  vertexEquiv_marking a := f.vertexEquiv.injective (by simp)

/-- Composition of half-edge isomorphisms. -/
def trans (f : HalfEdgeIso G H) (g : HalfEdgeIso H K) : HalfEdgeIso G K where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv; edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  branchPerm e := g.branchPerm (f.edgeEquiv e) * f.branchPerm e
  endpoint_edgeEquiv _ _ := by simp
  genus_vertexEquiv _ := by simp
  vertexEquiv_marking _ := by simp

@[simp] theorem symm_vertexEquiv (f : HalfEdgeIso G H) :
    f.symm.vertexEquiv = f.vertexEquiv.symm := rfl

@[simp] theorem symm_edgeEquiv (f : HalfEdgeIso G H) : f.symm.edgeEquiv = f.edgeEquiv.symm := rfl

@[simp] theorem symm_branchPerm (f : HalfEdgeIso G H) (e : H.Edge) :
    f.symm.branchPerm e = (f.branchPerm (f.edgeEquiv.symm e))⁻¹ := rfl

@[simp] theorem trans_vertexEquiv (f : HalfEdgeIso G H) (g : HalfEdgeIso H K) :
    (f.trans g).vertexEquiv = f.vertexEquiv.trans g.vertexEquiv := rfl

@[simp] theorem trans_edgeEquiv (f : HalfEdgeIso G H) (g : HalfEdgeIso H K) :
    (f.trans g).edgeEquiv = f.edgeEquiv.trans g.edgeEquiv := rfl

@[simp] theorem trans_branchPerm (f : HalfEdgeIso G H) (g : HalfEdgeIso H K) (e : G.Edge) :
    (f.trans g).branchPerm e = g.branchPerm (f.edgeEquiv e) * f.branchPerm e := rfl

/-- Forgetful map from `HalfEdgeIso G H` to `G.Iso H`. -/
def toIso (f : HalfEdgeIso G H) : G.Iso H where
  vertexEquiv := f.vertexEquiv; edgeEquiv := f.edgeEquiv
  ends_edgeEquiv e := by
    rw [ends_def, ends_def, Sym2.map_mk, ← f.endpoint_edgeEquiv e 0,
      ← f.endpoint_edgeEquiv e 1, Sym2.eq_iff]
    have hne : f.branchPerm e 0 ≠ f.branchPerm e 1 := (f.branchPerm e).injective.ne (by decide)
    rcases Fin.fin_two_eq_or_eq_rev 0 (f.branchPerm e 0) with h0 | h0 <;>
      rcases Fin.fin_two_eq_or_eq_rev 0 (f.branchPerm e 1) with h1 | h1
    exacts [absurd (h0.trans h1.symm) hne, .inl ⟨h0.symm ▸ rfl, h1.symm ▸ rfl⟩,
      .inr ⟨h1.symm ▸ rfl, h0.symm ▸ rfl⟩, absurd (h0.trans h1.symm) hne]
  genus_vertexEquiv := f.genus_vertexEquiv; vertexEquiv_marking := f.vertexEquiv_marking

/-- Equivalence between `HalfEdgeIso G G` and `HalfEdgeAut G`. -/
def selfEquivAut (G : DualGraph.{u, v} ι) : HalfEdgeIso G G ≃ HalfEdgeAut G :=
  ⟨fun f ↦ ⟨f.vertexEquiv, f.edgeEquiv, f.branchPerm, f.endpoint_edgeEquiv,
    f.genus_vertexEquiv, f.vertexEquiv_marking⟩,
   fun φ ↦ ⟨φ.vertexEquiv, φ.edgeEquiv, φ.branchPerm, φ.endpoint_edgeEquiv,
    φ.genus_vertexEquiv, φ.vertexEquiv_marking⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Induced bijection on all half-edges `(G.Edge × Fin 2) ≃ (H.Edge × Fin 2)`. -/
def halfEdgeEquiv (f : HalfEdgeIso G H) : (G.Edge × Fin 2) ≃ (H.Edge × Fin 2) :=
  ⟨fun h ↦ (f.edgeEquiv h.1, f.branchPerm h.1 h.2),
   fun h ↦ (f.edgeEquiv.symm h.1, (f.branchPerm (f.edgeEquiv.symm h.1))⁻¹ h.2),
   fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩

@[simp] theorem halfEdgeEquiv_apply (f : HalfEdgeIso G H) (e : G.Edge) (i : Fin 2) :
    f.halfEdgeEquiv (e, i) = (f.edgeEquiv e, f.branchPerm e i) := rfl

@[simp] theorem halfEdgeEquiv_symm_apply (f : HalfEdgeIso G H) (e : H.Edge) (i : Fin 2) :
    f.halfEdgeEquiv.symm (e, i) =
      (f.edgeEquiv.symm e, (f.branchPerm (f.edgeEquiv.symm e))⁻¹ i) := rfl

/-- Induced bijection on incident half-edges at `v`. -/
def incidentHalfEdgesEquiv (f : HalfEdgeIso G H) (v : G.Vertex) :
    incidentHalfEdges G v ≃ incidentHalfEdges H (f.vertexEquiv v) :=
  ⟨fun h ↦ ⟨f.halfEdgeEquiv h.1, (f.endpoint_edgeEquiv h.1.1 h.1.2).trans (congrArg _ h.2)⟩,
   fun h ↦ ⟨f.halfEdgeEquiv.symm h.1,
    (f.symm.endpoint_edgeEquiv h.1.1 h.1.2).trans (by simp [h.2])⟩,
   fun h ↦ Subtype.ext (f.halfEdgeEquiv.left_inv h.1),
   fun h ↦ Subtype.ext (f.halfEdgeEquiv.right_inv h.1)⟩

/-- Induced bijection on markings at `v`. -/
def markingsAtEquiv (f : HalfEdgeIso G H) (v : G.Vertex) :
    markingsAt G v ≃ markingsAt H (f.vertexEquiv v) :=
  ⟨fun a ↦ ⟨a.1, by rw [← f.vertexEquiv_marking, a.2]⟩,
   fun a ↦ ⟨a.1, f.vertexEquiv.injective (by rw [f.vertexEquiv_marking, a.2])⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩
end HalfEdgeIso
end HalfEdgeIsos

/-! ### 3. Vertex gluing on arbitrary dual graphs -/
section DualGraphGluing
variable {ι : Type v} (G : DualGraph.{u, v} ι) (v : G.Vertex) {k₀ : ℕ}
  (φ : (incidentHalfEdges G v ⊕ markingsAt G v) ≃ Fin k₀)
/-- **Vertex gluing** on `DualGraph`: replaces vertex `v` of `G` by `G₀`, identifying the `k₀`
markings of `G₀` with the incident half-edges and markings at `v` via `φ`. -/
def glueAtVertex (G₀ : DualGraph.{u', 0} (Fin k₀)) : DualGraph.{max u u', v} ι where
  Vertex := {w : G.Vertex // w ≠ v} ⊕ G₀.Vertex
  vertexNonempty := ⟨.inr G₀.vertexNonempty.some⟩
  Edge := G.Edge ⊕ G₀.Edge
  endpoint
    | .inl e, i => if h : G.endpoint e i = v then .inr (G₀.marking (φ (.inl ⟨(e, i), h⟩)))
        else .inl ⟨G.endpoint e i, h⟩
    | .inr e₀, i => .inr (G₀.endpoint e₀ i)
  genus | .inl w => G.genus w.1 | .inr u => G₀.genus u
  marking a := if h : G.marking a = v then .inr (G₀.marking (φ (.inr ⟨a, h⟩)))
      else .inl ⟨G.marking a, h⟩
  connected := by
    let ep : (G.Edge ⊕ G₀.Edge) → Fin 2 → ({w : G.Vertex // w ≠ v} ⊕ G₀.Vertex)
      | .inl e, i => if h : G.endpoint e i = v then .inr (G₀.marking (φ (.inl ⟨(e, i), h⟩)))
          else .inl ⟨G.endpoint e i, h⟩
      | .inr e₀, i => .inr (G₀.endpoint e₀ i)
    let adj' : ({w : G.Vertex // w ≠ v} ⊕ G₀.Vertex) →
        ({w : G.Vertex // w ≠ v} ⊕ G₀.Vertex) → Prop :=
      fun a b ↦ ∃ e, (ep e 0 = a ∧ ep e 1 = b) ∨ (ep e 0 = b ∧ ep e 1 = a)
    have hsymm : ∀ {a b}, Relation.ReflTransGen adj' a b → Relation.ReflTransGen adj' b a :=
      fun h ↦ by induction h with | refl => exact .refl | tail _ hs ih =>
        obtain ⟨e, he⟩ := hs; exact .trans (.single ⟨e, he.symm⟩) ih
    have hG₀ : ∀ u₁ u₂, Relation.ReflTransGen adj' (.inr u₁) (.inr u₂) :=
      fun u₁ u₂ ↦ (G₀.connected u₁ u₂).lift Sum.inr fun _ _ ⟨e₀, h⟩ ↦
        ⟨.inr e₀, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ep]⟩
    have step : ∀ e i (ha : G.endpoint e i ≠ v),
        ep (.inl e) i = .inl ⟨G.endpoint e i, ha⟩ := fun e i ha ↦ by
      dsimp only [ep]; rw [dite_eq_right ha]
    have hreach : ∀ a (ha : a ≠ v),
        ∃ u, Relation.ReflTransGen adj' (.inl ⟨a, ha⟩) (.inr u) := by
      intro a ha; induction (G.connected a v) using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl ha
      | @head a b hab _ ih =>
        by_cases hbv : b = v <;> obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
        · exact ⟨_, .single ⟨.inl e,
            .inl ⟨step e 0 ha, by dsimp only [ep]; rw [dite_eq_left hbv]⟩⟩⟩
        · exact ⟨_, .single ⟨.inl e,
            .inr ⟨by dsimp only [ep]; rw [dite_eq_left hbv], step e 1 ha⟩⟩⟩
        · obtain ⟨u, hu⟩ := ih hbv; exact ⟨u, .head ⟨.inl e, .inl ⟨step e 0 ha, step e 1 hbv⟩⟩ hu⟩
        · obtain ⟨u, hu⟩ := ih hbv; exact ⟨u, .head ⟨.inl e, .inr ⟨step e 0 hbv, step e 1 ha⟩⟩ hu⟩
    have hR : ∀ x, ∃ u, Relation.ReflTransGen adj' x (.inr u) := fun
      | .inl ⟨w, hw⟩ => hreach w hw | .inr u => ⟨u, .refl⟩
    intro x y; obtain ⟨ux, hux⟩ := hR x; obtain ⟨uy, huy⟩ := hR y
    exact (hux.trans (hG₀ ux uy)).trans (hsymm huy)

@[simp] theorem card_edge_glueAtVertex (G₀ : DualGraph.{u', 0} (Fin k₀)) :
    Fintype.card (glueAtVertex G v φ G₀).Edge = Fintype.card G.Edge + Fintype.card G₀.Edge :=
  Fintype.card_sum

/-- Vertex count identity under vertex gluing: `|V(G')| + 1 = |V(G)| + |V(G₀)|`. -/
theorem card_vertex_glueAtVertex (G₀ : DualGraph.{u', 0} (Fin k₀)) :
    Fintype.card (glueAtVertex G v φ G₀).Vertex + 1 =
      Fintype.card G.Vertex + Fintype.card G₀.Vertex := by
  classical
  change Fintype.card ({w : G.Vertex // w ≠ v} ⊕ G₀.Vertex) + 1 = _
  rw [Fintype.card_sum, Fintype.card_subtype_compl]; simp only [Fintype.card_unique]
  have hpos : 0 < Fintype.card G.Vertex := Fintype.card_pos; omega

private theorem sum_subtype_ne_add {α : Type*} [Fintype α] [DecidableEq α] (v : α) (f : α → ℕ) :
    (∑ w : {w : α // w ≠ v}, f w.1) + f v = ∑ w : α, f w := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  rw [add_comm] at h; refine Eq.trans ?_ h; congr 1
  exact (Finset.sum_subtype (Finset.univ.erase v) (fun _ ↦ by simp [Finset.mem_erase]) f).symm

/-- Arithmetic genus law for vertex gluing. -/
theorem arithmeticGenus_glueAtVertex (G₀ : DualGraph.{u', 0} (Fin k₀)) :
    (glueAtVertex G v φ G₀).arithmeticGenus + G.genus v =
      G.arithmeticGenus + G₀.arithmeticGenus := by
  have hG' := (glueAtVertex G v φ G₀).arithmeticGenus_add_card_vertex
  have hG := G.arithmeticGenus_add_card_vertex; have hG₀ := G₀.arithmeticGenus_add_card_vertex
  have hV := card_vertex_glueAtVertex G v φ G₀; have hE := card_edge_glueAtVertex G v φ G₀
  have h1 : (∑ x : (glueAtVertex G v φ G₀).Vertex, (glueAtVertex G v φ G₀).genus x) =
      (∑ w : {w : G.Vertex // w ≠ v}, G.genus w.1) + ∑ u : G₀.Vertex, G₀.genus u :=
    Fintype.sum_sum_type _
  have h2 := sum_subtype_ne_add v G.genus; omega

/-- Vertex gluing respects `HalfEdgeIso` on the inner dual graph `G₀`. -/
def glueAtVertexIsoRight {G₀ : DualGraph.{u', 0} (Fin k₀)}
    {G₀' : DualGraph.{u'', 0} (Fin k₀)} (f₀ : HalfEdgeIso G₀ G₀') :
    HalfEdgeIso (glueAtVertex G v φ G₀) (glueAtVertex G v φ G₀') where
  vertexEquiv := Equiv.sumCongr (.refl _) f₀.vertexEquiv
  edgeEquiv := Equiv.sumCongr (.refl _) f₀.edgeEquiv
  branchPerm | .inl _ => 1 | .inr e₀ => f₀.branchPerm e₀
  endpoint_edgeEquiv e i := by
    rcases e with e | e₀
    · change (glueAtVertex G v φ G₀').endpoint (.inl e) i =
        (Equiv.sumCongr (.refl _) f₀.vertexEquiv) ((glueAtVertex G v φ G₀).endpoint (.inl e) i)
      dsimp only [glueAtVertex]; split_ifs
      exacts [congrArg Sum.inr (f₀.vertexEquiv_marking _).symm, rfl]
    · exact congrArg Sum.inr (f₀.endpoint_edgeEquiv e₀ i)
  genus_vertexEquiv u := by
    dsimp only [glueAtVertex]; rcases u with w | u₀ <;> [rfl; exact f₀.genus_vertexEquiv u₀]
  vertexEquiv_marking a := by
    dsimp only [glueAtVertex]
    split_ifs <;> [exact congrArg Sum.inr (f₀.vertexEquiv_marking _); rfl]
end DualGraphGluing
end TauCeti.DualGraph

/-! ### 4. Finite canonical dual graphs, monomial decorations, and strata spaces $S_{g,n}$ -/
namespace AlgebraicGeometry
open Finset Function TauCeti TauCeti.DualGraph
universe u
/-- Dual graph with canonical finite types `Fin nv`, `Fin ne`, `Fin n`. -/
@[ext]
structure FinDualGraph (nv ne n : ℕ) where
  /-- Positivity of the vertex count (`0 < nv`). -/
  vertexPos : 0 < nv
  /-- Endpoint map assigning each half-edge `(e, i)` to a vertex. -/
  endpoint : Fin ne → Fin 2 → Fin nv
  /-- Geometric genus assignment on vertices. -/
  genus : Fin nv → ℕ
  /-- Marking assignment on vertices. -/
  marking : Fin n → Fin nv
  /-- Connectedness of the underlying graph. -/
  connected : ∀ v w : Fin nv, Relation.ReflTransGen
    (fun v w ↦ ∃ e, (endpoint e 0 = v ∧ endpoint e 1 = w) ∨
      (endpoint e 0 = w ∧ endpoint e 1 = v)) v w
namespace FinDualGraph
/-- View a `FinDualGraph nv ne n` as a `TauCeti.DualGraph.{0} (Fin n)`. -/
abbrev toDualGraph {nv ne n : ℕ} (G : FinDualGraph nv ne n) : DualGraph.{0} (Fin n) where
  Vertex := Fin nv; vertexNonempty := ⟨⟨0, G.vertexPos⟩⟩; Edge := Fin ne
  endpoint := G.endpoint; genus := G.genus; marking := G.marking; connected := G.connected

/-- Convert an arbitrary `DualGraph.{u, 0} (Fin n)` into a `FinDualGraph nv ne n`. -/
def ofEquiv {n nv ne : ℕ} {G : DualGraph.{u, 0} (Fin n)}
    (eV : G.Vertex ≃ Fin nv) (eE : G.Edge ≃ Fin ne) : FinDualGraph nv ne n where
  vertexPos := by rw [← Fintype.card_fin nv, ← Fintype.card_congr eV]; exact Fintype.card_pos
  endpoint e i := eV (G.endpoint (eE.symm e) i)
  genus v := G.genus (eV.symm v); marking a := eV (G.marking a)
  connected v w := by
    let adj' : Fin nv → Fin nv → Prop := fun x y ↦
      ∃ e, (eV (G.endpoint (eE.symm e) 0) = x ∧ eV (G.endpoint (eE.symm e) 1) = y) ∨
        (eV (G.endpoint (eE.symm e) 0) = y ∧ eV (G.endpoint (eE.symm e) 1) = x)
    change Relation.ReflTransGen adj' v w
    have h : Relation.ReflTransGen adj' (eV (eV.symm v)) (eV (eV.symm w)) :=
      (G.connected (eV.symm v) (eV.symm w)).lift (⇑eV) fun a b ⟨e, hab⟩ ↦
        ⟨eE e, by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    simpa using h

/-- Canonical `HalfEdgeIso` between `G` and `(ofEquiv eV eE).toDualGraph`. -/
def ofEquivIso {n nv ne : ℕ} {G : DualGraph.{u, 0} (Fin n)}
    (eV : G.Vertex ≃ Fin nv) (eE : G.Edge ≃ Fin ne) :
    HalfEdgeIso G (ofEquiv eV eE).toDualGraph where
  vertexEquiv := eV; edgeEquiv := eE; branchPerm _ := 1
  endpoint_edgeEquiv e i := by dsimp [ofEquiv]; rw [eE.symm_apply_apply]
  genus_vertexEquiv v := by dsimp [ofEquiv]; rw [eV.symm_apply_apply]
  vertexEquiv_marking _ := rfl
end FinDualGraph

/-- Monomial decoration on `FinDualGraph nv ne n`: $\kappa$-exponents at vertices and
$\psi$-exponents at half-edges and legs. -/
@[ext]
structure MonomialDecoration (nv ne n : ℕ) where
  /-- Vertex $\kappa$-class exponent multiset on each vertex. -/
  kappa : Fin nv → (ℕ →₀ ℕ)
  /-- Half-edge $\psi$-class exponent at each half-edge `(e, i)`. -/
  psiHalfEdge : Fin ne × Fin 2 → ℕ
  /-- Marking leg $\psi$-class exponent at each marking `a`. -/
  psiLeg : Fin n → ℕ
namespace MonomialDecoration
/-- Zero monomial decoration on `FinDualGraph nv ne n`. -/
instance instZero (nv ne n : ℕ) : Zero (MonomialDecoration nv ne n) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩⟩

@[simp] theorem zero_kappa {nv ne n : ℕ} (v : Fin nv) :
    (0 : MonomialDecoration nv ne n).kappa v = 0 := rfl

@[simp] theorem zero_psiHalfEdge {nv ne n : ℕ} (h : Fin ne × Fin 2) :
    (0 : MonomialDecoration nv ne n).psiHalfEdge h = 0 := rfl

@[simp] theorem zero_psiLeg {nv ne n : ℕ} (a : Fin n) :
    (0 : MonomialDecoration nv ne n).psiLeg a = 0 := rfl

/-- Total $\kappa$-class codimension degree $\sum_v \sum_a a \cdot m_{v,a}$. -/
def kappaDegree {nv ne n : ℕ} (d : MonomialDecoration nv ne n) : ℕ :=
  ∑ v : Fin nv, (d.kappa v).sum fun a m ↦ a * m

/-- Unfolding equation for `MonomialDecoration.kappaDegree`. -/
lemma kappaDegree_def {nv ne n : ℕ} (d : MonomialDecoration nv ne n) :
    d.kappaDegree = ∑ v : Fin nv, (d.kappa v).sum fun a m ↦ a * m := rfl

/-- Total $\psi$-class codimension degree $\sum_h c_h + \sum_a c_a$. -/
def psiDegree {nv ne n : ℕ} (d : MonomialDecoration nv ne n) : ℕ :=
  (∑ h : Fin ne × Fin 2, d.psiHalfEdge h) + ∑ a : Fin n, d.psiLeg a

/-- Unfolding equation for `MonomialDecoration.psiDegree`. -/
lemma psiDegree_def {nv ne n : ℕ} (d : MonomialDecoration nv ne n) :
    d.psiDegree = (∑ h : Fin ne × Fin 2, d.psiHalfEdge h) + ∑ a : Fin n, d.psiLeg a := rfl

@[simp] theorem kappaDegree_zero (nv ne n : ℕ) :
    (0 : MonomialDecoration nv ne n).kappaDegree = 0 := by simp [kappaDegree_def]

@[simp] theorem psiDegree_zero (nv ne n : ℕ) :
    (0 : MonomialDecoration nv ne n).psiDegree = 0 := by simp [psiDegree_def]
end MonomialDecoration

/-- A **decorated prestable graph** of arithmetic genus `g` with `n` markings. -/
structure DecoratedPrestableGraph (g n : ℕ) where
  /-- Number of vertices. -/
  nv : ℕ
  /-- Number of edges. -/
  ne : ℕ
  /-- Underlying canonical finite dual graph. -/
  graph : FinDualGraph nv ne n
  /-- Arithmetic genus constraint equal to `g`. -/
  arithmeticGenus_eq : graph.toDualGraph.arithmeticGenus = g
  /-- Monomial $\kappa$/$\psi$ decoration on `graph`. -/
  decoration : MonomialDecoration nv ne n
namespace DecoratedPrestableGraph
/-- Total codimension `ne + kappaDegree + psiDegree` of a decorated prestable graph. -/
def codimension {g n : ℕ} (Γ : DecoratedPrestableGraph g n) : ℕ :=
  Γ.ne + Γ.decoration.kappaDegree + Γ.decoration.psiDegree

/-- Unfolding equation for `DecoratedPrestableGraph.codimension`. -/
lemma codimension_def {g n : ℕ} (Γ : DecoratedPrestableGraph g n) :
    Γ.codimension = Γ.ne + Γ.decoration.kappaDegree + Γ.decoration.psiDegree := rfl

/-- Decoration-preserving half-edge isomorphism between decorated prestable graphs. -/
@[ext]
structure Iso {g n : ℕ} (Γ₁ Γ₂ : DecoratedPrestableGraph g n) where
  /-- Underlying half-edge isomorphism of dual graphs. -/
  toHalfEdgeIso : HalfEdgeIso Γ₁.graph.toDualGraph Γ₂.graph.toDualGraph
  /-- Compatibility of vertex $\kappa$-decorations under `vertexEquiv`. -/
  kappa_vertexEquiv (v : Fin Γ₁.nv) :
    Γ₂.decoration.kappa (toHalfEdgeIso.vertexEquiv v) = Γ₁.decoration.kappa v
  /-- Compatibility of half-edge $\psi$-decorations under `edgeEquiv` and `branchPerm`. -/
  psiHalfEdge_edgeEquiv (e : Fin Γ₁.ne) (i : Fin 2) :
    Γ₂.decoration.psiHalfEdge (toHalfEdgeIso.edgeEquiv e, toHalfEdgeIso.branchPerm e i) =
      Γ₁.decoration.psiHalfEdge (e, i)
  /-- Equality of leg $\psi$-decorations. -/
  psiLeg_eq (a : Fin n) : Γ₂.decoration.psiLeg a = Γ₁.decoration.psiLeg a
namespace Iso
variable {g n : ℕ}
/-- Identity isomorphism of a decorated prestable graph. -/
def refl (Γ : DecoratedPrestableGraph g n) : Γ.Iso Γ :=
  ⟨HalfEdgeIso.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse of a decorated prestable graph isomorphism. -/
def symm {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) : Γ₂.Iso Γ₁ where
  toHalfEdgeIso := f.toHalfEdgeIso.symm
  kappa_vertexEquiv v := by
    simpa using (f.kappa_vertexEquiv (f.toHalfEdgeIso.vertexEquiv.symm v)).symm
  psiHalfEdge_edgeEquiv e i := by
    simpa using (f.psiHalfEdge_edgeEquiv (f.toHalfEdgeIso.edgeEquiv.symm e)
      ((f.toHalfEdgeIso.branchPerm (f.toHalfEdgeIso.edgeEquiv.symm e))⁻¹ i)).symm
  psiLeg_eq a := (f.psiLeg_eq a).symm

/-- Composition of decorated prestable graph isomorphisms. -/
def trans {Γ₁ Γ₂ Γ₃ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) (h : Γ₂.Iso Γ₃) : Γ₁.Iso Γ₃ where
  toHalfEdgeIso := f.toHalfEdgeIso.trans h.toHalfEdgeIso
  kappa_vertexEquiv v := by simp [h.kappa_vertexEquiv, f.kappa_vertexEquiv]
  psiHalfEdge_edgeEquiv e i := by simp [h.psiHalfEdge_edgeEquiv, f.psiHalfEdge_edgeEquiv]
  psiLeg_eq a := (h.psiLeg_eq a).trans (f.psiLeg_eq a)

/-- Edge-count preservation under `DecoratedPrestableGraph.Iso`. -/
theorem ne_eq {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) :
    Γ₁.ne = Γ₂.ne := by simpa using Fintype.card_congr f.toHalfEdgeIso.edgeEquiv

/-- Codimension preservation under `DecoratedPrestableGraph.Iso`. -/
theorem codimension_eq {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) :
    Γ₁.codimension = Γ₂.codimension := by
  have hne := f.ne_eq
  have hκ : Γ₁.decoration.kappaDegree = Γ₂.decoration.kappaDegree := by
    rw [MonomialDecoration.kappaDegree_def, MonomialDecoration.kappaDegree_def,
      ← f.toHalfEdgeIso.vertexEquiv.sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [f.kappa_vertexEquiv]
  have hψ : Γ₁.decoration.psiDegree = Γ₂.decoration.psiDegree := by
    rw [MonomialDecoration.psiDegree_def, MonomialDecoration.psiDegree_def]; congr 1
    · rw [← f.toHalfEdgeIso.halfEdgeEquiv.sum_comp]
      exact Finset.sum_congr rfl fun ⟨e, i⟩ _ ↦ (f.psiHalfEdge_edgeEquiv e i).symm
    · exact Finset.sum_congr rfl fun a _ ↦ (f.psiLeg_eq a).symm
  rw [codimension_def, codimension_def]; omega
end Iso
/-- Isomorphism setoid on `DecoratedPrestableGraph g n`. -/
instance instSetoid (g n : ℕ) : Setoid (DecoratedPrestableGraph g n) where
  r Γ₁ Γ₂ := Nonempty (Γ₁.Iso Γ₂)
  iseqv := ⟨fun Γ ↦ ⟨Iso.refl Γ⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩, fun ⟨f⟩ ⟨h⟩ ↦ ⟨f.trans h⟩⟩
end DecoratedPrestableGraph

/-- Isomorphism classes of decorated prestable `(g, n)`-graphs. -/
def DecoratedStratum (g n : ℕ) : Type := Quotient (DecoratedPrestableGraph.instSetoid g n)
namespace DecoratedStratum
/-- Quotient map sending a decorated prestable graph to its isomorphism class. -/
def mk {g n : ℕ} (Γ : DecoratedPrestableGraph g n) : DecoratedStratum g n :=
  Quotient.mk (DecoratedPrestableGraph.instSetoid g n) Γ

/-- Isomorphic decorated prestable graphs represent the same `DecoratedStratum`. -/
theorem sound {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) :
    mk Γ₁ = mk Γ₂ := Quotient.sound ⟨f⟩

/-- Number of edges of an isomorphism class `DecoratedStratum g n`. -/
def edgeCount {g n : ℕ} : DecoratedStratum g n → ℕ :=
  Quotient.lift (fun Γ ↦ Γ.ne) fun _ _ ⟨f⟩ ↦ f.ne_eq

@[simp] theorem edgeCount_mk {g n : ℕ} (Γ : DecoratedPrestableGraph g n) :
    (mk Γ).edgeCount = Γ.ne := rfl

/-- Total codimension of an isomorphism class `DecoratedStratum g n`. -/
def codimension {g n : ℕ} : DecoratedStratum g n → ℕ :=
  Quotient.lift (fun Γ ↦ Γ.codimension) fun _ _ ⟨f⟩ ↦ f.codimension_eq

@[simp] theorem codimension_mk {g n : ℕ} (Γ : DecoratedPrestableGraph g n) :
    (mk Γ).codimension = Γ.codimension := rfl
end DecoratedStratum

/-- The free `ℚ`-vector space $S_{g,n}$ spanned by decorated prestable `(g, n)`-strata. -/
abbrev StrataSpace (g n : ℕ) : Type := DecoratedStratum g n →₀ ℚ

/-- Canonical basis vector `[s] ∈ StrataSpace g n` attached to `s`. -/
noncomputable def stratumBasis {g n : ℕ} (s : DecoratedStratum g n) : StrataSpace g n :=
  Finsupp.single s 1

/-- Unfolding equation for `stratumBasis`. -/
lemma stratumBasis_def {g n : ℕ} (s : DecoratedStratum g n) :
    stratumBasis s = Finsupp.single s 1 := rfl

@[simp] theorem stratumBasis_ne_zero {g n : ℕ} (s : DecoratedStratum g n) :
    stratumBasis s ≠ 0 := by rw [stratumBasis_def]; exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- `stratumBasis` is injective. -/
theorem stratumBasis_injective {g n : ℕ} : Function.Injective (@stratumBasis g n) :=
  fun _ _ h ↦ Finsupp.single_left_injective one_ne_zero h

/-- The `ℚ`-subspace of `StrataSpace g n` spanned by strata with `p` edges. -/
def strataSubspaceByEdges (g n p : ℕ) : Submodule ℚ (StrataSpace g n) where
  carrier := {x : StrataSpace g n | ∀ s, x s ≠ 0 → s.edgeCount = p}
  zero_mem' _ hs := absurd rfl hs
  add_mem' {x y} hx hy s hs :=
    if hxs : x s = 0 then hy s fun h ↦ hs (by simp [hxs, h]) else hx s hxs
  smul_mem' _ {x} hx s hs := hx s fun h ↦ hs (by simp [h])

@[simp] theorem mem_strataSubspaceByEdges_iff {g n p : ℕ} {x : StrataSpace g n} :
    x ∈ strataSubspaceByEdges g n p ↔ ∀ s, x s ≠ 0 → s.edgeCount = p := Iff.rfl

theorem stratumBasis_mem_strataSubspaceByEdges_iff {g n p : ℕ} {s : DecoratedStratum g n} :
    stratumBasis s ∈ strataSubspaceByEdges g n p ↔ s.edgeCount = p := by
  rw [mem_strataSubspaceByEdges_iff, stratumBasis_def]
  refine ⟨fun h ↦ h s (by simp), fun h t ht ↦ ?_⟩
  by_cases hts : t = s <;> [rwa [hts]; exact absurd (Finsupp.single_eq_of_ne hts) ht]

private def strataSubspaceByEdgesCompl (g n p : ℕ) : Submodule ℚ (StrataSpace g n) where
  carrier := {x : StrataSpace g n | ∀ s, x s ≠ 0 → s.edgeCount ≠ p}
  zero_mem' _ hs := absurd rfl hs
  add_mem' {x y} hx hy s hs :=
    if hxs : x s = 0 then hy s fun h ↦ hs (by simp [hxs, h]) else hx s hxs
  smul_mem' _ {x} hx s hs := hx s fun h ↦ hs (by simp [h])

/-- The edge-count graded subspaces `strataSubspaceByEdges g n` are independent. -/
theorem iSupIndep_strataSubspaceByEdges (g n : ℕ) : iSupIndep (strataSubspaceByEdges g n) := by
  rw [iSupIndep_def]; intro p; rw [disjoint_iff_inf_le]; intro x ⟨hxp, hxne⟩
  have hle : (⨆ j ≠ p, strataSubspaceByEdges g n j) ≤ strataSubspaceByEdgesCompl g n p :=
    iSup₂_le fun j hjp _ hxj s hs ↦ by rw [mem_strataSubspaceByEdges_iff.mp hxj s hs]; exact hjp
  ext s; by_contra hs; exact hle hxne s hs (hxp s hs)

/-- The edge-count graded subspaces `strataSubspaceByEdges g n p` span `StrataSpace g n`. -/
theorem iSup_strataSubspaceByEdges_eq_top (g n : ℕ) :
    ⨆ p : ℕ, strataSubspaceByEdges g n p = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [← x.sum_single]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [show Finsupp.single s (x s) = x s • stratumBasis s by
    rw [stratumBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem s.edgeCount (stratumBasis_mem_strataSubspaceByEdges_iff.mpr rfl))

/-- Internal direct-sum decomposition of `StrataSpace g n` by edge count. -/
theorem isInternal_strataSubspaceByEdges (g n : ℕ) :
    DirectSum.IsInternal (strataSubspaceByEdges g n) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_strataSubspaceByEdges g n) (iSup_strataSubspaceByEdges_eq_top g n)

/-! ### 5. Canonical prestable graphs and vertex gluing on decorated strata -/
section CanonicalGraphs
/-- Canonical `1`-vertex, `0`-edge prestable graph of genus `g` with `n` markings. -/
abbrev trivialPrestableGraph (g n : ℕ) : DecoratedPrestableGraph g n where
  nv := 1; ne := 0
  graph := FinDualGraph.mk Nat.zero_lt_one Fin.elim0 (fun _ ↦ g) (fun _ ↦ 0)
    (fun v w ↦ by rw [Subsingleton.elim v w])
  arithmeticGenus_eq := by simp [arithmeticGenus_def, firstBetti_def]
  decoration := 0

@[simp] theorem codimension_trivialPrestableGraph (g n : ℕ) :
    (trivialPrestableGraph g n).codimension = 0 := by simp [DecoratedPrestableGraph.codimension_def]

theorem isStable_trivialPrestableGraph_iff {g n : ℕ} :
    (trivialPrestableGraph g n).graph.toDualGraph.IsStable ↔ 2 < 2 * g + n := by
  rw [isStable_iff_forall_componentType, Fin.forall_fin_one, componentType_def, valence_def,
    numMarkings_def]
  simp [trivialPrestableGraph]

/-- Two-vertex, one-edge genus-`0` tree `D(I₁ | I₁ᶜ)`. -/
abbrev twoVertexTreeGraph (n : ℕ) (I₁ : Finset (Fin n)) : DecoratedPrestableGraph 0 n where
  nv := 2; ne := 1
  graph := FinDualGraph.mk Nat.zero_lt_two (fun _ i ↦ i) (fun _ ↦ 0)
    (fun a ↦ if a ∈ I₁ then 0 else 1) (fun v w ↦ by
      fin_cases v <;> fin_cases w
      exacts [.refl, .single ⟨0, .inl ⟨rfl, rfl⟩⟩,
        .single ⟨0, .inr ⟨rfl, rfl⟩⟩, .refl])
  arithmeticGenus_eq := by simp [arithmeticGenus_def, firstBetti_def]
  decoration := 0

@[simp] theorem codimension_twoVertexTreeGraph (n : ℕ) (I₁ : Finset (Fin n)) :
    (twoVertexTreeGraph n I₁).codimension = 1 := by simp [DecoratedPrestableGraph.codimension_def]

/-- A two-vertex tree graph has first Betti number `0`. -/
theorem firstBetti_twoVertexTreeGraph (n : ℕ) (I₁ : Finset (Fin n)) :
    (twoVertexTreeGraph n I₁).graph.toDualGraph.firstBetti = 0 := by simp [firstBetti_def]

@[simp] theorem valence_twoVertexTreeGraph (n : ℕ) (I₁ : Finset (Fin n)) (v : Fin 2) :
    (twoVertexTreeGraph n I₁).graph.toDualGraph.valence v = 1 := by
  rw [valence_eq_sum]; change (∑ _ : Fin 1, (Finset.univ.filter fun i : Fin 2 ↦ i = v).card) = 1
  fin_cases v <;> decide

@[simp] theorem numMarkings_twoVertexTreeGraph_zero (n : ℕ) (I₁ : Finset (Fin n)) :
    (twoVertexTreeGraph n I₁).graph.toDualGraph.numMarkings 0 = I₁.card := by
  rw [numMarkings_def]
  change (Finset.univ.filter fun a : Fin n ↦ (if a ∈ I₁ then (0 : Fin 2) else 1) = 0).card = _
  congr 1; ext a; by_cases ha : a ∈ I₁ <;> simp [ha]

@[simp] theorem numMarkings_twoVertexTreeGraph_one (n : ℕ) (I₁ : Finset (Fin n)) :
    (twoVertexTreeGraph n I₁).graph.toDualGraph.numMarkings 1 = n - I₁.card := by
  have hsum := (twoVertexTreeGraph n I₁).graph.toDualGraph.sum_numMarkings
  change (∑ v : Fin 2, _) = Fintype.card (Fin n) at hsum
  rw [Fin.sum_univ_two, numMarkings_twoVertexTreeGraph_zero, Fintype.card_fin] at hsum; omega

/-- Genus-`0` two-vertex tree $\Gamma_0$ with all `n` markings on `0` and an unmarked leaf `1`. -/
abbrev unstableLeafGraph (n : ℕ) : DecoratedPrestableGraph 0 n := twoVertexTreeGraph n Finset.univ

/-- `unstableLeafGraph n` fails semistability at the unmarked leaf vertex `1`. -/
theorem unstableLeafGraph_not_isSemistable (n : ℕ) :
    ¬ (unstableLeafGraph n).graph.toDualGraph.IsSemistable := by
  intro hss; rw [isSemistable_iff] at hss; have h1 := hss 1
  rw [logCanonicalDegree_def, valence_twoVertexTreeGraph, numMarkings_twoVertexTreeGraph_one,
    Finset.card_univ, Fintype.card_fin, Nat.sub_self] at h1
  change (0 : ℤ) ≤ 2 * (0 : ℕ) - 2 + 1 + 0 at h1; omega

/-- Genus-`0` two-vertex tree $\Gamma_i$ with marking `i` on `1` and all others on `0`. -/
abbrev semistableBubbleGraph (n : ℕ) (i : Fin n) : DecoratedPrestableGraph 0 n :=
  twoVertexTreeGraph n (Finset.univ.erase i)

/-- `semistableBubbleGraph n i` is semistable whenever `2 ≤ n`. -/
theorem semistableBubbleGraph_isSemistable (n : ℕ) (i : Fin n) (hn : 2 ≤ n) :
    (semistableBubbleGraph n i).graph.toDualGraph.IsSemistable := by
  rw [isSemistable_iff]; intro v; rw [logCanonicalDegree_def, valence_twoVertexTreeGraph]
  have hc : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  fin_cases v <;> [ (dsimp; rw [numMarkings_twoVertexTreeGraph_zero, hc]);
    (dsimp; rw [numMarkings_twoVertexTreeGraph_one, hc]) ] <;> omega

/-- `semistableBubbleGraph n i` is not stable because vertex `1` has only two special points. -/
theorem semistableBubbleGraph_not_isStable (n : ℕ) (i : Fin n) :
    ¬ (semistableBubbleGraph n i).graph.toDualGraph.IsStable := by
  intro hst; rw [isStable_iff] at hst; have h1 := hst 1
  rw [logCanonicalDegree_def, valence_twoVertexTreeGraph, numMarkings_twoVertexTreeGraph_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
  have := Fin.pos i; change (0 : ℤ) < 2 * (0 : ℕ) - 2 + 1 + (n - (n - 1) : ℕ) at h1; omega
end CanonicalGraphs

section VertexGluing
/-- Canonical equivalence `({w : Fin nv // w ≠ v} ⊕ Fin nv₀) ≃ Fin ((nv - 1) + nv₀)`. -/
def eraseSumEquiv {nv nv₀ : ℕ} (hpos : 0 < nv) (v : Fin nv) :
    ({w : Fin nv // w ≠ v} ⊕ Fin nv₀) ≃ Fin ((nv - 1) + nv₀) :=
  let eCast : Fin nv ≃ Fin ((nv - 1) + 1) := finCongr (Nat.succ_pred_eq_of_pos hpos).symm
  let eSub : {w : Fin nv // w ≠ v} ≃ {w : Fin ((nv - 1) + 1) // w ≠ eCast v} :=
    Equiv.subtypeEquiv eCast (fun _ ↦ eCast.injective.ne_iff.symm)
  ((eSub.trans (finSuccAboveEquiv (eCast v)).symm).sumCongr (.refl _)).trans finSumFinEquiv

/-- Gluing-site equivalence `(incidentHalfEdges G v ⊕ markingsAt G v) ≃ Fin k₀`. -/
abbrev GluingSiteEquiv {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (v : Fin Γ.nv) (k₀ : ℕ) : Type :=
  (incidentHalfEdges Γ.graph.toDualGraph v ⊕ markingsAt Γ.graph.toDualGraph v) ≃ Fin k₀

section GluingOps
variable {g n : ℕ} (Γ : DecoratedPrestableGraph g n) (v : Fin Γ.nv) {k₀ : ℕ}
  (φ : GluingSiteEquiv Γ v k₀)

/-- Gluing an inner decorated graph `Γ₀` into vertex `v` of `Γ` along `φ`. -/
def glueAtVertex (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀) :
    DecoratedPrestableGraph g n where
  nv := (Γ.nv - 1) + Γ₀.nv; ne := Γ.ne + Γ₀.ne
  graph := FinDualGraph.ofEquiv
    (G := TauCeti.DualGraph.glueAtVertex Γ.graph.toDualGraph v φ Γ₀.graph.toDualGraph)
    (eraseSumEquiv Γ.graph.vertexPos v) finSumFinEquiv
  arithmeticGenus_eq := by
    have hiso := FinDualGraph.ofEquivIso
      (G := TauCeti.DualGraph.glueAtVertex Γ.graph.toDualGraph v φ Γ₀.graph.toDualGraph)
      (eraseSumEquiv Γ.graph.vertexPos v) finSumFinEquiv
    have hgen := TauCeti.DualGraph.arithmeticGenus_glueAtVertex
      Γ.graph.toDualGraph v φ Γ₀.graph.toDualGraph
    rw [← hiso.toIso.arithmeticGenus_eq, Γ.arithmeticGenus_eq, Γ₀.arithmeticGenus_eq] at *
    change _ + Γ.graph.genus v = g + Γ.graph.genus v at hgen; omega
  decoration :=
    { kappa := fun u' ↦ match (eraseSumEquiv Γ.graph.vertexPos v).symm u' with
        | .inl w => Γ.decoration.kappa w.1 | .inr u => Γ₀.decoration.kappa u
      psiHalfEdge := fun ⟨e', i⟩ ↦ match finSumFinEquiv.symm e' with
        | .inl e => if h : Γ.graph.endpoint e i = v then
            Γ.decoration.psiHalfEdge (e, i) + Γ₀.decoration.psiLeg (φ (.inl ⟨(e, i), h⟩))
          else Γ.decoration.psiHalfEdge (e, i)
        | .inr e₀ => Γ₀.decoration.psiHalfEdge (e₀, i)
      psiLeg := fun a ↦ if h : Γ.graph.marking a = v then
          Γ.decoration.psiLeg a + Γ₀.decoration.psiLeg (φ (.inr ⟨a, h⟩))
        else Γ.decoration.psiLeg a }

@[simp] theorem glueAtVertex_ne (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀) :
    (glueAtVertex Γ v φ Γ₀).ne = Γ.ne + Γ₀.ne := rfl

private theorem sum_filter_ite_add {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℕ) (g : {a : α // p a} → ℕ) :
    (∑ a : α, if h : p a then f a + g ⟨a, h⟩ else f a) =
      (∑ a : α, f a) + ∑ a : {a : α // p a}, g a := by
  simp_rw [show ∀ a, (if h : p a then f a + g ⟨a, h⟩ else f a) =
      f a + if h : p a then g ⟨a, h⟩ else 0 from fun a ↦ by split_ifs <;> rfl,
    Finset.sum_add_distrib]; congr 1
  rw [show (∑ a : α, if h : p a then g ⟨a, h⟩ else 0) =
      ∑ a ∈ (Finset.univ : Finset α).filter p, if h : p a then g ⟨a, h⟩ else 0 by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl]
  exact Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨a, ha⟩ _ ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
    fun _ ha ↦ dite_eq_left (Finset.mem_filter.mp ha).2

private theorem glueAtVertex_kappa_apply (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀)
    (x : {w : Fin Γ.nv // w ≠ v} ⊕ Fin Γ₀.nv) :
    (glueAtVertex Γ v φ Γ₀).decoration.kappa (eraseSumEquiv Γ.graph.vertexPos v x) =
      match x with | .inl w => Γ.decoration.kappa w.1 | .inr u => Γ₀.decoration.kappa u := by
  dsimp only [glueAtVertex]; rw [Equiv.symm_apply_apply]

private theorem glueAtVertex_psiHalfEdge_apply
    (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀)
    (x : Fin Γ.ne ⊕ Fin Γ₀.ne) (i : Fin 2) :
    (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge (finSumFinEquiv x, i) =
      match x with
      | .inl e => if h : Γ.graph.endpoint e i = v then
          Γ.decoration.psiHalfEdge (e, i) + Γ₀.decoration.psiLeg (φ (.inl ⟨(e, i), h⟩))
        else Γ.decoration.psiHalfEdge (e, i)
      | .inr e₀ => Γ₀.decoration.psiHalfEdge (e₀, i) := by
  dsimp only [glueAtVertex]; rw [Equiv.symm_apply_apply]

/-- Subtraction-free codimension law for vertex gluing:
`(glueAtVertex Γ v φ Γ₀).codimension + deg_κ(Γ, v) = Γ.codimension + Γ₀.codimension`. -/
theorem glueAtVertex_codimension_add (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀) :
    (glueAtVertex Γ v φ Γ₀).codimension + (Γ.decoration.kappa v).sum (fun a m ↦ a * m) =
      Γ.codimension + Γ₀.codimension := by
  have hκ : (glueAtVertex Γ v φ Γ₀).decoration.kappaDegree +
      (Γ.decoration.kappa v).sum (fun a m ↦ a * m) =
      Γ.decoration.kappaDegree + Γ₀.decoration.kappaDegree := by
    have hsum : (glueAtVertex Γ v φ Γ₀).decoration.kappaDegree =
        (∑ w : {w : Fin Γ.nv // w ≠ v}, (Γ.decoration.kappa w.1).sum fun a m ↦ a * m) +
          Γ₀.decoration.kappaDegree := by
      calc (glueAtVertex Γ v φ Γ₀).decoration.kappaDegree
          = ∑ x, ((glueAtVertex Γ v φ Γ₀).decoration.kappa
              (eraseSumEquiv Γ.graph.vertexPos v x)).sum fun a m ↦ a * m :=
            (Fintype.sum_equiv (eraseSumEquiv Γ.graph.vertexPos v) _ _ fun _ ↦ rfl).symm
        _ = _ := by
            rw [Fintype.sum_sum_type]; congr 1 <;>
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [glueAtVertex_kappa_apply]
    have hsplit := sum_subtype_ne_add v (fun w ↦ (Γ.decoration.kappa w).sum fun a m ↦ a * m)
    change _ + _ = Γ.decoration.kappaDegree at hsplit; omega
  have hψ : (glueAtVertex Γ v φ Γ₀).decoration.psiDegree =
      Γ.decoration.psiDegree + Γ₀.decoration.psiDegree := by
    have hhe : (∑ h : Fin (glueAtVertex Γ v φ Γ₀).ne × Fin 2,
        (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge h) =
        (∑ h : Fin Γ.ne × Fin 2, Γ.decoration.psiHalfEdge h) +
          (∑ h₀ : Fin Γ₀.ne × Fin 2, Γ₀.decoration.psiHalfEdge h₀) +
          ∑ h : incidentHalfEdges Γ.graph.toDualGraph v,
            Γ₀.decoration.psiLeg (φ (.inl h)) := by
      calc (∑ h, (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge h)
          = ∑ x : (Fin Γ.ne ⊕ Fin Γ₀.ne) × Fin 2,
              (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge (finSumFinEquiv x.1, x.2) :=
            (Fintype.sum_equiv (finSumFinEquiv.prodCongr (.refl (Fin 2))) _ _ fun _ ↦ rfl).symm
        _ = (∑ e, ∑ i, (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge
                (finSumFinEquiv (.inl e), i)) + ∑ e₀, ∑ i,
              (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge (finSumFinEquiv (.inr e₀), i) := by
            rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
        _ = _ := by
            simp_rw [glueAtVertex_psiHalfEdge_apply]
            rw [← Fintype.sum_prod_type (f := fun h : Fin Γ.ne × Fin 2 ↦
                if hh : Γ.graph.endpoint h.1 h.2 = v then
                  Γ.decoration.psiHalfEdge h + Γ₀.decoration.psiLeg (φ (.inl ⟨h, hh⟩))
                else Γ.decoration.psiHalfEdge h),
              ← Fintype.sum_prod_type (f := Γ₀.decoration.psiHalfEdge),
              sum_filter_ite_add (fun h : Fin Γ.ne × Fin 2 ↦ Γ.graph.endpoint h.1 h.2 = v)
                Γ.decoration.psiHalfEdge (fun h ↦ Γ₀.decoration.psiLeg (φ (.inl h)))]
            ac_rfl
    have hleg : (∑ a : Fin n, (glueAtVertex Γ v φ Γ₀).decoration.psiLeg a) =
        (∑ a : Fin n, Γ.decoration.psiLeg a) +
          ∑ m : markingsAt Γ.graph.toDualGraph v, Γ₀.decoration.psiLeg (φ (.inr m)) :=
      sum_filter_ite_add (fun a : Fin n ↦ Γ.graph.marking a = v)
        Γ.decoration.psiLeg (fun m ↦ Γ₀.decoration.psiLeg (φ (.inr m)))
    have hφ : (∑ h, Γ₀.decoration.psiLeg (φ (.inl h))) +
        (∑ m, Γ₀.decoration.psiLeg (φ (.inr m))) = ∑ a₀ : Fin k₀, Γ₀.decoration.psiLeg a₀ :=
      (Fintype.sum_sum_type fun x ↦ Γ₀.decoration.psiLeg (φ x)).symm.trans (φ.sum_comp _)
    rw [MonomialDecoration.psiDegree_def, MonomialDecoration.psiDegree_def,
      MonomialDecoration.psiDegree_def, hhe, hleg]; omega
  have hne : (glueAtVertex Γ v φ Γ₀).ne = Γ.ne + Γ₀.ne := rfl
  rw [DecoratedPrestableGraph.codimension_def, DecoratedPrestableGraph.codimension_def,
    DecoratedPrestableGraph.codimension_def]; omega

/-- When `Γ.decoration.kappa v = 0`, vertex gluing adds codimensions. -/
theorem glueAtVertex_codimension_of_kappa_eq_zero
    (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀) (hκ : Γ.decoration.kappa v = 0) :
    (glueAtVertex Γ v φ Γ₀).codimension = Γ.codimension + Γ₀.codimension := by
  have h := glueAtVertex_codimension_add Γ v φ Γ₀; rw [hκ] at h; simpa using h

/-- Vertex gluing respects `DecoratedPrestableGraph.Iso` on the inner decorated graph `Γ₀`. -/
def glueAtVertexIso {Γ₀ Γ₀' : DecoratedPrestableGraph (Γ.graph.genus v) k₀}
    (f₀ : DecoratedPrestableGraph.Iso Γ₀ Γ₀') :
    DecoratedPrestableGraph.Iso (glueAtVertex Γ v φ Γ₀) (glueAtVertex Γ v φ Γ₀') :=
  let G := TauCeti.DualGraph.glueAtVertex Γ.graph.toDualGraph v φ Γ₀.graph.toDualGraph
  let G' := TauCeti.DualGraph.glueAtVertex Γ.graph.toDualGraph v φ Γ₀'.graph.toDualGraph
  let eV : G.Vertex ≃ Fin (Γ.nv - 1 + Γ₀.nv) := eraseSumEquiv Γ.graph.vertexPos v
  let eV' : G'.Vertex ≃ Fin (Γ.nv - 1 + Γ₀'.nv) := eraseSumEquiv Γ.graph.vertexPos v
  let eE : G.Edge ≃ Fin (Γ.ne + Γ₀.ne) := finSumFinEquiv
  let eE' : G'.Edge ≃ Fin (Γ.ne + Γ₀'.ne) := finSumFinEquiv
  let hiso : HalfEdgeIso (glueAtVertex Γ v φ Γ₀).graph.toDualGraph
      (glueAtVertex Γ v φ Γ₀').graph.toDualGraph :=
    (FinDualGraph.ofEquivIso eV eE).symm.trans
      ((TauCeti.DualGraph.glueAtVertexIsoRight Γ.graph.toDualGraph v φ
        f₀.toHalfEdgeIso).trans (FinDualGraph.ofEquivIso eV' eE'))
  { toHalfEdgeIso := hiso
    kappa_vertexEquiv := fun u ↦ by
      obtain ⟨u, rfl⟩ := eV.surjective u
      have hv : ∀ x, hiso.vertexEquiv (eV x) =
          eV' (Equiv.sumCongr (.refl _) f₀.toHalfEdgeIso.vertexEquiv x) := fun x ↦
        congrArg (fun z ↦ eV' (Equiv.sumCongr (.refl _) f₀.toHalfEdgeIso.vertexEquiv z))
          (Equiv.symm_apply_apply eV x)
      rcases u with w | u₀
      · exact (congrArg _ (hv (.inl w))).trans ((glueAtVertex_kappa_apply Γ v φ Γ₀' (.inl w)).trans
          (glueAtVertex_kappa_apply Γ v φ Γ₀ (.inl w)).symm)
      · exact (congrArg _ (hv (.inr u₀))).trans ((glueAtVertex_kappa_apply Γ v φ Γ₀' (.inr _)).trans
          ((f₀.kappa_vertexEquiv u₀).trans (glueAtVertex_kappa_apply Γ v φ Γ₀ (.inr u₀)).symm))
    psiHalfEdge_edgeEquiv := fun e i ↦ by
      obtain ⟨e, rfl⟩ := eE.surjective e
      have he : ∀ x, hiso.edgeEquiv (eE x) =
          eE' (Equiv.sumCongr (.refl _) f₀.toHalfEdgeIso.edgeEquiv x) := fun x ↦
        congrArg (fun z ↦ eE' (Equiv.sumCongr (.refl _) f₀.toHalfEdgeIso.edgeEquiv z))
          (Equiv.symm_apply_apply eE x)
      rcases e with e | e₀
      · have hbp : hiso.branchPerm (eE (.inl e)) = 1 := by
          dsimp only [hiso, HalfEdgeIso.trans, HalfEdgeIso.symm, FinDualGraph.ofEquivIso,
            glueAtVertexIsoRight]; rw [eE.symm_apply_apply (.inl e)]; simp
        rw [he (.inl e), hbp]
        change (glueAtVertex Γ v φ Γ₀').decoration.psiHalfEdge (finSumFinEquiv (.inl e), i) =
          (glueAtVertex Γ v φ Γ₀).decoration.psiHalfEdge (finSumFinEquiv (.inl e), i)
        rw [glueAtVertex_psiHalfEdge_apply, glueAtVertex_psiHalfEdge_apply]
        dsimp only; split_ifs <;> [rw [f₀.psiLeg_eq]; rfl]
      · have hbp : hiso.branchPerm (eE (.inr e₀)) = f₀.toHalfEdgeIso.branchPerm e₀ := by
          dsimp only [hiso, HalfEdgeIso.trans, HalfEdgeIso.symm, FinDualGraph.ofEquivIso,
            glueAtVertexIsoRight]; rw [eE.symm_apply_apply (.inr e₀)]; simp
        have hpair : (hiso.edgeEquiv (eE (.inr e₀)), hiso.branchPerm (eE (.inr e₀)) i) =
            (finSumFinEquiv (.inr (f₀.toHalfEdgeIso.edgeEquiv e₀)),
              f₀.toHalfEdgeIso.branchPerm e₀ i) :=
          Prod.ext (he (.inr e₀)) (congrArg (fun p : Equiv.Perm (Fin 2) ↦ p i) hbp)
        exact (congrArg _ hpair).trans ((glueAtVertex_psiHalfEdge_apply Γ v φ Γ₀' (.inr _) _).trans
          ((f₀.psiHalfEdge_edgeEquiv e₀ i).trans
            (glueAtVertex_psiHalfEdge_apply Γ v φ Γ₀ (.inr e₀) i).symm))
    psiLeg_eq := fun a ↦ by dsimp only [glueAtVertex]; split_ifs <;> [rw [f₀.psiLeg_eq]; rfl] }

/-- Vertex gluing descends to isomorphism classes `DecoratedStratum`. -/
def glueAtVertexStratum : DecoratedStratum (Γ.graph.genus v) k₀ → DecoratedStratum g n :=
  Quotient.lift (fun Γ₀ ↦ DecoratedStratum.mk (glueAtVertex Γ v φ Γ₀))
    fun _ _ ⟨f₀⟩ ↦ DecoratedStratum.sound (glueAtVertexIso Γ v φ f₀)

@[simp] theorem glueAtVertexStratum_mk (Γ₀ : DecoratedPrestableGraph (Γ.graph.genus v) k₀) :
    glueAtVertexStratum Γ v φ (DecoratedStratum.mk Γ₀) =
      DecoratedStratum.mk (glueAtVertex Γ v φ Γ₀) := rfl

/-- The `ℚ`-linear gluing map on `StrataSpace`. -/
noncomputable def glueAtVertexLinear : StrataSpace (Γ.graph.genus v) k₀ →ₗ[ℚ] StrataSpace g n :=
  Finsupp.lmapDomain ℚ ℚ (glueAtVertexStratum Γ v φ)

@[simp] theorem glueAtVertexLinear_stratumBasis (s : DecoratedStratum (Γ.graph.genus v) k₀) :
    glueAtVertexLinear Γ v φ (stratumBasis s) = stratumBasis (glueAtVertexStratum Γ v φ s) := by
  rw [glueAtVertexLinear, stratumBasis_def, stratumBasis_def, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
end GluingOps

/-- Canonical special-point identification at vertex `0` of `trivialPrestableGraph g n`. -/
def trivialSpecialEquiv (g n : ℕ) : GluingSiteEquiv (trivialPrestableGraph g n) 0 n where
  toFun | .inl h => Fin.elim0 h.1.1 | .inr a => a.1
  invFun a := .inr ⟨a, rfl⟩
  left_inv | .inl h => Fin.elim0 h.1.1 | .inr _ => rfl
  right_inv _ := rfl

/-- Gluing `Γ₀` into the unique vertex of `trivialPrestableGraph g n` reproduces `Γ₀`. -/
def glueAtVertexTrivialPrestableGraphIso {g n : ℕ} (Γ₀ : DecoratedPrestableGraph g n) :
    DecoratedPrestableGraph.Iso
      (glueAtVertex (trivialPrestableGraph g n) 0 (trivialSpecialEquiv g n) Γ₀) Γ₀ :=
  let G := TauCeti.DualGraph.glueAtVertex (trivialPrestableGraph g n).graph.toDualGraph 0
    (trivialSpecialEquiv g n) Γ₀.graph.toDualGraph
  let eV : G.Vertex ≃ Fin (((trivialPrestableGraph g n).nv - 1) + Γ₀.nv) :=
    eraseSumEquiv (trivialPrestableGraph g n).graph.vertexPos 0
  let eE : G.Edge ≃ Fin (0 + Γ₀.ne) := finSumFinEquiv
  let eEmptyV : IsEmpty {w : Fin (trivialPrestableGraph g n).nv // w ≠ 0} :=
    ⟨fun w ↦ w.2 (Subsingleton.elim w.1 0)⟩
  let eV₀ := @Equiv.emptySum _ (Fin Γ₀.nv) eEmptyV
  let eE₀ : (Fin 0 ⊕ Fin Γ₀.ne) ≃ Fin Γ₀.ne := Equiv.emptySum _ _
  let hiso₀ : HalfEdgeIso G Γ₀.graph.toDualGraph :=
    ⟨eV₀, eE₀, fun _ ↦ 1, fun e _ ↦ by rcases e with e | e₀ <;> [exact Fin.elim0 e; rfl],
      fun u ↦ by rcases u with w | u₀ <;> [exact False.elim (eEmptyV.false w); rfl],
      fun a ↦ by
        dsimp only [G, TauCeti.DualGraph.glueAtVertex]
        rw [dite_eq_left (rfl : (trivialPrestableGraph g n).graph.marking a = 0)]; rfl⟩
  let hiso := (FinDualGraph.ofEquivIso eV eE).symm.trans hiso₀
  { toHalfEdgeIso := hiso
    kappa_vertexEquiv := fun u ↦ by
      obtain ⟨u, rfl⟩ := eV.surjective u; rcases u with w | u₀
      · exact False.elim (eEmptyV.false w)
      · exact (congrArg (fun z ↦ Γ₀.decoration.kappa (eV₀ z))
          (eV.symm_apply_apply (.inr u₀))).trans (glueAtVertex_kappa_apply
            (trivialPrestableGraph g n) 0 (trivialSpecialEquiv g n) Γ₀ (.inr u₀)).symm
    psiHalfEdge_edgeEquiv := fun e i ↦ by
      obtain ⟨e, rfl⟩ := eE.surjective e; rcases e with e | e₀
      · exact Fin.elim0 e
      · have he1 : hiso.edgeEquiv (eE (.inr e₀)) = e₀ :=
          congrArg eE₀ (eE.symm_apply_apply (.inr e₀))
        have hbp : hiso.branchPerm (eE (.inr e₀)) = 1 := by
          dsimp only [hiso, hiso₀, HalfEdgeIso.trans, HalfEdgeIso.symm, FinDualGraph.ofEquivIso]
          simp
        exact (congrArg Γ₀.decoration.psiHalfEdge
          (Prod.ext he1 (congrArg (fun p : Equiv.Perm (Fin 2) ↦ p i) hbp))).trans
          (glueAtVertex_psiHalfEdge_apply (trivialPrestableGraph g n) 0
            (trivialSpecialEquiv g n) Γ₀ (.inr e₀) i).symm
    psiLeg_eq := fun a ↦ by
      dsimp only [glueAtVertex]; rw [dite_eq_left rfl]; simp [trivialSpecialEquiv] }

/-- Gluing at `trivialPrestableGraph g n` is the identity on `StrataSpace g n`. -/
@[simp] theorem glueAtVertexLinear_trivialPrestableGraph (g n : ℕ) :
    glueAtVertexLinear (trivialPrestableGraph g n) 0 (trivialSpecialEquiv g n) = LinearMap.id := by
  apply Finsupp.lhom_ext; intro s q
  rw [show Finsupp.single s q = q • stratumBasis s by
    rw [stratumBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, glueAtVertexLinear_stratumBasis, LinearMap.id_apply]
  have hs : glueAtVertexStratum (trivialPrestableGraph g n) 0 (trivialSpecialEquiv g n) s = s := by
    induction s using Quotient.inductionOn with
    | h Γ₀ => exact DecoratedStratum.sound (glueAtVertexTrivialPrestableGraphIso Γ₀)
  rw [hs]

/-- The `ℚ`-submodule of `StrataSpace g n` generated by seed relations `R` under all
vertex-gluing operations. -/
noncomputable def relationsGeneratedBy (R : ∀ g₀ k₀ : ℕ, Set (StrataSpace g₀ k₀))
    (g n : ℕ) : Submodule ℚ (StrataSpace g n) :=
  Submodule.span ℚ
    { x : StrataSpace g n | ∃ (Γ : DecoratedPrestableGraph g n) (v : Fin Γ.nv) (k₀ : ℕ)
      (φ : GluingSiteEquiv Γ v k₀) (r : StrataSpace (Γ.graph.genus v) k₀),
      r ∈ R (Γ.graph.genus v) k₀ ∧ x = glueAtVertexLinear Γ v φ r }

/-- Every seed relation in `R g n` belongs to `relationsGeneratedBy R g n`. -/
theorem subset_relationsGeneratedBy (R : ∀ g₀ k₀ : ℕ, Set (StrataSpace g₀ k₀)) (g n : ℕ) :
    R g n ⊆ (relationsGeneratedBy R g n : Set (StrataSpace g n)) := fun r hr ↦
  Submodule.subset_span ⟨trivialPrestableGraph g n, 0, n, trivialSpecialEquiv g n, r, hr,
    by rw [glueAtVertexLinear_trivialPrestableGraph, LinearMap.id_apply]⟩

/-- Gluing any seed relation `r ∈ R` into a vertex `v` of `Γ` lies in `relationsGeneratedBy R`. -/
theorem glueAtVertexLinear_mem_relationsGeneratedBy (R : ∀ g₀ k₀ : ℕ, Set (StrataSpace g₀ k₀))
    {g n : ℕ} (Γ : DecoratedPrestableGraph g n) (v : Fin Γ.nv) {k₀ : ℕ}
    (φ : GluingSiteEquiv Γ v k₀) {r : StrataSpace (Γ.graph.genus v) k₀}
    (hr : r ∈ R (Γ.graph.genus v) k₀) :
    glueAtVertexLinear Γ v φ r ∈ relationsGeneratedBy R g n :=
  Submodule.subset_span ⟨Γ, v, k₀, φ, r, hr, rfl⟩

/-- `relationsGeneratedBy` is monotone in the family of seed relation sets. -/
theorem relationsGeneratedBy_mono {R₁ R₂ : ∀ g₀ k₀ : ℕ, Set (StrataSpace g₀ k₀)}
    (h : ∀ g₀ k₀, R₁ g₀ k₀ ⊆ R₂ g₀ k₀) (g n : ℕ) :
    relationsGeneratedBy R₁ g n ≤ relationsGeneratedBy R₂ g n :=
  Submodule.span_mono fun _ ⟨Γ, v, k₀, φ, r, hr, hx⟩ ↦ ⟨Γ, v, k₀, φ, r, h _ _ hr, hx⟩

@[simp] theorem relationsGeneratedBy_empty (g n : ℕ) :
    relationsGeneratedBy (fun _ _ ↦ ∅) g n = ⊥ := by
  rw [relationsGeneratedBy, Submodule.span_eq_bot]
  rintro _ ⟨_, _, _, _, _, h, _⟩; exact False.elim h
end VertexGluing

/-! ### 6. `[Nontrivial]` witnesses and edge-count separation -/
section Witnesses
/-- Every `StrataSpace g n` is nontrivial. -/
instance instNontrivialStrataSpace (g n : ℕ) : Nontrivial (StrataSpace g n) :=
  ⟨⟨stratumBasis (.mk (trivialPrestableGraph g n)), 0, stratumBasis_ne_zero _⟩⟩

/-- Separation of strata by edge count, genus-0 tree leaf witness, and stability vs
semistability dichotomy on canonical 2-pointed graphs. -/
theorem witness_prestable_strata_and_tree_leaf :
    stratumBasis (DecoratedStratum.mk (trivialPrestableGraph 0 2)) ≠
      stratumBasis (DecoratedStratum.mk (unstableLeafGraph 2)) ∧
      (unstableLeafGraph 2).graph.toDualGraph.firstBetti = 0 ∧
      (unstableLeafGraph 2).graph.toDualGraph.valence 1 = 1 ∧
      ¬ (unstableLeafGraph 2).graph.toDualGraph.IsSemistable ∧
      (semistableBubbleGraph 2 0).graph.toDualGraph.IsSemistable ∧
      ¬ (semistableBubbleGraph 2 0).graph.toDualGraph.IsStable ∧
      (trivialPrestableGraph 0 3).graph.toDualGraph.IsStable := by
  refine ⟨fun h ↦ ?_, firstBetti_twoVertexTreeGraph 2 Finset.univ,
    valence_twoVertexTreeGraph 2 Finset.univ 1, unstableLeafGraph_not_isSemistable 2,
    semistableBubbleGraph_isSemistable 2 0 (by decide), semistableBubbleGraph_not_isStable 2 0,
    isStable_trivialPrestableGraph_iff.mpr (by decide)⟩
  have h2 := congrArg DecoratedStratum.edgeCount (stratumBasis_injective h); simp at h2

/-- Gluing additivity witness: gluing `unstableLeafGraph 1` into vertex `1` of
`unstableLeafGraph 2` yields a `2`-edge graph in `strataSubspaceByEdges 0 2 2` and a nontrivial
generated relation submodule. -/
theorem witness_glueAtVertex_edge_additivity :
    ∃ φ : GluingSiteEquiv (unstableLeafGraph 2) 1 1,
      let Γ' := glueAtVertex (unstableLeafGraph 2) 1 φ (unstableLeafGraph 1)
      let R : ∀ g₀ k₀ : ℕ, Set (StrataSpace g₀ k₀) := fun g₀ k₀ ↦
        if h : g₀ = 0 ∧ k₀ = 1 then
          h.1 ▸ h.2 ▸ {stratumBasis (DecoratedStratum.mk (unstableLeafGraph 1))} else ∅
      Γ'.ne = 2 ∧ stratumBasis (DecoratedStratum.mk Γ') ∈ strataSubspaceByEdges 0 2 2 ∧
        Nontrivial (relationsGeneratedBy R 0 2) := by
  let φ : GluingSiteEquiv (unstableLeafGraph 2) 1 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ .inl ⟨(0, 1), rfl⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨e, i⟩, h⟩ | ⟨a, h⟩
        · fin_cases e; fin_cases i <;> [exact absurd h (by decide); rfl]
        · exact absurd h (by simp [unstableLeafGraph, twoVertexTreeGraph])
      right_inv := fun i ↦ (Fin.eq_zero i).symm }
  let R : ∀ g₀ k₀ : ℕ, Set (StrataSpace g₀ k₀) := fun g₀ k₀ ↦
    if h : g₀ = 0 ∧ k₀ = 1 then
      h.1 ▸ h.2 ▸ {stratumBasis (DecoratedStratum.mk (unstableLeafGraph 1))} else ∅
  refine ⟨φ, rfl, stratumBasis_mem_strataSubspaceByEdges_iff.mpr (by simp), ?_⟩
  have hmem : glueAtVertexLinear (unstableLeafGraph 2) 1 φ
      (stratumBasis (.mk (unstableLeafGraph 1))) ∈ relationsGeneratedBy R 0 2 :=
    glueAtVertexLinear_mem_relationsGeneratedBy R (unstableLeafGraph 2) 1 φ (by simp [R])
  refine ⟨⟨⟨_, hmem⟩, 0, fun h0 ↦ ?_⟩⟩
  have hne : glueAtVertexLinear (unstableLeafGraph 2) 1 φ
      (stratumBasis (.mk (unstableLeafGraph 1))) ≠ 0 := by
    rw [glueAtVertexLinear_stratumBasis]; exact stratumBasis_ne_zero _
  exact hne (congrArg Subtype.val h0)
end Witnesses
end AlgebraicGeometry
