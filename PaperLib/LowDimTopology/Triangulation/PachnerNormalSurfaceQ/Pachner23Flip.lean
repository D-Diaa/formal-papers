/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.GeneralisedTriangulation.VertexLink

import PaperLib.LowDimTopology.Triangulation.PachnerNormalSurfaceQ.Pachner14Subdivision

/-!
# Gluing-Level Pachner `2 → 3` Bistellar Flip

Explicit gluing-level construction of the three-dimensional Pachner `2 → 3` bistellar flip on
`LowDimTopology.GeneralisedTriangulation` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `PaperLib.LowDimTopology.Triangulation.pachner23Flip`: replaces two distinct tetrahedra sharing
  a facet by three tetrahedra around a new central edge via outer-port conjugation and inner-facet
  swapping.
- Preservation of `IsFacetClosed` and `IsFaceInjective`.
- Exact $f$-vector transition `Δf = (0, 1, 2, 1)`, invariance of Euler characteristic and
  spherical vertex links, and the derived three-tetrahedron `S³` witness `threeTetSphereThree`.

## Main definitions

* `PaperLib.LowDimTopology.Triangulation.pachner23Flip`: gluing-level Pachner `2 → 3` bistellar
  flip on a shared facet between two distinct tetrahedra.
* `PaperLib.LowDimTopology.Triangulation.threeTetSphereThree`: three-tetrahedron generalised
  triangulation of `S³` obtained from `twoTetSphereThree` via `pachner23Flip`.

## Main results

* `PaperLib.LowDimTopology.Triangulation.pachner23Flip_isFacetClosed`,
  `PaperLib.LowDimTopology.Triangulation.pachner23Flip_isFaceInjective`: validity preservation
  under the gluing-level `2 → 3` flip.
* `PaperLib.LowDimTopology.Triangulation.pachner23Move_fVector`: exact $f$-vector transition
  `Δf = (0, 1, 2, 1)`.
* `PaperLib.LowDimTopology.Triangulation.pachner23Move_preservesEuler_linkSphere`: invariance of
  Euler characteristic and spherical vertex links, and `χ(T') = 0` for spherical links.
* `PaperLib.LowDimTopology.Triangulation.threeTetSphereThree_isFacetClosed`,
  `PaperLib.LowDimTopology.Triangulation.threeTetSphereThree_isFaceInjective`,
  `PaperLib.LowDimTopology.Triangulation.threeTetSphereThree_euler_and_links`: verification of
  `threeTetSphereThree`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 2–3, ISBN 0-521-79540-0, Zbl 1044.55001.
* U. Pachner, *P.L. homeomorphic manifolds are equivalent by elementary shellings*, European J.
  Combin. **12** (1991), no. 2, 129–145.
* S. Matveev, *Algorithmic Topology and Classification of 3-Manifolds*, Algorithms and Computation
  in Mathematics **9**, Springer, Berlin, 2003.

## Tags

three-manifold, generalised triangulation, Pachner move, bistellar flip, Euler characteristic
-/

public section

open Finset LowDimTopology LowDimTopology.GeneralisedTriangulation

namespace PaperLib.LowDimTopology.Triangulation

section Pachner23Flip

/-! ### Part 1: Combinatorial and Subsimplex Utilities -/

private theorem faceNumber_eq_card {m d k : ℕ} (T : GeneralisedTriangulation m d) :
    T.faceNumber k = Fintype.card (T.Face k) := rfl

private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {f : α → β}
    (hf : ∀ a b, r a b → f a = f b) {a b} (h : Relation.EqvGen r a b) : f a = f b :=
  have : IsEquiv α (Function.onFun Eq f) := (eq_equivalence.comap f).isEquiv
  Relation.EqvGen.eqvGen_le (r' := Function.onFun Eq f) hf _ _ h

private theorem eqvGen_mono {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) :=
  have : IsEquiv α (Function.onFun (Relation.EqvGen s) f) :=
    ((Relation.EqvGen.is_equivalence s).comap f).isEquiv
  Relation.EqvGen.eqvGen_le (r' := Function.onFun (Relation.EqvGen s) f)
    (fun a b hab ↦ .rel _ _ (hf a b hab)) _ _ h

private theorem mk0_eq_of_gluing {n : ℕ} (T : GeneralisedTriangulation n 3) {s : Fin n}
    {f i : Fin 4} {g : FacetGluing n 3} (hg : T.gluing s f = some g) (hfi : f ≠ i) :
    (Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) =
      Quotient.mk (T.faceSetoid 0) ⟨g.simplex, {g.perm i}, Finset.card_singleton _⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨f, g, hg, by simp [hfi], by ext <;> simp⟩)

private theorem card_corner_eq_sum {m : ℕ} (T : GeneralisedTriangulation m 3) (v : T.Face 0) :
    Fintype.card (T.Corner v) = ∑ s : Fin m, ∑ i : Fin 4, cornerDelta T s i v := by
  classical
  rw [← Fintype.sum_prod_type']
  simp only [cornerDelta_eq_ite, Finset.sum_boole (R := ℕ), Nat.cast_id]
  exact Fintype.card_subtype _

private theorem finset_map_swap_eq_self {α : Type*} [DecidableEq α] {vs : Finset α} {a b : α}
    (ha : a ∉ vs) (hb : b ∉ vs) : vs.map (Equiv.swap a b).toEmbedding = vs := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hx ↦ ⟨x, hx, Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hx))
    (fun h ↦ hb (h ▸ hx))⟩⟩
  rintro ⟨y, hy, rfl⟩
  have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
  have hyb : y ≠ b := fun h ↦ hb (h ▸ hy)
  rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
  exact hy

private theorem eqvGen_inv_rel {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {P : α → Prop} {f : α → β} (hP : ∀ a b, r a b → (P a ↔ P b))
    (hF : ∀ a b, r a b → P a → Relation.EqvGen s (f a) (f b)) {a b}
    (h : Relation.EqvGen r a b) (ha : P a) : Relation.EqvGen s (f a) (f b) := by
  have hPi {x y} (hxy : Relation.EqvGen r x y) : P x ↔ P y :=
    (eqvGen_map (fun u v huv ↦ propext (hP u v huv)) hxy).to_iff
  induction h with
  | rel _ _ hxy => exact hF _ _ hxy ha
  | refl _ => exact .refl _
  | symm _ _ hxy ih => exact .symm _ _ (ih ((hPi hxy).mpr ha))
  | trans _ _ _ h1 _ ih1 ih2 => exact .trans _ _ _ (ih1 ha) (ih2 ((hPi h1).mp ha))

private def ordToSub {m k : ℕ} (a : OrderedSubsimplex m 3 k) : Subsimplex m 3 k :=
  ⟨a.simplex, Finset.univ.image a.vertices, by
    rw [Finset.card_image_of_injective _ a.vertices.injective, Finset.card_univ, Fintype.card_fin]⟩

private noncomputable def subToOrd {m k : ℕ} (a : Subsimplex m 3 k) : OrderedSubsimplex m 3 k :=
  ⟨a.simplex, (Fintype.equivFinOfCardEq (α := { x // x ∈ a.vertices })
    (by simp [a.card_eq])).symm.toEmbedding.trans (Function.Embedding.subtype _)⟩

private theorem ordToSub_subToOrd {m k : ℕ} (a : Subsimplex m 3 k) :
    ordToSub (subToOrd a) = a :=
  Subsimplex.ext rfl (by
    ext x
    simp only [ordToSub, subToOrd, Finset.mem_image, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((Fintype.equivFinOfCardEq (α := { x // x ∈ a.vertices })
        (by simp [a.card_eq])).symm i).2,
      fun hx ↦ ⟨Fintype.equivFinOfCardEq (α := { x // x ∈ a.vertices })
        (by simp [a.card_eq]) ⟨x, hx⟩, by simp⟩⟩)

private theorem ordToSub_map {m k : ℕ} (a : OrderedSubsimplex m 3 k) (s : Fin m)
    (π : Equiv.Perm (Fin 4)) :
    ordToSub ⟨s, a.vertices.trans π.toEmbedding⟩ =
      ⟨s, (ordToSub a).vertices.map π.toEmbedding, by simp [(ordToSub a).card_eq]⟩ :=
  Subsimplex.ext rfl (by
    ext x
    simp only [ordToSub, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨a.vertices i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩)

private theorem ordToSub_faceRel {m k : ℕ} {T : GeneralisedTriangulation m 3}
    {a b : OrderedSubsimplex m 3 k} (h : T.OrderedFaceRel k a b) :
    T.FaceRel k (ordToSub a) (ordToSub b) :=
  eqvGen_mono (f := ordToSub)
    (by
      rintro x _ ⟨f, g, hg, hf, rfl⟩
      exact ⟨f, g, hg, by simpa [ordToSub] using hf, ordToSub_map x g.simplex g.perm⟩)
    h

/-! ### Part 2: Gluing Construction and Facet-Closedness -/

private abbrev Idx23 (n : ℕ) (s₀ s₁ : Fin n) := { s : Fin n // s ≠ s₀ ∧ s ≠ s₁ } ⊕ Fin 3

private noncomputable def equiv23 {n : ℕ} {s₀ s₁ : Fin n} (hne : s₁ ≠ s₀) :
    Idx23 n s₀ s₁ ≃ Fin (n + 1) :=
  Fintype.equivOfCardEq (by
    have hcard : Fintype.card { s : Fin n // s ≠ s₀ ∧ s ≠ s₁ } = n - 2 := by
      rw [Fintype.card_subtype]
      have hf : (Finset.univ.filter fun s : Fin n ↦ s ≠ s₀ ∧ s ≠ s₁) =
          (Finset.univ : Finset (Fin n)) \ {s₀, s₁} := by
        ext x
        simp
      rw [hf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne.symm]
    have hge : 2 ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ ({s₀, s₁} : Finset (Fin n)))
      rwa [Finset.card_pair hne.symm, Finset.card_univ, Fintype.card_fin] at this
    simp only [Idx23, Fintype.card_sum, Fintype.card_fin, hcard]
    omega)

private def isInner23 {n : ℕ} {s₀ s₁ : Fin n} (f₀ : Fin 4) : Idx23 n s₀ s₁ → Fin 4 → Prop
  | .inl _, _ => False
  | .inr a, f => f ≠ f₀ ∧ f ≠ f₀.succAbove a

private def outerPortT {n : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3) :
    Idx23 n s₀ g₀.simplex → Fin 4 → Fin n × Fin 4
  | .inl s, f => (s.1, f)
  | .inr a, f => if f = f₀ then (g₀.simplex, g₀.perm (f₀.succAbove a)) else (s₀, f)

private def outerPerm23 {n : ℕ} {s₀ : Fin n} (f₀ : Fin 4) (g₀ : FacetGluing n 3) :
    Idx23 n s₀ g₀.simplex → Fin 4 → Equiv.Perm (Fin 4)
  | .inl _, _ => Equiv.refl (Fin 4)
  | .inr a, f => if f = f₀ then (Equiv.swap f₀ (f₀.succAbove a)).trans g₀.perm else Equiv.refl _

private def ofOuterT {n : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    (s : Fin n) (f : Fin 4) : Idx23 n s₀ g₀.simplex × Fin 4 :=
  if h0 : s = s₀ then (.inr (removeIndex f₀ f), f)
  else if h1 : s = g₀.simplex then (.inr (removeIndex f₀ (g₀.perm.symm f)), f₀)
  else (.inl ⟨s, h0, h1⟩, f)

private theorem ofOuterT_spec {n : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    {s : Fin n} {f : Fin 4} (h0 : (s, f) ≠ (s₀, f₀))
    (h1 : (s, f) ≠ (g₀.simplex, g₀.perm f₀)) :
    ¬ isInner23 f₀ (ofOuterT s₀ f₀ g₀ s f).1 (ofOuterT s₀ f₀ g₀ s f).2 ∧
    outerPortT s₀ f₀ g₀ (ofOuterT s₀ f₀ g₀ s f).1 (ofOuterT s₀ f₀ g₀ s f).2 = (s, f) := by
  unfold ofOuterT
  split_ifs with hs0 hs1
  · subst hs0
    have hf : f ≠ f₀ := fun h ↦ h0 (Prod.ext rfl h)
    simp [isInner23, outerPortT, hf, succAbove_removeIndex f₀ f hf]
  · subst hs1
    have hf : g₀.perm.symm f ≠ f₀ := fun h ↦ h1 (Prod.ext rfl (by simp [← h]))
    simp [isInner23, outerPortT, succAbove_removeIndex f₀ _ hf]
  · simp [isInner23, outerPortT]

private theorem outerPortT_spec {n : ℕ} {s₀ : Fin n} {f₀ : Fin 4} {g₀ : FacetGluing n 3}
    (hne : g₀.simplex ≠ s₀) {u : Idx23 n s₀ g₀.simplex} {f : Fin 4} (hout : ¬ isInner23 f₀ u f) :
    outerPortT s₀ f₀ g₀ u f ≠ (s₀, f₀) ∧ outerPortT s₀ f₀ g₀ u f ≠ (g₀.simplex, g₀.perm f₀) ∧
    ofOuterT s₀ f₀ g₀ (outerPortT s₀ f₀ g₀ u f).1 (outerPortT s₀ f₀ g₀ u f).2 = (u, f) ∧
    outerPerm23 f₀ g₀ u f f = (outerPortT s₀ f₀ g₀ u f).2 := by
  cases u with
  | inl s => simp [outerPortT, ofOuterT, outerPerm23, s.2.1, s.2.2]
  | inr a =>
    by_cases hf : f = f₀
    · rw [hf]
      simp [outerPortT, ofOuterT, outerPerm23, hne, Fin.succAbove_ne f₀ a, removeIndex_succAbove]
    · have hfa : f = f₀.succAbove a := by
        simp only [isInner23, not_and, not_not] at hout
        exact hout hf
      rw [hfa]
      simp [outerPortT, ofOuterT, outerPerm23, Ne.symm hne, Fin.succAbove_ne f₀ a,
        removeIndex_succAbove]

private theorem gluing_outer_ne_shared {n : ℕ} (T : GeneralisedTriangulation n 3)
    {s₀ : Fin n} {f₀ : Fin 4} {g₀ : FacetGluing n 3} (hgl : T.gluing s₀ f₀ = some g₀)
    {p : Fin n × Fin 4} (hp0 : p ≠ (s₀, f₀)) (hp1 : p ≠ (g₀.simplex, g₀.perm f₀))
    {g : FacetGluing n 3} (hg : T.gluing p.1 p.2 = some g) :
    (g.simplex, g.perm p.2) ≠ (s₀, f₀) ∧ (g.simplex, g.perm p.2) ≠ (g₀.simplex, g₀.perm f₀) := by
  constructor <;> intro h <;> rcases Prod.mk.inj h with ⟨hs, hf⟩
  · have hsym := T.symm' p.1 p.2 g hg
    rw [hs, hf, hgl] at hsym
    have hg0 := Option.some.inj hsym
    exact hp1 (Prod.ext (congrArg FacetGluing.simplex hg0).symm (by
      have hperm := congrArg (fun x : FacetGluing n 3 ↦ x.perm f₀) hg0
      dsimp only at hperm ⊢
      rw [hperm, ← hf, Equiv.symm_apply_apply]))
  · have hsym := T.symm' p.1 p.2 g hg
    rw [hs, hf, T.symm' s₀ f₀ g₀ hgl] at hsym
    have hg0 := Option.some.inj hsym
    exact hp0 (Prod.ext (congrArg FacetGluing.simplex hg0).symm (by
      have hperm := congrArg (fun x : FacetGluing n 3 ↦ x.perm (g₀.perm f₀)) hg0
      dsimp only at hperm ⊢
      rw [Equiv.symm_apply_apply] at hperm
      rw [hperm, ← hf, Equiv.symm_apply_apply]))

private theorem outerPort_gluing_spec {n : ℕ} (T : GeneralisedTriangulation n 3) {s₀ : Fin n}
    {f₀ : Fin 4} {g₀ : FacetGluing n 3} (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    {u : Idx23 n s₀ g₀.simplex} {f : Fin 4} (hout : ¬ isInner23 f₀ u f) {gT : FacetGluing n 3}
    (hgT : T.gluing (outerPortT s₀ f₀ g₀ u f).1 (outerPortT s₀ f₀ g₀ u f).2 = some gT) :
    let p := outerPortT s₀ f₀ g₀ u f
    let q := ofOuterT s₀ f₀ g₀ gT.simplex (gT.perm p.2)
    ¬ isInner23 f₀ q.1 q.2 ∧
    outerPortT s₀ f₀ g₀ q.1 q.2 = (gT.simplex, gT.perm p.2) ∧
    ofOuterT s₀ f₀ g₀ p.1 p.2 = (u, f) ∧
    outerPerm23 f₀ g₀ u f f = p.2 ∧
    outerPerm23 f₀ g₀ q.1 q.2 q.2 = gT.perm p.2 ∧
    ((outerPerm23 f₀ g₀ u f).trans (gT.perm.trans (outerPerm23 f₀ g₀ q.1 q.2).symm)) f = q.2 := by
  let p := outerPortT s₀ f₀ g₀ u f
  let q := ofOuterT s₀ f₀ g₀ gT.simplex (gT.perm p.2)
  obtain ⟨hp0, hp1, hof_p, hαf⟩ := outerPortT_spec hne hout
  obtain ⟨hq0, hq1⟩ := gluing_outer_ne_shared T hgl hp0 hp1 hgT
  obtain ⟨hq_out, hq_port⟩ := ofOuterT_spec s₀ f₀ g₀ hq0 hq1
  have hβq : outerPerm23 f₀ g₀ q.1 q.2 q.2 = gT.perm p.2 := by
    have hspec := (outerPortT_spec hne hq_out).2.2.2
    rwa [hq_port] at hspec
  have hqf : ((outerPerm23 f₀ g₀ u f).trans
      (gT.perm.trans (outerPerm23 f₀ g₀ q.1 q.2).symm)) f = q.2 := by
    simp only [Equiv.trans_apply, hαf]
    exact (outerPerm23 f₀ g₀ q.1 q.2).symm_apply_eq.mpr hβq.symm
  exact ⟨hq_out, hq_port, hof_p, hαf, hβq, hqf⟩

private def gluing23Aux {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n) (f₀ : Fin 4)
    (g₀ : FacetGluing n 3) (u : Idx23 n s₀ g₀.simplex) (f : Fin 4) :
    Option (Idx23 n s₀ g₀.simplex × Equiv.Perm (Fin 4)) :=
  match u with
  | .inr a =>
    if f ≠ f₀ ∧ f ≠ f₀.succAbove a then
      some (.inr (removeIndex f₀ f), Equiv.swap (f₀.succAbove a) f)
    else
      let p := outerPortT s₀ f₀ g₀ (.inr a) f
      (T.gluing p.1 p.2).map fun g ↦
        let q := ofOuterT s₀ f₀ g₀ g.simplex (g.perm p.2)
        (q.1, (outerPerm23 (s₀ := s₀) f₀ g₀ (.inr a) f).trans
          (g.perm.trans (outerPerm23 f₀ g₀ q.1 q.2).symm))
  | .inl s =>
    (T.gluing s.1 f).map fun g ↦
      let q := ofOuterT s₀ f₀ g₀ g.simplex (g.perm f)
      (q.1, g.perm.trans (outerPerm23 f₀ g₀ q.1 q.2).symm)

private theorem gluing23Aux_inner {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (a : Fin 3) {f : Fin 4}
    (hf0 : f ≠ f₀) (hfa : f ≠ f₀.succAbove a) :
    gluing23Aux T s₀ f₀ g₀ (.inr a) f =
      some (.inr (removeIndex f₀ f), Equiv.swap (f₀.succAbove a) f) := by
  dsimp only [gluing23Aux]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf0, hfa⟩ h

private theorem gluing23Aux_outer {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) {u : Idx23 n s₀ g₀.simplex} {f : Fin 4}
    (hout : ¬ isInner23 f₀ u f) :
    gluing23Aux T s₀ f₀ g₀ u f =
      let p := outerPortT s₀ f₀ g₀ u f
      (T.gluing p.1 p.2).map fun g ↦
        let q := ofOuterT s₀ f₀ g₀ g.simplex (g.perm p.2)
        (q.1, (outerPerm23 f₀ g₀ u f).trans (g.perm.trans (outerPerm23 f₀ g₀ q.1 q.2).symm)) := by
  cases u with
  | inl s => simp [gluing23Aux, outerPortT, outerPerm23]
  | inr a =>
    dsimp only [gluing23Aux]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hout

/-- Gluing-level Pachner `2 → 3` bistellar flip replacing two distinct tetrahedra `s₀` and
`g₀.simplex` glued along `(s₀, f₀)` with three tetrahedra glued cyclically around a new central
edge connecting the two polar apices while preserving outer facet gluings via port conjugation. -/
noncomputable def pachner23Flip {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n) (f₀ : Fin 4)
    (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀) :
    GeneralisedTriangulation (n + 1) 3 where
  gluing s f :=
    (gluing23Aux T s₀ f₀ g₀ ((equiv23 hne).symm s) f).map fun p ↦ ⟨equiv23 hne p.1, p.2⟩
  symm' s f g hg := by
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨⟨u', π⟩, haux, rfl⟩ := hg
    simp only [Equiv.symm_apply_apply, Option.map_eq_some_iff]
    by_cases hin : isInner23 f₀ ((equiv23 hne).symm s) f
    · -- Step 1: Inner facets pair cyclically among the three new tetrahedra.
      cases hu : (equiv23 hne).symm s with
      | inl _ => simp [hu, isInner23] at hin
      | inr a =>
        simp only [hu, isInner23] at hin
        rw [hu, gluing23Aux_inner T s₀ f₀ g₀ a hin.1 hin.2] at haux
        rcases Prod.mk.inj (Option.some.inj haux) with ⟨rfl, rfl⟩
        have hb : f₀.succAbove (removeIndex f₀ f) = f := succAbove_removeIndex f₀ f hin.1
        refine ⟨(.inr a, Equiv.swap f (f₀.succAbove a)), ?_,
          FacetGluing.ext (by rw [← hu, Equiv.apply_symm_apply]) (by simp [Equiv.swap_comm])⟩
        rw [Equiv.swap_apply_right, gluing23Aux_inner T s₀ f₀ g₀ _ (Fin.succAbove_ne f₀ a)
          (by rw [hb]; exact hin.2.symm), hb, removeIndex_succAbove]
    · -- Step 2: Outer facets inherit symmetry via conjugated outer-port gluings of `T`.
      rw [gluing23Aux_outer T s₀ f₀ g₀ hin, Option.map_eq_some_iff] at haux
      obtain ⟨gT, hgT, hmk⟩ := haux
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      set u := (equiv23 hne).symm s
      obtain ⟨hq_out, hq_port, hof_p, _, _, hqf⟩ := outerPort_gluing_spec T hgl hne hin hgT
      rw [hqf, gluing23Aux_outer T s₀ f₀ g₀ hq_out, hq_port]
      dsimp only
      rw [T.symm' _ _ gT hgT]
      simp only [Option.map_some, Option.some.injEq]
      refine ⟨_, rfl, FacetGluing.ext (by simp [Equiv.symm_apply_apply, hof_p, u])
        (by simp only [Equiv.symm_apply_apply, hof_p]; ext x; simp)⟩
  ne_self' s f g hg := by
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨⟨u', π⟩, haux, rfl⟩ := hg
    intro hself
    have h1 : u' = (equiv23 hne).symm s := by
      simpa using congrArg (fun p : Fin (n + 1) × Fin 4 ↦ (equiv23 hne).symm p.1) hself
    have h2 : π f = f := congrArg Prod.snd hself
    by_cases hin : isInner23 f₀ ((equiv23 hne).symm s) f
    · cases hu : (equiv23 hne).symm s with
      | inl _ => simp [hu, isInner23] at hin
      | inr a =>
        simp only [hu, isInner23] at hin
        rw [hu, gluing23Aux_inner T s₀ f₀ g₀ a hin.1 hin.2] at haux
        rcases Prod.mk.inj (Option.some.inj haux) with ⟨rfl, rfl⟩
        simp at h2
        exact hin.2 h2.symm
    · rw [gluing23Aux_outer T s₀ f₀ g₀ hin, Option.map_eq_some_iff] at haux
      obtain ⟨gT, hgT, hmk⟩ := haux
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      obtain ⟨_, hq_port, _, _, _, hqf⟩ := outerPort_gluing_spec T hgl hne hin hgT
      exact T.ne_self' _ _ gT hgT (by rw [← hq_port, h1, hqf.symm.trans h2])

/-- `pachner23Flip T s₀ f₀ g₀ hgl hne` is facet-closed whenever `T` is facet-closed. -/
theorem pachner23Flip_isFacetClosed {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    [hcl : T.IsFacetClosed] : (pachner23Flip T s₀ f₀ g₀ hgl hne).IsFacetClosed := by
  have hcl' := (isFacetClosed_iff T).mp hcl
  refine (isFacetClosed_iff _).mpr fun s f ↦ ?_
  dsimp only [pachner23Flip, Option.isSome_map]
  by_cases hin : isInner23 f₀ ((equiv23 hne).symm s) f
  · cases hu : (equiv23 hne).symm s with
    | inl _ => simp [hu, isInner23] at hin
    | inr a =>
      simp only [hu, isInner23] at hin
      rw [gluing23Aux_inner T s₀ f₀ g₀ a hin.1 hin.2]
      rfl
  · rw [gluing23Aux_outer T s₀ f₀ g₀ hin]
    simp [hcl']

/-! ### Part 3: Centrality, Projection, and Face-Injectivity -/

private def isCentral23 {n : ℕ} {s₀ s₁ : Fin n} (f₀ : Fin 4) :
    Idx23 n s₀ s₁ → Finset (Fin 4) → Prop
  | .inl _, _ => False
  | .inr a, vs => f₀ ∈ vs ∧ f₀.succAbove a ∈ vs

private def centralTag23 {n : ℕ} {s₀ s₁ : Fin n} (f₀ : Fin 4) :
    Idx23 n s₀ s₁ → Fin 4 → Option (Fin 4)
  | .inl _, x => some x
  | .inr a, x => if x = f₀.succAbove a then none else some x

private def projSimplex23 {n : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3) :
    Idx23 n s₀ g₀.simplex → Finset (Fin 4) → Fin n
  | .inl s, _ => s.1
  | .inr a, vs => if f₀.succAbove a ∉ vs then s₀ else g₀.simplex

private def projPerm23 {n : ℕ} {s₀ : Fin n} (f₀ : Fin 4) (g₀ : FacetGluing n 3) :
    Idx23 n s₀ g₀.simplex → Finset (Fin 4) → Equiv.Perm (Fin 4)
  | .inl _, _ => Equiv.refl (Fin 4)
  | .inr a, vs =>
    if f₀.succAbove a ∉ vs then Equiv.refl (Fin 4)
    else (Equiv.swap f₀ (f₀.succAbove a)).trans g₀.perm

private theorem proj23_rel_outer {n : ℕ} {s₀ : Fin n} {f₀ : Fin 4} {g₀ : FacetGluing n 3}
    {u : Idx23 n s₀ g₀.simplex} {vs : Finset (Fin 4)} {f : Fin 4}
    (hout : ¬ isInner23 f₀ u f) (hf : f ∉ vs) :
    (projSimplex23 s₀ f₀ g₀ u vs = (outerPortT s₀ f₀ g₀ u f).1 ∧
      ∀ x ∈ vs, projPerm23 f₀ g₀ u vs x = outerPerm23 f₀ g₀ u f x) ∨
    (projSimplex23 s₀ f₀ g₀ u vs = s₀ ∧ (outerPortT s₀ f₀ g₀ u f).1 = g₀.simplex ∧
      f₀ ∉ vs ∧ ∀ x ∈ vs, projPerm23 f₀ g₀ u vs x = x ∧ outerPerm23 f₀ g₀ u f x = g₀.perm x) := by
  cases u with
  | inl s => exact Or.inl ⟨rfl, fun _ _ ↦ rfl⟩
  | inr a =>
    by_cases hff0 : f = f₀
    · rw [hff0] at hf ⊢
      by_cases ha : f₀.succAbove a ∈ vs
      · exact Or.inl ⟨by simp [projSimplex23, outerPortT, ha],
          fun _ _ ↦ by simp [projPerm23, outerPerm23, ha]⟩
      · refine Or.inr ⟨by simp [projSimplex23, ha], by simp [outerPortT], hf, fun x hx ↦
          ⟨by simp [projPerm23, ha], ?_⟩⟩
        have hx0 : x ≠ f₀ := fun h ↦ hf (h ▸ hx)
        have hxa : x ≠ f₀.succAbove a := fun h ↦ ha (h ▸ hx)
        simp only [outerPerm23, ↓reduceIte, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hx0 hxa]
    · have hfa : f = f₀.succAbove a := by
        simp only [isInner23, not_and, not_not] at hout
        exact hout hff0
      rw [hfa] at hf
      exact Or.inl ⟨by simp [projSimplex23, outerPortT, hff0, hf],
        fun _ _ ↦ by simp [projPerm23, outerPerm23, hff0, hf]⟩

private theorem not_isCentral23_of_not_isInner23 {n : ℕ} {s₀ s₁ : Fin n} {f₀ : Fin 4}
    {w : Idx23 n s₀ s₁} {ws : Finset (Fin 4)} {fw : Fin 4}
    (ho : ¬ isInner23 f₀ w fw) (hfw : fw ∉ ws) : ¬ isCentral23 f₀ w ws := by
  cases w with
  | inl _ => simp [isCentral23]
  | inr a =>
    simp only [isInner23, not_and, not_not] at ho
    by_cases h1 : fw = f₀
    · rw [h1] at hfw
      simp [isCentral23, hfw]
    · rw [ho h1] at hfw
      simp [isCentral23, hfw]

private theorem pachner23_step_core {n : ℕ} (T : GeneralisedTriangulation n 3) {s₀ : Fin n}
    {f₀ : Fin 4} {g₀ : FacetGluing n 3} {hgl : T.gluing s₀ f₀ = some g₀} {hne : g₀.simplex ≠ s₀}
    {s : Fin (n + 1)} {f : Fin 4} {g : FacetGluing (n + 1) 3}
    (hg : (pachner23Flip T s₀ f₀ g₀ hgl hne).gluing s f = some g)
    {vs : Finset (Fin 4)} (hf : f ∉ vs) :
    let u := (equiv23 hne).symm s
    let u' := (equiv23 hne).symm g.simplex
    let vs' := vs.map g.perm.toEmbedding
    (isCentral23 f₀ u vs ↔ isCentral23 f₀ u' vs') ∧
    (isCentral23 f₀ u vs → ∀ x ∈ vs, centralTag23 f₀ u' (g.perm x) = centralTag23 f₀ u x) ∧
    (¬ isCentral23 f₀ u vs →
      (projSimplex23 s₀ f₀ g₀ u' vs' = projSimplex23 s₀ f₀ g₀ u vs ∧
        ∀ x ∈ vs, projPerm23 f₀ g₀ u' vs' (g.perm x) = projPerm23 f₀ g₀ u vs x) ∨
      (¬ isInner23 f₀ u f ∧ ∃ gT : FacetGluing n 3,
        let p := outerPortT s₀ f₀ g₀ u f
        let q := ofOuterT s₀ f₀ g₀ gT.simplex (gT.perm p.2)
        T.gluing p.1 p.2 = some gT ∧ ¬ isInner23 f₀ q.1 q.2 ∧ u' = q.1 ∧
        outerPortT s₀ f₀ g₀ q.1 q.2 = (gT.simplex, gT.perm p.2) ∧ q.2 ∉ vs' ∧
        outerPerm23 f₀ g₀ u f f = p.2 ∧
        ∀ x ∈ vs, outerPerm23 f₀ g₀ q.1 q.2 (g.perm x) = gT.perm (outerPerm23 f₀ g₀ u f x))) := by
  dsimp only [pachner23Flip] at hg
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨⟨u₁, π⟩, haux, rfl⟩ := hg
  set u := (equiv23 hne).symm s
  set vs' := vs.map π.toEmbedding
  have hgu : (equiv23 hne).symm (equiv23 hne u₁) = u₁ := Equiv.symm_apply_apply _ _
  by_cases hin : isInner23 f₀ u f
  · -- Step 1: Inner facet transposition preserves centrality, central tags, and projections.
    cases hu : u with
    | inl _ => simp [hu, isInner23] at hin
    | inr a =>
      simp only [hu, isInner23] at hin
      rw [hu, gluing23Aux_inner T s₀ f₀ g₀ a hin.1 hin.2] at haux
      rcases Prod.mk.inj (Option.some.inj haux) with ⟨rfl, rfl⟩
      have hb : f₀.succAbove (removeIndex f₀ f) = f := succAbove_removeIndex f₀ f hin.1
      have hmem_f0 : f₀ ∈ vs' ↔ f₀ ∈ vs := by
        simp only [vs', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, hx, hxf⟩ ↦ by
            rw [← (Equiv.swap (f₀.succAbove a) f).injective
              (hxf.trans
                (Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne f₀ a).symm hin.1.symm).symm)]
            exact hx,
          fun hx ↦ ⟨f₀, hx,
            Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne f₀ a).symm hin.1.symm⟩⟩
      have hmem_eb : f ∈ vs' ↔ f₀.succAbove a ∈ vs := by
        simp only [vs', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, hx, hxf⟩ ↦ by
            rw [← (Equiv.swap (f₀.succAbove a) f).injective
              (hxf.trans (Equiv.swap_apply_left _ _).symm)]
            exact hx,
          fun hx ↦ ⟨f₀.succAbove a, hx, Equiv.swap_apply_left _ _⟩⟩
      refine ⟨by simp [isCentral23, hgu, hb, hmem_f0, hmem_eb], fun _ x hx ↦ ?_,
        fun hnc ↦ Or.inl ?_⟩
      · simp only [centralTag23, hgu, hb]
        by_cases hxa : x = f₀.succAbove a
        · simp [hxa]
        · have hxf : x ≠ f := fun h ↦ hf (h ▸ hx)
          rw [Equiv.swap_apply_of_ne_of_ne hxa hxf]
          simp [hxa, hxf]
      · simp only [projSimplex23, projPerm23, hgu, hb, hmem_eb]
        by_cases ha : f₀.succAbove a ∈ vs
        · have hf0_vs : f₀ ∉ vs := fun h ↦ hnc (by simp [isCentral23, h, ha])
          refine ⟨trivial, fun x hx ↦ ?_⟩
          simp only [ha, not_true_eq_false, ↓reduceIte, Equiv.trans_apply]
          by_cases hxa : x = f₀.succAbove a
          · simp [hxa]
          · have hxf : x ≠ f := fun h ↦ hf (h ▸ hx)
            have hxf0 : x ≠ f₀ := fun h ↦ hf0_vs (h ▸ hx)
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxf, Equiv.swap_apply_of_ne_of_ne hxf0 hxf,
              Equiv.swap_apply_of_ne_of_ne hxf0 hxa]
        · refine ⟨trivial, fun x hx ↦ ?_⟩
          simp only [ha, not_false_eq_true, ↓reduceIte, Equiv.refl_apply]
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hx)) (fun h ↦ hf (h ▸ hx))
  · -- Step 2: Outer facet conjugation yields non-central `T`-port transport.
    rw [gluing23Aux_outer T s₀ f₀ g₀ hin, Option.map_eq_some_iff] at haux
    obtain ⟨gT, hgT, hmk⟩ := haux
    rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
    set p := outerPortT s₀ f₀ g₀ u f
    set q := ofOuterT s₀ f₀ g₀ gT.simplex (gT.perm p.2)
    obtain ⟨hq_out, hq_port, _, hαf, _, hqf⟩ := outerPort_gluing_spec T hgl hne hin hgT
    have hq2_not : q.2 ∉ vs' := by
      intro hm
      obtain ⟨x, hx, hxq⟩ := Finset.mem_map.mp hm
      exact hf (((outerPerm23 f₀ g₀ u f).trans
        (gT.perm.trans (outerPerm23 f₀ g₀ q.1 q.2).symm)).injective (hxq.trans hqf.symm) ▸ hx)
    have hnc_u : ¬ isCentral23 f₀ u vs := not_isCentral23_of_not_isInner23 hin hf
    have hnc_u' : ¬ isCentral23 f₀ q.1 vs' := not_isCentral23_of_not_isInner23 hq_out hq2_not
    exact ⟨by rw [hgu]; exact iff_of_false hnc_u hnc_u', fun h ↦ absurd h hnc_u, fun _ ↦
      Or.inr ⟨hin, gT, hgT, hq_out, hgu, hq_port, hq2_not, hαf, fun x _ ↦ by
        dsimp only [Equiv.trans_apply]
        rw [Equiv.apply_symm_apply]⟩⟩

private theorem pachner23_ord_rel {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    {a b : OrderedSubsimplex (n + 1) 3 k}
    (hrel : (pachner23Flip T s₀ f₀ g₀ hgl hne).OrderedFaceRel k a b) :
    let e := equiv23 hne
    let projOrd (x : OrderedSubsimplex (n + 1) 3 k) : OrderedSubsimplex n 3 k :=
      ⟨projSimplex23 s₀ f₀ g₀ (e.symm x.simplex) (ordToSub x).vertices,
        x.vertices.trans (projPerm23 f₀ g₀ (e.symm x.simplex) (ordToSub x).vertices).toEmbedding⟩
    (isCentral23 f₀ (e.symm a.simplex) (ordToSub a).vertices ↔
      isCentral23 f₀ (e.symm b.simplex) (ordToSub b).vertices) ∧
    (isCentral23 f₀ (e.symm a.simplex) (ordToSub a).vertices →
      ∀ m, centralTag23 f₀ (e.symm a.simplex) (a.vertices m) =
        centralTag23 f₀ (e.symm b.simplex) (b.vertices m)) ∧
    (¬ isCentral23 f₀ (e.symm a.simplex) (ordToSub a).vertices →
      T.OrderedFaceRel k (projOrd a) (projOrd b)) := by
  let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
  let e := equiv23 hne
  let projOrd (x : OrderedSubsimplex (n + 1) 3 k) : OrderedSubsimplex n 3 k :=
    ⟨projSimplex23 s₀ f₀ g₀ (e.symm x.simplex) (ordToSub x).vertices,
      x.vertices.trans (projPerm23 f₀ g₀ (e.symm x.simplex) (ordToSub x).vertices).toEmbedding⟩
  -- Step 1: Ordered facet steps preserve centrality.
  have hcs (x y : OrderedSubsimplex (n + 1) 3 k) (h : T'.OrderedFaceStep k x y) :
      isCentral23 f₀ (e.symm x.simplex) (ordToSub x).vertices ↔
        isCentral23 f₀ (e.symm y.simplex) (ordToSub y).vertices := by
    rcases h with ⟨f, g, hg, hf, rfl⟩
    have hvm := congrArg Subsimplex.vertices (ordToSub_map x g.simplex g.perm)
    dsimp only [e]
    rw [hvm]
    exact (pachner23_step_core T hg (by simpa [ordToSub] using hf)).1
  -- Step 2: Bridge `projOrd` to the outer port along any non-inner facet `f`.
  have hlink (x : OrderedSubsimplex (n + 1) 3 k) (f : Fin 4)
      (hout : ¬ isInner23 f₀ (e.symm x.simplex) f) (hf : f ∉ (ordToSub x).vertices) :
      T.OrderedFaceRel k (projOrd x)
        ⟨(outerPortT s₀ f₀ g₀ (e.symm x.simplex) f).1,
          x.vertices.trans (outerPerm23 f₀ g₀ (e.symm x.simplex) f).toEmbedding⟩ := by
    rcases proj23_rel_outer (s₀ := s₀) (f₀ := f₀) (g₀ := g₀) hout hf with
      ⟨hs, hp⟩ | ⟨hs, ho, hf0, hp⟩
    · have heq : projOrd x = ⟨(outerPortT s₀ f₀ g₀ (e.symm x.simplex) f).1,
          x.vertices.trans (outerPerm23 f₀ g₀ (e.symm x.simplex) f).toEmbedding⟩ :=
        OrderedSubsimplex.ext hs (by
          ext m
          exact congrArg Fin.val (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      exact heq ▸ .refl _
    · refine .rel _ _ ⟨f₀, g₀, by dsimp only [projOrd]; rw [hs]; exact hgl, fun ⟨m, hm⟩ ↦ hf0 (by
        have h1 := (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))).1
        simp only [projOrd, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hm
        rw [h1] at hm
        exact hm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ m)),
        OrderedSubsimplex.ext (by simp [ho]) (by
          ext m
          simp only [projOrd, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          have hm := hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
          rw [hm.1, ← hm.2])⟩
  -- Step 3: Transport centrality, central tags, and `projOrd` across `OrderedFaceRel`.
  have hproj_step : ∀ x y, T'.OrderedFaceStep k x y →
      ¬ isCentral23 f₀ (e.symm x.simplex) (ordToSub x).vertices →
      T.OrderedFaceRel k (projOrd x) (projOrd y) := by
    rintro x _ ⟨f, g, hg, hf, rfl⟩ hx
    have hf' : f ∉ (ordToSub x).vertices := by simpa [ordToSub] using hf
    have hvm := congrArg Subsimplex.vertices (ordToSub_map x g.simplex g.perm)
    rcases (pachner23_step_core T hg hf').2.2 hx with ⟨hs, hp⟩ |
      ⟨hout, gT, hgT, hq_out, hgu, hq_port, hq2_not, hαf, hβ⟩
    · have hpeq : projOrd ⟨g.simplex, x.vertices.trans g.perm.toEmbedding⟩ = projOrd x :=
        OrderedSubsimplex.ext (by simp only [projOrd, hvm]; exact hs) (by
          ext m
          simp only [projOrd, hvm, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          exact congrArg Fin.val (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      exact hpeq ▸ .refl _
    · set p := outerPortT s₀ f₀ g₀ (e.symm x.simplex) f
      set q := ofOuterT s₀ f₀ g₀ gT.simplex (gT.perm p.2)
      have h2 : T.OrderedFaceRel k
          ⟨p.1, x.vertices.trans (outerPerm23 f₀ g₀ (e.symm x.simplex) f).toEmbedding⟩
          ⟨(outerPortT s₀ f₀ g₀ (e.symm g.simplex) q.2).1,
            (x.vertices.trans g.perm.toEmbedding).trans
              (outerPerm23 f₀ g₀ (e.symm g.simplex) q.2).toEmbedding⟩ :=
        .rel _ _ ⟨p.2, gT, hgT, fun ⟨m, hm⟩ ↦ hf' (by
          exact ((outerPerm23 f₀ g₀ (e.symm x.simplex) f).injective (hm.trans hαf.symm)) ▸
            Finset.mem_image_of_mem _ (Finset.mem_univ m)),
          OrderedSubsimplex.ext (by simp [e, hgu, hq_port]) (by
            ext m
            simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, e, hgu]
            exact congrArg Fin.val (hβ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))⟩
      exact .trans _ _ _ (.trans _ _ _ (hlink x f hout hf') h2)
        (hlink ⟨g.simplex, x.vertices.trans g.perm.toEmbedding⟩ q.2
          (hgu ▸ hq_out) (hvm ▸ hq2_not)).symm
  refine ⟨(eqvGen_map (fun x y h ↦ propext (hcs x y h)) hrel).to_iff, fun hC m ↦ ?_,
    eqvGen_inv_rel (f := projOrd) (fun x y h ↦ not_congr (hcs x y h)) hproj_step hrel⟩
  have htag : Relation.EqvGen Eq (centralTag23 f₀ (e.symm a.simplex) (a.vertices m))
      (centralTag23 f₀ (e.symm b.simplex) (b.vertices m)) :=
    eqvGen_inv_rel (f := fun x ↦ centralTag23 f₀ (e.symm x.simplex) (x.vertices m)) hcs (by
      rintro x _ ⟨f, g, hg, hf, rfl⟩ hx
      exact .rel _ _ ((pachner23_step_core T hg (by simpa [ordToSub] using hf)).2.1
        (by simpa [e, ordToSub] using hx) (x.vertices m)
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))).symm) hrel hC
  exact eqvGen_map (f := id) (fun _ _ h ↦ h) htag

/-- `pachner23Flip T s₀ f₀ g₀ hgl hne` is face-injective whenever `T` is face-injective. -/
theorem pachner23Flip_isFaceInjective {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    [hinj : T.IsFaceInjective] : (pachner23Flip T s₀ f₀ g₀ hgl hne).IsFaceInjective := by
  let e := equiv23 hne
  refine (isFaceInjective_iff _).mpr fun k hk s ι₁ ι₂ hrange hrel ↦ ?_
  obtain ⟨_, hctag, hpr⟩ := pachner23_ord_rel T s₀ f₀ g₀ hgl hne hrel
  by_cases hC : isCentral23 f₀ (e.symm s) (ordToSub ⟨s, ι₁⟩).vertices
  · -- Step 1: Central subsimplices preserve vertex tags across interior facet transpositions.
    ext m
    have ht := hctag hC m
    cases hu : e.symm s with
    | inl _ => simp only [isCentral23, hu] at hC
    | inr a =>
      have ht' : centralTag23 f₀ (.inr a : Idx23 n s₀ g₀.simplex) (ι₁ m) =
          centralTag23 f₀ (.inr a : Idx23 n s₀ g₀.simplex) (ι₂ m) := by
        simpa only [hu, e] using ht
      simp only [centralTag23] at ht'
      by_cases hx : ι₁ m = f₀.succAbove a <;> by_cases hy : ι₂ m = f₀.succAbove a
      · exact congrArg Fin.val (hx.trans hy.symm)
      · simp [hx, hy] at ht'
      · simp [hx, hy] at ht'
      · simp only [hx, hy, ↓reduceIte, Option.some.injEq] at ht'
        exact congrArg Fin.val ht'
  · -- Step 2: Non-central subsimplices project to `T`-equivalent ordered subsimplices.
    have hvs : (ordToSub ⟨s, ι₁⟩).vertices = (ordToSub ⟨s, ι₂⟩).vertices := by
      ext x
      simp only [ordToSub, Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hrange x
    have hpr' := hpr hC
    let vs := (ordToSub ⟨s, ι₁⟩).vertices
    let π := projPerm23 f₀ g₀ (e.symm s) vs
    have hrange' : Set.range (ι₁.trans π.toEmbedding) = Set.range (ι₂.trans π.toEmbedding) := by
      ext x
      simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨m, hm⟩ ↦ by
          obtain ⟨m', hm'⟩ := (Set.ext_iff.mp hrange (ι₁ m)).mp ⟨m, rfl⟩
          exact ⟨m', by rw [hm', hm]⟩,
        fun ⟨m, hm⟩ ↦ by
          obtain ⟨m', hm'⟩ := (Set.ext_iff.mp hrange (ι₂ m)).mpr ⟨m, rfl⟩
          exact ⟨m', by rw [hm', hm]⟩⟩
    have h2 : (⟨projSimplex23 s₀ f₀ g₀ (e.symm s) (ordToSub ⟨s, ι₂⟩).vertices,
        ι₂.trans (projPerm23 f₀ g₀ (e.symm s) (ordToSub ⟨s, ι₂⟩).vertices).toEmbedding⟩ :
        OrderedSubsimplex n 3 k) =
        ⟨projSimplex23 s₀ f₀ g₀ (e.symm s) vs, ι₂.trans π.toEmbedding⟩ := by
      simp [vs, π, hvs]
    have heq := hinj.eq_of_orderedFaceRel k hk (projSimplex23 s₀ f₀ g₀ (e.symm s) vs)
      (ι₁.trans π.toEmbedding) (ι₂.trans π.toEmbedding) hrange' (h2 ▸ hpr')
    ext m
    have hm := congrArg (fun f : Fin (k + 1) ↪ Fin 4 ↦ f m) heq
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hm
    exact congrArg Fin.val (π.injective hm)

/-! ### Part 4: Face Transitions, `$f$-Vector`, and Euler / Link Invariance -/

private noncomputable def projSub23 {n k : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    (hne : g₀.simplex ≠ s₀) (a : Subsimplex (n + 1) 3 k) : Subsimplex n 3 k :=
  let u := (equiv23 hne).symm a.simplex
  ⟨projSimplex23 s₀ f₀ g₀ u a.vertices,
    a.vertices.map (projPerm23 f₀ g₀ u a.vertices).toEmbedding, by simp [a.card_eq]⟩

private theorem pachner23_faceStep_props {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    (a b : Subsimplex (n + 1) 3 k)
    (h : (pachner23Flip T s₀ f₀ g₀ hgl hne).FaceStep k a b) :
    let e := equiv23 hne
    (isCentral23 f₀ (e.symm a.simplex) a.vertices ↔
      isCentral23 f₀ (e.symm b.simplex) b.vertices) ∧
    (¬ isCentral23 f₀ (e.symm a.simplex) a.vertices →
      T.FaceRel k (projSub23 s₀ f₀ g₀ hne a) (projSub23 s₀ f₀ g₀ hne b)) := by
  let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
  rcases h with ⟨f, g, hg, hf, rfl⟩
  have haO : ordToSub (subToOrd a) = a := ordToSub_subToOrd a
  have hfv : f ∉ Set.range (subToOrd a).vertices := by
    intro ⟨i, hi⟩
    exact hf (by
      have : f ∈ (ordToSub (subToOrd a)).vertices :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      rwa [haO] at this)
  have hO : T'.OrderedFaceStep k (subToOrd a)
      ⟨g.simplex, (subToOrd a).vertices.trans g.perm.toEmbedding⟩ := ⟨f, g, hg, hfv, rfl⟩
  obtain ⟨hce, _, hpo⟩ := pachner23_ord_rel T s₀ f₀ g₀ hgl hne (.rel _ _ hO)
  have hbO : ordToSub ⟨g.simplex, (subToOrd a).vertices.trans g.perm.toEmbedding⟩ =
      ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩ := by
    rw [ordToSub_map, haO]
  have haOv : (ordToSub (subToOrd a)).vertices = a.vertices := congrArg Subsimplex.vertices haO
  have hbOv : (ordToSub ⟨g.simplex, (subToOrd a).vertices.trans g.perm.toEmbedding⟩).vertices =
      a.vertices.map g.perm.toEmbedding := congrArg Subsimplex.vertices hbO
  have hce' : isCentral23 f₀ ((equiv23 hne).symm a.simplex) a.vertices ↔
      isCentral23 f₀ ((equiv23 hne).symm g.simplex) (a.vertices.map g.perm.toEmbedding) := by
    rw [haOv, hbOv] at hce
    exact hce
  refine ⟨hce', fun hnc ↦ ?_⟩
  have hnc' : ¬ isCentral23 f₀ ((equiv23 hne).symm (subToOrd a).simplex)
      (ordToSub (subToOrd a)).vertices := by
    rw [haOv]
    exact hnc
  have hr := ordToSub_faceRel (hpo hnc')
  have h1 : ordToSub ⟨projSimplex23 s₀ f₀ g₀ ((equiv23 hne).symm (subToOrd a).simplex)
      (ordToSub (subToOrd a)).vertices, (subToOrd a).vertices.trans (projPerm23 f₀ g₀
        ((equiv23 hne).symm (subToOrd a).simplex) (ordToSub (subToOrd a)).vertices).toEmbedding⟩ =
      projSub23 s₀ f₀ g₀ hne a :=
    Subsimplex.ext (by rw [haOv]; rfl) (by
      rw [haOv]
      ext z
      simp only [ordToSub, projSub23, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      have haI : Finset.univ.image (subToOrd a).vertices = a.vertices := haOv
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨(subToOrd a).vertices i,
          by rw [← haI]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩,
        fun ⟨y, hy, hyz⟩ ↦ ?_⟩
      rw [← haI] at hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, hyz⟩)
  have h2 : ordToSub ⟨projSimplex23 s₀ f₀ g₀ ((equiv23 hne).symm g.simplex)
      (ordToSub ⟨g.simplex, (subToOrd a).vertices.trans g.perm.toEmbedding⟩).vertices,
      ((subToOrd a).vertices.trans g.perm.toEmbedding).trans (projPerm23 f₀ g₀
        ((equiv23 hne).symm g.simplex) (ordToSub ⟨g.simplex,
          (subToOrd a).vertices.trans g.perm.toEmbedding⟩).vertices).toEmbedding⟩ =
      projSub23 s₀ f₀ g₀ hne ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩ :=
    Subsimplex.ext (by rw [hbOv]; rfl) (by
      rw [hbOv]
      ext z
      simp only [ordToSub, projSub23, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      have haI : Finset.univ.image (subToOrd a).vertices = a.vertices := haOv
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨g.perm ((subToOrd a).vertices i),
          ⟨(subToOrd a).vertices i,
            by rw [← haI]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩, hi⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hyz⟩ ↦ ?_⟩
      rw [← haI] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, hyz⟩)
  rwa [h1, h2] at hr

private theorem pachner23_inner_step {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    (a b : Fin 3) (hab : b ≠ a) (vs : Finset (Fin 4)) (hc : vs.card = k + 1)
    (hb : f₀.succAbove b ∉ vs) :
    (pachner23Flip T s₀ f₀ g₀ hgl hne).FaceRel k ⟨equiv23 hne (.inr a), vs, hc⟩
      ⟨equiv23 hne (.inr b), vs.map (Equiv.swap (f₀.succAbove a) (f₀.succAbove b)).toEmbedding,
        by simp [hc]⟩ :=
  .rel _ _ ⟨f₀.succAbove b, ⟨equiv23 hne (.inr b), Equiv.swap (f₀.succAbove a) (f₀.succAbove b)⟩,
    by
      dsimp only [pachner23Flip]
      rw [Equiv.symm_apply_apply, gluing23Aux_inner T s₀ f₀ g₀ a (Fin.succAbove_ne f₀ b)
        (fun h ↦ hab (Fin.succAbove_right_injective h)), removeIndex_succAbove]
      rfl,
    hb, rfl⟩

private theorem pachner23_inner_s0 {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    {vs : Finset (Fin 4)} (hc : vs.card = k + 1) {c₁ c₂ : Fin 3}
    (h1 : f₀.succAbove c₁ ∉ vs) (h2 : f₀.succAbove c₂ ∉ vs) :
    (pachner23Flip T s₀ f₀ g₀ hgl hne).FaceRel k
      ⟨equiv23 hne (.inr c₁), vs, hc⟩ ⟨equiv23 hne (.inr c₂), vs, hc⟩ := by
  by_cases heq : c₁ = c₂
  · subst heq; exact .refl _
  · exact (Subsimplex.ext rfl (finset_map_swap_eq_self h1 h2) :
      (⟨equiv23 hne (.inr c₂), vs.map (Equiv.swap (f₀.succAbove c₁) (f₀.succAbove c₂)).toEmbedding,
        by simp [hc]⟩ : Subsimplex (n + 1) 3 k) = ⟨equiv23 hne (.inr c₂), vs, hc⟩) ▸
      pachner23_inner_step T s₀ f₀ g₀ hgl hne c₁ c₂ (Ne.symm heq) vs hc h2

private theorem pachner23_inner_s1 {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    {τ : Finset (Fin 4)} (hc : τ.card = k + 1) {c₁ c₂ : Fin 3}
    (h1 : f₀.succAbove c₁ ∉ τ) (h2 : f₀.succAbove c₂ ∉ τ) :
    (pachner23Flip T s₀ f₀ g₀ hgl hne).FaceRel k
      ⟨equiv23 hne (.inr c₁), τ.map (Equiv.swap f₀ (f₀.succAbove c₁)).toEmbedding, by simp [hc]⟩
      ⟨equiv23 hne (.inr c₂), τ.map (Equiv.swap f₀ (f₀.succAbove c₂)).toEmbedding,
        by simp [hc]⟩ := by
  by_cases heq : c₁ = c₂
  · subst heq; exact .refl _
  · have h2' : f₀.succAbove c₂ ∉ τ.map (Equiv.swap f₀ (f₀.succAbove c₁)).toEmbedding := by
      intro hm
      obtain ⟨x, hx, hx2⟩ := Finset.mem_map.mp hm
      exact h2 ((Equiv.swap f₀ (f₀.succAbove c₁)).injective (hx2.trans
        (Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne f₀ c₂)
          (fun h ↦ heq (Fin.succAbove_right_injective h).symm)).symm) ▸ hx)
    have heq_sub : (⟨equiv23 hne (.inr c₂),
          (τ.map (Equiv.swap f₀ (f₀.succAbove c₁)).toEmbedding).map
            (Equiv.swap (f₀.succAbove c₁) (f₀.succAbove c₂)).toEmbedding, by simp [hc]⟩ :
          Subsimplex (n + 1) 3 k) =
        ⟨equiv23 hne (.inr c₂), τ.map (Equiv.swap f₀ (f₀.succAbove c₂)).toEmbedding,
          by simp [hc]⟩ := by
      refine Subsimplex.ext rfl ?_
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      have hpt : ∀ y ∈ τ, Equiv.swap (f₀.succAbove c₁) (f₀.succAbove c₂)
          (Equiv.swap f₀ (f₀.succAbove c₁) y) = Equiv.swap f₀ (f₀.succAbove c₂) y := fun y hy ↦ by
        by_cases hy0 : y = f₀
        · simp [hy0]
        · have hy1 : y ≠ f₀.succAbove c₁ := fun h ↦ h1 (h ▸ hy)
          have hy2 : y ≠ f₀.succAbove c₂ := fun h ↦ h2 (h ▸ hy)
          rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1, Equiv.swap_apply_of_ne_of_ne hy1 hy2,
            Equiv.swap_apply_of_ne_of_ne hy0 hy2]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, (hpt y hy).symm.trans h⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, (hpt y hy).trans h⟩⟩
    exact heq_sub ▸ pachner23_inner_step T s₀ f₀ g₀ hgl hne c₁ c₂ (Ne.symm heq) _ (by simp [hc]) h2'

private def Match23 {n k : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    (hne : g₀.simplex ≠ s₀) (a : Subsimplex n 3 k) (b : Subsimplex (n + 1) 3 k) : Prop :=
  let e := equiv23 hne
  (a.simplex = s₀ ∧ ∃ c : Fin 3, e.symm b.simplex = .inr c ∧ f₀.succAbove c ∉ a.vertices ∧
    b.vertices = a.vertices) ∨
  (a.simplex = g₀.simplex ∧ ∃ c : Fin 3, e.symm b.simplex = .inr c ∧
    f₀.succAbove c ∉ a.vertices.map g₀.perm.symm.toEmbedding ∧
    b.vertices = (a.vertices.map g₀.perm.symm.toEmbedding).map
      (Equiv.swap f₀ (f₀.succAbove c)).toEmbedding) ∨
  (∃ h0 h1, e.symm b.simplex = .inl ⟨a.simplex, h0, h1⟩ ∧ b.vertices = a.vertices)

private theorem pachner23_match_exists {n k : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    (hne : g₀.simplex ≠ s₀) (hk : k ≤ 1) (a : Subsimplex n 3 k) :
    ∃ b, Match23 s₀ f₀ g₀ hne a b := by
  have pick (vs : Finset (Fin 4)) (hc : vs.card = k + 1) : ∃ c : Fin 3, f₀.succAbove c ∉ vs := by
    by_contra h
    push Not at h
    have hsub : Finset.univ.image f₀.succAbove ⊆ vs := fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact h c
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, Finset.card_univ,
      Fintype.card_fin, hc] at hcard
    omega
  by_cases h0 : a.simplex = s₀
  · obtain ⟨c, hc⟩ := pick a.vertices a.card_eq
    exact ⟨⟨equiv23 hne (.inr c), a.vertices, a.card_eq⟩,
      Or.inl ⟨h0, c, Equiv.symm_apply_apply _ _, hc, rfl⟩⟩
  · by_cases h1 : a.simplex = g₀.simplex
    · obtain ⟨c, hc⟩ := pick (a.vertices.map g₀.perm.symm.toEmbedding) (by simp [a.card_eq])
      exact ⟨⟨equiv23 hne (.inr c), (a.vertices.map g₀.perm.symm.toEmbedding).map
        (Equiv.swap f₀ (f₀.succAbove c)).toEmbedding, by simp [a.card_eq]⟩,
        Or.inr (Or.inl ⟨h1, c, Equiv.symm_apply_apply _ _, hc, rfl⟩)⟩
    · exact ⟨⟨equiv23 hne (.inl ⟨a.simplex, h0, h1⟩), a.vertices, a.card_eq⟩,
        Or.inr (Or.inr ⟨h0, h1, Equiv.symm_apply_apply _ _, rfl⟩)⟩

private theorem pachner23_match_nc_proj {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    {a : Subsimplex n 3 k} {b : Subsimplex (n + 1) 3 k} (h : Match23 s₀ f₀ g₀ hne a b) :
    ¬ isCentral23 f₀ ((equiv23 hne).symm b.simplex) b.vertices ∧
    T.FaceRel k (projSub23 s₀ f₀ g₀ hne b) a := by
  rcases h with ⟨h0, c, hu, hc, hv⟩ | ⟨h1, c, hu, hc, hv⟩ | ⟨_, _, hu, hv⟩
  · refine ⟨by simp [isCentral23, hu, hv, hc], ?_⟩
    exact (Subsimplex.ext (by simp [projSub23, projSimplex23, hu, hv, hc, h0])
      (by simp [projSub23, projPerm23, hu, hv, hc]) : projSub23 s₀ f₀ g₀ hne b = a) ▸ .refl _
  · set τ := a.vertices.map g₀.perm.symm.toEmbedding
    have hf0b : f₀ ∉ b.vertices := by
      rw [hv]
      intro hm
      obtain ⟨x, hx, hxf⟩ := Finset.mem_map.mp hm
      exact hc ((Equiv.swap f₀ (f₀.succAbove c)).injective
        (hxf.trans (Equiv.swap_apply_right _ _).symm) ▸ hx)
    refine ⟨by simp [isCentral23, hu, hf0b], ?_⟩
    by_cases hf0 : f₀ ∈ τ
    · have hmem : f₀.succAbove c ∈ b.vertices := by
        rw [hv]
        exact Finset.mem_map.mpr ⟨f₀, hf0, Equiv.swap_apply_left _ _⟩
      have heq : projSub23 s₀ f₀ g₀ hne b = a := Subsimplex.ext
        (by simp [projSub23, projSimplex23, hu, hmem, h1]) (by
          dsimp only [projSub23]
          rw [hu]
          dsimp only [projPerm23]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hmem h, hv]
          ext x
          simp only [τ, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
          exact ⟨fun ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h⟩ ↦ (by simpa using h : y = x) ▸ hy,
            fun hx ↦ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩⟩)
      rw [heq]
      exact .refl _
    · have hmem : f₀.succAbove c ∉ b.vertices := by
        rw [hv]
        intro hm
        obtain ⟨x, hx, hx'⟩ := Finset.mem_map.mp hm
        exact hf0 ((Equiv.swap f₀ _).injective (hx'.trans (Equiv.swap_apply_left _ _).symm) ▸ hx)
      have hfix : b.vertices = τ := hv.trans (finset_map_swap_eq_self hf0 hc)
      have hpeq : projSub23 s₀ f₀ g₀ hne b = ⟨s₀, τ, by simp [τ, a.card_eq]⟩ :=
        Subsimplex.ext (by simp [projSub23, projSimplex23, hu, hmem]) (by
          dsimp only [projSub23]
          rw [hu]
          dsimp only [projPerm23]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hfix]
          simp)
      rw [hpeq]
      exact .rel _ _ ⟨f₀, g₀, hgl, hf0, Subsimplex.ext h1 (by ext x; simp [τ])⟩
  · exact ⟨by simp [isCentral23, hu],
      (Subsimplex.ext (by simp [projSub23, projSimplex23, hu])
        (by simp [projSub23, projPerm23, hu, hv]) : projSub23 s₀ f₀ g₀ hne b = a) ▸ .refl _⟩

private theorem pachner23_match_self {n k : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    (hne : g₀.simplex ≠ s₀) (b : Subsimplex (n + 1) 3 k)
    (hnc : ¬ isCentral23 f₀ ((equiv23 hne).symm b.simplex) b.vertices) :
    Match23 s₀ f₀ g₀ hne (projSub23 s₀ f₀ g₀ hne b) b := by
  cases hu : (equiv23 hne).symm b.simplex with
  | inl s =>
    exact Or.inr (Or.inr ⟨by simpa [projSub23, projSimplex23, hu] using s.2.1,
      by simpa [projSub23, projSimplex23, hu] using s.2.2,
      by simp [projSub23, projSimplex23, hu],
      by simp [projSub23, projPerm23, hu]⟩)
  | inr c =>
    by_cases hc : f₀.succAbove c ∈ b.vertices
    · have hf0 : f₀ ∉ b.vertices := fun h ↦ hnc (by simp [isCentral23, hu, h, hc])
      have hτ : (projSub23 s₀ f₀ g₀ hne b).vertices.map g₀.perm.symm.toEmbedding =
          b.vertices.map (Equiv.swap f₀ (f₀.succAbove c)).toEmbedding := by
        ext x
        simp only [projSub23, projPerm23, hu, hc, not_true_eq_false, ↓reduceIte,
          Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, by simpa using h⟩,
          fun ⟨y, hy, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, by simpa using h⟩⟩
      refine Or.inr (Or.inl ⟨by simp [projSub23, projSimplex23, hu, hc], c, hu, ?_, ?_⟩)
      · rw [hτ]
        intro hm
        obtain ⟨x, hx, hx'⟩ := Finset.mem_map.mp hm
        exact hf0 ((Equiv.swap f₀ _).injective (hx'.trans (Equiv.swap_apply_left _ _).symm) ▸ hx)
      · rw [hτ]
        ext x
        simp
    · exact Or.inl ⟨by simp [projSub23, projSimplex23, hu, hc], c, hu,
        by simp [projSub23, projPerm23, hu, hc], by simp [projSub23, projPerm23, hu, hc]⟩

private theorem pachner23_match_uniq {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    {a : Subsimplex n 3 k} {b₁ b₂ : Subsimplex (n + 1) 3 k}
    (h1 : Match23 s₀ f₀ g₀ hne a b₁) (h2 : Match23 s₀ f₀ g₀ hne a b₂) :
    (pachner23Flip T s₀ f₀ g₀ hgl hne).FaceRel k b₁ b₂ := by
  let e := equiv23 hne
  rcases h1 with ⟨ha0, c₁, hu1, hc1, hv1⟩ | ⟨ha1, c₁, hu1, hc1, hv1⟩ | ⟨ha0, ha1, hu1, hv1⟩ <;>
  rcases h2 with ⟨hb0, c₂, hu2, hc2, hv2⟩ | ⟨hb1, c₂, hu2, hc2, hv2⟩ | ⟨hb0, hb1, hu2, hv2⟩
  · have h1' : b₁ = ⟨e (.inr c₁), a.vertices, a.card_eq⟩ :=
      Subsimplex.ext (by rw [← hu1, Equiv.apply_symm_apply]) hv1
    have h2' : b₂ = ⟨e (.inr c₂), a.vertices, a.card_eq⟩ :=
      Subsimplex.ext (by rw [← hu2, Equiv.apply_symm_apply]) hv2
    exact h1'.symm ▸ h2'.symm ▸ pachner23_inner_s0 T s₀ f₀ g₀ hgl hne a.card_eq hc1 hc2
  · exact absurd (hb1.symm.trans ha0) hne
  · exact absurd ha0 hb0
  · exact absurd (ha1.symm.trans hb0) hne
  · have h1' : b₁ = ⟨e (.inr c₁), (a.vertices.map g₀.perm.symm.toEmbedding).map
        (Equiv.swap f₀ (f₀.succAbove c₁)).toEmbedding, by simp [a.card_eq]⟩ :=
      Subsimplex.ext (by rw [← hu1, Equiv.apply_symm_apply]) hv1
    have h2' : b₂ = ⟨e (.inr c₂), (a.vertices.map g₀.perm.symm.toEmbedding).map
        (Equiv.swap f₀ (f₀.succAbove c₂)).toEmbedding, by simp [a.card_eq]⟩ :=
      Subsimplex.ext (by rw [← hu2, Equiv.apply_symm_apply]) hv2
    exact h1'.symm ▸ h2'.symm ▸
      pachner23_inner_s1 T s₀ f₀ g₀ hgl hne (by simp [a.card_eq]) hc1 hc2
  · exact absurd ha1 hb1
  · exact absurd hb0 ha0
  · exact absurd hb1 ha1
  · exact (Subsimplex.ext (e.symm.injective (hu1.trans hu2.symm)) (hv1.trans hv2.symm) :
      b₁ = b₂) ▸ .refl _

private theorem pachner23_match_outer {n k : ℕ} (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3)
    (hne : g₀.simplex ≠ s₀) (a : Subsimplex n 3 k) (f : Fin 4)
    (h0 : (a.simplex, f) ≠ (s₀, f₀)) (h1 : (a.simplex, f) ≠ (g₀.simplex, g₀.perm f₀))
    (hf : f ∉ a.vertices) :
    let q := ofOuterT s₀ f₀ g₀ a.simplex f
    Match23 s₀ f₀ g₀ hne a ⟨equiv23 hne q.1,
      a.vertices.map (outerPerm23 f₀ g₀ q.1 q.2).symm.toEmbedding, by simp [a.card_eq]⟩ := by
  dsimp only [ofOuterT, Match23]
  split_ifs with hs0 hs1
  · have hff0 : f ≠ f₀ := fun h ↦ h0 (Prod.ext hs0 h)
    refine Or.inl ⟨hs0, removeIndex f₀ f, Equiv.symm_apply_apply _ _,
      by rwa [succAbove_removeIndex f₀ f hff0], by simp [outerPerm23, hff0]⟩
  · have hff0 : g₀.perm.symm f ≠ f₀ := fun h ↦ h1 (Prod.ext hs1 (by simp [← h]))
    refine Or.inr (Or.inl ⟨hs1, removeIndex f₀ (g₀.perm.symm f), Equiv.symm_apply_apply _ _,
      by rw [succAbove_removeIndex f₀ _ hff0]; simpa using hf,
      by
        ext x
        simp only [outerPerm23, ↓reduceIte, Finset.mem_map, Equiv.coe_toEmbedding,
          Equiv.symm_trans_apply, Equiv.symm_swap]
        exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨g₀.perm.symm y, ⟨y, hy, rfl⟩, h⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩⟩)
  · exact Or.inr (Or.inr ⟨hs0, hs1, Equiv.symm_apply_apply _ _, by simp [outerPerm23]⟩)

private theorem pachner23_lift_faceRel {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    (hk : k ≤ 1) {b₁ b₂ : Subsimplex (n + 1) 3 k}
    (h1 : ¬ isCentral23 f₀ ((equiv23 hne).symm b₁.simplex) b₁.vertices)
    (h2 : ¬ isCentral23 f₀ ((equiv23 hne).symm b₂.simplex) b₂.vertices)
    (hrel : T.FaceRel k (projSub23 s₀ f₀ g₀ hne b₁) (projSub23 s₀ f₀ g₀ hne b₂)) :
    (pachner23Flip T s₀ f₀ g₀ hgl hne).FaceRel k b₁ b₂ := by
  let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
  let e := equiv23 hne
  have hP : ∀ x y, T.FaceRel k x y → ∀ c₁ c₂,
      Match23 s₀ f₀ g₀ hne x c₁ → Match23 s₀ f₀ g₀ hne y c₂ → T'.FaceRel k c₁ c₂ :=
    fun x y h ↦ h.rec (by
      rintro a _ ⟨f, g, hg, hf, rfl⟩ c₁ c₂ hc1 hc2
      by_cases hp0 : (a.simplex, f) = (s₀, f₀)
      · obtain ⟨hs0, hf_eq⟩ := Prod.mk.inj hp0
        rw [hf_eq] at hg hf
        have hgg : g = g₀ := Option.some.inj (by rw [← hg, hs0, hgl])
        cases hgg
        obtain ⟨b, hb⟩ := pachner23_match_exists s₀ f₀ g₀ hne hk a
        rcases hb with ⟨_, c, hu, hc, hv⟩ | ⟨ha1, _⟩ | ⟨ha0, _⟩
        · have hb2 : Match23 s₀ f₀ g₀ hne ⟨g₀.simplex, a.vertices.map g₀.perm.toEmbedding,
              by simp [a.card_eq]⟩ b := by
            have hτ : (a.vertices.map g₀.perm.toEmbedding).map g₀.perm.symm.toEmbedding =
                a.vertices := by
              ext z
              simp
            exact Or.inr (Or.inl ⟨rfl, c, hu, by rwa [hτ], by
              rw [hτ, hv]; exact (finset_map_swap_eq_self hf hc).symm⟩)
          exact .trans _ _ _
            (pachner23_match_uniq T s₀ f₀ g₀ hgl hne hc1 (Or.inl ⟨hs0, c, hu, hc, hv⟩))
            (pachner23_match_uniq T s₀ f₀ g₀ hgl hne hb2 hc2)
        · exact absurd (ha1.symm.trans hs0) hne
        · exact absurd hs0 ha0
      · by_cases hp1 : (a.simplex, f) = (g₀.simplex, g₀.perm f₀)
        · obtain ⟨hs1, hf_eq⟩ := Prod.mk.inj hp1
          rw [hf_eq] at hg hf
          have hgg : g = ⟨s₀, g₀.perm.symm⟩ :=
            Option.some.inj (by rw [← hg, hs1, T.symm' s₀ f₀ g₀ hgl])
          cases hgg
          let b' : Subsimplex n 3 k :=
            ⟨s₀, a.vertices.map g₀.perm.symm.toEmbedding, by simp [a.card_eq]⟩
          obtain ⟨b, hb⟩ := pachner23_match_exists s₀ f₀ g₀ hne hk b'
          rcases hb with ⟨_, c, hu, hc, hv⟩ | ⟨ha1, _⟩ | ⟨ha0, _⟩
          · have hf0 : f₀ ∉ a.vertices.map g₀.perm.symm.toEmbedding := by simpa using hf
            have hb1 : Match23 s₀ f₀ g₀ hne a b := Or.inr (Or.inl ⟨hs1, c, hu, hc,
              hv.trans (finset_map_swap_eq_self hf0 hc).symm⟩)
            exact .trans _ _ _ (pachner23_match_uniq T s₀ f₀ g₀ hgl hne hc1 hb1)
              (pachner23_match_uniq T s₀ f₀ g₀ hgl hne (Or.inl ⟨rfl, c, hu, hc, hv⟩) hc2)
          · exact absurd ha1.symm hne
          · exact absurd rfl ha0
        · obtain ⟨hq0, hq1⟩ := gluing_outer_ne_shared T hgl hp0 hp1 hg
          obtain ⟨hp_out, hp_port⟩ := ofOuterT_spec s₀ f₀ g₀ hp0 hp1
          set p' := ofOuterT s₀ f₀ g₀ a.simplex f
          set q' := ofOuterT s₀ f₀ g₀ g.simplex (g.perm f)
          have hαf : outerPerm23 f₀ g₀ p'.1 p'.2 p'.2 = f := by
            have hspec := (outerPortT_spec hne hp_out).2.2.2
            rwa [hp_port] at hspec
          let a' : Subsimplex (n + 1) 3 k :=
            ⟨e p'.1, a.vertices.map (outerPerm23 f₀ g₀ p'.1 p'.2).symm.toEmbedding,
              by simp [a.card_eq]⟩
          let b' : Subsimplex (n + 1) 3 k :=
            ⟨e q'.1, (a.vertices.map g.perm.toEmbedding).map
              (outerPerm23 f₀ g₀ q'.1 q'.2).symm.toEmbedding, by simp [a.card_eq]⟩
          have hm : T'.FaceRel k a' b' :=
            .rel _ _ ⟨p'.2, ⟨e q'.1, (outerPerm23 f₀ g₀ p'.1 p'.2).trans
                (g.perm.trans (outerPerm23 f₀ g₀ q'.1 q'.2).symm)⟩, by
              dsimp only [T', pachner23Flip, a']
              rw [Equiv.symm_apply_apply, gluing23Aux_outer T s₀ f₀ g₀ hp_out, hp_port]
              dsimp only
              rw [hg]
              rfl, by
              intro hm
              obtain ⟨z, hz, hzp⟩ := Finset.mem_map.mp hm
              exact hf (((outerPerm23 f₀ g₀ p'.1 p'.2).symm_apply_eq.mp hzp).trans hαf ▸ hz),
              Subsimplex.ext rfl (by
                ext z
                simp only [a', b', Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
                exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦
                    ⟨(outerPerm23 f₀ g₀ p'.1 p'.2).symm y, ⟨y, hy, rfl⟩, by simp [h]⟩,
                  fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨g.perm y, ⟨y, hy, rfl⟩, by simpa using h⟩⟩)⟩
          exact .trans _ _ _
            (.trans _ _ _ (pachner23_match_uniq T s₀ f₀ g₀ hgl hne hc1
              (pachner23_match_outer s₀ f₀ g₀ hne a f hp0 hp1 hf)) hm)
            (pachner23_match_uniq T s₀ f₀ g₀ hgl hne
              (pachner23_match_outer s₀ f₀ g₀ hne
                ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩
                (g.perm f) hq0 hq1 (by simpa using hf)) hc2))
      (fun _ _ _ hc1 hc2 ↦ pachner23_match_uniq T s₀ f₀ g₀ hgl hne hc1 hc2)
      (fun _ _ _ ih c₁ c₂ hc1 hc2 ↦ (ih c₂ c₁ hc2 hc1).symm)
      (fun _ y _ _ _ ih1 ih2 c₁ c₂ hc1 hc2 ↦ by
        obtain ⟨cm, hcm⟩ := pachner23_match_exists s₀ f₀ g₀ hne hk y
        exact .trans _ _ _ (ih1 c₁ cm hc1 hcm) (ih2 cm c₂ hcm hc2))
  exact hP _ _ hrel b₁ b₂ (pachner23_match_self s₀ f₀ g₀ hne b₁ h1)
    (pachner23_match_self s₀ f₀ g₀ hne b₂ h2)

private theorem pachner23_corner_sum_eq {n : ℕ} (T : GeneralisedTriangulation n 3) {s₀ : Fin n}
    {f₀ : Fin 4} {g₀ : FacetGluing n 3} (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    (v : T.Face 0) (δ' : Idx23 n s₀ g₀.simplex → Fin 4 → ℕ)
    (hcd : ∀ u i, δ' u i =
      cornerDelta T (projSimplex23 s₀ f₀ g₀ u {i}) (projPerm23 f₀ g₀ u {i} i) v) :
    (∑ u : Idx23 n s₀ g₀.simplex, ∑ i : Fin 4, δ' u i) =
      (∑ s : Fin n, ∑ i : Fin 4, cornerDelta T s i v) +
        2 * (cornerDelta T s₀ f₀ v + cornerDelta T g₀.simplex (g₀.perm f₀) v) := by
  classical
  let δ (s : Fin n) (i : Fin 4) : ℕ := cornerDelta T s i v
  have hcd' : (∑ u : Idx23 n s₀ g₀.simplex, ∑ i : Fin 4, δ' u i) =
      (∑ u : Idx23 n s₀ g₀.simplex, ∑ i : Fin 4,
        δ (projSimplex23 s₀ f₀ g₀ u {i}) (projPerm23 f₀ g₀ u {i} i)) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ hcd u i
  rw [hcd', Fintype.sum_sum_type]
  have hT : (∑ s : Fin n, ∑ i : Fin 4, δ s i) =
      (∑ s : { s : Fin n // s ≠ s₀ ∧ s ≠ g₀.simplex }, ∑ i : Fin 4, δ s.1 i) +
      (∑ i : Fin 4, δ s₀ i) + ∑ i : Fin 4, δ g₀.simplex i := by
    rw [← Finset.sum_add_sum_compl {s₀, g₀.simplex}, Finset.sum_pair hne.symm]
    have hsub : (∑ x ∈ ({s₀, g₀.simplex} : Finset (Fin n))ᶜ, ∑ i : Fin 4, δ x i) =
        ∑ s : { s : Fin n // s ≠ s₀ ∧ s ≠ g₀.simplex }, ∑ i : Fin 4, δ s.1 i :=
      Finset.sum_subtype ({s₀, g₀.simplex}ᶜ) (by intro x; simp) (fun x ↦ ∑ i : Fin 4, δ x i)
    rw [hsub]
    omega
  have hsum_s1 : (∑ i : Fin 4, δ g₀.simplex i) =
      δ g₀.simplex (g₀.perm f₀) + ∑ b : Fin 3, δ s₀ (f₀.succAbove b) := by
    rw [← Equiv.sum_comp g₀.perm, Fin.sum_univ_succAbove _ f₀]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [δ, cornerDelta_eq_ite, (mk0_eq_of_gluing T hgl (Fin.succAbove_ne f₀ b).symm).symm]
  have hsum_a (a : Fin 3) :
      (∑ i : Fin 4, δ (projSimplex23 s₀ f₀ g₀ (.inr a) {i})
        (projPerm23 f₀ g₀ (.inr a : Idx23 n s₀ g₀.simplex) {i} i)) =
      δ s₀ f₀ + δ g₀.simplex (g₀.perm f₀) +
      ∑ b : Fin 3, if b ≠ a then δ s₀ (f₀.succAbove b) else 0 := by
    rw [Fin.sum_univ_succAbove _ f₀]
    have h0 : projSimplex23 s₀ f₀ g₀ (.inr a) {f₀} = s₀ ∧
        projPerm23 f₀ g₀ (.inr a : Idx23 n s₀ g₀.simplex) {f₀} f₀ = f₀ := by
      simp [projSimplex23, projPerm23, Fin.succAbove_ne f₀ a]
    rw [h0.1, h0.2, ← Finset.sum_add_sum_compl {a}]
    simp only [Finset.sum_singleton]
    have hdiag : δ (projSimplex23 s₀ f₀ g₀ (.inr a) {f₀.succAbove a})
        (projPerm23 f₀ g₀ (.inr a : Idx23 n s₀ g₀.simplex) {f₀.succAbove a} (f₀.succAbove a)) =
        δ g₀.simplex (g₀.perm f₀) := by
      simp [projSimplex23, projPerm23]
    have hoff : (∑ b ∈ ({a} : Finset (Fin 3))ᶜ,
        δ (projSimplex23 s₀ f₀ g₀ (.inr a) {f₀.succAbove b})
          (projPerm23 f₀ g₀ (.inr a : Idx23 n s₀ g₀.simplex) {f₀.succAbove b}
            (f₀.succAbove b))) =
        ∑ b : Fin 3, if b ≠ a then δ s₀ (f₀.succAbove b) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext b; simp) fun b hb ↦ ?_
      have hba : b ≠ a := by simpa using hb
      have hne' : f₀.succAbove a ≠ f₀.succAbove b := fun h ↦
        hba (Fin.succAbove_right_injective h).symm
      simp [projSimplex23, projPerm23, hne']
    rw [hdiag, hoff]
    omega
  have hsum3 : (∑ a : Fin 3, ∑ b : Fin 3, if b ≠ a then δ s₀ (f₀.succAbove b) else 0) =
      2 * ∑ b : Fin 3, δ s₀ (f₀.succAbove b) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : (Finset.univ.filter fun a : Fin 3 ↦ b ≠ a) = Finset.univ.erase b := by
      ext x
      simp [ne_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp_rw [hsum_a]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul, hsum3]
  change (∑ s : { s : Fin n // s ≠ s₀ ∧ s ≠ g₀.simplex }, ∑ i : Fin 4, δ s.1 i) + _ =
    (∑ s : Fin n, ∑ i : Fin 4, δ s i) + 2 * (δ s₀ f₀ + δ g₀.simplex (g₀.perm f₀))
  rw [hT, Fin.sum_univ_succAbove (δ s₀) f₀, hsum_s1]
  omega

private theorem pachner23_transitions {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀) :
    let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
    ∃ (vE : T.Face 0 ≃ T'.Face 0) (eE : Option (T.Face 1) ≃ T'.Face 1),
      (∀ v e, edgeEndpointCount T' (vE v) (eE (some e)) = edgeEndpointCount T v e) ∧
      (∀ v, edgeEndpointCount T' (vE v) (eE none) =
        cornerDelta T s₀ f₀ v + cornerDelta T g₀.simplex (g₀.perm f₀) v) ∧
      (∀ v, Fintype.card (T'.Corner (vE v)) =
        Fintype.card (T.Corner v) +
          2 * (cornerDelta T s₀ f₀ v + cornerDelta T g₀.simplex (g₀.perm f₀) v)) := by
  classical
  let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
  let e := equiv23 hne
  -- Step 1: Build the vertex bijection `vE : T.Face 0 ≃ T'.Face 0`.
  have hnc0 (a : Subsimplex (n + 1) 3 0) : ¬ isCentral23 f₀ (e.symm a.simplex) a.vertices := by
    cases e.symm a.simplex with
    | inl _ => simp [isCentral23]
    | inr c =>
      rintro ⟨h1, h2⟩
      have hcard := Finset.card_le_card
        (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      rw [Finset.card_pair (Fin.succAbove_ne f₀ c).symm, a.card_eq] at hcard
      omega
  let vInv : T'.Face 0 → T.Face 0 :=
    Quotient.lift (fun a ↦ Quotient.mk (T.faceSetoid 0) (projSub23 s₀ f₀ g₀ hne a))
      fun a b h ↦ Quotient.sound (eqvGen_inv_rel
        (fun x y hxy ↦ not_congr (pachner23_faceStep_props T s₀ f₀ g₀ hgl hne x y hxy).1)
        (fun x y hxy hx ↦ (pachner23_faceStep_props T s₀ f₀ g₀ hgl hne x y hxy).2 hx) h (hnc0 a))
  have hvBij : Function.Bijective vInv := by
    refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      exact Quotient.sound
        (pachner23_lift_faceRel T s₀ f₀ g₀ hgl hne (Nat.zero_le 1) (hnc0 a) (hnc0 b)
          (Quotient.exact hxy))
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep v
      obtain ⟨b, hb⟩ := pachner23_match_exists s₀ f₀ g₀ hne (Nat.zero_le 1) a
      exact ⟨Quotient.mk _ b, Quotient.sound (pachner23_match_nc_proj T s₀ f₀ g₀ hgl hne hb).2⟩
  let vE : T.Face 0 ≃ T'.Face 0 := (Equiv.ofBijective vInv hvBij).symm
  -- Step 2: Build the edge bijection `eE : Option (T.Face 1) ≃ T'.Face 1`.
  let cEdge (a : Fin 3) : Subsimplex (n + 1) 3 1 :=
    ⟨e (.inr a), {f₀, f₀.succAbove a}, Finset.card_pair (Fin.succAbove_ne f₀ a).symm⟩
  have hcEdge_rel (a : Fin 3) : T'.FaceRel 1 (cEdge 0) (cEdge a) := by
    by_cases ha : a = 0
    · subst ha; exact .refl _
    · have ha0 : f₀.succAbove a ∉ (cEdge 0).vertices := by
        simp [cEdge, Fin.succAbove_ne f₀ a, ha]
      have heq : (⟨e (.inr a), (cEdge 0).vertices.map
          (Equiv.swap (f₀.succAbove 0) (f₀.succAbove a)).toEmbedding,
          by simp [(cEdge 0).card_eq]⟩ : Subsimplex (n + 1) 3 1) = cEdge a := by
        refine Subsimplex.ext rfl ?_
        ext x
        simp only [cEdge, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
          Equiv.coe_toEmbedding]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hy | hy, rfl⟩
          · rw [hy, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne f₀ 0).symm
              (Fin.succAbove_ne f₀ a).symm]
            exact Or.inl rfl
          · rw [hy, Equiv.swap_apply_left]
            exact Or.inr rfl
        · rintro (hx | hx)
          · exact ⟨f₀, Or.inl rfl, (Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne f₀ 0).symm
              (Fin.succAbove_ne f₀ a).symm).trans hx.symm⟩
          · exact ⟨f₀.succAbove 0, Or.inr rfl, (Equiv.swap_apply_left _ _).trans hx.symm⟩
      exact heq ▸
        pachner23_inner_step T s₀ f₀ g₀ hgl hne 0 a ha (cEdge 0).vertices (cEdge 0).card_eq ha0
  let toE1 (a : Subsimplex (n + 1) 3 1) : Option (T.Face 1) :=
    if isCentral23 f₀ (e.symm a.simplex) a.vertices then none
    else some (Quotient.mk (T.faceSetoid 1) (projSub23 s₀ f₀ g₀ hne a))
  have htoE1 : ∀ a b, T'.FaceStep 1 a b → toE1 a = toE1 b := fun a b h ↦ by
    dsimp only [toE1]
    have hprops := pachner23_faceStep_props T s₀ f₀ g₀ hgl hne a b h
    split_ifs with ha hb hb
    · rfl
    · exact absurd (hprops.1.mp ha) hb
    · exact absurd (hprops.1.mpr hb) ha
    · exact congrArg some (@Quotient.sound _ (T.faceSetoid 1) _ _ (hprops.2 ha))
  let eInv : T'.Face 1 → Option (T.Face 1) := Quotient.lift toE1 fun _ _ ↦ eqvGen_map htoE1
  have heBij : Function.Bijective eInv := by
    refine ⟨fun x y hxy ↦ ?_, fun o ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      change toE1 a = toE1 b at hxy
      dsimp only [toE1] at hxy
      by_cases ha : isCentral23 f₀ (e.symm a.simplex) a.vertices <;>
      by_cases hb : isCentral23 f₀ (e.symm b.simplex) b.vertices <;>
      simp only [ha, hb, ↓reduceIte, reduceCtorEq] at hxy
      · have hcOf (z : Subsimplex (n + 1) 3 1)
            (hz : isCentral23 f₀ (e.symm z.simplex) z.vertices) :
            T'.FaceRel 1 (cEdge 0) z := by
          cases hu : e.symm z.simplex with
          | inl _ => simp [isCentral23, hu] at hz
          | inr c =>
            simp only [isCentral23, hu] at hz
            have hvs : z.vertices = {f₀, f₀.succAbove c} :=
              (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset hz.1 (Finset.singleton_subset_iff.mpr hz.2))
                (by rw [Finset.card_pair (Fin.succAbove_ne f₀ c).symm, z.card_eq])).symm
            exact (Subsimplex.ext (by dsimp only [cEdge]; rw [← hu, Equiv.apply_symm_apply]) hvs :
              z = cEdge c).symm ▸ hcEdge_rel c
        exact Quotient.sound (.trans _ _ _ (hcOf a ha).symm (hcOf b hb))
      · exact Quotient.sound
          (pachner23_lift_faceRel T s₀ f₀ g₀ hgl hne le_rfl ha hb
            (Quotient.exact (Option.some.inj hxy)))
    · rcases o with _ | f
      · exact ⟨Quotient.mk _ (cEdge 0),
          ite_eq_left_iff.mpr fun h ↦ absurd (by simp [isCentral23, cEdge]) h⟩
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep f
        obtain ⟨b, hb⟩ := pachner23_match_exists s₀ f₀ g₀ hne le_rfl a
        obtain ⟨hnc, hp⟩ := pachner23_match_nc_proj T s₀ f₀ g₀ hgl hne hb
        have hnc' : ¬ isCentral23 f₀ (e.symm b.simplex) b.vertices := hnc
        exact ⟨Quotient.mk _ b, by
          change toE1 b = _
          simp only [toE1, hnc', ↓reduceIte]
          exact congrArg some (@Quotient.sound _ (T.faceSetoid 1) _ _ hp)⟩
  let eE : Option (T.Face 1) ≃ T'.Face 1 := (Equiv.ofBijective eInv heBij).symm
  -- Step 3: Verify edge-endpoint multiplicities and vertex corner counts.
  have hcd23 (s : Fin (n + 1)) (x : Fin 4) (v : T.Face 0) :
      cornerDelta T' s x (vE v) =
        cornerDelta T (projSimplex23 s₀ f₀ g₀ (e.symm s) {x})
          (projPerm23 f₀ g₀ (e.symm s) {x} x) v := by
    rw [cornerDelta_eq_ite, cornerDelta_eq_ite]
    congr 1
    apply propext
    exact ⟨fun h ↦ (congrArg vE.symm h).trans (vE.symm_apply_apply v),
      fun h ↦ vE.symm.injective (h.trans (vE.symm_apply_apply v).symm)⟩
  have heE_none : eE none = Quotient.mk (T'.faceSetoid 1) (cEdge 0) :=
    eE.symm.injective ((eE.symm_apply_apply _).trans (by
      change none = toE1 (cEdge 0)
      simp [toE1, isCentral23, cEdge]))
  refine ⟨vE, eE, fun v f ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep f
    obtain ⟨b, hb⟩ := pachner23_match_exists s₀ f₀ g₀ hne le_rfl a
    obtain ⟨hnc, hp⟩ := pachner23_match_nc_proj T s₀ f₀ g₀ hgl hne hb
    have hnc' : ¬ isCentral23 f₀ (e.symm b.simplex) b.vertices := hnc
    have hbe : eE (some (Quotient.mk (T.faceSetoid 1) a)) = Quotient.mk (T'.faceSetoid 1) b :=
      eE.symm.injective ((eE.symm_apply_apply _).trans (by
        change some _ = toE1 b
        simp only [toE1, hnc', ↓reduceIte]
        exact congrArg some (@Quotient.sound _ (T.faceSetoid 1) _ _ hp.symm)))
    rw [hbe, edgeEndpointCount_mk, edgeEndpointCount_mk, subsimplexEndpointCount_apply,
      subsimplexEndpointCount_apply]
    have hcd' (x : Fin 4) : cornerDelta (pachner23Flip T s₀ f₀ g₀ hgl hne) b.simplex x (vE v) =
        cornerDelta T (projSimplex23 s₀ f₀ g₀ ((equiv23 hne).symm b.simplex) {x})
          (projPerm23 f₀ g₀ ((equiv23 hne).symm b.simplex) {x} x) v := hcd23 b.simplex x v
    simp_rw [hcd']
    rcases hb with ⟨h0, c, hu, hc, hv⟩ | ⟨h1, c, hu, hc, hv⟩ | ⟨_, _, hu, hv⟩
    · rw [hv]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne' : f₀.succAbove c ≠ x := fun h ↦ hc (h ▸ hx)
      simp [projSimplex23, projPerm23, hu, hne', h0]
    · rw [hv, Finset.sum_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxp : g₀.perm.symm x ≠ f₀.succAbove c := fun h ↦ hc (h ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      by_cases hxf : g₀.perm.symm x = f₀
      · have hx' : g₀.perm f₀ = x := by rw [← hxf, Equiv.apply_symm_apply]
        simp [projSimplex23, projPerm23, hu, hxf, h1, hx']
      · have hsw : Equiv.swap f₀ (f₀.succAbove c) (g₀.perm.symm x) = g₀.perm.symm x :=
          Equiv.swap_apply_of_ne_of_ne hxf hxp
        have hne' : f₀.succAbove c ≠ g₀.perm.symm x := hxp.symm
        simp only [Equiv.coe_toEmbedding, hu, hsw, projSimplex23, projPerm23,
          Finset.mem_singleton, hne', not_false_eq_true, ↓reduceIte, Equiv.refl_apply,
          cornerDelta_eq_ite]
        have hm := mk0_eq_of_gluing T hgl (Ne.symm hxf)
        simp only [Equiv.apply_symm_apply] at hm
        rw [hm, h1]
    · rw [hv]
      simp [projSimplex23, projPerm23, hu]
  · rw [heE_none, edgeEndpointCount_mk, subsimplexEndpointCount_apply]
    dsimp only [cEdge]
    rw [Finset.sum_pair (Fin.succAbove_ne f₀ 0).symm]
    rw [show cornerDelta (pachner23Flip T s₀ f₀ g₀ hgl hne) (e (.inr 0)) f₀ (vE v) = _ from
        hcd23 _ _ _,
      show cornerDelta (pachner23Flip T s₀ f₀ g₀ hgl hne) (e (.inr 0)) (f₀.succAbove 0) (vE v) = _
        from hcd23 _ _ _]
    simp [Equiv.symm_apply_apply, projSimplex23, projPerm23, Fin.succAbove_ne f₀ 0]
  · rw [card_corner_eq_sum T', card_corner_eq_sum T, ← Equiv.sum_comp e]
    exact pachner23_corner_sum_eq T hgl hne v (fun u i ↦ cornerDelta T' (e u) i (vE v)) fun u i ↦ by
      simpa only [Equiv.symm_apply_apply] using hcd23 (e u) i v

/-- Exact $f$-vector transition `Δf = (0, 1, 2, 1)` for the gluing-level Pachner `2 → 3` move. -/
theorem pachner23Move_fVector {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n) (f₀ : Fin 4)
    (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀) (hne : g₀.simplex ≠ s₀)
    [T.IsFacetClosed] :
    let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
    T'.faceNumber 0 = T.faceNumber 0 ∧ T'.faceNumber 1 = T.faceNumber 1 + 1 ∧
    T'.faceNumber 2 = T.faceNumber 2 + 2 ∧ T'.faceNumber 3 = T.faceNumber 3 + 1 := by
  have := pachner23Flip_isFacetClosed T s₀ f₀ g₀ hgl hne
  let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
  obtain ⟨vE, eE, _⟩ := pachner23_transitions T s₀ f₀ g₀ hgl hne
  have hf3 : T'.faceNumber 3 = T.faceNumber 3 + 1 := by rw [T'.faceNumber_top, T.faceNumber_top]
  refine ⟨(Fintype.card_congr vE).symm,
    by rw [faceNumber_eq_card, ← Fintype.card_congr eE, Fintype.card_option]; rfl,
    by rw [threeDim_faceNumber_two_eq_two_mul_three T',
      threeDim_faceNumber_two_eq_two_mul_three T, hf3]; omega, hf3⟩

/-- The gluing-level Pachner `2 → 3` bistellar flip preserves the Euler characteristic, preserves
`2 f₃ = f₂`, preserves the combinatorial `2`-sphere vertex-link condition, and forces `χ(T') = 0`
whenever all vertex links have `χ = 2`. -/
theorem pachner23Move_preservesEuler_linkSphere {n : ℕ} (T : GeneralisedTriangulation n 3)
    (s₀ : Fin n) (f₀ : Fin 4) (g₀ : FacetGluing n 3) (hgl : T.gluing s₀ f₀ = some g₀)
    (hne : g₀.simplex ≠ s₀) [T.IsFacetClosed] [T.IsFaceInjective] :
    let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
    T'.eulerChar = T.eulerChar ∧ 2 * T'.faceNumber 3 = T'.faceNumber 2 ∧
    ((∀ v : T.Face 0, (T.vertexLink v).eulerChar = 2) ↔
      (∀ v' : T'.Face 0, (T'.vertexLink v').eulerChar = 2)) ∧
    ((∀ v : T.Face 0, (T.vertexLink v).eulerChar = 2) → T'.eulerChar = 0) := by
  have := pachner23Flip_isFacetClosed T s₀ f₀ g₀ hgl hne
  have := pachner23Flip_isFaceInjective T s₀ f₀ g₀ hgl hne
  let T' := pachner23Flip T s₀ f₀ g₀ hgl hne
  obtain ⟨vE, eE, heo, hen, hct⟩ := pachner23_transitions T s₀ f₀ g₀ hgl hne
  have hf := pachner23Move_fVector T s₀ f₀ g₀ hgl hne
  have hchi : T'.eulerChar = T.eulerChar := by
    rw [eulerChar_dim3 T', eulerChar_dim3 T, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
    push_cast
    ring
  have hlink (v : T.Face 0) :
      (T'.vertexLink (vE v)).eulerChar = (T.vertexLink v).eulerChar :=
    eulerChar_dim2_add_subdiv _ _ _ (by
      rw [vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount T',
        vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount T,
        ← Equiv.sum_comp eE, Fintype.sum_option, hen v, add_comm]
      exact congrArg (· + _) (Finset.sum_congr rfl fun e _ ↦ heo v e))
      (by simpa [GeneralisedTriangulation.faceNumber_top] using hct v)
  exact ⟨hchi, (threeDim_faceNumber_two_eq_two_mul_three T').symm,
    ⟨fun h v' ↦ by rw [← vE.apply_symm_apply v', hlink]; exact h _,
     fun h v ↦ by rw [← hlink v]; exact h _⟩,
    fun hs ↦ hchi ▸ (threeDim_eulerChar_eq_zero_of_vertexLink_sphere T hs).1⟩

/-! ### Part 5: Three-Tetrahedron `S³` Witness -/

/-- Three-tetrahedron triangulation of `S³` obtained from `twoTetSphereThree` by applying the
gluing-level Pachner `2 → 3` bistellar flip across the shared facet `(0, 3)`. -/
noncomputable def threeTetSphereThree : GeneralisedTriangulation 3 3 :=
  pachner23Flip twoTetSphereThree 0 3 ⟨1, Equiv.refl (Fin 4)⟩
    (twoTetSphereThree_gluing 0 3) (by decide)

/-- `threeTetSphereThree` is facet-closed. -/
theorem threeTetSphereThree_isFacetClosed : threeTetSphereThree.IsFacetClosed :=
  have := twoTetSphereThree_isFacetClosed
  pachner23Flip_isFacetClosed twoTetSphereThree 0 3 ⟨1, Equiv.refl (Fin 4)⟩
    (twoTetSphereThree_gluing 0 3) (by decide)

/-- `threeTetSphereThree` is face-injective. -/
theorem threeTetSphereThree_isFaceInjective : threeTetSphereThree.IsFaceInjective :=
  have := twoTetSphereThree_isFaceInjective
  pachner23Flip_isFaceInjective twoTetSphereThree 0 3 ⟨1, Equiv.refl (Fin 4)⟩
    (twoTetSphereThree_gluing 0 3) (by decide)

/-- `threeTetSphereThree` has vanishing Euler characteristic and sphere vertex links. -/
theorem threeTetSphereThree_euler_and_links :
    threeTetSphereThree.eulerChar = 0 ∧
    ∀ v : threeTetSphereThree.Face 0, (threeTetSphereThree.vertexLink v).eulerChar = 2 := by
  have := twoTetSphereThree_isFacetClosed
  have := twoTetSphereThree_isFaceInjective
  have h := pachner23Move_preservesEuler_linkSphere twoTetSphereThree 0 3
    ⟨1, Equiv.refl (Fin 4)⟩ (twoTetSphereThree_gluing 0 3) (by decide)
  exact ⟨h.2.2.2 twoTetSphereThree_vertexLink_eulerChar,
    h.2.2.1.mp twoTetSphereThree_vertexLink_eulerChar⟩

end Pachner23Flip

end PaperLib.LowDimTopology.Triangulation
