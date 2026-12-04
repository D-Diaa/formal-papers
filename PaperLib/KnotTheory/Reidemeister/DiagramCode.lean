/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Reidemeister.PolygonalEquivalence
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.KnotTheory.GaussCode.PDCode.Basic
public import TauCeti.KnotTheory.GaussCode.Polygon.Basic
public import TauCeti.KnotTheory.PDCode.Components
public import TauCeti.KnotTheory.PDCode.Planar
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.Order.Partition.FormPerm

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Segment
import TauCeti.Geometry.Polygon.DoublePoint
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Double Points, Transversality, and Oriented PD-Codes of Regular Link Diagrams

This module extends the single-polygon double-point and Gauss-code infrastructure of `TauCeti` to
arbitrary `m`-component `KnotTheory.PolygonalLink`s, and constructs the canonical oriented planar
diagram code `KnotTheory.PolygonalLink.toOrientedPDCode` of any regular projection along a direction
`d` in a `3`-dimensional real affine space.

## Main definitions

* `KnotTheory.PolygonalLink.doublePoints`: points on `L.support` sharing their projection image
  with another point of `L.support`.
* `KnotTheory.PolygonalLink.doublePointPartner`: partner map exchanging the two strands at each
  double point.
* `KnotTheory.IsRegularProjectionLink.perfectMatchingDoublePoints`: the partner involution as a
  perfect matching on double points.
* `KnotTheory.PolygonalLink.crossingVisits`: crossing parameter pairs `(i, t)` in lexicographic
  traversal order.
* `KnotTheory.PolygonalLink.toOrientedPDCode`: the oriented PD-code attached to a regular
  projection of an `m`-component real polygonal link along `d`, oriented by a basis `b`.

## Main results

* `KnotTheory.IsRegularProjectionLink.eq_doublePointPartner`,
  `KnotTheory.IsRegularProjectionLink.involutive_doublePointPartner`,
  `KnotTheory.IsRegularProjectionLink.apply_notMem_doublePoints`.
* `KnotTheory.IsRegularProjectionLink.subsingleton_setOf_mem_edgeSet`,
  `KnotTheory.IsRegularProjectionLink.finite_doublePoints`,
  `KnotTheory.IsRegularProjectionLink.even_ncard_doublePoints`.
* `KnotTheory.IsRegularProjectionLink.linearIndependent_of_projAlong_eq`: transversality of every
  intra- and inter-component crossing of a regular link projection.
* `KnotTheory.PolygonalLink.toOrientedPDCode_componentCount`: `L.toOrientedPDCode p₀ d hπ b` has
  exact component count `m`.
* `KnotTheory.PolygonalLink.toOrientedPDCode_polygonalKnot_eq`: agreement with
  `(Polygon.gaussCode ...).toOrientedPDCode` on `1`-component polygonal knots.
* `KnotTheory.PolygonalLink.exists_orderIso_toOrientedPDCode_perm`: over/under-independent
  description of the crossing rotation and edge-pairing permutations of
  `L.toOrientedPDCode p₀ d hπ b`.
-/

public section

open Set Function AffineMap Module TauCeti

namespace KnotTheory

section DoublePoints

variable {R : Type*} {V P Q : Type*}
variable [Ring R] [PartialOrder R] [ZeroLEOneClass R]
  [AddCommGroup V] [Module R V] [AddTorsor V P]

variable (R) in
/-- The **double points** of a polygonal link `L` under `π : P → Q`: the points of `L.support`
that share their image under `π` with another point of `L.support`. -/
def PolygonalLink.doublePoints {m : ℕ} (L : PolygonalLink R P m) (π : P → Q) : Set P :=
  {x | x ∈ L.support ∧ ∃ y ∈ L.support, y ≠ x ∧ π y = π x}

/-- Membership characterization for `PolygonalLink.doublePoints`. -/
@[simp]
theorem PolygonalLink.mem_doublePoints {m : ℕ} {L : PolygonalLink R P m} {π : P → Q} {x : P} :
    x ∈ L.doublePoints R π ↔ x ∈ L.support ∧ ∃ y ∈ L.support, y ≠ x ∧ π y = π x :=
  Iff.rfl

/-- Every double point lies on the geometric support of the link. -/
theorem PolygonalLink.doublePoints_subset_support {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} : L.doublePoints R π ⊆ L.support :=
  fun _ hx ↦ hx.1

/-- Double points depend only on the fibre equivalence relation of `π` on `L.support`. -/
theorem PolygonalLink.doublePoints_congr {Q' : Type*} {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} {π' : P → Q'}
    (h : ∀ x ∈ L.support, ∀ y ∈ L.support, π x = π y ↔ π' x = π' y) :
    L.doublePoints R π = L.doublePoints R π' := by
  ext x
  simp only [PolygonalLink.mem_doublePoints]
  exact and_congr_right fun hx ↦ exists_congr fun y ↦ and_congr_right fun hy ↦
    and_congr_right fun _ ↦ h y hy x hx

variable (R) in
/-- The **partner** of a double point `x` of `L` under `π`: another point of `L.support` with the
same image under `π`, or `x` itself when `x` is not a double point. -/
noncomputable def PolygonalLink.doublePointPartner {m : ℕ} (L : PolygonalLink R P m)
    (π : P → Q) (x : P) : P :=
  @dite P (x ∈ L.doublePoints R π) (Classical.propDecidable _) (fun hx ↦ hx.2.choose)
    (fun _ ↦ x)

private theorem doublePointPartner_spec {m : ℕ} {L : PolygonalLink R P m} {π : P → Q} {x : P}
    (hx : x ∈ L.doublePoints R π) :
    L.doublePointPartner R π x ∈ L.support ∧ L.doublePointPartner R π x ≠ x ∧
      π (L.doublePointPartner R π x) = π x := by
  rw [PolygonalLink.doublePointPartner, dite_eq_left_of_eq_true (eq_true hx)]
  exact hx.2.choose_spec

/-- A point outside `L.doublePoints R π` is fixed by `doublePointPartner`. -/
@[simp]
theorem PolygonalLink.doublePointPartner_of_notMem {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} {x : P} (hx : x ∉ L.doublePoints R π) :
    L.doublePointPartner R π x = x := by
  rw [PolygonalLink.doublePointPartner, dite_eq_right_of_eq_false (eq_false hx)]

/-- The partner of any point has the same projection image under `π`. -/
theorem PolygonalLink.apply_doublePointPartner {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} (x : P) : π (L.doublePointPartner R π x) = π x := by
  by_cases hx : x ∈ L.doublePoints R π
  · exact (doublePointPartner_spec hx).2.2
  · rw [PolygonalLink.doublePointPartner_of_notMem hx]

/-- The partner of a double point is distinct from it. -/
theorem PolygonalLink.doublePointPartner_ne {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} {x : P} (hx : x ∈ L.doublePoints R π) :
    L.doublePointPartner R π x ≠ x :=
  (doublePointPartner_spec hx).2.1

/-- The partner of a point on `L.support` lies on `L.support`. -/
theorem PolygonalLink.doublePointPartner_mem_support {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} {x : P} (hx : x ∈ L.support) :
    L.doublePointPartner R π x ∈ L.support := by
  by_cases hx' : x ∈ L.doublePoints R π
  · exact (doublePointPartner_spec hx').1
  · rwa [PolygonalLink.doublePointPartner_of_notMem hx']

/-- A point is its own partner if and only if it is not a double point. -/
@[simp]
theorem PolygonalLink.doublePointPartner_eq_self_iff {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} {x : P} :
    L.doublePointPartner R π x = x ↔ x ∉ L.doublePoints R π :=
  ⟨fun h hx ↦ L.doublePointPartner_ne hx h, PolygonalLink.doublePointPartner_of_notMem⟩

/-- The partner of a double point is again a double point. -/
theorem PolygonalLink.doublePointPartner_mem_doublePoints {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} {x : P} (hx : x ∈ L.doublePoints R π) :
    L.doublePointPartner R π x ∈ L.doublePoints R π :=
  ⟨L.doublePointPartner_mem_support hx.1, x, hx.1, (L.doublePointPartner_ne hx).symm,
    (L.apply_doublePointPartner x).symm⟩

/-- For a regular link projection, the partner of `x` is the unique other point of `L.support`
with the same projection image. -/
theorem IsRegularProjectionLink.eq_doublePointPartner {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} (hπ : IsRegularProjectionLink L π) {x y : P}
    (hx : x ∈ L.support) (hy : y ∈ L.support) (hne : y ≠ x) (h : π y = π x) :
    y = L.doublePointPartner R π x := by
  obtain ⟨hz, hzx, hπz⟩ := doublePointPartner_spec (L := L) ⟨hx, y, hy, hne, h⟩
  rcases hπ.eq_or_eq_or_eq_of_apply_eq hx hy hz h.symm hπz.symm with h' | h' | h'
  exacts [(hne h'.symm).elim, (hzx h'.symm).elim, h']

/-- For a regular link projection, `doublePointPartner` is an involution. -/
theorem IsRegularProjectionLink.involutive_doublePointPartner {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} (hπ : IsRegularProjectionLink L π) :
    Involutive (L.doublePointPartner R π) := by
  intro x
  by_cases hx : x ∈ L.doublePoints R π
  · exact (hπ.eq_doublePointPartner (L.doublePointPartner_mem_support hx.1) hx.1
      (L.doublePointPartner_ne hx).symm (L.apply_doublePointPartner x).symm).symm
  · rw [L.doublePointPartner_of_notMem hx, L.doublePointPartner_of_notMem hx]

private noncomputable def doublePointPartnerOnDoublePoints {m : ℕ} (L : PolygonalLink R P m)
    (π : P → Q) : L.doublePoints R π → L.doublePoints R π :=
  Set.MapsTo.restrict _ _ _ fun _ ↦ PolygonalLink.doublePointPartner_mem_doublePoints

private lemma involutive_doublePointPartnerOnDoublePoints {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} (hπ : IsRegularProjectionLink L π) :
    Involutive (doublePointPartnerOnDoublePoints L π) :=
  fun x ↦ Subtype.ext (hπ.involutive_doublePointPartner x.val)

private lemma ne_doublePointPartnerOnDoublePoints {m : ℕ} (L : PolygonalLink R P m)
    (π : P → Q) (x : L.doublePoints R π) :
    doublePointPartnerOnDoublePoints L π x ≠ x :=
  fun hx ↦ PolygonalLink.doublePointPartner_ne x.2 (congrArg Subtype.val hx)

/-- For a regular link projection, pairing double points with their partners defines a perfect
matching. -/
noncomputable def IsRegularProjectionLink.perfectMatchingDoublePoints {m : ℕ}
    {L : PolygonalLink R P m} {π : P → Q} (hπ : IsRegularProjectionLink L π) :
    TauCeti.PerfectMatching (L.doublePoints R π) :=
  TauCeti.PerfectMatching.ofInvolutive (involutive_doublePointPartnerOnDoublePoints hπ)
    (ne_doublePointPartnerOnDoublePoints L π)

/-- Applying `perfectMatchingDoublePoints` returns the double-point partner. -/
@[simp]
theorem IsRegularProjectionLink.perfectMatchingDoublePoints_val_apply {m : ℕ}
    {L : PolygonalLink R P m} {π : P → Q} (hπ : IsRegularProjectionLink L π)
    (x : L.doublePoints R π) :
    ((hπ.perfectMatchingDoublePoints).val x : P) = L.doublePointPartner R π x := by
  rw [IsRegularProjectionLink.perfectMatchingDoublePoints,
    TauCeti.PerfectMatching.ofInvolutive_apply]
  rfl

/-- No vertex of any component is a double point of a regular link projection. -/
theorem IsRegularProjectionLink.apply_notMem_doublePoints {m : ℕ} {L : PolygonalLink R P m}
    {π : P → Q} (hπ : IsRegularProjectionLink L π) (i : Fin m)
    (v : Fin (L.component i).numVertices) :
    (L.component i).toPolygon v ∉ L.doublePoints R π := by
  rintro ⟨-, y, hy, hne, hyx⟩
  obtain ⟨j, hyj⟩ := (PolygonalLink.mem_support_iff L).mp hy
  by_cases hij : j = i
  · subst hij
    exact hne ((hπ.component_regular j).eq_vertex_of_apply_eq v hyj hyx)
  · exact hπ.vertex_not_mem_other (Ne.symm hij) v hyj hyx.symm

end DoublePoints

section FiniteAndTransversality

variable {R : Type*} {V P W Q : Type*}
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V] [AddTorsor V P]
  [AddCommGroup W] [Module R W] [AddTorsor W Q]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma exists_edgePath_reparam_two {n₁ n₂ : ℕ}
    (poly₁ : Polygon P n₁) (poly₂ : Polygon P n₂) {π : P →ᵃ[R] Q}
    {e₁ : Fin n₁} {e₂ : Fin n₂} {s s' t t' : R} (htt' : t ≠ t')
    (hxy : π (poly₁.edgePath R e₁ s) = π (poly₂.edgePath R e₂ t))
    (hxy' : π (poly₁.edgePath R e₁ s') = π (poly₂.edgePath R e₂ t')) :
    ∃ h : R → R, (∀ u, h u = lineMap (h 0) (h 1) u) ∧ h t = s ∧ h t' = s' ∧
      ∀ u, π (poly₁.edgePath R e₁ (h u)) = π (poly₂.edgePath R e₂ u) := by
  have htt'₀ : t' - t ≠ 0 := sub_ne_zero.2 htt'.symm
  set h : R → R := fun u ↦ lineMap s s' ((u - t) / (t' - t)) with h_def
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [h_def, lineMap_apply_ring']
    field_simp
    ring
  · simp [h_def]
  · simp [h_def, div_self htt'₀]
  · intro u
    have hu : lineMap t t' ((u - t) / (t' - t)) = u := by
      rw [lineMap_apply_ring']
      field_simp
      ring
    conv_rhs => rw [← hu]
    simp only [h_def, AffineMap.apply_lineMap, hxy, hxy']

/-- Two distinct edges of a polygonal link (either on the same component or on distinct components)
contain at most one pair of points with the same image under an affine regular projection. -/
theorem IsRegularProjectionLink.subsingleton_setOf_mem_edgeSet {m : ℕ}
    {L : PolygonalLink R P m} {π : P →ᵃ[R] Q} (hπ : IsRegularProjectionLink L π)
    {i j : Fin m} {e₁ : Fin (L.component i).numVertices}
    {e₂ : Fin (L.component j).numVertices}
    (hne : (⟨i, e₁⟩ : Σ k, Fin (L.component k).numVertices) ≠ ⟨j, e₂⟩) :
    {q : P × P | q.1 ∈ (L.component i).toPolygon.edgeSet R e₁ ∧
      q.2 ∈ (L.component j).toPolygon.edgeSet R e₂ ∧ π q.1 = π q.2}.Subsingleton := by
  by_cases hij : i = j
  · subst hij
    have he : e₁ ≠ e₂ := fun h ↦ hne (congrArg (Sigma.mk i) h)
    exact (hπ.component_regular i).subsingleton_setOf_mem_edgeSet (L.component i).isSimple he
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩ ⟨x', y'⟩ ⟨hx', hy', hxy'⟩
    dsimp only at hx hy hxy hx' hy' hxy'
    by_cases hxx : x = x'
    · subst x'
      rw [(hπ.component_regular j).injOn_edgeSet e₂ hy hy' (hxy.symm.trans hxy')]
    · exfalso
      rw [Polygon.edgeSet_eq_image_edgePath] at hx hy hx' hy'
      obtain ⟨s, hsI, rfl⟩ := hx
      obtain ⟨s', hsI', rfl⟩ := hx'
      obtain ⟨t, htI, rfl⟩ := hy
      obtain ⟨t', htI', rfl⟩ := hy'
      have hss' : s ≠ s' := by
        rintro rfl
        exact hxx rfl
      have htt' : t ≠ t' := by
        rintro rfl
        exact hxx ((hπ.component_regular i).injOn_edgeSet e₁
          (Polygon.edgePath_mem_edgeSet e₁ hsI) (Polygon.edgePath_mem_edgeSet e₁ hsI')
          (hxy.trans hxy'.symm))
      obtain ⟨h, hh, ht₀, ht₁, hrel⟩ := exists_edgePath_reparam_two
        (L.component i).toPolygon (L.component j).toPolygon htt' hxy hxy'
      obtain ⟨u₁, u₂, -, hu⟩ := TauCeti.exists_lineMap_endpoint htI htI'
        (by rw [← hh, ht₀]; exact hsI) (by rw [← hh, ht₁]; exact hsI')
        (by rw [← hh, ← hh, ht₀, ht₁]; exact hss')
      obtain ⟨huI, hhuI, hcases⟩ := hu u₁ (by simp)
      have hmem₁ : (L.component i).toPolygon.edgePath R e₁ (h u₁) ∈
          (L.component i).toPolygon.boundary R :=
        Set.mem_iUnion.mpr ⟨e₁, Polygon.edgePath_mem_edgeSet e₁ (by rwa [hh])⟩
      have hmem₂ : (L.component j).toPolygon.edgePath R e₂ u₁ ∈
          (L.component j).toPolygon.boundary R :=
        Set.mem_iUnion.mpr ⟨e₂, Polygon.edgePath_mem_edgeSet e₂ huI⟩
      have heq := hrel u₁
      rcases hcases with rfl | rfl | h0 | h1
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_zero] at heq
        exact hπ.vertex_not_mem_other (Ne.symm hij) e₂ hmem₁ heq.symm
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_one] at heq
        exact hπ.vertex_not_mem_other (Ne.symm hij) (finRotate _ e₂) hmem₁ heq.symm
      · rw [← hh u₁] at h0
        rw [h0] at heq
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_zero] at heq
        exact hπ.vertex_not_mem_other hij e₁ hmem₂ heq
      · rw [← hh u₁] at h1
        rw [h1] at heq
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_one] at heq
        exact hπ.vertex_not_mem_other hij (finRotate _ e₁) hmem₂ heq

private lemma IsRegularProjectionLink.subsingleton_setOf_mem_edgeSet_of_ne {m : ℕ}
    {L : PolygonalLink R P m} {π : P →ᵃ[R] Q} (hπ : IsRegularProjectionLink L π)
    (p₁ p₂ : Σ k, Fin (L.component k).numVertices) :
    {q : P × P | q.1 ∈ (L.component p₁.1).toPolygon.edgeSet R p₁.2 ∧
      q.2 ∈ (L.component p₂.1).toPolygon.edgeSet R p₂.2 ∧
      π q.1 = π q.2 ∧ q.1 ≠ q.2}.Subsingleton := by
  by_cases hne : p₁ = p₂
  · subst hne
    rintro ⟨x, y⟩ ⟨hx, hy, hxy, hne'⟩
    exact False.elim (hne' ((hπ.component_regular p₁.1).injOn_edgeSet p₁.2 hx hy hxy))
  · exact (hπ.subsingleton_setOf_mem_edgeSet hne).anti fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every affine regular projection of a polygonal link has finitely many double points. -/
theorem IsRegularProjectionLink.finite_doublePoints {m : ℕ}
    {L : PolygonalLink R P m} {π : P →ᵃ[R] Q} (hπ : IsRegularProjectionLink L π) :
    (L.doublePoints R π).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun p₁ : Σ k, Fin (L.component k).numVertices ↦
    Set.finite_iUnion fun p₂ : Σ k, Fin (L.component k).numVertices ↦
      ((hπ.subsingleton_setOf_mem_edgeSet_of_ne p₁ p₂).image Prod.fst).finite) ?_
  rintro x ⟨hx, y, hy, hyx, hπyx⟩
  obtain ⟨i, hxi⟩ := (PolygonalLink.mem_support_iff L).mp hx
  obtain ⟨e₁, hxe₁⟩ := Set.mem_iUnion.mp hxi
  obtain ⟨j, hyj⟩ := (PolygonalLink.mem_support_iff L).mp hy
  obtain ⟨e₂, hye₂⟩ := Set.mem_iUnion.mp hyj
  exact Set.mem_iUnion₂.mpr
    ⟨⟨i, e₁⟩, ⟨j, e₂⟩, (x, y), ⟨hxe₁, hye₂, hπyx.symm, hyx.symm⟩, rfl⟩

end FiniteAndTransversality

section EvenDoublePoints

variable {R V P Q : Type*} [Ring R] [PartialOrder R] [ZeroLEOneClass R]
  [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- Every regular projection of a polygonal link has an even `ncard` of double points. -/
theorem IsRegularProjectionLink.even_ncard_doublePoints {m : ℕ}
    {L : PolygonalLink R P m} {π : P → Q} (hπ : IsRegularProjectionLink L π) :
    Even (L.doublePoints R π).ncard := by
  classical
  by_cases hfin : (L.doublePoints R π).Finite
  · let _ := hfin.fintype
    have heven := TauCeti.even_card_of_nonempty_perfectMatching
      (L.doublePoints R π) ⟨hπ.perfectMatchingDoublePoints⟩
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at heven
  · rw [Set.Infinite.ncard hfin]
    exact Even.zero

end EvenDoublePoints

section Transversality

open Filter Topology

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private theorem false_of_edgePath_move_link {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    {i j : Fin m} (hij : i ≠ j)
    {e₁ : Fin (L.component i).numVertices} {e₂ : Fin (L.component j).numVertices} {s t : ℝ}
    (hsI : s ∈ Ioo (0 : ℝ) 1) (htI : t ∈ Ioo (0 : ℝ) 1)
    (h : Polygon.projAlong ℝ p₀ d ((L.component i).toPolygon.edgePath ℝ e₁ s) =
      Polygon.projAlong ℝ p₀ d ((L.component j).toPolygon.edgePath ℝ e₂ t))
    {a : ℝ} (ha : a • d =
      (L.component i).toPolygon.edgePath ℝ e₁ s -ᵥ (L.component j).toPolygon.edgePath ℝ e₂ t)
    {g : Fin 3 → ℝ}
    (hg : g 0 • ((L.component i).toPolygon (finRotate _ e₁) -ᵥ (L.component i).toPolygon e₁) +
      g 1 • ((L.component j).toPolygon (finRotate _ e₂) -ᵥ (L.component j).toPolygon e₂) +
      g 2 • d = 0)
    (h0 : g 0 ≠ 0) : False := by
  let poly₁ := (L.component i).toPolygon
  let poly₂ := (L.component j).toPolygon
  have hev : ∀ᶠ l in 𝓝 (0 : ℝ),
      s + l * g 0 ∈ Ioo (0 : ℝ) 1 ∧ t + -(l * g 1) ∈ Ioo (0 : ℝ) 1 := by
    refine (Tendsto.eventually_mem ?_ (Ioo_mem_nhds hsI.1 hsI.2)).and
      (Tendsto.eventually_mem ?_ (Ioo_mem_nhds htI.1 htI.2))
    · have : Continuous fun l : ℝ ↦ s + l * g 0 := by fun_prop
      simpa using this.tendsto 0
    · have : Continuous fun l : ℝ ↦ t + -(l * g 1) := by fun_prop
      simpa using this.tendsto 0
  obtain ⟨l, ⟨hl₁, hl₂⟩, hl₀⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have hl₀ : l ≠ 0 := hl₀
  have hproj : Polygon.projAlong ℝ p₀ d (poly₁.edgePath ℝ e₁ (s + l * g 0)) =
      Polygon.projAlong ℝ p₀ d (poly₂.edgePath ℝ e₂ (t + -(l * g 1))) := by
    refine Polygon.projAlong_eq_projAlong_iff.2 ⟨a - l * g 2, ?_⟩
    rw [Polygon.edgePath_add, Polygon.edgePath_add, vadd_vsub_vadd_comm, ← ha]
    linear_combination (norm := module) (-l) • hg
  let S : Set (P × P) := {q | q.1 ∈ poly₁.edgeSet ℝ e₁ ∧ q.2 ∈ poly₂.edgeSet ℝ e₂ ∧
    Polygon.projAlong ℝ p₀ d q.1 = Polygon.projAlong ℝ p₀ d q.2}
  have hq₀ : (poly₁.edgePath ℝ e₁ s, poly₂.edgePath ℝ e₂ t) ∈ S :=
    ⟨Polygon.edgePath_mem_edgeSet e₁ (Ioo_subset_Icc_self hsI),
      Polygon.edgePath_mem_edgeSet e₂ (Ioo_subset_Icc_self htI), h⟩
  have hq₁ : (poly₁.edgePath ℝ e₁ (s + l * g 0), poly₂.edgePath ℝ e₂ (t + -(l * g 1))) ∈ S :=
    ⟨Polygon.edgePath_mem_edgeSet e₁ (Ioo_subset_Icc_self hl₁),
      Polygon.edgePath_mem_edgeSet e₂ (Ioo_subset_Icc_self hl₂), hproj⟩
  have hne : (⟨i, e₁⟩ : Σ k, Fin (L.component k).numVertices) ≠ ⟨j, e₂⟩ := fun he ↦
    hij (congrArg Sigma.fst he)
  have hpair := hπ.subsingleton_setOf_mem_edgeSet hne hq₀ hq₁
  have hx := congrArg Prod.fst hpair
  dsimp only at hx
  rw [Polygon.edgePath_add, eq_comm] at hx
  have hv := (vadd_vsub _ _).symm.trans ((congrArg (· -ᵥ poly₁.edgePath ℝ e₁ s) hx).trans
    (vsub_self _))
  rw [smul_eq_zero, vsub_eq_zero_iff_eq] at hv
  exact hv.elim (mul_ne_zero hl₀ h0) fun hnd ↦
    (L.component i).isSimple.hasNondegenerateEdges e₁ hnd.symm

/-- Every crossing (intra- or inter-component) of a regular projection along `d` is transverse: the
two edge direction vectors and the projection direction `d` are linearly independent. -/
theorem IsRegularProjectionLink.linearIndependent_of_projAlong_eq {m : ℕ}
    {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    {i j : Fin m} {e₁ : Fin (L.component i).numVertices}
    {e₂ : Fin (L.component j).numVertices} {s t : ℝ}
    (hsI : s ∈ Ioo (0 : ℝ) 1) (htI : t ∈ Ioo (0 : ℝ) 1)
    (hne : (L.component i).toPolygon.edgePath ℝ e₁ s ≠
      (L.component j).toPolygon.edgePath ℝ e₂ t)
    (h : Polygon.projAlong ℝ p₀ d ((L.component i).toPolygon.edgePath ℝ e₁ s) =
      Polygon.projAlong ℝ p₀ d ((L.component j).toPolygon.edgePath ℝ e₂ t)) :
    LinearIndependent ℝ
      ![(L.component i).toPolygon (finRotate _ e₁) -ᵥ (L.component i).toPolygon e₁,
        (L.component j).toPolygon (finRotate _ e₂) -ᵥ (L.component j).toPolygon e₂, d] := by
  by_cases hij : i = j
  · subst hij
    exact (hπ.component_regular i).linearIndependent_of_projAlong_eq
      (L.component i).isSimple hsI htI hne h
  · have hnpar (c : Fin m) (e : Fin (L.component c).numVertices) (a : ℝ)
        (ha : a • d = (L.component c).toPolygon (finRotate _ e) -ᵥ
          (L.component c).toPolygon e) : False :=
      (L.component c).isSimple.hasNondegenerateEdges e
        ((hπ.component_regular c).eq_vertex_of_apply_eq e
          (Set.mem_iUnion.mpr ⟨e, (L.component c).toPolygon.apply_finRotate_mem_edgeSet ℝ e⟩)
          (Polygon.projAlong_eq_projAlong_iff.mpr ⟨a, ha⟩)).symm
    obtain ⟨a, ha⟩ := Polygon.projAlong_eq_projAlong_iff.mp h
    have hd : d ≠ 0 := by
      rintro rfl
      rw [smul_zero, eq_comm, vsub_eq_zero_iff_eq] at ha
      exact hne ha
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    suffices h01 : g 0 = 0 ∧ g 1 = 0 by
      obtain ⟨h0, h1⟩ := h01
      have h2 : g 2 = 0 := by
        rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at hg
        exact hg.resolve_right hd
      intro k
      fin_cases k <;> assumption
    by_cases h0 : g 0 = 0
    · refine ⟨h0, by_contra fun h1 ↦ hnpar j e₂ (-((g 1)⁻¹ * g 2)) ?_⟩
      rw [h0, zero_smul, zero_add] at hg
      have := congrArg ((g 1)⁻¹ • ·) hg
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
      rw [neg_smul, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero, add_comm, this]
    by_cases h1 : g 1 = 0
    · refine (hnpar i e₁ (-((g 0)⁻¹ * g 2)) ?_).elim
      rw [h1, zero_smul, add_zero] at hg
      have := congrArg ((g 0)⁻¹ • ·) hg
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero] at this
      rw [neg_smul, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero, add_comm, this]
    exact (false_of_edgePath_move_link hπ hij hsI htI h ha hg h0).elim

end Transversality

section LinkDiagramCode

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

variable (p₀ d) in
/-- The **crossing visits** of an `m`-component polygonal link `L` under
`Polygon.projAlong ℝ p₀ d`: pairs `(i, t)` with component index `i : Fin m` and time
`t ∈ [0, (L.component i).numVertices)` at which the `i`-th component passes through a double point
of `L`. -/
def PolygonalLink.crossingVisits {m : ℕ} (L : PolygonalLink ℝ P m) : Set (Fin m × ℝ) :=
  {v | v.2 ∈ Ico (0 : ℝ) (L.component v.1).numVertices ∧
    (L.component v.1).toPolygon.boundaryParam v.2 ∈ L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)}

/-- Membership characterization for `PolygonalLink.crossingVisits`. -/
@[simp]
theorem PolygonalLink.mem_crossingVisits {m : ℕ} {L : PolygonalLink ℝ P m}
    {p₀ : P} {d : V} {v : Fin m × ℝ} :
    v ∈ L.crossingVisits p₀ d ↔
      v.2 ∈ Ico (0 : ℝ) (L.component v.1).numVertices ∧
        (L.component v.1).toPolygon.boundaryParam v.2 ∈
          L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) :=
  Iff.rfl

private noncomputable def evalVisit {m : ℕ} (L : PolygonalLink ℝ P m) (v : Fin m × ℝ) : P :=
  (L.component v.1).toPolygon.boundaryParam v.2

private lemma evalVisit_mem_boundary {m : ℕ} (L : PolygonalLink ℝ P m) (v : Fin m × ℝ) :
    evalVisit L v ∈ (L.component v.1).toPolygon.boundary ℝ :=
  (L.component v.1).toPolygon.boundaryParam_mem_boundary v.2

private lemma evalVisit_mem_support {m : ℕ} (L : PolygonalLink ℝ P m) (v : Fin m × ℝ) :
    evalVisit L v ∈ L.support :=
  (PolygonalLink.mem_support_iff L).mpr ⟨v.1, evalVisit_mem_boundary L v⟩

private lemma injOn_evalVisit_crossingVisits {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) : InjOn (evalVisit L) (L.crossingVisits p₀ d) := by
  rintro ⟨i, s⟩ ⟨hsI, _⟩ ⟨j, t⟩ ⟨htI, _⟩ hst
  by_cases hij : i = j
  · subst hij
    exact Prod.ext rfl ((L.component i).isSimple.injOn_boundaryParam hsI htI hst)
  · exact False.elim ((Set.disjoint_left.mp (L.pairwiseDisjoint_boundary hij))
      (evalVisit_mem_boundary L (i, s)) (hst ▸ evalVisit_mem_boundary L (j, t)))

private lemma image_evalVisit_crossingVisits {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) :
    evalVisit L '' L.crossingVisits p₀ d = L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) := by
  refine Subset.antisymm (Set.image_subset_iff.mpr fun _ hv ↦ hv.2) fun x hx ↦ ?_
  obtain ⟨i, hxi⟩ := (PolygonalLink.mem_support_iff L).mp (L.doublePoints_subset_support hx)
  obtain ⟨t, htI, hbt⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hxi
  exact ⟨(i, t), ⟨htI, hbt ▸ hx⟩, hbt⟩

private noncomputable def crossingVisitsEquivDoublePoints {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) :
    L.crossingVisits p₀ d ≃ L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) :=
  (Equiv.Set.imageOfInjOn _ _ (injOn_evalVisit_crossingVisits L p₀ d)).trans
    (Set.equivOfEq (image_evalVisit_crossingVisits L p₀ d))

private noncomputable def lexCrossingVisitsEquivDoublePoints {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) :
    ↥(toLex '' L.crossingVisits p₀ d) ≃ L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) :=
  (Equiv.Set.image toLex (L.crossingVisits p₀ d) toLex.injective).symm.trans
    (crossingVisitsEquivDoublePoints L p₀ d)

private lemma finite_lexCrossingVisits {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    (toLex '' L.crossingVisits p₀ d).Finite := by
  refine Set.Finite.image toLex (Set.Finite.of_finite_image ?_
    (injOn_evalVisit_crossingVisits L p₀ d))
  rw [image_evalVisit_crossingVisits]
  exact hπ.finite_doublePoints

private lemma card_lexCrossingVisits {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    [Fintype ↥(toLex '' L.crossingVisits p₀ d)] :
    Fintype.card ↥(toLex '' L.crossingVisits p₀ d) =
      2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) := by
  have hcard := @Fintype.card_congr _ _ _ hπ.finite_doublePoints.fintype
    (lexCrossingVisitsEquivDoublePoints L p₀ d)
  have hnc : @Fintype.card ↥(L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d))
      hπ.finite_doublePoints.fintype =
      (L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard := by
    rw [← @Nat.card_eq_fintype_card _ hπ.finite_doublePoints.fintype, Nat.card_coe_set_eq]
  rw [hcard, hnc]
  exact (Nat.two_mul_div_two_of_even hπ.even_ncard_doublePoints).symm

private noncomputable def linkVisitOrderIso {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2)) ≃o
      ↥(toLex '' L.crossingVisits p₀ d) :=
  @Fintype.orderIsoFinOfCardEq _ _ (finite_lexCrossingVisits hπ).fintype _
    (@card_lexCrossingVisits V P _ _ _ _ L p₀ d hπ (finite_lexCrossingVisits hπ).fintype)

private noncomputable def linkVisit {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (k : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) : Fin m × ℝ :=
  ofLex (linkVisitOrderIso hπ k).val

private lemma linkVisit_mem_crossingVisits {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (k : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) :
    linkVisit hπ k ∈ L.crossingVisits p₀ d := by
  obtain ⟨v, hv, hveq⟩ := (linkVisitOrderIso hπ k).2
  change ofLex (linkVisitOrderIso hπ k).val ∈ L.crossingVisits p₀ d
  rw [← hveq, ofLex_toLex]
  exact hv

private noncomputable def linkCrossingMatching {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    TauCeti.PerfectMatching ↥(toLex '' L.crossingVisits p₀ d) :=
  TauCeti.PerfectMatching.congr (lexCrossingVisitsEquivDoublePoints L p₀ d).symm
    hπ.perfectMatchingDoublePoints

private lemma coe_lexCrossingVisitsEquivDoublePoints {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (u : ↥(toLex '' L.crossingVisits p₀ d)) :
    (lexCrossingVisitsEquivDoublePoints L p₀ d u : P) = evalVisit L (ofLex u.val) := by
  obtain ⟨u', w, hw, hweq⟩ := u
  subst hweq
  have hsymm :
      (Equiv.Set.image toLex (L.crossingVisits p₀ d) toLex.injective).symm
        ⟨toLex w, ⟨w, hw, rfl⟩⟩ = ⟨w, hw⟩ := by
    apply (Equiv.Set.image toLex (L.crossingVisits p₀ d) toLex.injective).injective
    simp only [Equiv.apply_symm_apply]
    rfl
  change ((Equiv.Set.imageOfInjOn (evalVisit L) (L.crossingVisits p₀ d)
      (injOn_evalVisit_crossingVisits L p₀ d))
      ((Equiv.Set.image toLex (L.crossingVisits p₀ d) toLex.injective).symm
        ⟨toLex w, ⟨w, hw, rfl⟩⟩) : P) = evalVisit L w
  rw [hsymm]
  rfl

private lemma evalVisit_linkCrossingMatching {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (v : ↥(toLex '' L.crossingVisits p₀ d)) :
    evalVisit L (ofLex ((linkCrossingMatching hπ).val v).val) =
      L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d) (evalVisit L (ofLex v.val)) := by
  rw [linkCrossingMatching, TauCeti.PerfectMatching.congr_val_apply]
  let e := lexCrossingVisitsEquivDoublePoints L p₀ d
  change evalVisit L (ofLex (e.symm _).val) = _
  rw [← coe_lexCrossingVisitsEquivDoublePoints L p₀ d (e.symm _), Equiv.apply_symm_apply]
  simp only [Equiv.symm_symm, IsRegularProjectionLink.perfectMatchingDoublePoints_val_apply]
  exact congrArg (L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d))
    (coe_lexCrossingVisitsEquivDoublePoints L p₀ d v)

private noncomputable def linkCrossingOver {m : ℕ} (L : PolygonalLink ℝ P m) (p₀ : P) (d : V)
    (v : Fin m × ℝ) : Bool :=
  @decide (∃ c : ℝ, 0 < c ∧ c • d =
      evalVisit L v -ᵥ L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d) (evalVisit L v))
    (Classical.propDecidable _)

private lemma exists_smul_eq_vsub_doublePointPartner {m : ℕ} {L : PolygonalLink ℝ P m}
    {p₀ : P} {d : V} {v : Fin m × ℝ} (hv : v ∈ L.crossingVisits p₀ d) :
    ∃ a : ℝ, a ≠ 0 ∧ a • d =
      evalVisit L v -ᵥ L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d) (evalVisit L v) := by
  obtain ⟨a, ha⟩ := Polygon.projAlong_eq_projAlong_iff.mp
    (L.apply_doublePointPartner (R := ℝ) (π := Polygon.projAlong ℝ p₀ d) (evalVisit L v)).symm
  refine ⟨a, ?_, ha⟩
  rintro rfl
  rw [zero_smul, eq_comm, vsub_eq_zero_iff_eq] at ha
  exact L.doublePointPartner_ne hv.2 ha.symm

private lemma linkCrossingOver_matching {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (v : ↥(toLex '' L.crossingVisits p₀ d)) :
    linkCrossingOver L p₀ d (ofLex ((linkCrossingMatching hπ).val v).val) =
      !linkCrossingOver L p₀ d (ofLex v.val) := by
  have hvmem : ofLex v.val ∈ L.crossingVisits p₀ d := by
    obtain ⟨w, hw, hweq⟩ := v.2
    rwa [← hweq, ofLex_toLex]
  obtain ⟨a, ha₀, ha⟩ := exists_smul_eq_vsub_doublePointPartner hvmem
  have hd : d ≠ 0 := by
    rintro rfl
    rw [smul_zero, eq_comm, vsub_eq_zero_iff_eq] at ha
    exact L.doublePointPartner_ne hvmem.2 ha.symm
  have hkey (r : ℝ) : (∃ c : ℝ, 0 < c ∧ c • d = r • d) ↔ 0 < r :=
    ⟨fun ⟨c, hc, h⟩ ↦ smul_left_injective ℝ hd h ▸ hc, fun h ↦ ⟨r, h, rfl⟩⟩
  have hev_partner := evalVisit_linkCrossingMatching hπ v
  have hpartner_back :
      L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d)
        (L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d) (evalVisit L (ofLex v.val))) =
      evalVisit L (ofLex v.val) :=
    hπ.involutive_doublePointPartner _
  rw [linkCrossingOver, linkCrossingOver, hev_partner, hpartner_back,
    ← neg_vsub_eq_vsub_rev (evalVisit L (ofLex v.val)), ← ha, ← neg_smul, hkey, hkey]
  rcases ha₀.lt_or_gt with h | h
  · simp [h, h.le]
  · simp [h, h.not_gt]

private noncomputable def linkEdgeVecAt {m : ℕ} (L : PolygonalLink ℝ P m) (v : Fin m × ℝ) : V :=
  let poly := (L.component v.1).toPolygon
  poly (finRotate _ (Polygon.edgeIndexAt _ v.2)) -ᵥ poly (Polygon.edgeIndexAt _ v.2)

private lemma linkEdgeVecAt_zero (K : PolygonalKnot ℝ P) (v : Fin 1 × ℝ) :
    linkEdgeVecAt K v =
      (K.component 0).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v.2)) -ᵥ
        (K.component 0).toPolygon (Polygon.edgeIndexAt _ v.2) := by
  obtain ⟨i, t⟩ := v
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rfl

private noncomputable def linkCrossingSign {m : ℕ} (L : PolygonalLink ℝ P m) (p₀ : P) (d : V)
    (b : Basis (Fin 3) ℝ V)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (v : ↥(toLex '' L.crossingVisits p₀ d)) : ℤˣ :=
  let w := (linkCrossingMatching hπ).val v
  let u := linkEdgeVecAt L (ofLex v.val)
  let u' := linkEdgeVecAt L (ofLex w.val)
  if linkCrossingOver L p₀ d (ofLex v.val) then
    if 0 < b.det ![u, u', d] then 1 else -1
  else
    if 0 < b.det ![u', u, d] then 1 else -1

private lemma linkCrossingSign_matching {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (b : Basis (Fin 3) ℝ V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (v : ↥(toLex '' L.crossingVisits p₀ d)) :
    linkCrossingSign L p₀ d b hπ ((linkCrossingMatching hπ).val v) =
      linkCrossingSign L p₀ d b hπ v := by
  rw [linkCrossingSign, linkCrossingSign, linkCrossingOver_matching hπ v,
    (linkCrossingMatching hπ).apply_apply v]
  cases linkCrossingOver L p₀ d (ofLex v.val) <;> rfl

private lemma linkCrossingSign_of_over {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (b : Basis (Fin 3) ℝ V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (v : ↥(toLex '' L.crossingVisits p₀ d))
    (hv : linkCrossingOver L p₀ d (ofLex v.val) = true) :
    linkCrossingSign L p₀ d b hπ v =
      if 0 < b.det ![linkEdgeVecAt L (ofLex v.val),
          linkEdgeVecAt L (ofLex ((linkCrossingMatching hπ).val v).val), d] then 1 else -1 := by
  simp [linkCrossingSign, hv]

private noncomputable def linkGaussCode {m : ℕ} (L : PolygonalLink ℝ P m) (p₀ : P) (d : V)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Basis (Fin 3) ℝ V) :
    TauCeti.BasedOrientedGaussCode ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) :=
  @TauCeti.BasedOrientedGaussCode.ofPerfectMatching _ _ (finite_lexCrossingVisits hπ).fintype _
    (@card_lexCrossingVisits V P _ _ _ _ L p₀ d hπ (finite_lexCrossingVisits hπ).fintype)
    (linkCrossingMatching hπ) (fun v ↦ linkCrossingOver L p₀ d (ofLex v.val))
    (linkCrossingOver_matching hπ) (linkCrossingSign L p₀ d b hπ)

private lemma linkVisit_partner {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (k : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) :
    linkVisit hπ ((linkGaussCode L p₀ d hπ b).partner.val k) =
      ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k)).val := by
  have h := @TauCeti.BasedOrientedGaussCode.orderIsoFinOfCardEq_ofPerfectMatching_partner _ _
    (finite_lexCrossingVisits hπ).fintype _
    (@card_lexCrossingVisits V P _ _ _ _ L p₀ d hπ (finite_lexCrossingVisits hπ).fintype)
    (linkCrossingMatching hπ) (fun v ↦ linkCrossingOver L p₀ d (ofLex v.val))
    (linkCrossingOver_matching hπ) (linkCrossingSign L p₀ d b hπ) k
  exact congrArg (fun x : ↥(toLex '' L.crossingVisits p₀ d) ↦ ofLex x.val) h

private lemma linkGaussCode_over {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (k : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) :
    (linkGaussCode L p₀ d hπ b).over k = linkCrossingOver L p₀ d (linkVisit hπ k) :=
  @TauCeti.BasedOrientedGaussCode.ofPerfectMatching_over _ _
    (finite_lexCrossingVisits hπ).fintype _
    (@card_lexCrossingVisits V P _ _ _ _ L p₀ d hπ (finite_lexCrossingVisits hπ).fintype)
    (linkCrossingMatching hπ) (fun v ↦ linkCrossingOver L p₀ d (ofLex v.val))
    (linkCrossingOver_matching hπ) (linkCrossingSign L p₀ d b hπ) k

private lemma linkGaussCode_sign_visit {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (k : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) :
    (linkGaussCode L p₀ d hπ b).sign ((linkGaussCode L p₀ d hπ b).visit k) =
      linkCrossingSign L p₀ d b hπ (linkVisitOrderIso hπ k) :=
  @TauCeti.BasedOrientedGaussCode.ofPerfectMatching_sign_visit _ _
    (finite_lexCrossingVisits hπ).fintype _
    (@card_lexCrossingVisits V P _ _ _ _ L p₀ d hπ (finite_lexCrossingVisits hπ).fintype)
    (linkCrossingMatching hπ) (fun v ↦ linkCrossingOver L p₀ d (ofLex v.val))
    (linkCrossingOver_matching hπ) (linkCrossingSign L p₀ d b hπ)
    (linkCrossingSign_matching b hπ) k

private lemma linkGaussCode_visit_lt_visit_iff {m : ℕ} {L : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (k₁ k₂ : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) :
    (linkGaussCode L p₀ d hπ b).visit k₁ < (linkGaussCode L p₀ d hπ b).visit k₂ ↔
      min (linkVisitOrderIso hπ k₁)
          ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k₁)) <
        min (linkVisitOrderIso hπ k₂)
          ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k₂)) :=
  @TauCeti.BasedOrientedGaussCode.ofPerfectMatching_visit_lt_visit_iff _ _
    (finite_lexCrossingVisits hπ).fintype _
    (@card_lexCrossingVisits V P _ _ _ _ L p₀ d hπ (finite_lexCrossingVisits hπ).fintype)
    (linkCrossingMatching hπ) (fun v ↦ linkCrossingOver L p₀ d (ofLex v.val))
    (linkCrossingOver_matching hπ) (linkCrossingSign L p₀ d b hπ) k₁ k₂

private def linkTraversalEdge {n : ℕ} (part : Finpartition (Finset.univ : Finset (Fin (2 * n))))
    (p : Fin (2 * n) × Bool) : Fin (2 * n) × Bool :=
  if p.2 then (part.formPerm p.1, false) else (part.formPerm.symm p.1, true)

private lemma linkTraversalEdge_involutive {n : ℕ}
    (part : Finpartition (Finset.univ : Finset (Fin (2 * n)))) :
    Involutive (linkTraversalEdge part) := by
  rintro ⟨i, outgoing⟩
  cases outgoing
  · exact Prod.ext (part.formPerm.apply_symm_apply i) rfl
  · exact Prod.ext (part.formPerm.symm_apply_apply i) rfl

private def linkTraversalEdgePair {n : ℕ}
    (part : Finpartition (Finset.univ : Finset (Fin (2 * n)))) :
    TauCeti.PerfectMatching (Fin (2 * n) × Bool) :=
  TauCeti.PerfectMatching.ofInvolutive (linkTraversalEdge_involutive part)
    (by rintro ⟨i, outgoing⟩ h; cases outgoing <;> simp [linkTraversalEdge] at h)

private noncomputable def pdCodeOfGaussCodeAndPartition {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n)
    (part : Finpartition (Finset.univ : Finset (Fin (2 * n))))
    (c₀ : ℕ) : TauCeti.OrientedPDCode n where
  halfEdge := G.toOrientedPDCode.halfEdge
  edgePair := TauCeti.PerfectMatching.congr (TauCeti.visitHalfEdgeEquiv n)
    (linkTraversalEdgePair part)
  crossinglessComponentCount := c₀
  overPair := fun _ ↦ false
  orientation := fun h ↦ ((TauCeti.visitHalfEdgeEquiv n).symm h).2
  orientation_edgePair := by
    intro h
    rw [TauCeti.PerfectMatching.congr_val_apply]
    obtain ⟨i, outgoing⟩ := (TauCeti.visitHalfEdgeEquiv n).symm h
    rw [Equiv.symm_apply_apply]
    cases outgoing <;> simp [linkTraversalEdgePair, linkTraversalEdge]
  orientation_oppositeCrossingSlot := fun c slot ↦ by
    rw [BasedOrientedGaussCode.toOrientedPDCode_crossing,
      BasedOrientedGaussCode.toOrientedPDCode_crossing,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      BasedOrientedGaussCode.crossingOutgoing_oppositeCrossingSlot]
  crossinglessComponents := Multiset.replicate c₀ true
  card_crossinglessComponents := Multiset.card_replicate c₀ true

private lemma pdCodeOfGaussCodeAndPartition_componentPermOutgoing {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n)
    (part : Finpartition (Finset.univ : Finset (Fin (2 * n)))) (c₀ : ℕ) :
    let D := pdCodeOfGaussCodeAndPartition G part c₀
    let e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true} :=
      { toFun := fun i ↦ ⟨TauCeti.visitHalfEdgeEquiv n (i, true), by
          change ((TauCeti.visitHalfEdgeEquiv n).symm
            (TauCeti.visitHalfEdgeEquiv n (i, true))).2 = true
          simp⟩
        invFun := fun h ↦ ((TauCeti.visitHalfEdgeEquiv n).symm h.1).1
        left_inv := fun i ↦ by simp
        right_inv := fun ⟨h, hh⟩ ↦ Subtype.ext <| by
          have h2 : ((TauCeti.visitHalfEdgeEquiv n).symm h).2 = true := hh
          have hpair : (TauCeti.visitHalfEdgeEquiv n).symm h =
              (((TauCeti.visitHalfEdgeEquiv n).symm h).1, true) :=
            Prod.ext rfl h2
          calc
            TauCeti.visitHalfEdgeEquiv n (((TauCeti.visitHalfEdgeEquiv n).symm h).1, true)
              = TauCeti.visitHalfEdgeEquiv n ((TauCeti.visitHalfEdgeEquiv n).symm h) :=
                  congrArg (TauCeti.visitHalfEdgeEquiv n) hpair.symm
            _ = h := (TauCeti.visitHalfEdgeEquiv n).apply_symm_apply h }
    D.componentPermOutgoing = e.permCongr part.formPerm := by
  intro D e
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨i, rfl⟩ := e.surjective h
  refine Subtype.ext ?_
  have hrhs :
      ((e.permCongr part.formPerm (e i) : {h : Fin (4 * n) // D.orientation h = true}) :
        Fin (4 * n)) = TauCeti.visitHalfEdgeEquiv n (part.formPerm i, true) := by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  simp only [OrientedPDCode.componentPermOutgoing_apply, PDCode.componentPerm_apply]
  rw [hrhs]
  have hedge : D.toPDCode.edgePair.val (TauCeti.visitHalfEdgeEquiv n (i, true)) =
      TauCeti.visitHalfEdgeEquiv n (part.formPerm i, false) := by
    simp [D, pdCodeOfGaussCodeAndPartition, linkTraversalEdgePair, linkTraversalEdge]
  have hturn : ∀ j : Fin (2 * n),
      D.toPDCode.crossingTurn (TauCeti.visitHalfEdgeEquiv n (j, false)) =
        TauCeti.visitHalfEdgeEquiv n (j, true) := by
    intro j
    let x := G.toOrientedPDCode.halfEdge.symm (TauCeti.visitHalfEdgeEquiv n (j, false))
    obtain ⟨⟨c, slot⟩, hcs⟩ := (PDCode.crossingSlotEquiv n).surjective x
    have hhalf : G.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, slot)) =
        TauCeti.visitHalfEdgeEquiv n (j, false) := by
      rw [hcs, Equiv.apply_symm_apply]
    have hvisit_out : G.crossingVisit c slot = j ∧ G.crossingOutgoing c slot = false := by
      rw [BasedOrientedGaussCode.toOrientedPDCode_crossing] at hhalf
      exact Prod.mk.inj ((TauCeti.visitHalfEdgeEquiv n).injective hhalf)
    have hturn' : D.toPDCode.crossingTurn (D.toPDCode.halfEdge
        (PDCode.crossingSlotEquiv n (c, slot))) =
        D.toPDCode.crossing c (PDCode.oppositeCrossingSlot slot) :=
      D.toPDCode.crossingTurn_crossing c slot
    have hhalfD : D.toPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, slot)) =
        TauCeti.visitHalfEdgeEquiv n (j, false) := hhalf
    rw [hhalfD, PDCode.crossing_apply] at hturn'
    rw [hturn']
    change G.toOrientedPDCode.halfEdge
        (PDCode.crossingSlotEquiv n (c, PDCode.oppositeCrossingSlot slot)) = _
    rw [BasedOrientedGaussCode.toOrientedPDCode_crossing,
      BasedOrientedGaussCode.crossingVisit_oppositeCrossingSlot,
      BasedOrientedGaussCode.crossingOutgoing_oppositeCrossingSlot, hvisit_out.1, hvisit_out.2]
    rfl
  change D.toPDCode.crossingTurn (D.toPDCode.edgePair.val
      (TauCeti.visitHalfEdgeEquiv n (i, true))) =
    TauCeti.visitHalfEdgeEquiv n (part.formPerm i, true)
  rw [hedge, hturn]

private lemma pdCodeOfGaussCodeAndPartition_crossingComponentCount {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n)
    (part : Finpartition (Finset.univ : Finset (Fin (2 * n)))) (c₀ : ℕ) :
    (pdCodeOfGaussCodeAndPartition G part c₀).toPDCode.crossingComponentCount =
      part.parts.card := by
  rw [← OrientedPDCode.orbitCount_componentPermOutgoing,
    pdCodeOfGaussCodeAndPartition_componentPermOutgoing,
    Equiv.orbitCount_permCongr, Finpartition.orbitCount_formPerm]

private lemma card_parts_ofSetoid_ker {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]
    (f : α → β) [DecidableRel (Setoid.ker f).r] :
    (Finpartition.ofSetoid (Setoid.ker f)).parts.card = (Finset.univ.image f).card := by
  let part := Finpartition.ofSetoid (Setoid.ker f)
  have hpart_eq {a b : α} : part.part a = part.part b ↔ f a = f b := by
    constructor
    · intro h
      have hb : b ∈ part.part a := h ▸ part.mem_part (Finset.mem_univ b)
      exact Finpartition.mem_part_ofSetoid_iff_rel.mp hb
    · intro h
      have hb : b ∈ part.part a := Finpartition.mem_part_ofSetoid_iff_rel.mpr h
      exact (part.part_eq_of_mem (part.part_mem.mpr (Finset.mem_univ a)) hb).symm
  have hparts : part.parts = Finset.univ.image part.part := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hB ↦ by
      obtain ⟨x, hx⟩ := part.nonempty_of_mem_parts hB
      exact ⟨x, part.part_eq_of_mem hB hx⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ part.part_mem.mpr (Finset.mem_univ x)⟩
  rw [hparts]
  refine Finset.card_bij (fun B hB ↦ f (Finset.mem_image.mp hB).choose)
    (fun B hB ↦ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
    (fun y hy ↦ ?_)
  · have h1 := (Finset.mem_image.mp hB₁).choose_spec.2
    have h2 := (Finset.mem_image.mp hB₂).choose_spec.2
    rw [← h1, ← h2]
    exact hpart_eq.mpr heq
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    let hmem : part.part a ∈ Finset.univ.image part.part :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    refine ⟨part.part a, hmem, ?_⟩
    exact hpart_eq.mp (Finset.mem_image.mp hmem).choose_spec.2

private noncomputable def linkComponentPartition {m : ℕ} {L : PolygonalLink ℝ P m}
    {p₀ : P} {d : V} (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    Finpartition
      (Finset.univ :
        Finset (Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2)))) :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker fun k ↦ (linkVisit hπ k).1)
    (fun _ _ ↦ Classical.propDecidable _)

private noncomputable def linkCrossinglessCount {m : ℕ} {L : PolygonalLink ℝ P m}
    {p₀ : P} {d : V} (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) : ℕ :=
  m - (Finset.univ.image fun k ↦ (linkVisit hπ k).1).card

/-- The canonical **oriented PD-code** attached to a regular projection of an `m`-component real
polygonal link `L` along `d` from `p₀`, oriented by a basis `b`. Each component contributes either a
directed cycle through its crossing visits in parameter order or a crossing-free circle, so the
total component count equals `m`, and for `m = 1` it agrees with
`(Polygon.gaussCode ...).toOrientedPDCode`. -/
noncomputable def PolygonalLink.toOrientedPDCode {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Basis (Fin 3) ℝ V) :
    TauCeti.OrientedPDCode ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) :=
  pdCodeOfGaussCodeAndPartition (linkGaussCode L p₀ d hπ b) (linkComponentPartition hπ)
    (linkCrossinglessCount hπ)

private lemma coe_image_fst_linkVisit_eq {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    ((Finset.univ.image fun k ↦ (linkVisit hπ k).1 : Finset (Fin m)) : Set (Fin m)) =
      {i : Fin m | ∃ x ∈ (L.component i).toPolygon.boundary ℝ,
        x ∈ L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)} := by
  ext i
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    have hmem := linkVisit_mem_crossingVisits hπ k
    exact ⟨(L.component (linkVisit hπ k).1).toPolygon.boundaryParam (linkVisit hπ k).2,
      (L.component _).toPolygon.boundaryParam_mem_boundary _, hmem.2⟩
  · rintro ⟨x, hxi, hxdp⟩
    obtain ⟨t, htI, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hxi
    have hv : (i, t) ∈ L.crossingVisits p₀ d := ⟨htI, hxdp⟩
    obtain ⟨k, hk⟩ := (linkVisitOrderIso hπ).surjective ⟨toLex (i, t), ⟨_, hv, rfl⟩⟩
    exact ⟨k, congrArg (fun u : ↥(toLex '' L.crossingVisits p₀ d) ↦ (ofLex u.val).1) hk⟩

/-- The number of crossing-bearing components of `L.toOrientedPDCode p₀ d hπ b` equals the number
of components of `L` that encounter at least one double point. -/
theorem PolygonalLink.toOrientedPDCode_crossingComponentCount {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Basis (Fin 3) ℝ V) :
    (L.toOrientedPDCode p₀ d hπ b).toPDCode.crossingComponentCount =
      {i : Fin m | ∃ x ∈ (L.component i).toPolygon.boundary ℝ,
        x ∈ L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)}.ncard := by
  classical
  rw [PolygonalLink.toOrientedPDCode, pdCodeOfGaussCodeAndPartition_crossingComponentCount,
    linkComponentPartition, ← coe_image_fst_linkVisit_eq L p₀ d hπ, Set.ncard_coe_finset]
  exact card_parts_ofSetoid_ker fun k ↦ (linkVisit hπ k).1

/-- The oriented PD-code `L.toOrientedPDCode p₀ d hπ b` of an `m`-component polygonal link has
exact total component count `m`. -/
@[simp]
theorem PolygonalLink.toOrientedPDCode_componentCount {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Basis (Fin 3) ℝ V) :
    (L.toOrientedPDCode p₀ d hπ b).toPDCode.componentCount = m := by
  classical
  rw [PDCode.componentCount_eq, PolygonalLink.toOrientedPDCode_crossingComponentCount,
    ← coe_image_fst_linkVisit_eq L p₀ d hπ, Set.ncard_coe_finset]
  change (Finset.univ.image fun k ↦ (linkVisit hπ k).1).card +
      (m - (Finset.univ.image fun k ↦ (linkVisit hπ k).1).card) = m
  have hle : (Finset.univ.image fun k ↦ (linkVisit hπ k).1).card ≤ m := by
    calc
      (Finset.univ.image fun k ↦ (linkVisit hπ k).1).card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_univ _
      _ = m := Finset.card_fin m
  exact Nat.add_sub_of_le hle

/-- A `1`-component polygonal knot `K` has the same double points under any map `π` as its single
simple-polygon component `K.component 0`. -/
theorem PolygonalLink.doublePoints_polygonalKnot_eq {Q : Type*}
    (K : PolygonalKnot ℝ P) (π : P → Q) :
    K.doublePoints ℝ π = (K.component 0).toPolygon.doublePoints ℝ π := by
  ext x
  have hsupp : K.support = (K.component 0).toPolygon.boundary ℝ := by
    ext y
    simp [PolygonalLink.mem_support_iff]
  simp only [PolygonalLink.mem_doublePoints, Polygon.mem_doublePoints, hsupp]

/-- For a `1`-component polygonal knot `K`, `K.toOrientedPDCode p₀ d hπ b` agrees (together with
its crossing count) with
`(Polygon.gaussCode (K.component 0).isSimple (hπ.component_regular 0) b).toOrientedPDCode`. -/
theorem PolygonalLink.toOrientedPDCode_polygonalKnot_eq (K : PolygonalKnot ℝ P)
    (p₀ : P) (d : V) (hπ : IsRegularProjectionLink K (Polygon.projAlong ℝ p₀ d))
    (b : Basis (Fin 3) ℝ V) :
    (⟨_, K.toOrientedPDCode p₀ d hπ b⟩ : Σ k, TauCeti.OrientedPDCode k) =
      ⟨_, (Polygon.gaussCode (K.component 0).isSimple
        (hπ.component_regular 0) b).toOrientedPDCode⟩ := by
  let poly := (K.component 0).toPolygon
  let hs₀ := (K.component 0).isSimple
  let hπ₀ := hπ.component_regular 0
  have hsupp : K.support = poly.boundary ℝ := by
    ext y
    simp [poly, PolygonalLink.mem_support_iff]
  have hdp : K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) =
      poly.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) :=
    K.doublePoints_polygonalKnot_eq _
  have hm : (K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 =
      (poly.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 := by
    rw [hdp]
  have h2 : 2 * ((K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) =
      2 * ((poly.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) := by
    rw [hm]
  have hvisit_fst : ∀ k, (linkVisit hπ k).1 = 0 := fun k ↦ Subsingleton.elim _ 0
  have hvt_snd : ∀ k, (linkVisit hπ k).2 = Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k) := by
    let f : Fin (2 * ((K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2)) → ℝ :=
      fun k ↦ (linkVisit hπ k).2
    let g : Fin (2 * ((K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2)) → ℝ :=
      fun k ↦ Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)
    have hf : StrictMono f := by
      intro k₁ k₂ hk
      have hlex : (linkVisitOrderIso hπ k₁).val < (linkVisitOrderIso hπ k₂).val :=
        Subtype.coe_lt_coe.mpr ((linkVisitOrderIso hπ).strictMono hk)
      have hlex' := Prod.Lex.lt_iff.mp hlex
      rcases hlex' with hlt | ⟨_, hlt⟩
      · have h0 : (0 : Fin 1) < 0 := by
          simp [Subsingleton.elim (ofLex (linkVisitOrderIso hπ k₁).val).1 0,
            Subsingleton.elim (ofLex (linkVisitOrderIso hπ k₂).val).1 0] at hlt
        exact False.elim (lt_irrefl _ h0)
      · exact hlt
    have hg : StrictMono g :=
      (Polygon.strictMono_visitTime hs₀ hπ₀).comp (Fin.cast_strictMono h2)
    have hrange : range f = range g := by
      have hcast : Surjective (Fin.cast h2) := fun x ↦ ⟨Fin.cast h2.symm x, by simp⟩
      rw [show range g = range (Polygon.visitTime hs₀ hπ₀) from
          by rw [show g = Polygon.visitTime hs₀ hπ₀ ∘ Fin.cast h2 from rfl, range_comp,
            hcast.range_eq, image_univ],
        Polygon.range_visitTime]
      ext t
      constructor
      · rintro ⟨k, rfl⟩
        have hmem := linkVisit_mem_crossingVisits hπ k
        rw [PolygonalLink.mem_crossingVisits, hvisit_fst] at hmem
        exact Polygon.mem_crossingTimes.mpr ⟨hmem.1, hdp ▸ hmem.2⟩
      · intro ht
        obtain ⟨htI, htdp⟩ := Polygon.mem_crossingTimes.mp ht
        have hv : ((0 : Fin 1), t) ∈ K.crossingVisits p₀ d := ⟨htI, hdp.symm ▸ htdp⟩
        obtain ⟨k, hk⟩ := (linkVisitOrderIso hπ).surjective ⟨toLex ((0 : Fin 1), t), ⟨_, hv, rfl⟩⟩
        refine ⟨k, ?_⟩
        change (ofLex (linkVisitOrderIso hπ k).val).2 = t
        rw [hk, ofLex_toLex]
    exact fun k ↦ congrFun ((hf.range_inj_of_wellFoundedLT hg).1 hrange) k
  have hbp : ∀ k, evalVisit K (linkVisit hπ k) =
      poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)) := by
    intro k
    change (K.component (linkVisit hπ k).1).toPolygon.boundaryParam (linkVisit hπ k).2 = _
    rw [hvisit_fst, hvt_snd]
  have hdp_poly : ∀ k,
      K.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d)
          (poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))) =
        poly.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d)
          (poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))) := by
    intro k
    have hvtmem := Polygon.mem_crossingTimes.mp
      (Polygon.visitTime_mem_crossingTimes hs₀ hπ₀ (Fin.cast h2 k))
    have hx := hvtmem.2
    have hxk : poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)) ∈
        K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) :=
      (Set.ext_iff.mp hdp _).mpr hx
    have hmem :
        K.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d)
            (poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))) ∈
          poly.boundary ℝ :=
      (Set.ext_iff.mp hsupp _).mp (K.doublePointPartner_mem_support hxk.1)
    exact hπ₀.eq_doublePointPartner (Polygon.mem_doublePoints.mp hx).1 hmem
      (K.doublePointPartner_ne hxk)
      (K.apply_doublePointPartner (R := ℝ) (π := ⇑(Polygon.projAlong ℝ p₀ d))
        (poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))))
  have hpartner (k) :
      Fin.cast h2 ((linkGaussCode K p₀ d hπ b).partner.val k) =
        (Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k) := by
    refine (Polygon.strictMono_visitTime hs₀ hπ₀).injective (hs₀.injOn_boundaryParam
      (Polygon.mem_crossingTimes.mp (Polygon.visitTime_mem_crossingTimes hs₀ hπ₀ _)).1
      (Polygon.mem_crossingTimes.mp (Polygon.visitTime_mem_crossingTimes hs₀ hπ₀ _)).1 ?_)
    have hv₁ := linkVisit_partner hπ b k
    have hdp_eq :
        evalVisit K (ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k)).val) =
          K.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d)
            (poly.boundaryParam (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))) := by
      rw [evalVisit_linkCrossingMatching, ← hbp k]
      rfl
    rw [← hbp ((linkGaussCode K p₀ d hπ b).partner.val k), hv₁, hdp_eq, hdp_poly k,
      Polygon.boundaryParam_visitTime_partner]
  have hover (k) :
      (linkGaussCode K p₀ d hπ b).over k =
        (Polygon.gaussCode hs₀ hπ₀ b).over (Fin.cast h2 k) := by
    classical
    rw [Bool.eq_iff_iff, linkGaussCode_over, Polygon.gaussCode_over_eq_true_iff,
      linkCrossingOver, decide_eq_true_eq]
    rw [hbp k, hdp_poly k, ← Polygon.boundaryParam_visitTime_partner]
  have hsign (k) (hk : (linkGaussCode K p₀ d hπ b).over k = true) :
      (linkGaussCode K p₀ d hπ b).sign ((linkGaussCode K p₀ d hπ b).visit k) =
        (Polygon.gaussCode hs₀ hπ₀ b).sign
          ((Polygon.gaussCode hs₀ hπ₀ b).visit (Fin.cast h2 k)) := by
    have hk' : (Polygon.gaussCode hs₀ hπ₀ b).over (Fin.cast h2 k) = true := by
      rwa [← hover k]
    have hdet : b.det ![(K.component 0).toPolygon (finRotate _ (Polygon.edgeIndexAt _
          (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)))) -ᵥ
          (K.component 0).toPolygon (Polygon.edgeIndexAt _
            (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))),
        (K.component 0).toPolygon (finRotate _ (Polygon.edgeIndexAt _ (Polygon.visitTime hs₀ hπ₀
          ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k))))) -ᵥ
          (K.component 0).toPolygon (Polygon.edgeIndexAt _ (Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k)))),
        d] ≠ 0 := by
      have hvt₁ := Polygon.visitTime_mem_crossingTimes hs₀ hπ₀ (Fin.cast h2 k)
      have hvt₂ := Polygon.visitTime_mem_crossingTimes hs₀ hπ₀
        ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k))
      have hf₁ := Polygon.fract_mem_Ioo_of_mem_crossingTimes hπ₀ hvt₁
      have hf₂ := Polygon.fract_mem_Ioo_of_mem_crossingTimes hπ₀ hvt₂
      have hne : poly.edgePath ℝ (Polygon.edgeIndexAt _
            (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)))
            (Int.fract (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))) ≠
          poly.edgePath ℝ (Polygon.edgeIndexAt _ (Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k))))
            (Int.fract (Polygon.visitTime hs₀ hπ₀
              ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k)))) := by
        rw [← Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
          ← Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
          Polygon.boundaryParam_visitTime_partner]
        exact (poly.doublePointPartner_ne (Polygon.mem_crossingTimes.mp hvt₁).2).symm
      have hpr : Polygon.projAlong ℝ p₀ d (poly.edgePath ℝ (Polygon.edgeIndexAt _
            (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)))
            (Int.fract (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)))) =
          Polygon.projAlong ℝ p₀ d (poly.edgePath ℝ (Polygon.edgeIndexAt _
            (Polygon.visitTime hs₀ hπ₀
              ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k))))
            (Int.fract (Polygon.visitTime hs₀ hπ₀
              ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k))))) := by
        rw [← Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
          ← Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
          Polygon.boundaryParam_visitTime_partner]
        exact (Polygon.apply_doublePointPartner (R := ℝ) (poly := poly)
          (π := ⇑(Polygon.projAlong ℝ p₀ d)) _).symm
      have hli := hπ₀.linearIndependent_of_projAlong_eq hs₀ hf₁ hf₂ hne hpr
      exact (b.is_basis_iff_det.mp ⟨hli, hli.span_eq_top_of_card_eq_finrank
        (by simp [Module.finrank_eq_card_basis b])⟩).ne_zero
    have hsign_poly := Polygon.gaussCode_sign_visit b hs₀ hπ₀ hk'
    have hs1 := linkGaussCode_sign_visit hπ b k
    have hover_k : linkCrossingOver K p₀ d (ofLex (linkVisitOrderIso hπ k).val) = true := by
      change linkCrossingOver K p₀ d (linkVisit hπ k) = true
      rwa [← linkGaussCode_over hπ b k]
    have hu : linkEdgeVecAt K (ofLex (linkVisitOrderIso hπ k).val) =
        (K.component 0).toPolygon (finRotate _ (Polygon.edgeIndexAt _
          (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k)))) -ᵥ
          (K.component 0).toPolygon (Polygon.edgeIndexAt _
            (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k))) := by
      change linkEdgeVecAt K (linkVisit hπ k) = _
      rw [linkEdgeVecAt_zero, hvt_snd]
    have hu' : linkEdgeVecAt K (ofLex ((linkCrossingMatching hπ).val
          (linkVisitOrderIso hπ k)).val) =
        (K.component 0).toPolygon (finRotate _ (Polygon.edgeIndexAt _ (Polygon.visitTime hs₀ hπ₀
          ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k))))) -ᵥ
          (K.component 0).toPolygon (Polygon.edgeIndexAt _ (Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k)))) := by
      rw [← linkVisit_partner hπ b k, linkEdgeVecAt_zero, hvt_snd, hpartner]
    refine Units.ext ?_
    rw [hs1, linkCrossingSign_of_over b hπ _ hover_k, hu, hu', hsign_poly]
    rcases hdet.lt_or_gt with hd | hd
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.not_gt), sign_neg hd]
      rfl
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd), sign_pos hd]
      rfl
  have hgauss_eq :
      (⟨_, linkGaussCode K p₀ d hπ b⟩ : Σ k, TauCeti.BasedOrientedGaussCode k) =
        ⟨_, Polygon.gaussCode hs₀ hπ₀ b⟩ := by
    refine TauCeti.BasedOrientedGaussCode.sigma_mk_eq_of_visit_lt_visit_iff hm
      (fun k₁ k₂ ↦ ?_) hover hsign
    have hlt_iff : ∀ a b : ↥(toLex '' K.crossingVisits p₀ d),
        a < b ↔ (ofLex a.val).2 < (ofLex b.val).2 := by
      intro a b
      rw [← Subtype.coe_lt_coe, Prod.Lex.lt_iff]
      constructor
      · rintro (hlt | ⟨_, hlt⟩)
        · have h0 : (0 : Fin 1) < 0 := by
            simp [Subsingleton.elim (ofLex a.val).1 0,
              Subsingleton.elim (ofLex b.val).1 0] at hlt
          exact False.elim (lt_irrefl _ h0)
        · exact hlt
      · intro hlt
        exact Or.inr ⟨Subsingleton.elim _ _, hlt⟩
    rw [linkGaussCode_visit_lt_visit_iff, Polygon.gaussCode_visit_lt_visit_iff]
    have hmin_fst : min (ofLex (linkVisitOrderIso hπ k₁).val).2
          (ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k₁)).val).2 =
        min (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k₁))
          (Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k₁))) := by
      have hv1 : (ofLex (linkVisitOrderIso hπ k₁).val).2 =
          Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k₁) := hvt_snd k₁
      have hv2 : (ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k₁)).val).2 =
          Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k₁)) := by
        rw [← linkVisit_partner hπ b k₁]
        rw [hvt_snd, hpartner]
      rw [hv1, hv2]
    have hmin_snd : min (ofLex (linkVisitOrderIso hπ k₂).val).2
          (ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k₂)).val).2 =
        min (Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k₂))
          (Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k₂))) := by
      have hv1 : (ofLex (linkVisitOrderIso hπ k₂).val).2 =
          Polygon.visitTime hs₀ hπ₀ (Fin.cast h2 k₂) := hvt_snd k₂
      have hv2 : (ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k₂)).val).2 =
          Polygon.visitTime hs₀ hπ₀
            ((Polygon.gaussCode hs₀ hπ₀ b).partner.val (Fin.cast h2 k₂)) := by
        rw [← linkVisit_partner hπ b k₂]
        rw [hvt_snd, hpartner]
      rw [hv1, hv2]
    have hm1 : ∀ a b : ↥(toLex '' K.crossingVisits p₀ d),
        (ofLex (min a b).val).2 = min (ofLex a.val).2 (ofLex b.val).2 := fun a b ↦ by
      rcases le_total a b with h | h
      · have hle : (ofLex a.val).2 ≤ (ofLex b.val).2 := by
          rcases lt_or_eq_of_le h with hlt | rfl
          · exact ((hlt_iff a b).mp hlt).le
          · exact le_rfl
        rw [min_eq_left h, min_eq_left hle]
      · have hle : (ofLex b.val).2 ≤ (ofLex a.val).2 := by
          rcases lt_or_eq_of_le h with hlt | rfl
          · exact ((hlt_iff b a).mp hlt).le
          · exact le_rfl
        rw [min_eq_right h, min_eq_right hle]
    rw [hlt_iff, hm1, hm1, hmin_fst, hmin_snd]
  have hpd_self :
      K.toOrientedPDCode p₀ d hπ b = (linkGaussCode K p₀ d hπ b).toOrientedPDCode := by
    classical
    have hpart_top : linkComponentPartition hπ = ⊤ := by
      refine le_antisymm le_top fun B hB ↦ ?_
      have hBne : B ≠ ⊥ := (⊤ : Finpartition _).ne_bot hB
      obtain ⟨x, -⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
      have hBx : B ⊆ (linkComponentPartition hπ).part x := fun y _ ↦ by
        rw [linkComponentPartition, Finpartition.mem_part_ofSetoid_iff_rel]
        exact Subsingleton.elim _ _
      exact ⟨(linkComponentPartition hπ).part x,
        (linkComponentPartition hπ).part_mem.mpr (Finset.mem_univ x), hBx⟩
    have hc0 : linkCrossinglessCount hπ =
        if (K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 = 0 then 1 else 0 := by
      simp only [linkCrossinglessCount]
      by_cases hn : (K.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 = 0
      · have himg : Finset.univ.image (fun k ↦ (linkVisit hπ k).1) = ∅ := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_exists]
          rintro ⟨k, hk⟩ _
          rw [hn, mul_zero] at hk
          exact Nat.not_lt_zero k hk
        rw [himg, Finset.card_empty]
        simp [hn]
      · have himg : Finset.univ.image (fun k ↦ (linkVisit hπ k).1) = Finset.univ := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨⟨0, by omega⟩, Subsingleton.elim _ i⟩
        rw [himg, Finset.card_fin, Nat.sub_self]
        simp [hn]
    apply TauCeti.OrientedPDCode.ext
    · apply TauCeti.PDCode.ext
      · rfl
      · refine Subtype.ext (Equiv.ext fun h ↦ ?_)
        change (TauCeti.PerfectMatching.congr (TauCeti.visitHalfEdgeEquiv _)
            (linkTraversalEdgePair (linkComponentPartition hπ))).val h =
          (linkGaussCode K p₀ d hπ b).toOrientedPDCode.edgePair.val h
        obtain ⟨⟨i, outgoing⟩, rfl⟩ := (TauCeti.visitHalfEdgeEquiv _).surjective h
        rw [TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
          TauCeti.BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
          linkTraversalEdgePair, TauCeti.PerfectMatching.ofInvolutive_apply]
        cases outgoing <;> simp [linkTraversalEdge, hpart_top]
      · simpa only [PolygonalLink.toOrientedPDCode, pdCodeOfGaussCodeAndPartition,
          TauCeti.BasedOrientedGaussCode.toOrientedPDCode_crossinglessComponentCount] using hc0
      · funext c
        exact (TauCeti.BasedOrientedGaussCode.toOrientedPDCode_overPair _ c).symm
    · funext h
      obtain ⟨⟨i, outgoing⟩, rfl⟩ := (TauCeti.visitHalfEdgeEquiv _).surjective h
      dsimp only [PolygonalLink.toOrientedPDCode, pdCodeOfGaussCodeAndPartition]
      rw [Equiv.symm_apply_apply]
      exact
        (TauCeti.BasedOrientedGaussCode.toOrientedPDCode_orientation_halfEdge _ i outgoing).symm
    · simp only [PolygonalLink.toOrientedPDCode, pdCodeOfGaussCodeAndPartition,
        TauCeti.BasedOrientedGaussCode.toOrientedPDCode_crossinglessComponents, hc0]
      split_ifs <;> simp
  have hsigma : ∀ {a b : ℕ} {G₁ : TauCeti.BasedOrientedGaussCode a}
      {G₂ : TauCeti.BasedOrientedGaussCode b},
      (⟨a, G₁⟩ : Σ k, TauCeti.BasedOrientedGaussCode k) = ⟨b, G₂⟩ →
        (⟨a, G₁.toOrientedPDCode⟩ : Σ k, TauCeti.OrientedPDCode k) =
          ⟨b, G₂.toOrientedPDCode⟩ := by
    intro a b G₁ G₂ h
    cases h
    rfl
  rw [hpd_self]
  exact hsigma hgauss_eq

private lemma crossingRotation_toOrientedPDCode {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Basis (Fin 3) ℝ V)
    (k : Fin (2 * ((L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2))) (out : Bool) :
    let n := (L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2
    let G := linkGaussCode L p₀ d hπ b
    (L.toOrientedPDCode p₀ d hπ b).toPDCode.crossingRotation (visitHalfEdgeEquiv n (k, out)) =
      visitHalfEdgeEquiv n (G.partner.val k,
        if @decide (0 < b.det ![linkEdgeVecAt L (linkVisit hπ k),
            linkEdgeVecAt L (linkVisit hπ (G.partner.val k)), d]) (Classical.propDecidable _)
        then out else !out) := by
  intro n G; set k' := G.partner.val k
  obtain ⟨x, hx⟩ := G.toOrientedPDCode.halfEdge.surjective (visitHalfEdgeEquiv n (k, out))
  obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
  have hhalf : (L.toOrientedPDCode p₀ d hπ b).toPDCode.halfEdge
      (PDCode.crossingSlotEquiv n (c, slot)) = visitHalfEdgeEquiv n (k, out) := hx
  rw [← hhalf, PDCode.crossingRotation_crossing, PDCode.crossing_apply]
  change G.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, slot + 1)) = _
  rw [BasedOrientedGaussCode.toOrientedPDCode_crossing]
  have ⟨hk, hout⟩ := Prod.mk.inj ((visitHalfEdgeEquiv n).injective
    ((BasedOrientedGaussCode.toOrientedPDCode_crossing G c slot).symm.trans hx))
  have hc : G.visit k = c := hk ▸ G.visit_crossingVisit c slot
  have hpart : G.crossingVisit c (slot + 1) = k' := by
    change G.crossingVisit c (slot + 1) = G.partner.val k; rw [← hk]
    apply G.visitDataEquiv.injective
    simp only [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visit_partner,
      BasedOrientedGaussCode.over_partner, BasedOrientedGaussCode.visit_crossingVisit,
      BasedOrientedGaussCode.over_crossingVisit]; fin_cases slot <;> simp
  have hdet_ne : b.det ![linkEdgeVecAt L (linkVisit hπ k), linkEdgeVecAt L (linkVisit hπ k'), d] ≠
      0 := by
    have hfr (j) : Int.fract (linkVisit hπ j).2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨(Int.fract_nonneg _).lt_of_ne' fun h0 ↦ hπ.apply_notMem_doublePoints (linkVisit hπ j).1 _ <|
        (by rw [Polygon.boundaryParam_eq_edgePath_edgeIndexAt, h0, Polygon.edgePath,
            AffineMap.lineMap_apply_zero] :
          (L.component (linkVisit hπ j).1).toPolygon.boundaryParam (linkVisit hπ j).2 = _) ▸
          (linkVisit_mem_crossingVisits hπ j).2, Int.fract_lt_one _⟩
    have hev : evalVisit L (linkVisit hπ k') =
        L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d) (evalVisit L (linkVisit hπ k)) := by
      rw [linkVisit_partner hπ b k, evalVisit_linkCrossingMatching hπ]; rfl
    have hli := hπ.linearIndependent_of_projAlong_eq (i := (linkVisit hπ k).1)
      (j := (linkVisit hπ k').1) (e₁ := Polygon.edgeIndexAt _ (linkVisit hπ k).2)
      (e₂ := Polygon.edgeIndexAt _ (linkVisit hπ k').2) (hfr k) (hfr k')
      (by rw [← Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
            ← Polygon.boundaryParam_eq_edgePath_edgeIndexAt]; change evalVisit L _ ≠ evalVisit L _
          rw [hev]; exact (L.doublePointPartner_ne (linkVisit_mem_crossingVisits hπ k).2).symm)
      (by rw [← Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
            ← Polygon.boundaryParam_eq_edgePath_edgeIndexAt]
          change Polygon.projAlong ℝ p₀ d (evalVisit L _) = Polygon.projAlong ℝ p₀ d (evalVisit L _)
          rw [hev, L.apply_doublePointPartner (R := ℝ) (π := ⇑(Polygon.projAlong ℝ p₀ d))])
    exact (b.is_basis_iff_det.mp ⟨hli, hli.span_eq_top_of_card_eq_finrank
      (by simp [Module.finrank_eq_card_basis b])⟩).ne_zero
  have hsign_iff : (G.sign c = 1 ↔ G.over k = true) ↔
      0 < b.det ![linkEdgeVecAt L (linkVisit hπ k), linkEdgeVecAt L (linkVisit hπ k'), d] := by
    have hswap : b.det ![linkEdgeVecAt L (linkVisit hπ k'), linkEdgeVecAt L (linkVisit hπ k), d] =
        -b.det ![linkEdgeVecAt L (linkVisit hπ k), linkEdgeVecAt L (linkVisit hπ k'), d] := by
      simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    have hwk : ofLex ((linkCrossingMatching hπ).val (linkVisitOrderIso hπ k)).val =
        linkVisit hπ k' := (linkVisit_partner hπ b k).symm
    rw [show G.sign c = linkCrossingSign L p₀ d b hπ (linkVisitOrderIso hπ k) from
      hc ▸ linkGaussCode_sign_visit hπ b k]; dsimp only [linkCrossingSign]; rw [hwk]
    change ((if linkCrossingOver L p₀ d (linkVisit hπ k) = true then
      if 0 < b.det ![linkEdgeVecAt L (linkVisit hπ k), linkEdgeVecAt L (linkVisit hπ k'), d]
      then 1 else -1 else if 0 < b.det ![linkEdgeVecAt L (linkVisit hπ k'),
        linkEdgeVecAt L (linkVisit hπ k), d] then 1 else -1) = 1 ↔ _) ↔ _
    rw [← linkGaussCode_over hπ b k]
    cases G.over k <;> simp only [Bool.false_eq_true, ↓reduceIte, iff_false, iff_true]
    · simp only [hswap, neg_pos]; split_ifs with hneg
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm hneg)⟩
      · exact ⟨fun _ ↦ hdet_ne.lt_or_gt.resolve_left hneg, fun _ ↦ by decide⟩
    · split_ifs with hpos
      · exact ⟨fun _ ↦ hpos, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hpos⟩
  congr 1; refine Prod.ext hpart ?_
  rw [← hout, BasedOrientedGaussCode.crossingOutgoing_def,
    BasedOrientedGaussCode.crossingOutgoing_def]
  have hover_slot : G.over k = decide (slot = 0 ∨ slot = 2) := hk ▸ G.over_crossingVisit c slot
  classical
  by_cases hdet :
      0 < b.det ![linkEdgeVecAt L (linkVisit hπ k), linkEdgeVecAt L (linkVisit hπ k'), d]
  · have hiff := hsign_iff.mpr hdet; simp only [decide_eq_true hdet, ↓reduceIte]
    rcases eq_or_ne (G.sign c) 1 with hs | hs <;> fin_cases slot <;> dsimp only at * <;> simp_all
  · have hiff : ¬ (G.sign c = 1 ↔ G.over k = true) := fun h ↦ hdet (hsign_iff.mp h)
    simp only [decide_eq_false hdet, Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_ne (G.sign c) 1 with hs | hs <;> fin_cases slot <;> dsimp only at * <;> simp_all

/-- Characterization of the crossing rotation and edge-pairing permutations of
`L.toOrientedPDCode p₀ d hπ b` in terms of the lexicographic order isomorphism on
`L.crossingVisits p₀ d`, independent of over/under crossing choices. -/
theorem PolygonalLink.exists_orderIso_toOrientedPDCode_perm {m : ℕ}
    (L : PolygonalLink ℝ P m) (p₀ : P) (d : V)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V) :
    let n := (L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2
    ∃ (e : Fin (2 * n) ≃o ↥(toLex '' L.crossingVisits p₀ d))
      (partner : Equiv.Perm (Fin (2 * n))),
      (∀ k, (L.component (ofLex (e (partner k)).val).1).toPolygon.boundaryParam
          (ofLex (e (partner k)).val).2 =
        L.doublePointPartner ℝ (Polygon.projAlong ℝ p₀ d)
          ((L.component (ofLex (e k).val).1).toPolygon.boundaryParam (ofLex (e k).val).2)) ∧
      (∀ k out, (L.toOrientedPDCode p₀ d hπ b).toPDCode.crossingRotation
          (visitHalfEdgeEquiv n (k, out)) =
        visitHalfEdgeEquiv n (partner k,
          let v := ofLex (e k).val
          let v' := ofLex (e (partner k)).val
          let u := (L.component v.1).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v.2)) -ᵥ
            (L.component v.1).toPolygon (Polygon.edgeIndexAt _ v.2)
          let u' := (L.component v'.1).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v'.2)) -ᵥ
            (L.component v'.1).toPolygon (Polygon.edgeIndexAt _ v'.2)
          if @decide (0 < b.det ![u, u', d]) (Classical.propDecidable _) then out else !out)) ∧
      (∀ k out, (L.toOrientedPDCode p₀ d hπ b).toPDCode.edgePair.val
          (visitHalfEdgeEquiv n (k, out)) =
        let fp := (@Finpartition.ofSetoid _ _ _ (Setoid.ker fun j ↦ (ofLex (e j).val).1)
          (Classical.decRel _)).formPerm
        visitHalfEdgeEquiv n (if out then (fp k, false) else (fp.symm k, true))) := by
  intro n
  refine ⟨linkVisitOrderIso hπ, (linkGaussCode L p₀ d hπ b).partner.val,
    fun k ↦ by
      change evalVisit L (linkVisit hπ _) = _
      rw [linkVisit_partner hπ b k, evalVisit_linkCrossingMatching hπ]; rfl,
    fun k out ↦ crossingRotation_toOrientedPDCode L p₀ d hπ b k out,
    fun k out ↦ ?_⟩
  change (PerfectMatching.congr (visitHalfEdgeEquiv n)
      (linkTraversalEdgePair (linkComponentPartition hπ))).val (visitHalfEdgeEquiv n (k, out)) = _
  simp only [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, linkTraversalEdgePair,
    PerfectMatching.ofInvolutive_apply, linkTraversalEdge]
  have hpart : linkComponentPartition hπ =
      @Finpartition.ofSetoid _ _ _
        (Setoid.ker fun j ↦ (ofLex (linkVisitOrderIso hπ j).val).1) (Classical.decRel _) := by
    dsimp only [linkComponentPartition]; congr 1
  rw [hpart]

end LinkDiagramCode

end KnotTheory
