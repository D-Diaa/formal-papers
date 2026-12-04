/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.KnotTheory.Reidemeister.LinkPLIsotopy
public import PaperLib.KnotTheory.Reidemeister.PolygonalSubdivision
public import PaperLib.Order.Interval.Subdivision

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented Boundary Subdivision and Common Refinement for Polygonal Links

Edge subdivision helpers and common-refinement `Δ`-equivalence for polygonal links in real normed
affine spaces of dimension at least `2`: inserting breakpoints along polygon edges preserves
`MapsBoundaryOriented id`, and any componentwise oriented boundary identity
`MapsBoundaryOriented id` yields a component-preserving `DeltaEquiv`.

## Main definitions

* `PaperLib.KnotTheory.SimplePolygon.subdivideEdges`: refines every edge of a simple polygon along
  prescribed strict interval subdivisions of `[0, 1]`.

## Main results

* `PaperLib.KnotTheory.SimplePolygon.boundary_subdivideEdges`,
  `PaperLib.KnotTheory.SimplePolygon.mapsBoundaryOriented_subdivideEdges`,
  `PaperLib.KnotTheory.SimplePolygon.edgePath_subdivideEdges_mem`: boundary, oriented-boundary, and
  subsegment-parametrization properties of `SimplePolygon.subdivideEdges`.
* `PaperLib.KnotTheory.DeltaEquiv.of_mapsBoundaryOriented_id`: if `id` maps the oriented boundary
  of each component of `K` onto that of `J`, then `DeltaEquiv K J`.

## References

* K. Reidemeister, *Elementare Begründung der Knotentheorie*, Abh. Math. Sem. Univ. Hamburg 5
  (1927), 24–32.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Springer GTM 57 (1977), Chapter I.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer (1997), Chapter 1.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Chapter 1.
-/

public section

open Set Function Filter Topology Metric Module TauCeti KnotTheory
open scoped unitInterval

namespace PaperLib.KnotTheory

private lemma polygon_ext {P : Type*} {n : ℕ} {a b : Polygon P n}
    (h : ∀ i, a.vertices i = b.vertices i) : a = b := by
  cases a; cases b; congr 1; funext i; exact h i
private lemma simplePolygon_ext {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {p q : SimplePolygon ℝ P} (hn : p.numVertices = q.numVertices)
    (hv : ∀ i : Fin p.numVertices,
      p.toPolygon.vertices i = q.toPolygon.vertices (Fin.cast hn i)) : p = q := by
  cases p; cases q; dsimp only at hn hv; subst hn; congr 1; exact polygon_ext hv

section SubdivisionHelpers

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma finRotate_eq_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n) :
    finRotate n k = ⟨(k : ℕ) + 1, hk⟩ := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · rw [finRotate_apply]; exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])
private lemma finRotate_eq_zero {n : ℕ} [NeZero n] (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    finRotate n k = 0 := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [finRotate_apply]; apply Fin.ext
    rcases eq_or_ne m 0 with rfl | hm
    · exact congrArg Fin.val (Fin.eq_zero _)
    · simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 1), hk]
private lemma lineMap_sub_sub_eq {a b : P} {s₀ s₁ u : ℝ} :
    AffineMap.lineMap (AffineMap.lineMap a b s₀) (AffineMap.lineMap a b s₁) u =
      AffineMap.lineMap a b (AffineMap.lineMap s₀ s₁ u) := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ a, AffineMap.lineMap_vsub_left]
  rw [← vsub_add_vsub_cancel (AffineMap.lineMap (AffineMap.lineMap a b s₀) _ u)
      (AffineMap.lineMap a b s₀) a,
    AffineMap.lineMap_vsub_left, AffineMap.lineMap_vsub_left,
    ← vsub_sub_vsub_cancel_right (AffineMap.lineMap a b s₁) (AffineMap.lineMap a b s₀) a,
    AffineMap.lineMap_vsub_left, AffineMap.lineMap_vsub_left, AffineMap.lineMap_apply_module']
  module
private lemma edgePath_insertVertex_lt {n : ℕ} (poly : Polygon P n) (idx : Fin n) (c : P)
    {j : ℕ} (hj : j < (idx : ℕ)) (u : ℝ) :
    (poly.insertVertex idx c).edgePath ℝ ⟨j, by omega⟩ u =
      poly.edgePath ℝ ⟨j, by omega⟩ u := by
  change AffineMap.lineMap ((poly.insertVertex idx c).vertices ⟨j, by omega⟩)
      ((poly.insertVertex idx c).vertices (finRotate (n + 1) ⟨j, by omega⟩)) u =
    AffineMap.lineMap (poly.vertices ⟨j, by omega⟩) (poly.vertices (finRotate n ⟨j, by omega⟩)) u
  rw [Polygon.insertVertex_apply, finRotate_eq_succ ⟨j, by omega⟩ (by change j + 1 < n + 1; omega),
    finRotate_eq_succ ⟨j, by omega⟩ (by change j + 1 < n; omega), Polygon.insertVertex_apply]
  dsimp only [Fin.val_mk]
  split_ifs <;> first | omega | rfl
private lemma edgePath_insertVertex_gt {n : ℕ} (poly : Polygon P n) (idx : Fin n) (c : P)
    {j : ℕ} (hj_gt : (idx : ℕ) < j) (hj_lt : j < n) (u : ℝ) :
    (poly.insertVertex idx c).edgePath ℝ ⟨j + 1, by omega⟩ u =
      poly.edgePath ℝ ⟨j, hj_lt⟩ u := by
  have : NeZero n := ⟨by omega⟩
  change AffineMap.lineMap ((poly.insertVertex idx c).vertices ⟨j + 1, by omega⟩)
      ((poly.insertVertex idx c).vertices (finRotate (n + 1) ⟨j + 1, by omega⟩)) u =
    AffineMap.lineMap (poly.vertices ⟨j, hj_lt⟩) (poly.vertices (finRotate n ⟨j, hj_lt⟩)) u
  have hv1 : (poly.insertVertex idx c).vertices ⟨j + 1, by omega⟩ =
      poly.vertices ⟨j, hj_lt⟩ := by
    rw [Polygon.insertVertex_apply]; dsimp only [Fin.val_mk]; split_ifs <;> first | omega | rfl
  have hv2 : (poly.insertVertex idx c).vertices (finRotate (n + 1) ⟨j + 1, by omega⟩) =
      poly.vertices (finRotate n ⟨j, hj_lt⟩) := by
    by_cases hlast : j + 1 = n
    · rw [finRotate_eq_zero (n := n + 1) ⟨j + 1, by omega⟩ (by change (j + 1) + 1 = n + 1; omega),
        finRotate_eq_zero (n := n) ⟨j, hj_lt⟩ hlast, Polygon.insertVertex_apply]
      dsimp only [Fin.val_zero]; split_ifs <;> first | omega | rfl
    · rw [finRotate_eq_succ (n := n + 1) ⟨j + 1, by omega⟩ (by change (j + 1) + 1 < n + 1; omega),
        finRotate_eq_succ (n := n) ⟨j, hj_lt⟩ (by change j + 1 < n; omega),
        Polygon.insertVertex_apply]
      dsimp only [Fin.val_mk]; split_ifs <;> first | omega | rfl
  rw [hv1, hv2]
private lemma edgePath_insertVertex_left {n : ℕ} (poly : Polygon P n) (idx : Fin n) (s u : ℝ) :
    (poly.insertVertex idx (poly.edgePath ℝ idx s)).edgePath ℝ idx.castSucc u =
      poly.edgePath ℝ idx (s * u) := by
  change AffineMap.lineMap
      ((poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices idx.castSucc)
      ((poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices
        (finRotate (n + 1) idx.castSucc)) u =
    poly.edgePath ℝ idx (s * u)
  have hv1 : (poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices idx.castSucc =
      poly.vertices idx := by
    rw [Polygon.insertVertex_apply]; simp only [Fin.val_castSucc]; split_ifs <;> first | omega | rfl
  have hv2 : (poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices
      (finRotate (n + 1) idx.castSucc) = poly.edgePath ℝ idx s := by
    rw [finRotate_eq_succ idx.castSucc (by change (idx : ℕ) + 1 < n + 1; omega),
      Polygon.insertVertex_apply]
    simp only [Fin.val_castSucc]; split_ifs <;> first | omega | rfl
  rw [hv1, hv2]
  change AffineMap.lineMap (poly.vertices idx)
      (AffineMap.lineMap (poly.vertices idx) (poly.vertices (finRotate n idx)) s) u =
    AffineMap.lineMap (poly.vertices idx) (poly.vertices (finRotate n idx)) (s * u)
  have h := lineMap_sub_sub_eq (a := poly.vertices idx) (b := poly.vertices (finRotate n idx))
    (s₀ := 0) (s₁ := s) (u := u)
  rw [AffineMap.lineMap_apply_zero] at h
  rw [h, AffineMap.lineMap_apply_module', smul_eq_mul, sub_zero, add_zero, mul_comm]
private lemma edgePath_insertVertex_right {n : ℕ} (poly : Polygon P n) (idx : Fin n) (s u : ℝ) :
    (poly.insertVertex idx (poly.edgePath ℝ idx s)).edgePath ℝ idx.succ u =
      poly.edgePath ℝ idx (AffineMap.lineMap s 1 u) := by
  have : NeZero n := ⟨idx.pos.ne'⟩
  change AffineMap.lineMap
      ((poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices idx.succ)
      ((poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices
        (finRotate (n + 1) idx.succ)) u =
    poly.edgePath ℝ idx (AffineMap.lineMap s 1 u)
  have hv1 : (poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices idx.succ =
      poly.edgePath ℝ idx s := by
    rw [Polygon.insertVertex_apply]; simp only [Fin.val_succ]; split_ifs <;> first | omega | rfl
  have hv2 : (poly.insertVertex idx (poly.edgePath ℝ idx s)).vertices
      (finRotate (n + 1) idx.succ) = poly.vertices (finRotate n idx) := by
    by_cases hlast : (idx : ℕ) + 1 = n
    · rw [finRotate_eq_zero (n := n + 1) idx.succ (by change ((idx : ℕ) + 1) + 1 = n + 1; omega),
        finRotate_eq_zero idx hlast, Polygon.insertVertex_apply]
      simp only [Fin.val_zero]; split_ifs <;> first | omega | rfl
    · rw [finRotate_eq_succ (n := n + 1) idx.succ (by change ((idx : ℕ) + 1) + 1 < n + 1; omega),
        finRotate_eq_succ idx (by omega), Polygon.insertVertex_apply]
      simp only [Fin.val_succ]; split_ifs <;> first | omega | rfl
  rw [hv1, hv2]
  change AffineMap.lineMap
      (AffineMap.lineMap (poly.vertices idx) (poly.vertices (finRotate n idx)) s)
      (poly.vertices (finRotate n idx)) u =
    AffineMap.lineMap (poly.vertices idx) (poly.vertices (finRotate n idx))
      (AffineMap.lineMap s 1 u)
  have h := lineMap_sub_sub_eq (a := poly.vertices idx) (b := poly.vertices (finRotate n idx))
    (s₀ := s) (s₁ := 1) (u := u)
  rwa [AffineMap.lineMap_apply_one] at h
private lemma boundary_insertVertex_edgePath {n : ℕ} (poly : Polygon P n) (idx : Fin n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (poly.insertVertex idx (poly.edgePath ℝ idx s)).boundary ℝ = poly.boundary ℝ := by
  ext x; rw [Polygon.mem_boundary_iff, Polygon.mem_boundary_iff]; constructor
  · rintro ⟨j, u, hu, rfl⟩
    by_cases hj_lt : (j : ℕ) < (idx : ℕ)
    · exact ⟨⟨j, by omega⟩, u, hu, (edgePath_insertVertex_lt poly idx _ hj_lt u).symm⟩
    · by_cases hj_eq : (j : ℕ) = (idx : ℕ)
      · refine ⟨idx, s * u, ⟨mul_nonneg hs.1 hu.1, (mul_le_of_le_one_right hs.1 hu.2).trans hs.2⟩,
          ?_⟩
        rw [show j = idx.castSucc from Fin.ext hj_eq, edgePath_insertVertex_left]
      · by_cases hj_succ : (j : ℕ) = (idx : ℕ) + 1
        · refine ⟨idx, AffineMap.lineMap s 1 u, ?_, ?_⟩
          · rw [AffineMap.lineMap_apply_module', smul_eq_mul]
            exact ⟨by nlinarith [hs.1, hu.1, hu.2], by nlinarith [hs.2, hu.1, hu.2]⟩
          · rw [show j = idx.succ from Fin.ext hj_succ, edgePath_insertVertex_right]
        · have hj_gt : (idx : ℕ) < (j : ℕ) - 1 := by omega
          have hj_lt_n : (j : ℕ) - 1 < n := by omega
          refine ⟨⟨(j : ℕ) - 1, hj_lt_n⟩, u, hu, ?_⟩
          have hj_eq' : j = ⟨((j : ℕ) - 1) + 1, by have := j.isLt; omega⟩ :=
            Fin.ext (show (j : ℕ) = ((j : ℕ) - 1) + 1 by omega)
          conv_rhs => rw [hj_eq']
          exact (edgePath_insertVertex_gt poly idx (poly.edgePath ℝ idx s) hj_gt hj_lt_n u).symm
  · rintro ⟨j, u, hu, rfl⟩
    rcases lt_trichotomy (j : ℕ) (idx : ℕ) with hj_lt | hj_eq | hj_gt
    · exact ⟨⟨j, by omega⟩, u, hu, edgePath_insertVertex_lt poly idx _ hj_lt u⟩
    · rw [show j = idx from Fin.ext hj_eq]
      by_cases hu_s : u ≤ s
      · by_cases hs0 : s = 0
        · subst hs0; rw [le_antisymm hu_s hu.1]
          exact ⟨idx.castSucc, 0, ⟨le_rfl, zero_le_one⟩,
            by rw [edgePath_insertVertex_left, mul_zero]⟩
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          exact ⟨idx.castSucc, u / s,
            ⟨div_nonneg hu.1 hs_pos.le, (div_le_one hs_pos).mpr hu_s⟩,
            by rw [edgePath_insertVertex_left, mul_div_cancel₀ u hs_pos.ne']⟩
      · have hs1 : 0 < 1 - s := by linarith [hu.2, lt_of_not_ge hu_s]
        refine ⟨idx.succ, (u - s) / (1 - s),
          ⟨div_nonneg (by linarith [lt_of_not_ge hu_s]) hs1.le,
           (div_le_one hs1).mpr (by linarith [hu.2])⟩, ?_⟩
        rw [edgePath_insertVertex_right]
        congr 1; rw [AffineMap.lineMap_apply_module', smul_eq_mul]; field_simp [hs1.ne']; ring
    · exact ⟨⟨(j : ℕ) + 1, by omega⟩, u, hu, edgePath_insertVertex_gt poly idx _ hj_gt j.isLt u⟩
private noncomputable def subShift (idx s t : ℝ) : ℝ :=
  if t ≤ idx then t
  else if t ≤ idx + s then idx + (t - idx) / s
  else if t ≤ idx + 1 then idx + 1 + (t - idx - s) / (1 - s)
  else t + 1
private lemma subShift_le {idx s t : ℝ} (ht : t ≤ idx) : subShift idx s t = t := by
  simp [subShift, ht]
private lemma subShift_mem₁ {idx s t : ℝ} (ht1 : idx ≤ t) (ht2 : t ≤ idx + s) :
    subShift idx s t = idx + (t - idx) / s := by
  rcases eq_or_lt_of_le ht1 with rfl | _
  · simp [subShift]
  · simp only [subShift]; split_ifs <;> linarith
private lemma subShift_mem₂ {idx s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht1 : idx + s ≤ t) (ht2 : t ≤ idx + 1) :
    subShift idx s t = idx + 1 + (t - idx - s) / (1 - s) := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  rcases eq_or_lt_of_le ht1 with rfl | _
  · rw [subShift_mem₁ (by linarith) le_rfl]; field_simp [hs0.ne', hs1.ne']; ring
  · simp only [subShift]; split_ifs <;> linarith
private lemma subShift_ge {idx s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : idx + 1 ≤ t) :
    subShift idx s t = t + 1 := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  rcases eq_or_lt_of_le ht with rfl | _
  · rw [subShift_mem₂ hs (by linarith [hs.2]) le_rfl]; field_simp [hs1.ne']; ring
  · simp only [subShift]; split_ifs <;> linarith [hs.2]
private lemma subShift_continuous {idx s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Continuous (subShift idx s) := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hc1 : Continuous (fun t : ℝ ↦ idx + (t - idx) / s) :=
    continuous_const.add ((continuous_id.sub continuous_const).div_const s)
  have hc2 : Continuous (fun t : ℝ ↦ idx + 1 + (t - idx - s) / (1 - s)) :=
    continuous_const.add (((continuous_id.sub continuous_const).sub continuous_const).div_const _)
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const fun t ht ↦ ?_
  · refine Continuous.if_le hc1 ?_ continuous_id continuous_const fun t ht ↦ ?_
    · refine Continuous.if_le hc2 (continuous_id.add continuous_const)
        continuous_id continuous_const fun t ht ↦ ?_
      rw [ht]; field_simp [hs1.ne']; ring
    · rw [ht]; split_ifs
      · field_simp [hs0.ne', hs1.ne']; ring
      · linarith [hs.2]
  · rw [ht]; split_ifs with h1 h2
    · simp
    · exact absurd (by linarith [hs0] : idx ≤ idx + s) h1
    · exact absurd (by linarith [hs0] : idx ≤ idx + s) h1
private lemma subShift_strictMono {idx s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    StrictMono (subShift idx s) := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hb : ∀ t, (idx < t → idx < subShift idx s t) ∧
      (t ≤ idx + s → subShift idx s t ≤ idx + 1) ∧
      (idx + s < t → idx + 1 < subShift idx s t) ∧
      (t ≤ idx + 1 → subShift idx s t ≤ idx + 2) ∧
      (idx + 1 < t → idx + 2 < subShift idx s t) := fun t ↦ by
    by_cases h1 : t ≤ idx + s
    · by_cases h0 : t ≤ idx
      · rw [subShift_le h0]; refine ⟨fun h ↦ h, fun _ ↦ by linarith,
          fun h ↦ absurd h (not_lt.mpr (by linarith)), fun _ ↦ by linarith,
          fun h ↦ absurd h (not_lt.mpr (by linarith))⟩
      · rw [subShift_mem₁ (le_of_not_ge h0) h1]
        have hq : (t - idx) / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
        exact ⟨fun _ ↦ by linarith [div_pos (by linarith [not_le.mp h0] : 0 < t - idx) hs0],
          fun _ ↦ by linarith, fun h ↦ absurd h (not_lt.mpr h1),
          fun _ ↦ by linarith, fun h ↦ absurd h (not_lt.mpr (by linarith [hs.2]))⟩
    · by_cases h2 : t ≤ idx + 1
      · rw [subShift_mem₂ hs (le_of_not_ge h1) h2]
        have hq1 : 0 < (t - idx - s) / (1 - s) := div_pos (by linarith [not_le.mp h1]) hs1
        have hq2 : (t - idx - s) / (1 - s) ≤ 1 := (div_le_one hs1).mpr (by linarith)
        exact ⟨fun _ ↦ by linarith, fun h ↦ absurd h h1, fun _ ↦ by linarith,
          fun _ ↦ by linarith, fun h ↦ absurd h (not_lt.mpr h2)⟩
      · rw [subShift_ge hs (le_of_not_ge h2)]
        exact ⟨fun _ ↦ by linarith [not_le.mp h2], fun h ↦ absurd h h1,
          fun _ ↦ by linarith [not_le.mp h2], fun h ↦ absurd h h2,
          fun _ ↦ by linarith [not_le.mp h2]⟩
  intro a b hab
  rcases le_or_gt a idx with ha1 | ha1
  · by_cases hb1 : b ≤ idx
    · rw [subShift_le ha1, subShift_le hb1]; exact hab
    · exact (subShift_le ha1 ▸ ha1).trans_lt ((hb b).1 (lt_of_not_ge hb1))
  · rcases le_or_gt a (idx + s) with ha2 | ha2
    · by_cases hb2 : b ≤ idx + s
      · rw [subShift_mem₁ ha1.le ha2, subShift_mem₁ (hab.le.trans' ha1.le) hb2]
        linarith [div_lt_div_of_pos_right (by linarith : a - idx < b - idx) hs0]
      · exact ((hb a).2.1 ha2).trans_lt ((hb b).2.2.1 (lt_of_not_ge hb2))
    · rcases le_or_gt a (idx + 1) with ha3 | ha3
      · by_cases hb3 : b ≤ idx + 1
        · rw [subShift_mem₂ hs ha2.le ha3, subShift_mem₂ hs (hab.le.trans' ha2.le) hb3]
          linarith [div_lt_div_of_pos_right (by linarith : a - idx - s < b - idx - s) hs1]
        · exact ((hb a).2.2.2.1 ha3).trans_lt ((hb b).2.2.2.2 (lt_of_not_ge hb3))
      · rw [subShift_ge hs ha3.le, subShift_ge hs (ha3.le.trans hab.le)]; linarith
private noncomputable def subReparam (n idx : ℕ) (s t : ℝ) : ℝ :=
  let k : ℤ := ⌊t / (n : ℝ)⌋
  ((n + 1 : ℝ) * (k : ℝ)) + subShift (idx : ℝ) s (t - (n : ℝ) * (k : ℝ))
private lemma zmod_finEquiv_symm_nat' (n j : ℕ) [NeZero n] (hj : j < n) :
    (ZMod.finEquiv n).symm (j : ZMod n) = ⟨j, hj⟩ := by
  rcases n with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.ext (ZMod.val_natCast_of_lt hj)
private lemma polygon_boundaryParam_add_nat_mul' {n : ℕ} [NeZero n]
    (poly : Polygon P n) (m : ℤ) (s : ℝ) :
    poly.boundaryParam (s + (m : ℝ) * (n : ℝ)) = poly.boundaryParam s := by
  have h1 : ∀ u : ℝ, poly.boundaryParam (u + (n : ℝ)) = poly.boundaryParam u := fun u ↦ by
    let k : ℤ := ⌊u⌋
    have hu : u ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
    have hun : u + (n : ℝ) ∈ Icc ((k + n : ℤ) : ℝ) (((k + n : ℤ) : ℝ) + 1) := by
      push_cast; constructor <;> linarith [hu.1, hu.2]
    rw [Polygon.boundaryParam_eq_edgePath poly (k + n) hun,
      Polygon.boundaryParam_eq_edgePath poly k hu,
      show u + (n : ℝ) - ((k + n : ℤ) : ℝ) = u - (k : ℝ) by push_cast; ring,
      show (ZMod.finEquiv n).symm ((k + n : ℤ) : ZMod n) =
        (ZMod.finEquiv n).symm (k : ZMod n) by simp]
  have h_neg : ∀ u : ℝ, poly.boundaryParam (u - (n : ℝ)) = poly.boundaryParam u := fun u ↦
    (h1 (u - (n : ℝ))).symm.trans (by rw [sub_add_cancel])
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    rwa [show s + ((m : ℝ) + 1) * (n : ℝ) = (s + ((m : ℤ) : ℝ) * (n : ℝ)) + (n : ℝ) by
      push_cast; ring, h1]
  | pred m ih =>
    simp only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_natCast]
    rwa [show s + (-(m : ℝ) - 1) * (n : ℝ) = (s + ((-↑m : ℤ) : ℝ) * (n : ℝ)) - (n : ℝ) by
      push_cast; ring, h_neg]
private lemma subReparam_add_nat (n idx : ℕ) (hn : 0 < n) (s t : ℝ) :
    subReparam n idx s (t + (n : ℝ)) = subReparam n idx s t + ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp [subReparam]
  rw [add_div, div_self hn_pos.ne', Int.floor_add_one]; push_cast
  rw [show t + (n : ℝ) - (n : ℝ) * ((⌊t / (n : ℝ)⌋ : ℝ) + 1) =
    t - (n : ℝ) * (⌊t / (n : ℝ)⌋ : ℝ) by ring]; ring
private lemma subReparam_eq_on_Icc (n idx : ℕ) (hn : 0 < n) (hidx : idx < n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (k : ℤ)
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ))) :
    subReparam n idx s t =
      ((n + 1 : ℝ) * (k : ℝ)) + subShift (idx : ℝ) s (t - (n : ℝ) * (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · dsimp [subReparam]
    rw [show ((k : ℝ) + 1) * (n : ℝ) / (n : ℝ) = ((k + 1 : ℤ) : ℝ) by
        push_cast; field_simp [hn_pos.ne'],
      Int.floor_intCast]; push_cast
    rw [show ((k : ℝ) + 1) * (n : ℝ) - (n : ℝ) * ((k : ℝ) + 1) = 0 by ring,
      subShift_le (Nat.cast_nonneg idx),
      show ((k : ℝ) + 1) * (n : ℝ) - (n : ℝ) * (k : ℝ) = (n : ℝ) by ring,
      subShift_ge hs (by exact_mod_cast hidx)]; ring
  · dsimp [subReparam]
    rw [Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hn_pos).mpr ht.1, (div_lt_iff₀ hn_pos).mpr hlt⟩]
private lemma continuous_subReparam (n idx : ℕ) (hn : 0 < n) (hidx : idx < n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : Continuous (subReparam n idx s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfc : ∀ k : ℤ, Continuous (fun t : ℝ ↦
      ((n + 1 : ℝ) * (k : ℝ)) + subShift (idx : ℝ) s (t - (n : ℝ) * (k : ℝ))) := fun k ↦
    continuous_const.add ((subShift_continuous hs).comp (continuous_id.sub continuous_const))
  rw [continuous_iff_continuousAt]
  intro t₀
  let k : ℤ := ⌊t₀ / (n : ℝ)⌋
  have hlo : (k : ℝ) * (n : ℝ) ≤ t₀ := (le_div_iff₀ hn_pos).mp (Int.floor_le _)
  have hhi : t₀ < ((k : ℝ) + 1) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _)
  rcases eq_or_lt_of_le hlo with h_eq | hgt
  · have heq_l : subReparam n idx s =ᶠ[𝓝[≤] t₀] fun t ↦
        ((n + 1 : ℝ) * ((k - 1 : ℤ) : ℝ)) +
          subShift (idx : ℝ) s (t - (n : ℝ) * ((k - 1 : ℤ) : ℝ)) := by
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo (a := ((k - 1 : ℤ) : ℝ) * (n : ℝ)) (b := t₀ + 1)).mem_nhds
          ⟨by rw [← h_eq]; push_cast; nlinarith, by linarith⟩)) self_mem_nhdsWithin] with t ht
      exact subReparam_eq_on_Icc n idx hn hidx hs (k - 1)
        ⟨ht.1.1.le, by rw [show (((k - 1 : ℤ) : ℝ) + 1) * (n : ℝ) = t₀ by
          push_cast; rw [← h_eq]; ring]; exact ht.2⟩
    have heq_r : subReparam n idx s =ᶠ[𝓝[≥] t₀] fun t ↦
        ((n + 1 : ℝ) * (k : ℝ)) + subShift (idx : ℝ) s (t - (n : ℝ) * (k : ℝ)) := by
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo (a := t₀ - 1) (b := ((k : ℝ) + 1) * (n : ℝ))).mem_nhds
          ⟨by linarith, by rw [← h_eq]; linarith⟩)) self_mem_nhdsWithin] with t ht
      exact subReparam_eq_on_Icc n idx hn hidx hs k
        ⟨by linarith [Set.mem_Ici.mp ht.2, h_eq], ht.1.2.le⟩
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨(hfc (k - 1)).continuousAt.continuousWithinAt.congr_of_eventuallyEq heq_l
        (subReparam_eq_on_Icc n idx hn hidx hs (k - 1)
          (by rw [← h_eq]; push_cast; constructor <;> linarith)),
       (hfc k).continuousAt.continuousWithinAt.congr_of_eventuallyEq heq_r
        (subReparam_eq_on_Icc n idx hn hidx hs k (by rw [← h_eq]; exact ⟨le_rfl, by linarith⟩))⟩
  · exact (hfc k).continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, isOpen_Ioo.mem_nhds ⟨hgt, hhi⟩,
        fun t ht ↦ (subReparam_eq_on_Icc n idx hn hidx hs k ⟨ht.1.le, ht.2.le⟩).symm⟩)
private lemma subReparam_strictMono (n idx : ℕ) (hn : 0 < n) (hidx : idx < n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : StrictMono (subReparam n idx s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpiece : ∀ (k : ℤ) {a b : ℝ},
      a ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) →
      b ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) →
      a < b → subReparam n idx s a < subReparam n idx s b := fun k a b ha hb hab ↦ by
    rw [subReparam_eq_on_Icc n idx hn hidx hs k ha, subReparam_eq_on_Icc n idx hn hidx hs k hb]
    gcongr; exact subShift_strictMono hs (sub_lt_sub_right hab _)
  have hval : ∀ k : ℤ, subReparam n idx s ((k : ℝ) * (n : ℝ)) = (n + 1 : ℝ) * (k : ℝ) := fun k ↦ by
    rw [subReparam_eq_on_Icc n idx hn hidx hs k ⟨le_rfl, by linarith⟩,
      show (k : ℝ) * (n : ℝ) - (n : ℝ) * (k : ℝ) = 0 by ring,
      subShift_le (Nat.cast_nonneg idx), add_zero]
  intro a b hab
  let k₁ : ℤ := ⌊a / (n : ℝ)⌋
  let k₂ : ℤ := ⌊b / (n : ℝ)⌋
  have hk₁_lo : (k₁ : ℝ) * (n : ℝ) ≤ a := (le_div_iff₀ hn_pos).mp (Int.floor_le _)
  have hk₁_hi : a ≤ ((k₁ : ℝ) + 1) * (n : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _)).le
  have hk₂_lo : (k₂ : ℝ) * (n : ℝ) ≤ b := (le_div_iff₀ hn_pos).mp (Int.floor_le _)
  have hk₂_hi : b ≤ ((k₂ : ℝ) + 1) * (n : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _)).le
  rcases eq_or_lt_of_le (Int.floor_mono (div_le_div_of_nonneg_right hab.le hn_pos.le)) with
    hk_eq | hk_lt
  · rw [show k₁ = k₂ from hk_eq] at hk₁_lo hk₁_hi
    exact hpiece k₂ ⟨hk₁_lo, hk₁_hi⟩ ⟨hk₂_lo, hk₂_hi⟩ hab
  · have h1 : subReparam n idx s a < subReparam n idx s ((k₁ + 1 : ℤ) * (n : ℝ)) := by
      push_cast; exact hpiece k₁ ⟨hk₁_lo, hk₁_hi⟩ ⟨by linarith, le_rfl⟩
        ((div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _))
    have h2 : subReparam n idx s ((k₁ + 1 : ℤ) * (n : ℝ)) ≤
        subReparam n idx s ((k₂ : ℝ) * (n : ℝ)) := by
      rw [hval (k₁ + 1), hval k₂]
      exact mul_le_mul_of_nonneg_left
        (Int.cast_le.mpr (Int.add_one_le_iff.mpr hk_lt)) (by positivity)
    have h3 : subReparam n idx s ((k₂ : ℝ) * (n : ℝ)) ≤ subReparam n idx s b := by
      rcases eq_or_lt_of_le hk₂_lo with heq | hb_gt
      · rw [← heq]
      · exact (hpiece k₂ ⟨le_rfl, by linarith⟩ ⟨hk₂_lo, hk₂_hi⟩ hb_gt).le
    exact lt_of_lt_of_le h1 (h2.trans h3)
private lemma mapsBoundaryOriented_id_insertVertex_edgePath (p : SimplePolygon ℝ P)
    (idx : Fin p.numVertices) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    MapsBoundaryOriented id p
      (p.insertVertex idx (p.toPolygon.edgePath ℝ idx s)
        (p.isSimple.insertVertex_edgePath idx hs)) := by
  have := p.neZero
  let q := p.insertVertex idx (p.toPolygon.edgePath ℝ idx s)
    (p.isSimple.insertVertex_edgePath idx hs)
  have := q.neZero
  let n := p.numVertices
  have hn_pos : 0 < n := Nat.pos_of_ne_zero p.neZero.out
  rw [mapsBoundaryOriented_iff]
  refine ⟨subReparam n idx s, continuous_subReparam n idx hn_pos idx.isLt hs,
    subReparam_strictMono n idx hn_pos idx.isLt hs, fun t ↦ ?_, fun t ↦ ?_⟩
  · change subReparam n idx s (t + (n : ℝ)) = subReparam n idx s t + (q.numVertices : ℝ)
    rw [SimplePolygon.insertVertex_numVertices]; exact subReparam_add_nat n idx hn_pos s t
  · let qpoly : Polygon P (n + 1) := q.toPolygon
    have hq_eq : qpoly = p.toPolygon.insertVertex idx (p.toPolygon.edgePath ℝ idx s) :=
      SimplePolygon.insertVertex_toPolygon p idx _ _
    let k : ℤ := ⌊t / (n : ℝ)⌋
    let t₀ : ℝ := t - (n : ℝ) * (k : ℝ)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have ht₀_lo : 0 ≤ t₀ := by have := (le_div_iff₀ hnR).mp (Int.floor_le (t / (n : ℝ))); linarith
    have ht₀_hi : t₀ < (n : ℝ) := by
      have := (div_lt_iff₀ hnR).mp (Int.lt_floor_add_one (t / (n : ℝ))); linarith
    change p.toPolygon.boundaryParam t = qpoly.boundaryParam (subReparam n idx s t)
    rw [show subReparam n idx s t = subShift (idx : ℝ) s t₀ + (k : ℝ) * ((n + 1 : ℕ) : ℝ) by
        dsimp [subReparam, t₀, k]; push_cast; ring,
      polygon_boundaryParam_add_nat_mul' qpoly k (subShift (idx : ℝ) s t₀)]
    conv_lhs => rw [show t = t₀ + (k : ℤ) * (n : ℝ) by dsimp [t₀]; ring,
      polygon_boundaryParam_add_nat_mul' p.toPolygon k t₀]
    let j : ℕ := ⌊t₀⌋.toNat
    have hj_lt : j < n := by
      have := Int.floor_lt.mpr (by exact_mod_cast ht₀_hi : t₀ < (n : ℤ))
      have := Int.floor_nonneg.mpr ht₀_lo; omega
    have hj_cast : ((j : ℤ) : ℝ) = (⌊t₀⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht₀_lo)
    have ht₀_icc : t₀ ∈ Icc ((j : ℤ) : ℝ) (((j : ℤ) : ℝ) + 1) := by
      rw [hj_cast]; exact ⟨Int.floor_le t₀, (Int.lt_floor_add_one t₀).le⟩
    have hr_mem : t₀ - (j : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have h1 : (j : ℝ) ≤ t₀ := by exact_mod_cast ht₀_icc.1
      have h2 : t₀ ≤ (j : ℝ) + 1 := by exact_mod_cast ht₀_icc.2
      exact ⟨by linarith, by linarith⟩
    rw [Polygon.boundaryParam_eq_edgePath p.toPolygon (j : ℤ) ht₀_icc]
    simp only [Int.cast_natCast]
    rw [zmod_finEquiv_symm_nat' n j hj_lt]
    have hq_zmod : ∀ (k' : ℕ) (hk' : k' < n + 1),
        (ZMod.finEquiv (n + 1)).symm ((k' : ℤ) : ZMod (n + 1)) = ⟨k', hk'⟩ := fun k' hk' ↦ by
      rw [Int.cast_natCast]; exact zmod_finEquiv_symm_nat' (n + 1) k' hk'
    rcases lt_trichotomy j (idx : ℕ) with hj_lt_idx | hj_eq_idx | hj_gt_idx
    · have hle : t₀ ≤ (idx : ℝ) := by
        have : (j : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast hj_lt_idx
        linarith [hr_mem.2]
      rw [subShift_le hle, Polygon.boundaryParam_eq_edgePath qpoly (j : ℤ) ht₀_icc]
      simp only [Int.cast_natCast]
      rw [zmod_finEquiv_symm_nat' (n + 1) j (by omega), hq_eq,
        edgePath_insertVertex_lt p.toPolygon idx _ hj_lt_idx]
    · have hj_coe : (j : ℝ) = (idx : ℝ) := by exact_mod_cast hj_eq_idx
      rw [show (⟨j, hj_lt⟩ : Fin n) = idx from Fin.ext hj_eq_idx]
      set r := t₀ - (j : ℝ)
      by_cases hrs : r ≤ s
      · have hshift : subShift (idx : ℝ) s t₀ = (idx : ℝ) + r / s := by
          rw [subShift_mem₁ (by linarith [hj_coe, hr_mem.1]) (by linarith [hj_coe]),
            show t₀ - (idx : ℝ) = r by dsimp [r]; linarith [hj_coe]]
        have hmem : (idx : ℝ) + r / s ∈ Icc ((idx : ℤ) : ℝ) (((idx : ℤ) : ℝ) + 1) := by
          push_cast; exact ⟨by linarith [div_nonneg hr_mem.1 hs.1.le],
            by linarith [(div_le_one hs.1).mpr hrs]⟩
        rw [hshift, Polygon.boundaryParam_eq_edgePath qpoly (idx : ℤ) hmem,
          hq_zmod idx (by omega), hq_eq,
          show (⟨(idx : ℕ), _⟩ : Fin (n + 1)) = idx.castSucc from rfl,
          edgePath_insertVertex_left p.toPolygon idx s,
          show (idx : ℝ) + r / s - ((idx : ℤ) : ℝ) = r / s by push_cast; ring,
          mul_div_cancel₀ r hs.1.ne']
      · have h1s : 0 < 1 - s := sub_pos.mpr hs.2
        have hshift : subShift (idx : ℝ) s t₀ = (idx : ℝ) + 1 + (r - s) / (1 - s) := by
          rw [subShift_mem₂ hs (by linarith [hj_coe, not_le.mp hrs])
              (by linarith [hj_coe, hr_mem.2]),
            show t₀ - (idx : ℝ) - s = r - s by dsimp [r]; linarith [hj_coe]]
        have hmem : (idx : ℝ) + 1 + (r - s) / (1 - s) ∈
            Icc (((idx : ℕ) + 1 : ℤ) : ℝ) ((((idx : ℕ) + 1 : ℤ) : ℝ) + 1) := by
          push_cast
          exact ⟨by linarith [div_nonneg (by linarith [not_le.mp hrs] : 0 ≤ r - s) h1s.le],
            by linarith [(div_le_one h1s).mpr (by linarith [hr_mem.2] : r - s ≤ 1 - s)]⟩
        rw [hshift, Polygon.boundaryParam_eq_edgePath qpoly ((idx : ℕ) + 1 : ℤ) hmem,
          show (((idx : ℕ) + 1 : ℤ) : ZMod (n + 1)) =
            ((((idx : ℕ) + 1 : ℕ) : ℤ) : ZMod (n + 1)) by push_cast; rfl,
          hq_zmod ((idx : ℕ) + 1) (by omega), hq_eq,
          show (⟨(idx : ℕ) + 1, _⟩ : Fin (n + 1)) = idx.succ from rfl,
          edgePath_insertVertex_right p.toPolygon idx s,
          show (idx : ℝ) + 1 + (r - s) / (1 - s) - (((idx : ℕ) + 1 : ℤ) : ℝ) =
            (r - s) / (1 - s) by push_cast; ring]
        congr 1; rw [AffineMap.lineMap_apply_module', smul_eq_mul]; field_simp [h1s.ne']; ring
    · have hge : (idx : ℝ) + 1 ≤ t₀ := by
        have : (idx : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_gt_idx
        linarith [hr_mem.1]
      have hmem : t₀ + 1 ∈ Icc (((j + 1 : ℕ) : ℤ) : ℝ) ((((j + 1 : ℕ) : ℤ) : ℝ) + 1) := by
        push_cast; exact ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
      rw [subShift_ge hs hge, Polygon.boundaryParam_eq_edgePath qpoly ((j + 1 : ℕ) : ℤ) hmem,
        hq_zmod (j + 1) (by omega), hq_eq,
        edgePath_insertVertex_gt p.toPolygon idx _ hj_gt_idx hj_lt,
        show t₀ + 1 - (((j + 1 : ℕ) : ℤ) : ℝ) = t₀ - (j : ℝ) by push_cast; ring]
private lemma strictSub_tail {N : ℕ} {s : Fin (N + 3) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1) :
    s 1 ∈ Ioo (0 : ℝ) 1 ∧
      Order.IsStrictIntervalSubdivision
        (fun k : Fin (N + 2) ↦ (s k.succ - s 1) / (1 - s 1)) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff] at hs ⊢
  have h01 : (0 : Fin (N + 3)) < 1 := Fin.lt_def.mpr (by
    change 0 < 1 % (N + 3); rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h1l : (1 : Fin (N + 3)) < Fin.last (N + 2) := Fin.lt_def.mpr (by
    change 1 % (N + 3) < N + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have ht : s 1 ∈ Ioo (0 : ℝ) 1 := ⟨hs.2.1 ▸ hs.1 h01, hs.2.2 ▸ hs.1 h1l⟩
  refine ⟨ht, fun a b hab ↦ div_lt_div_of_pos_right
    (sub_lt_sub_right (hs.1 (Fin.succ_lt_succ_iff.mpr hab)) _) (sub_pos.mpr ht.2),
    by simp, by rw [Fin.succ_last, hs.2.2, div_self (sub_pos.mpr ht.2).ne']⟩
private def replaceComponent {m : ℕ} (K : PolygonalLink ℝ P m) (i₀ : Fin m)
    (p' : SimplePolygon ℝ P)
    (hb : p'.toPolygon.boundary ℝ = (K.component i₀).toPolygon.boundary ℝ) :
    PolygonalLink ℝ P m where
  component j := if j = i₀ then p' else K.component j
  pairwiseDisjoint_boundary := fun i j hij ↦ by
    have hbd : ∀ k, (if k = i₀ then p' else K.component k).toPolygon.boundary ℝ =
        (K.component k).toPolygon.boundary ℝ := fun k ↦ by
      by_cases hk : k = i₀
      · have h1 : (if k = i₀ then p' else K.component k) = p' := by simp [hk]
        rw [h1, hk, hb]
      · have h1 : (if k = i₀ then p' else K.component k) = K.component k := by simp [hk]
        rw [h1]
    dsimp only [Function.onFun]; rw [hbd i, hbd j]; exact K.pairwiseDisjoint_boundary hij
private noncomputable def subdivideEdgeAux (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) :
    ∀ (N : ℕ) (s : Fin (N + 2) → ℝ), Order.IsStrictIntervalSubdivision s 0 1 →
      SimplePolygon ℝ P
  | 0, _, _ => p
  | N + 1, s, hs =>
    let p' := p.insertVertex ⟨idx, hidx⟩ (p.toPolygon.edgePath ℝ ⟨idx, hidx⟩ (s 1))
      (p.isSimple.insertVertex_edgePath ⟨idx, hidx⟩ (strictSub_tail hs).1)
    subdivideEdgeAux p' (idx + 1) (by rw [SimplePolygon.insertVertex_numVertices]; omega) N
      (fun k ↦ (s k.succ - s 1) / (1 - s 1)) (strictSub_tail hs).2
private lemma subdivideEdgeAux_numVertices (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) :
    (subdivideEdgeAux p idx hidx N s hs).numVertices = p.numVertices + N := by
  induction N generalizing p idx with
  | zero => rfl
  | succ N ih =>
    dsimp only [subdivideEdgeAux]; rw [ih, SimplePolygon.insertVertex_numVertices]; omega
private lemma subdivideEdgeAux_boundary (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) :
    (subdivideEdgeAux p idx hidx N s hs).toPolygon.boundary ℝ = p.toPolygon.boundary ℝ := by
  induction N generalizing p idx with
  | zero => rfl
  | succ N ih =>
    dsimp only [subdivideEdgeAux]; rw [ih, SimplePolygon.insertVertex_toPolygon]
    have ht := (strictSub_tail hs).1
    exact boundary_insertVertex_edgePath p.toPolygon ⟨idx, hidx⟩ ⟨ht.1.le, ht.2.le⟩
private lemma subdivideEdgeAux_mapsBoundaryOriented (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) :
    MapsBoundaryOriented id p (subdivideEdgeAux p idx hidx N s hs) := by
  induction N generalizing p idx with
  | zero => exact MapsBoundaryOriented.refl p
  | succ N ih =>
    dsimp only [subdivideEdgeAux]
    exact (mapsBoundaryOriented_id_insertVertex_edgePath p ⟨idx, hidx⟩ (strictSub_tail hs).1).trans
      (ih _ _ _ _ _)
private lemma subdivideEdgeAux_edgePath_lt (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) {j : ℕ} (hj : j < idx) (u : ℝ) :
    (subdivideEdgeAux p idx hidx N s hs).toPolygon.edgePath ℝ
        ⟨j, by rw [subdivideEdgeAux_numVertices]; omega⟩ u =
      p.toPolygon.edgePath ℝ ⟨j, by omega⟩ u := by
  induction N generalizing p idx with
  | zero => rfl
  | succ N ih =>
    dsimp only [subdivideEdgeAux]
    let p' := p.insertVertex ⟨idx, hidx⟩ (p.toPolygon.edgePath ℝ ⟨idx, hidx⟩ (s 1))
      (p.isSimple.insertVertex_edgePath ⟨idx, hidx⟩ (strictSub_tail hs).1)
    rw [ih p' (idx + 1) (by rw [SimplePolygon.insertVertex_numVertices]; omega)
        _ (strictSub_tail hs).2 (by omega),
      show p'.toPolygon = p.toPolygon.insertVertex ⟨idx, hidx⟩ _ from
        SimplePolygon.insertVertex_toPolygon p ⟨idx, hidx⟩ _ _]
    exact edgePath_insertVertex_lt p.toPolygon ⟨idx, hidx⟩ _ hj u
private lemma edgePath_poly_congr {p q : SimplePolygon ℝ P} (hpq : p = q)
    {a b : ℕ} (ha : a < p.numVertices) (hb : b < q.numVertices) (hab : a = b) (u : ℝ) :
    p.toPolygon.edgePath ℝ ⟨a, ha⟩ u = q.toPolygon.edgePath ℝ ⟨b, hb⟩ u := by
  subst hpq; subst hab; rfl
private lemma insertVertex_edgePath_eq {p : SimplePolygon ℝ P} {idx : Fin p.numVertices} {c : P}
    {hs : (p.toPolygon.insertVertex idx c).IsSimple ℝ} (a : ℕ)
    (ha : a < (p.insertVertex idx c hs).numVertices) (hb : a < p.numVertices + 1) (u : ℝ) :
    (p.insertVertex idx c hs).toPolygon.edgePath ℝ ⟨a, ha⟩ u =
      (p.toPolygon.insertVertex idx c).edgePath ℝ ⟨a, hb⟩ u := by
  rw [SimplePolygon.insertVertex_toPolygon]; rfl
private lemma subdivideEdgeAux_edgePath_sub (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) (r : Fin (N + 1)) (u : ℝ) :
    (subdivideEdgeAux p idx hidx N s hs).toPolygon.edgePath ℝ
      ⟨idx + r, by rw [subdivideEdgeAux_numVertices]; omega⟩ u =
      p.toPolygon.edgePath ℝ ⟨idx, hidx⟩ (AffineMap.lineMap (s r.castSucc) (s r.succ) u) := by
  induction N generalizing p idx with
  | zero =>
    rw [Fin.eq_zero r]
    have h0 : subdivideEdgeAux p idx hidx 0 s hs = p := rfl
    rw [edgePath_poly_congr h0 _ hidx (by simp) u]
    rw [Order.isStrictIntervalSubdivision_iff] at hs
    rw [show s (0 : Fin 1).castSucc = 0 from hs.2.1, show s (0 : Fin 1).succ = 1 from hs.2.2]
    simp [AffineMap.lineMap_apply_module']
  | succ N ih =>
    have ht := (strictSub_tail hs).1
    let p' := p.insertVertex ⟨idx, hidx⟩ (p.toPolygon.edgePath ℝ ⟨idx, hidx⟩ (s 1))
      (p.isSimple.insertVertex_edgePath ⟨idx, hidx⟩ ht)
    have hp'_num : p'.numVertices = p.numVertices + 1 :=
      SimplePolygon.insertVertex_numVertices _ _ _ _
    have hstep : subdivideEdgeAux p idx hidx (N + 1) s hs =
        subdivideEdgeAux p' (idx + 1) (by omega) N
          (fun k ↦ (s k.succ - s 1) / (1 - s 1)) (strictSub_tail hs).2 := rfl
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have hb_lt : idx < (subdivideEdgeAux p' (idx + 1) (by omega) N
          (fun k ↦ (s k.succ - s 1) / (1 - s 1)) (strictSub_tail hs).2).numVertices := by
        rw [subdivideEdgeAux_numVertices, hp'_num]; omega
      rw [edgePath_poly_congr hstep _ hb_lt (by simp) u,
        subdivideEdgeAux_edgePath_lt p' (idx + 1) (by omega) N _ _ (by omega) u,
        insertVertex_edgePath_eq idx _ (by omega) u,
        show (⟨idx, by omega⟩ : Fin (p.numVertices + 1)) =
          (⟨idx, hidx⟩ : Fin p.numVertices).castSucc from rfl,
        edgePath_insertVertex_left p.toPolygon ⟨idx, hidx⟩ (s 1) u]
      rw [Order.isStrictIntervalSubdivision_iff] at hs
      congr 1; rw [show (0 : Fin (N + 2)).castSucc = 0 from rfl, hs.2.1,
        show (0 : Fin (N + 2)).succ = 1 from rfl, AffineMap.lineMap_apply_module']; simp [mul_comm]
    · have hb_lt : (idx + 1) + (r' : ℕ) < (subdivideEdgeAux p' (idx + 1) (by omega) N
          (fun k ↦ (s k.succ - s 1) / (1 - s 1)) (strictSub_tail hs).2).numVertices := by
        rw [subdivideEdgeAux_numVertices, hp'_num]; omega
      rw [edgePath_poly_congr hstep _ hb_lt (by simp [Fin.val_succ]; omega) u,
        ih p' (idx + 1) (by omega) _ (strictSub_tail hs).2 r',
        insertVertex_edgePath_eq (idx + 1) _ (by omega) _,
        show (⟨idx + 1, by omega⟩ : Fin (p.numVertices + 1)) =
          (⟨idx, hidx⟩ : Fin p.numVertices).succ from rfl,
        edgePath_insertVertex_right p.toPolygon ⟨idx, hidx⟩ (s 1) _]
      congr 1; have hs1_ne : 1 - s 1 ≠ 0 := (sub_pos.mpr ht.2).ne'
      simp only [AffineMap.lineMap_apply_module', smul_eq_mul, Fin.castSucc_succ]
      field_simp [hs1_ne]; ring
private lemma subdivideEdgeAux_edgePath_gt (p : SimplePolygon ℝ P) (idx : ℕ)
    (hidx : idx < p.numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) {j : ℕ} (hj_gt : idx < j)
    (hj_lt : j < p.numVertices) (u : ℝ) :
    (subdivideEdgeAux p idx hidx N s hs).toPolygon.edgePath ℝ
      ⟨j + N, by rw [subdivideEdgeAux_numVertices]; omega⟩ u =
      p.toPolygon.edgePath ℝ ⟨j, hj_lt⟩ u := by
  induction N generalizing p idx j with
  | zero => rfl
  | succ N ih =>
    let p' := p.insertVertex ⟨idx, hidx⟩ (p.toPolygon.edgePath ℝ ⟨idx, hidx⟩ (s 1))
      (p.isSimple.insertVertex_edgePath ⟨idx, hidx⟩ (strictSub_tail hs).1)
    have hp'_num : p'.numVertices = p.numVertices + 1 :=
      SimplePolygon.insertVertex_numVertices _ _ _ _
    have hstep : subdivideEdgeAux p idx hidx (N + 1) s hs =
        subdivideEdgeAux p' (idx + 1) (by omega) N
          (fun k ↦ (s k.succ - s 1) / (1 - s 1)) (strictSub_tail hs).2 := rfl
    have hb_lt : (j + 1) + N < (subdivideEdgeAux p' (idx + 1) (by omega) N
        (fun k ↦ (s k.succ - s 1) / (1 - s 1)) (strictSub_tail hs).2).numVertices := by
      rw [subdivideEdgeAux_numVertices, hp'_num]; omega
    rw [edgePath_poly_congr hstep _ hb_lt (by omega : j + (N + 1) = (j + 1) + N) u,
      ih p' (idx + 1) (by omega) _ (strictSub_tail hs).2 (by omega) (by omega),
      insertVertex_edgePath_eq (j + 1) _ (by omega) u]
    exact edgePath_insertVertex_gt p.toPolygon ⟨idx, hidx⟩ _ hj_gt hj_lt u
private lemma subdivideEdgeAux_congr {p q : SimplePolygon ℝ P} (hpq : p = q)
    {idx : ℕ} (hp : idx < p.numVertices) {N : ℕ} {s : Fin (N + 2) → ℝ}
    {hs : Order.IsStrictIntervalSubdivision s 0 1} :
    subdivideEdgeAux p idx hp N s hs = subdivideEdgeAux q idx (hpq ▸ hp) N s hs := by
  subst hpq; rfl
private lemma deltaEquiv_replaceComponent_subdivideEdgeAux {m : ℕ}
    (hV : 2 ≤ Module.finrank ℝ V) (K : PolygonalLink ℝ P m) (i₀ : Fin m)
    (idx : ℕ) (hidx : idx < (K.component i₀).numVertices) (N : ℕ) (s : Fin (N + 2) → ℝ)
    (hs : Order.IsStrictIntervalSubdivision s 0 1) :
    ∃ K' : PolygonalLink ℝ P m,
      K'.component i₀ = subdivideEdgeAux (K.component i₀) idx hidx N s hs ∧
      (∀ j ≠ i₀, K'.component j = K.component j) ∧
      DeltaEquiv K K' := by
  induction N generalizing K idx with
  | zero => exact ⟨K, rfl, fun _ _ ↦ rfl, DeltaEquiv.refl K⟩
  | succ N ih =>
    let p := K.component i₀
    have ht₁ := (strictSub_tail hs).1
    let p' := p.insertVertex ⟨idx, hidx⟩ (p.toPolygon.edgePath ℝ ⟨idx, hidx⟩ (s 1))
      (p.isSimple.insertVertex_edgePath ⟨idx, hidx⟩ ht₁)
    have hb : p'.toPolygon.boundary ℝ = p.toPolygon.boundary ℝ := by
      rw [show p'.toPolygon = p.toPolygon.insertVertex ⟨idx, hidx⟩ _ from
        SimplePolygon.insertVertex_toPolygon p ⟨idx, hidx⟩ _ _]
      exact boundary_insertVertex_edgePath p.toPolygon ⟨idx, hidx⟩ ⟨ht₁.1.le, ht₁.2.le⟩
    let K₁ := replaceComponent K i₀ p' hb
    have hK₁_i₀ : K₁.component i₀ = p' := by simp [K₁, replaceComponent]
    have hK₁_other : ∀ j ≠ i₀, K₁.component j = K.component j := fun j hj ↦ by
      simp [K₁, replaceComponent, hj]
    have hΔ₁ : DeltaEquiv K K₁ :=
      DeltaEquiv.of_insertVertex_edgePath hV K K₁ i₀ ⟨idx, hidx⟩ ht₁ hK₁_i₀ hK₁_other
    have hidx' : idx + 1 < (K₁.component i₀).numVertices := by
      rw [hK₁_i₀]; dsimp [p']; have : idx < p.numVertices := hidx; omega
    rcases ih K₁ (idx + 1) hidx' _ (strictSub_tail hs).2 with ⟨K', hK'_i₀, hK'_other, hΔ₂⟩
    exact ⟨K', by rw [hK'_i₀, subdivideEdgeAux_congr hK₁_i₀]; rfl,
      fun j hj ↦ (hK'_other j hj).trans (hK₁_other j hj), hΔ₁.trans hΔ₂⟩
private noncomputable def subdivideAllEdgesSuffix (p_orig : SimplePolygon ℝ P)
    (N : Fin p_orig.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1) :
    ∀ (m : ℕ), m ≤ p_orig.numVertices → (p_cur : SimplePolygon ℝ P) →
      m ≤ p_cur.numVertices → SimplePolygon ℝ P
  | 0, _, p_cur, _ => p_cur
  | m + 1, hm, p_cur, hp_cur =>
    let p₁ := subdivideEdgeAux p_cur m (by omega) (N ⟨m, hm⟩) (s ⟨m, hm⟩) (hs ⟨m, hm⟩)
    subdivideAllEdgesSuffix p_orig N s hs m (by omega) p₁
      (by rw [subdivideEdgeAux_numVertices]; omega)
private lemma subdivideAllEdgesSuffix_boundary (p_orig : SimplePolygon ℝ P)
    (N : Fin p_orig.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1)
    (m : ℕ) (hm : m ≤ p_orig.numVertices) (p_cur : SimplePolygon ℝ P)
    (hp_cur : m ≤ p_cur.numVertices) :
    (subdivideAllEdgesSuffix p_orig N s hs m hm p_cur hp_cur).toPolygon.boundary ℝ =
      p_cur.toPolygon.boundary ℝ := by
  induction m generalizing p_cur with
  | zero => rfl
  | succ m ih => dsimp only [subdivideAllEdgesSuffix]; rw [ih, subdivideEdgeAux_boundary]
private lemma subdivideAllEdgesSuffix_mapsBoundaryOriented (p_orig : SimplePolygon ℝ P)
    (N : Fin p_orig.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1)
    (m : ℕ) (hm : m ≤ p_orig.numVertices) (p_cur : SimplePolygon ℝ P)
    (hp_cur : m ≤ p_cur.numVertices) :
    MapsBoundaryOriented id p_cur (subdivideAllEdgesSuffix p_orig N s hs m hm p_cur hp_cur) := by
  induction m generalizing p_cur with
  | zero => exact MapsBoundaryOriented.refl p_cur
  | succ m ih =>
    dsimp only [subdivideAllEdgesSuffix]
    exact (subdivideEdgeAux_mapsBoundaryOriented p_cur m (by omega) _ _ _).trans (ih _ _ _)
private lemma subdivideAllEdgesSuffix_edgePath_mem (p_orig : SimplePolygon ℝ P)
    (N : Fin p_orig.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1)
    (m : ℕ) (hm : m ≤ p_orig.numVertices) (p_cur : SimplePolygon ℝ P)
    (hp_cur : m ≤ p_cur.numVertices)
    (h_prefix : ∀ (j : Fin p_orig.numVertices) (hj : (j : ℕ) < m),
      ∀ u : ℝ, p_cur.toPolygon.edgePath ℝ ⟨j, hj.trans_le hp_cur⟩ u =
        p_orig.toPolygon.edgePath ℝ j u)
    (h_suffix : ∀ (k : Fin p_cur.numVertices), m ≤ (k : ℕ) →
      ∃ (j : Fin p_orig.numVertices) (r : Fin (N j + 1)), ∀ u : ℝ,
        p_cur.toPolygon.edgePath ℝ k u =
          p_orig.toPolygon.edgePath ℝ j (AffineMap.lineMap (s j r.castSucc) (s j r.succ) u))
    (k : Fin (subdivideAllEdgesSuffix p_orig N s hs m hm p_cur hp_cur).numVertices) :
    ∃ (j : Fin p_orig.numVertices) (r : Fin (N j + 1)), ∀ u : ℝ,
      (subdivideAllEdgesSuffix p_orig N s hs m hm p_cur hp_cur).toPolygon.edgePath ℝ k u =
        p_orig.toPolygon.edgePath ℝ j (AffineMap.lineMap (s j r.castSucc) (s j r.succ) u) := by
  induction m generalizing p_cur with
  | zero => exact h_suffix k (Nat.zero_le _)
  | succ m ih =>
    dsimp only [subdivideAllEdgesSuffix]
    let j₀ : Fin p_orig.numVertices := ⟨m, hm⟩
    let p₁ := subdivideEdgeAux p_cur m (by omega) (N j₀) (s j₀) (hs j₀)
    have hnum := subdivideEdgeAux_numVertices p_cur m (by omega) (N j₀) (s j₀) (hs j₀)
    have hp₁_bound : m ≤ p₁.numVertices := by dsimp [p₁]; rw [hnum]; omega
    refine ih (by omega) p₁ hp₁_bound (fun j hj u ↦ ?_) (fun k' hk' ↦ ?_) k
    · rw [subdivideEdgeAux_edgePath_lt p_cur m (by omega) _ _ _ hj u]
      exact h_prefix j (Nat.lt_succ_of_lt hj) u
    · by_cases hk_sub : (k' : ℕ) < m + (N j₀ + 1)
      · let r : Fin (N j₀ + 1) := ⟨(k' : ℕ) - m, by omega⟩
        refine ⟨j₀, r, fun u ↦ ?_⟩
        rw [show k' = ⟨m + (r : ℕ), by dsimp [p₁]; rw [hnum]; omega⟩ from
            Fin.ext (by change (k' : ℕ) = m + ((k' : ℕ) - m); omega),
          subdivideEdgeAux_edgePath_sub p_cur m (by omega) _ _ _ r u,
          h_prefix j₀ (Nat.lt_succ_self m) _]
      · have hk'_ge : m + (N j₀ + 1) ≤ (k' : ℕ) := le_of_not_gt hk_sub
        let idx_old : ℕ := (k' : ℕ) - N j₀
        have hk'_lt' : (k' : ℕ) < p_cur.numVertices + N j₀ := by
          have := k'.isLt; dsimp [p₁] at this; exact hnum ▸ this
        have hk'_lt : idx_old < p_cur.numVertices := by dsimp [idx_old]; omega
        have hk'_eq : k' = ⟨idx_old + N j₀, by dsimp [p₁]; rw [hnum]; omega⟩ :=
          Fin.ext (by change (k' : ℕ) = ((k' : ℕ) - N j₀) + N j₀; omega)
        have hm_le : m + 1 ≤ idx_old := by dsimp [idx_old]; omega
        rcases h_suffix ⟨idx_old, hk'_lt⟩ hm_le with ⟨j, r, hjr⟩
        refine ⟨j, r, fun u ↦ ?_⟩
        have hgt : m < idx_old := by omega
        rw [hk'_eq, subdivideEdgeAux_edgePath_gt p_cur m (by omega) _ _ _ hgt hk'_lt u]
        exact hjr u

/-- Subdivide every edge `j` of a simple polygon `p` along a strict interval subdivision `s j` of
`[0, 1]` with `N j` interior breakpoints. -/
noncomputable def SimplePolygon.subdivideEdges (p : SimplePolygon ℝ P)
    (N : Fin p.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1) : SimplePolygon ℝ P :=
  subdivideAllEdgesSuffix p N s hs p.numVertices le_rfl p le_rfl

/-- `SimplePolygon.subdivideEdges` preserves the geometric boundary of `p`. -/
@[simp, grind =]
theorem SimplePolygon.boundary_subdivideEdges (p : SimplePolygon ℝ P)
    (N : Fin p.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1) :
    (SimplePolygon.subdivideEdges p N s hs).toPolygon.boundary ℝ = p.toPolygon.boundary ℝ :=
  subdivideAllEdgesSuffix_boundary p N s hs p.numVertices le_rfl p le_rfl

/-- `id` maps the oriented boundary of `p` onto that of `SimplePolygon.subdivideEdges p N s hs`. -/
theorem SimplePolygon.mapsBoundaryOriented_subdivideEdges (p : SimplePolygon ℝ P)
    (N : Fin p.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1) :
    MapsBoundaryOriented id p (SimplePolygon.subdivideEdges p N s hs) :=
  subdivideAllEdgesSuffix_mapsBoundaryOriented p N s hs p.numVertices le_rfl p le_rfl

/-- Every edge of `SimplePolygon.subdivideEdges p N s hs` is an affine subsegment of an original
edge of `p` determined by one subinterval of the prescribed subdivision. -/
theorem SimplePolygon.edgePath_subdivideEdges_mem (p : SimplePolygon ℝ P)
    (N : Fin p.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1)
    (k : Fin (SimplePolygon.subdivideEdges p N s hs).numVertices) :
    ∃ (j : Fin p.numVertices) (r : Fin (N j + 1)), ∀ u : ℝ,
      (SimplePolygon.subdivideEdges p N s hs).toPolygon.edgePath ℝ k u =
        p.toPolygon.edgePath ℝ j (AffineMap.lineMap (s j r.castSucc) (s j r.succ) u) :=
  subdivideAllEdgesSuffix_edgePath_mem p N s hs p.numVertices le_rfl p le_rfl
    (fun _ _ _ ↦ rfl) (fun k' hk' ↦ absurd hk' (not_le_of_gt k'.isLt)) k
private lemma deltaEquiv_replaceComponent_subdivideAllEdgesSuffix {m : ℕ}
    (hV : 2 ≤ Module.finrank ℝ V) (i₀ : Fin m)
    (p_orig : SimplePolygon ℝ P) (N : Fin p_orig.numVertices → ℕ)
    (s : ∀ j, Fin (N j + 2) → ℝ) (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1)
    (k : ℕ) (hk : k ≤ p_orig.numVertices) (p_cur : SimplePolygon ℝ P)
    (hp_cur : k ≤ p_cur.numVertices)
    (K_cur : PolygonalLink ℝ P m) (hK_cur : K_cur.component i₀ = p_cur) :
    ∃ K' : PolygonalLink ℝ P m,
      K'.component i₀ = subdivideAllEdgesSuffix p_orig N s hs k hk p_cur hp_cur ∧
      (∀ j ≠ i₀, K'.component j = K_cur.component j) ∧
      DeltaEquiv K_cur K' := by
  induction k generalizing p_cur K_cur with
  | zero => exact ⟨K_cur, hK_cur, fun _ _ ↦ rfl, DeltaEquiv.refl K_cur⟩
  | succ k ih =>
    rcases deltaEquiv_replaceComponent_subdivideEdgeAux hV K_cur i₀ k (by rw [hK_cur]; omega)
        (N ⟨k, hk⟩) (s ⟨k, hk⟩) (hs ⟨k, hk⟩) with ⟨K₁, hK₁_i₀, hK₁_other, hΔ₁⟩
    let p₁ := subdivideEdgeAux p_cur k (by omega) (N ⟨k, hk⟩) (s ⟨k, hk⟩) (hs ⟨k, hk⟩)
    rcases ih (by omega) p₁ (by rw [subdivideEdgeAux_numVertices]; omega) K₁
        (by rw [hK₁_i₀, subdivideEdgeAux_congr hK_cur]) with ⟨K', hK'_i₀, hK'_other, hΔ₂⟩
    exact ⟨K', hK'_i₀, fun j hj ↦ (hK'_other j hj).trans (hK₁_other j hj), hΔ₁.trans hΔ₂⟩
end SubdivisionHelpers

section CommonRefinement
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma pairwise_lt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℝ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).mp (by simp)
  | a :: as, b :: bs, ha, hb, h => by
    have ha_mem := (List.pairwise_cons.mp ha).1; have hb_mem := (List.pairwise_cons.mp hb).1
    have hab : a ≤ b := by
      rcases List.mem_cons.mp ((h b).mpr (by simp)) with hab_eq | hm
      · exact hab_eq.ge
      · exact (ha_mem b hm).le
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ((h a).mp (by simp)) with hba_eq | hm
      · exact hba_eq.ge
      · exact (hb_mem a hm).le
    rcases le_antisymm hab hba with rfl
    refine congrArg (a :: ·) (pairwise_lt_eq_of_mem_iff (List.pairwise_cons.mp ha).2
      (List.pairwise_cons.mp hb).2 fun x ↦ ?_)
    by_cases hx : x = a
    · subst hx; exact ⟨fun h1 ↦ absurd (ha_mem _ h1) (lt_irrefl _),
        fun h1 ↦ absurd (hb_mem _ h1) (lt_irrefl _)⟩
    · simpa [hx] using h x
private lemma list_rotate_append {α : Type*} (l₁ l₂ : List α) :
    (l₁ ++ l₂).rotate l₁.length = l₂ ++ l₁ := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_rotate]
  simp only [List.length_append] at hi₁ hi₂
  by_cases h : i < l₂.length
  · have hi' : (i + l₁.length) % (l₁ ++ l₂).length = l₁.length + i := by
      rw [List.length_append, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hi']
    rw [List.getElem_append_right (by omega), List.getElem_append_left h]
    congr 1; omega
  · have hi' : (i + l₁.length) % (l₁ ++ l₂).length = i - l₂.length := by
      rw [List.length_append,
        show i + l₁.length = (i - l₂.length) + (l₁.length + l₂.length) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hi']
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
private lemma list_pairwise_filter_split :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ c : ℝ,
      l = l.filter (fun x ↦ decide (x < c)) ++ l.filter (fun x ↦ decide (c ≤ x))
  | [], _, _ => rfl
  | a :: as, h, c => by
    have ha := (List.pairwise_cons.mp h).1
    have ih := list_pairwise_filter_split (List.pairwise_cons.mp h).2 c
    by_cases hac : a < c
    · have hf1 : (a :: as).filter (fun x ↦ decide (x < c)) =
          a :: as.filter (fun x ↦ decide (x < c)) := by simp [hac]
      have hf2 : (a :: as).filter (fun x ↦ decide (c ≤ x)) =
          as.filter (fun x ↦ decide (c ≤ x)) := by simp [not_le.mpr hac]
      rw [hf1, hf2, List.cons_append, ← ih]
    · have hge : c ≤ a := le_of_not_gt hac
      have hnil : as.filter (fun x ↦ decide (x < c)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [not_lt.mpr (hge.trans (ha x hx).le)]
      have hf1 : (a :: as).filter (fun x ↦ decide (x < c)) = [] := by
        simp [hac, hnil]
      have hf2 : (a :: as).filter (fun x ↦ decide (c ≤ x)) =
          a :: as.filter (fun x ↦ decide (c ≤ x)) := by simp [hge]
      rw [hf1, hf2, List.nil_append]; conv_lhs => rw [ih, hnil, List.nil_append]
private noncomputable def subdivFun (F : Finset ℝ) (k : Fin (F.card + 2)) : ℝ :=
  if hk0 : (k : ℕ) = 0 then 0
  else if hk : (k : ℕ) ≤ F.card then (F.orderIsoOfFin rfl ⟨(k : ℕ) - 1, by omega⟩ : ℝ)
  else 1
private lemma subdivFun_isStrict (F : Finset ℝ) (hF : ∀ u ∈ F, u ∈ Ioo (0 : ℝ) 1) :
    Order.IsStrictIntervalSubdivision (subdivFun F) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun a b hab ↦ ?_, by simp [subdivFun], by simp [subdivFun]⟩
  have hmem : ∀ i : Fin F.card, (F.orderIsoOfFin rfl i : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    fun i ↦ hF _ (F.orderIsoOfFin rfl i).2
  dsimp only [subdivFun]
  split_ifs with ha0 ha ha1 hb0 hb hb1
  · omega
  · exact (hmem _).1
  · exact zero_lt_one
  · omega
  · exact (F.orderIsoOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  · exact (hmem _).2
  all_goals omega
private lemma subdivFun_mem_iff (F : Finset ℝ) {u : ℝ} :
    (∃ r : Fin (F.card + 1), subdivFun F r.castSucc = u) ↔ u = 0 ∨ u ∈ F := by
  constructor
  · rintro ⟨r, rfl⟩; dsimp only [subdivFun]
    split_ifs with hr0 hr
    · exact Or.inl rfl
    · exact Or.inr (F.orderIsoOfFin rfl _).2
    · simp only [Fin.val_castSucc] at hr0 hr; exact absurd r.isLt (by omega)
  · rintro (rfl | hu)
    · exact ⟨0, by simp [subdivFun]⟩
    · let i := (F.orderIsoOfFin rfl).symm ⟨u, hu⟩
      refine ⟨⟨(i : ℕ) + 1, by omega⟩, ?_⟩
      simp only [Fin.castSucc_mk, subdivFun, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, show (i : ℕ) + 1 ≤ F.card by omega, Nat.add_sub_cancel]
      exact congrArg Subtype.val ((F.orderIsoOfFin rfl).apply_symm_apply ⟨u, hu⟩)
private lemma boundaryParam_nat_add (p : SimplePolygon ℝ P) (j : Fin p.numVertices)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    p.toPolygon.boundaryParam ((j : ℝ) + u) = p.toPolygon.edgePath ℝ j u := by
  have := p.neZero
  have hmem : (j : ℝ) + u ∈ Icc ((j : ℤ) : ℝ) (((j : ℤ) : ℝ) + 1) := by
    push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [Polygon.boundaryParam_eq_edgePath p.toPolygon (j : ℤ) hmem]
  simp only [Int.cast_natCast, add_sub_cancel_left]
  rw [zmod_finEquiv_symm_nat' p.numVertices j j.isLt]
private lemma iterate_rotate_numVertices (p : SimplePolygon ℝ P) (d : ℕ) :
    (SimplePolygon.rotate^[d] p).numVertices = p.numVertices := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', SimplePolygon.rotate_numVertices, ih]
private lemma iterate_rotate_vertices (p : SimplePolygon ℝ P) (d : ℕ)
    (i : ℕ) (hi : i < (SimplePolygon.rotate^[d] p).numVertices) :
    (SimplePolygon.rotate^[d] p).toPolygon.vertices ⟨i, hi⟩ =
      p.toPolygon.vertices ⟨(i + d) % p.numVertices,
        Nat.mod_lt _ (Nat.pos_of_ne_zero p.neZero.out)⟩ := by
  have hn := p.neZero
  induction d generalizing i with
  | zero => simp [Nat.mod_eq_of_lt (show i < p.numVertices from hi)]
  | succ d ih =>
    have hd : i < (SimplePolygon.rotate^[d] p).numVertices := by
      rw [iterate_rotate_numVertices] at hi ⊢; exact hi
    have hrot : (SimplePolygon.rotate^[d] p).rotate.toPolygon =
        (SimplePolygon.rotate^[d] p).toPolygon.rotate :=
      SimplePolygon.rotate_toPolygon _
    have hv_congr : ∀ {q₁ q₂ : SimplePolygon ℝ P} (hq : q₁ = q₂)
        (h₁ : i < q₁.numVertices) (h₂ : i < q₂.numVertices),
        q₁.toPolygon.vertices ⟨i, h₁⟩ = q₂.toPolygon.vertices ⟨i, h₂⟩ := by
      rintro q₁ _ rfl h₁ h₂; rfl
    have hi_rot : i < (SimplePolygon.rotate^[d] p).rotate.numVertices := by
      rw [SimplePolygon.rotate_numVertices]; exact hd
    rw [hv_congr (Function.iterate_succ_apply' SimplePolygon.rotate d p) hi hi_rot]
    change (SimplePolygon.rotate^[d] p).rotate.toPolygon.vertices ⟨i, hi_rot⟩ = _
    rw [hrot]
    change (SimplePolygon.rotate^[d] p).toPolygon.rotate.vertices ⟨i, hd⟩ = _
    rw [Polygon.rotate_apply]
    have hmod : (i + 1) % (SimplePolygon.rotate^[d] p).numVertices <
        (SimplePolygon.rotate^[d] p).numVertices :=
      Nat.mod_lt _ (by rw [iterate_rotate_numVertices]; exact Nat.pos_of_ne_zero p.neZero.out)
    rw [show finRotate _ ⟨i, hd⟩ = ⟨(i + 1) % (SimplePolygon.rotate^[d] p).numVertices, hmod⟩ from
      Fin.ext (by rw [finRotate_apply]; simp [Fin.val_add])]
    rw [ih _ hmod, iterate_rotate_numVertices]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show i + 1 + d = i + (d + 1) by omega]
private noncomputable def stepParams (p : SimplePolygon ℝ P)
    (N : Fin p.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ) (m : ℕ) : List ℝ :=
  (List.ofFn fun j : Fin m ↦ (j : ℝ)) ++
    ((List.finRange p.numVertices).drop m).flatMap fun j ↦
      List.ofFn fun r : Fin (N j + 1) ↦ (j : ℝ) + s j r.castSucc
private lemma stepParams_length_succ (p : SimplePolygon ℝ P) (N : Fin p.numVertices → ℕ)
    (s : ∀ j, Fin (N j + 2) → ℝ) {m : ℕ} (hm : m + 1 ≤ p.numVertices) :
    (stepParams p N s m).length = (stepParams p N s (m + 1)).length + N ⟨m, hm⟩ := by
  have hdrop : (List.finRange p.numVertices).drop m =
      (⟨m, hm⟩ : Fin p.numVertices) :: (List.finRange p.numVertices).drop (m + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  simp only [stepParams, hdrop, List.flatMap_cons, List.length_append, List.length_ofFn]
  omega
private lemma stepParams_getElem (p : SimplePolygon ℝ P) (N : Fin p.numVertices → ℕ)
    (s : ∀ j, Fin (N j + 2) → ℝ) {m : ℕ} (hm : m + 1 ≤ p.numVertices)
    {i : ℕ} (hi : i < (stepParams p N s m).length) :
    (i < m → ∃ hi' : i < (stepParams p N s (m + 1)).length,
      (stepParams p N s m)[i] = (stepParams p N s (m + 1))[i]'hi') ∧
    (∀ (_hmi : m ≤ i) (him : i < m + (N ⟨m, hm⟩ + 1)),
      (stepParams p N s m)[i] = (m : ℝ) + s ⟨m, hm⟩ ⟨i - m, by omega⟩) ∧
    (m + (N ⟨m, hm⟩ + 1) ≤ i → ∃ hi' : i - N ⟨m, hm⟩ < (stepParams p N s (m + 1)).length,
      (stepParams p N s m)[i] = (stepParams p N s (m + 1))[i - N ⟨m, hm⟩]'hi') := by
  have hdrop : (List.finRange p.numVertices).drop m =
      (⟨m, hm⟩ : Fin p.numVertices) :: (List.finRange p.numVertices).drop (m + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  have hlen : (stepParams p N s m).length = (stepParams p N s (m + 1)).length + N ⟨m, hm⟩ :=
    stepParams_length_succ p N s hm
  have hi_lt : i < m → i < (stepParams p N s (m + 1)).length := fun him ↦ by
    dsimp only [stepParams]; rw [List.length_append, List.length_ofFn]; omega
  have hi_ge : m + (N ⟨m, hm⟩ + 1) ≤ i → i - N ⟨m, hm⟩ < (stepParams p N s (m + 1)).length :=
    fun _ ↦ by omega
  dsimp only [stepParams]
  simp only [hdrop, List.flatMap_cons, ← List.append_assoc]
  refine ⟨fun him ↦ ⟨hi_lt him, ?_⟩, fun hmi him ↦ ?_, fun hle ↦ ⟨hi_ge hle, ?_⟩⟩
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_left (by simp only [List.length_ofFn]; omega),
      List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
    simp only [List.getElem_ofFn]
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, Fin.castSucc_mk]
  · rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_append, List.length_ofFn]
    congr 1; omega
private lemma subdivideAllEdgesSuffix_vertices (p : SimplePolygon ℝ P)
    (N : Fin p.numVertices → ℕ) (s : ∀ j, Fin (N j + 2) → ℝ)
    (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1)
    (m : ℕ) (hm : m ≤ p.numVertices) (p_cur : SimplePolygon ℝ P) (hp_cur : m ≤ p_cur.numVertices)
    (hlen : p_cur.numVertices = (stepParams p N s m).length)
    (hvert : ∀ l : Fin p_cur.numVertices, p_cur.toPolygon.vertices l =
      p.toPolygon.boundaryParam ((stepParams p N s m)[(l : ℕ)]'(hlen ▸ l.isLt)))
    (hpre : ∀ (j : Fin p.numVertices) (hj : (j : ℕ) < m) (u : ℝ),
      p_cur.toPolygon.edgePath ℝ ⟨j, hj.trans_le hp_cur⟩ u = p.toPolygon.edgePath ℝ j u) :
    ∃ hlen' : (subdivideAllEdgesSuffix p N s hs m hm p_cur hp_cur).numVertices =
        (stepParams p N s 0).length,
      ∀ l : Fin (subdivideAllEdgesSuffix p N s hs m hm p_cur hp_cur).numVertices,
        (subdivideAllEdgesSuffix p N s hs m hm p_cur hp_cur).toPolygon.vertices l =
          p.toPolygon.boundaryParam ((stepParams p N s 0)[(l : ℕ)]'(hlen' ▸ l.isLt)) := by
  induction m generalizing p_cur with
  | zero => exact ⟨hlen, hvert⟩
  | succ m ih =>
    dsimp only [subdivideAllEdgesSuffix]
    let j₀ : Fin p.numVertices := ⟨m, hm⟩
    let p₁ := subdivideEdgeAux p_cur m (by omega) (N j₀) (s j₀) (hs j₀)
    have hnum := subdivideEdgeAux_numVertices p_cur m (by omega) (N j₀) (s j₀) (hs j₀)
    have hlen₁ : p₁.numVertices = (stepParams p N s m).length := by
      dsimp [p₁]; rw [hnum, hlen, stepParams_length_succ p N s hm]
    refine ih (by omega) p₁ (by dsimp [p₁]; rw [hnum]; omega) hlen₁ (fun l ↦ ?_) fun j hj u ↦ ?_
    · have hl := stepParams_getElem p N s hm (Nat.lt_of_lt_of_eq l.isLt hlen₁)
      have ep0 : ∀ (q : SimplePolygon ℝ P) (j : Fin q.numVertices),
          q.toPolygon.edgePath ℝ j 0 = q.toPolygon.vertices j := fun q j ↦
        AffineMap.lineMap_apply_zero _ _
      by_cases hlm : (l : ℕ) < m
      · obtain ⟨hl', heq⟩ := hl.1 hlm
        have hlt := subdivideEdgeAux_edgePath_lt p_cur m (by omega) (N j₀) (s j₀) (hs j₀) hlm 0
        have hcast : l = ⟨(l : ℕ), l.isLt⟩ := Fin.ext rfl
        conv_lhs => rw [← ep0 p₁ l, hcast, hlt, ep0]
        rw [heq]; exact hvert ⟨l, by omega⟩
      · by_cases hl_mid : (l : ℕ) < m + (N j₀ + 1)
        · rw [hl.2.1 (le_of_not_gt hlm) hl_mid]
          let r : Fin (N j₀ + 1) := ⟨(l : ℕ) - m, by omega⟩
          have hsub := subdivideEdgeAux_edgePath_sub p_cur m (by omega) (N j₀) (s j₀) (hs j₀) r 0
          have hcast : l = ⟨m + (r : ℕ), by dsimp [p₁]; rw [hnum]; dsimp [r]; omega⟩ :=
            Fin.ext (by change (l : ℕ) = m + ((l : ℕ) - m); omega)
          conv_lhs => rw [← ep0 p₁ l, hcast, hsub, AffineMap.lineMap_apply_zero]
          rw [hpre j₀ (Nat.lt_succ_self m)]
          have hs_mem : s j₀ r.castSucc ∈ Icc (0 : ℝ) 1 := by
            have hs' := Order.isStrictIntervalSubdivision_iff.mp (hs j₀)
            exact ⟨hs'.2.1 ▸ hs'.1.monotone (Fin.zero_le _),
              hs'.2.2 ▸ hs'.1.monotone (Fin.le_last _)⟩
          exact (boundaryParam_nat_add p j₀ hs_mem).symm
        · have hl_ge : m + (N j₀ + 1) ≤ (l : ℕ) := le_of_not_gt hl_mid
          obtain ⟨hl', heq⟩ := hl.2.2 hl_ge
          let j' : ℕ := (l : ℕ) - N j₀
          have hj'_lt : j' < p_cur.numVertices := by dsimp [j', j₀] at *; omega
          have hgt := subdivideEdgeAux_edgePath_gt p_cur m (by omega) (N j₀) (s j₀) (hs j₀)
            (by dsimp [j', j₀] at *; omega) hj'_lt 0
          have hcast : l = ⟨j' + N j₀, by dsimp [p₁]; rw [hnum]; dsimp [j']; omega⟩ :=
            Fin.ext (by change (l : ℕ) = ((l : ℕ) - N j₀) + N j₀; dsimp [j₀] at hl_ge; omega)
          conv_lhs => rw [← ep0 p₁ l, hcast, hgt, ep0]
          rw [heq]; exact hvert ⟨j', hj'_lt⟩
    · rw [subdivideEdgeAux_edgePath_lt p_cur m (by omega) _ _ _ hj u]
      exact hpre j (Nat.lt_succ_of_lt hj) u
private lemma edgeParams_pairwise (p : SimplePolygon ℝ P) (N : Fin p.numVertices → ℕ)
    (s : ∀ j, Fin (N j + 2) → ℝ) (hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1) :
    (stepParams p N s 0).Pairwise (· < ·) := by
  simp only [stepParams, List.ofFn_zero, List.drop_zero, List.nil_append]
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ ↦ List.pairwise_ofFn.mpr fun a b hab ↦ ?_,
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
  · gcongr; exact (Order.isStrictIntervalSubdivision_iff.mp (hs j)).1
      (Fin.castSucc_lt_castSucc_iff.mpr hab)
  · intro x hx y hy
    simp only [List.mem_ofFn] at hx hy
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    have hsa : s (List.finRange p.numVertices)[i] a.castSucc < 1 := by
      have hs' := Order.isStrictIntervalSubdivision_iff.mp (hs (List.finRange p.numVertices)[i])
      exact hs'.2.2 ▸ hs'.1 (Fin.castSucc_lt_last a)
    have hsb : 0 ≤ s (List.finRange p.numVertices)[j] b.castSucc := by
      have hs' := Order.isStrictIntervalSubdivision_iff.mp (hs (List.finRange p.numVertices)[j])
      exact hs'.2.1 ▸ hs'.1.monotone (Fin.zero_le _)
    have hj₁ : ((List.finRange p.numVertices)[i] : ℕ) = i := by simp
    have hj₂ : ((List.finRange p.numVertices)[j] : ℕ) = j := by simp
    have hij' : ((List.finRange p.numVertices)[i] : ℝ) + 1 ≤
        ((List.finRange p.numVertices)[j] : ℝ) := by
      exact_mod_cast (by omega : ((List.finRange p.numVertices)[i] : ℕ) + 1 ≤
        ((List.finRange p.numVertices)[j] : ℕ))
    linarith
private lemma stepParams_subdiv_mem (p : SimplePolygon ℝ P) (φ ψ : ℝ → ℝ)
    (hψφ : ∀ t, ψ (φ t) = t) (hφψ : ∀ u, φ (ψ u) = u) (hφm : StrictMono φ) :
    let F : Fin p.numVertices → Finset ℝ := fun j ↦
      ((Finset.Ico ⌈φ (j : ℝ)⌉ ⌈φ ((j : ℝ) + 1)⌉).image
        fun k : ℤ ↦ ψ (k : ℝ) - (j : ℝ)).filter fun u ↦ 0 < u ∧ u < 1
    ∀ t, t ∈ stepParams p (fun j ↦ (F j).card) (fun j ↦ subdivFun (F j)) 0 ↔
      0 ≤ t ∧ t < (p.numVertices : ℝ) ∧
        ((∃ j : ℕ, t = (j : ℝ)) ∨ (∃ k : ℤ, φ t = (k : ℝ))) := by
  intro F t
  simp only [stepParams, List.ofFn_zero, List.drop_zero, List.nil_append, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_ofFn]
  constructor
  · rintro ⟨j, r, rfl⟩
    rcases (subdivFun_mem_iff (F j)).mp ⟨r, rfl⟩ with h0 | hu
    · refine ⟨by rw [h0]; simp, by rw [h0, add_zero]; exact_mod_cast j.isLt,
        Or.inl ⟨j.1, by rw [h0]; simp⟩⟩
    · rcases Finset.mem_filter.mp hu with ⟨him, hu0, hu1⟩
      rcases Finset.mem_image.mp him with ⟨k, _, hkeq⟩
      have hj1 : (j : ℝ) + 1 ≤ (p.numVertices : ℝ) := by exact_mod_cast j.isLt
      refine ⟨by linarith, by linarith,
        Or.inr ⟨k, by rw [show (j : ℝ) + subdivFun (F j) r.castSucc = ψ (k : ℝ) by linarith,
          hφψ]⟩⟩
  · rintro ⟨ht0, htn, (⟨j, rfl⟩ | ⟨k, hk⟩)⟩
    · exact ⟨⟨j, by exact_mod_cast htn⟩, 0, by simp [subdivFun]⟩
    · let j : ℕ := ⌊t⌋.toNat
      have hj_lt : j < p.numVertices := by
        have := Int.floor_lt.mpr (by exact_mod_cast htn : t < (p.numVertices : ℤ))
        have := Int.floor_nonneg.mpr ht0; omega
      have hj_cast : (j : ℝ) = (⌊t⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht0)
      have hjt : (j : ℝ) ≤ t ∧ t < (j : ℝ) + 1 := by
        rw [hj_cast]; exact ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
      rcases eq_or_lt_of_le hjt.1 with h_eq | h_lt
      · exact ⟨⟨j, hj_lt⟩, 0, by simp [subdivFun, h_eq]⟩
      · have huF : t - (j : ℝ) ∈ F ⟨j, hj_lt⟩ := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩,
            sub_pos.mpr h_lt, sub_lt_iff_lt_add'.mpr hjt.2⟩
          · exact Int.ceil_le.mpr (hk ▸ (hφm h_lt).le)
          · exact Int.lt_ceil.mpr (hk ▸ hφm hjt.2)
          · rw [← hk, hψφ]
        rcases (subdivFun_mem_iff (F ⟨j, hj_lt⟩)).mpr (Or.inr huF) with ⟨r, hr⟩
        exact ⟨⟨j, hj_lt⟩, r, by linarith⟩
private lemma deltaEquiv_of_mapsBoundaryOriented_single {m : ℕ}
    (hV : 2 ≤ Module.finrank ℝ V) (K : PolygonalLink ℝ P m) (i₀ : Fin m)
    (q : SimplePolygon ℝ P) (h : MapsBoundaryOriented id (K.component i₀) q) :
    ∃ J : PolygonalLink ℝ P m, J.component i₀ = q ∧
      (∀ j ≠ i₀, J.component j = K.component j) ∧ DeltaEquiv K J := by
  classical
  let p := K.component i₀
  have hp_nz := p.neZero; have hq_nz := q.neZero
  let n₁ := p.numVertices; let n₂ := q.numVertices
  have hn₁ : 0 < n₁ := Nat.pos_of_ne_zero p.neZero.out
  have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero q.neZero.out
  rcases (mapsBoundaryOriented_iff _ _ _).mp h with ⟨φ, hφc, hφm, hφ_per, hφ_bd⟩
  have hφ_surj : Function.Surjective φ := by
    have hstep : ∀ k : ℕ, ∀ t : ℝ, φ (t + (k : ℝ) * (n₁ : ℝ)) = φ t + (k : ℝ) * (n₂ : ℝ) := by
      intro k t; induction k with
      | zero => simp
      | succ k ih =>
        push_cast; rw [show t + ((k : ℝ) + 1) * (n₁ : ℝ) =
          (t + (k : ℝ) * (n₁ : ℝ)) + (n₁ : ℝ) by ring, hφ_per, ih]; ring
    intro y; have hn₂R : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((y - φ 0) / (n₂ : ℝ))
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((φ 0 - y) / (n₂ : ℝ))
    have hlo : φ (-((k₂ : ℝ) * (n₁ : ℝ))) ≤ y := by
      have hs := hstep k₂ (-((k₂ : ℝ) * (n₁ : ℝ))); rw [neg_add_cancel] at hs
      have := (div_lt_iff₀ hn₂R).mp hk₂; linarith
    have hhi : y ≤ φ ((k₁ : ℝ) * (n₁ : ℝ)) := by
      have hs := hstep k₁ 0; rw [zero_add] at hs
      have := (div_lt_iff₀ hn₂R).mp hk₁; linarith
    have h1 : (0 : ℝ) ≤ (k₁ : ℝ) * (n₁ : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (k₂ : ℝ) * (n₁ : ℝ) := by positivity
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith) hφc.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let eφ : ℝ ≃ ℝ := Equiv.ofBijective φ ⟨hφm.injective, hφ_surj⟩
  let ψ : ℝ → ℝ := eφ.symm
  have hψφ : ∀ t, ψ (φ t) = t := eφ.symm_apply_apply
  have hφψ : ∀ u, φ (ψ u) = u := eφ.apply_symm_apply
  have hψm : StrictMono ψ := fun a b hab ↦ hφm.lt_iff_lt.mp (by rw [hφψ, hφψ]; exact hab)
  have hψ_per : ∀ u, ψ (u + (n₂ : ℝ)) = ψ u + (n₁ : ℝ) := fun u ↦
    hφm.injective (by rw [hφψ, hφ_per, hφψ])
  have hψ_per_nat : ∀ (k : ℕ) (u : ℝ), ψ (u + (k : ℝ) * (n₂ : ℝ)) = ψ u + (k : ℝ) * (n₁ : ℝ) := by
    intro k u; induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show u + ((k : ℝ) + 1) * (n₂ : ℝ) = (u + (k : ℝ) * (n₂ : ℝ)) + (n₂ : ℝ) by ring,
        hψ_per, ih]; ring
  have hψ_per_z : ∀ (k : ℤ) (u : ℝ), ψ (u + (k : ℝ) * (n₂ : ℝ)) = ψ u + (k : ℝ) * (n₁ : ℝ) := by
    intro k u; rcases k with k | k
    · simpa using hψ_per_nat k u
    · have h := hψ_per_nat (k + 1) (u + (Int.negSucc k : ℝ) * (n₂ : ℝ))
      have hsum : u + (Int.negSucc k : ℝ) * (n₂ : ℝ) + ((k + 1 : ℕ) : ℝ) * (n₂ : ℝ) = u := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hsum] at h
      have hcast : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by rw [Int.cast_negSucc]
      rw [hcast] at h ⊢; linarith
  have hψ_bd : ∀ u, q.toPolygon.boundaryParam u = p.toPolygon.boundaryParam (ψ u) := fun u ↦ by
    have h1 := (hφ_bd (ψ u)).symm; rwa [hφψ, id_eq] at h1
  let F₁ : Fin n₁ → Finset ℝ := fun j ↦
    ((Finset.Ico ⌈φ (j : ℝ)⌉ ⌈φ ((j : ℝ) + 1)⌉).image fun k : ℤ ↦ ψ (k : ℝ) - (j : ℝ)).filter
      fun u ↦ 0 < u ∧ u < 1
  let F₂ : Fin n₂ → Finset ℝ := fun k ↦
    ((Finset.Ico ⌈ψ (k : ℝ)⌉ ⌈ψ ((k : ℝ) + 1)⌉).image fun j : ℤ ↦ φ (j : ℝ) - (k : ℝ)).filter
      fun u ↦ 0 < u ∧ u < 1
  let N₁ := fun j ↦ (F₁ j).card; let s₁ := fun j ↦ subdivFun (F₁ j)
  have hs₁ := fun j ↦ subdivFun_isStrict (F₁ j) fun u hu ↦ (Finset.mem_filter.mp hu).2
  let N₂ := fun k ↦ (F₂ k).card; let s₂ := fun k ↦ subdivFun (F₂ k)
  have hs₂ := fun k ↦ subdivFun_isStrict (F₂ k) fun u hu ↦ (Finset.mem_filter.mp hu).2
  let L_p := stepParams p N₁ s₁ 0; let L_q := stepParams q N₂ s₂ 0
  have hLp_mem : ∀ t, t ∈ L_p ↔ 0 ≤ t ∧ t < (n₁ : ℝ) ∧
      ((∃ j : ℕ, t = (j : ℝ)) ∨ (∃ k : ℤ, φ t = (k : ℝ))) :=
    stepParams_subdiv_mem p φ ψ hψφ hφψ hφm
  have hLq_mem : ∀ u, u ∈ L_q ↔ 0 ≤ u ∧ u < (n₂ : ℝ) ∧
      ((∃ k : ℕ, u = (k : ℝ)) ∨ (∃ j : ℤ, ψ u = (j : ℝ))) :=
    stepParams_subdiv_mem q ψ φ hφψ hψφ hψm
  let r₀ : ℤ := ⌊φ 0 / (n₂ : ℝ)⌋
  let c : ℝ := ((r₀ + 1 : ℤ) : ℝ) * (n₂ : ℝ)
  have hn₂R : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hr₀_lo : (r₀ : ℝ) * (n₂ : ℝ) ≤ φ 0 := (le_div_iff₀ hn₂R).mp (Int.floor_le _)
  have hr₀_hi : φ 0 < c := by
    have := (div_lt_iff₀ hn₂R).mp (Int.lt_floor_add_one (φ 0 / (n₂ : ℝ)))
    dsimp [c]; push_cast; linarith
  let A := L_p.map φ
  have hA_pw : A.Pairwise (· < ·) :=
    List.pairwise_map.mpr ((edgeParams_pairwise p N₁ s₁ hs₁).imp fun h ↦ hφm h)
  let A₁ := A.filter fun x ↦ decide (x < c)
  let A₂ := A.filter fun x ↦ decide (c ≤ x)
  have hA_eq : A = A₁ ++ A₂ := list_pairwise_filter_split hA_pw c
  let L_q' := A₂.map (· - c) ++ A₁.map (· - (r₀ : ℝ) * (n₂ : ℝ))
  have hLq'_pw : L_q'.Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (hA_pw.filter _ |>.imp fun h ↦ by linarith),
      List.pairwise_map.mpr (hA_pw.filter _ |>.imp fun h ↦ by linarith), fun a ha b hb ↦ ?_⟩
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, A₂, A₁, A] at ha hb
    rcases ha with ⟨y, ⟨⟨t₁, ht₁, rfl⟩, hyc⟩, rfl⟩
    rcases hb with ⟨z, ⟨⟨t₂, ht₂, rfl⟩, hzc⟩, rfl⟩
    have ht₁_hi : φ t₁ < φ 0 + (n₂ : ℝ) := by
      have := hφm ((hLp_mem t₁).mp ht₁).2.1
      have := hφ_per 0; rw [zero_add] at this; linarith
    have ht₂_lo : φ 0 ≤ φ t₂ := hφm.monotone ((hLp_mem t₂).mp ht₂).1
    dsimp [c] at *; push_cast at *; linarith
  have hLq'_eq : L_q = L_q' := by
    refine pairwise_lt_eq_of_mem_iff (edgeParams_pairwise q N₂ s₂ hs₂) hLq'_pw fun u ↦ ?_
    rw [hLq_mem]
    simp only [L_q', List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, A₂, A₁, A]
    have hper₀ : φ (n₁ : ℝ) = φ 0 + (n₂ : ℝ) := by simpa [n₁, n₂] using hφ_per 0
    constructor
    · rintro ⟨hu0, hun, hu_kind⟩
      by_cases huc : u + (r₀ : ℝ) * (n₂ : ℝ) < φ 0
      · left
        have hy_lo : φ 0 ≤ u + c := by linarith [hr₀_hi, hu0]
        have hy_hi : u + c < φ 0 + (n₂ : ℝ) := by dsimp [c]; push_cast; linarith
        have ht_lo : 0 ≤ ψ (u + c) := by simpa [hψφ] using hψm.monotone hy_lo
        have ht_hi : ψ (u + c) < (n₁ : ℝ) := by
          have h1 := hψm hy_hi; rwa [← hper₀, hψφ] at h1
        refine ⟨u + c, ⟨⟨ψ (u + c), (hLp_mem _).mpr ⟨ht_lo, ht_hi, ?_⟩, hφψ _⟩, ?_⟩, by ring⟩
        · rcases hu_kind with ⟨k, rfl⟩ | ⟨j, hj⟩
          · right; refine ⟨(k : ℤ) + (r₀ + 1) * (n₂ : ℤ), ?_⟩
            rw [hφψ]; dsimp [c]; push_cast; ring
          · left; have := hψ_per_z (r₀ + 1) u; rw [hj] at this
            have hval : ((j + (r₀ + 1) * (n₁ : ℤ) : ℤ) : ℝ) = ψ (u + c) := by
              dsimp [c]; rw [this]; push_cast; ring
            have hnn : 0 ≤ j + (r₀ + 1) * (n₁ : ℤ) := by exact_mod_cast hval ▸ ht_lo
            exact ⟨(j + (r₀ + 1) * (n₁ : ℤ)).toNat,
              by rw [← hval]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm⟩
        · dsimp [c]; linarith
      · have hle : φ 0 ≤ u + (r₀ : ℝ) * (n₂ : ℝ) := le_of_not_gt huc
        have hlt : u + (r₀ : ℝ) * (n₂ : ℝ) < c := by dsimp [c]; push_cast; linarith
        have ht_lo : 0 ≤ ψ (u + (r₀ : ℝ) * (n₂ : ℝ)) := by simpa [hψφ] using hψm.monotone hle
        have ht_hi : ψ (u + (r₀ : ℝ) * (n₂ : ℝ)) < (n₁ : ℝ) := by
          have hlt2 : u + (r₀ : ℝ) * (n₂ : ℝ) < φ 0 + (n₂ : ℝ) := by linarith [hun, hr₀_lo]
          have h1 := hψm hlt2; rwa [← hper₀, hψφ] at h1
        right; refine ⟨u + (r₀ : ℝ) * (n₂ : ℝ),
          ⟨⟨ψ (u + (r₀ : ℝ) * (n₂ : ℝ)), (hLp_mem _).mpr ⟨ht_lo, ht_hi, ?_⟩, hφψ _⟩, hlt⟩,
          by ring⟩
        rcases hu_kind with ⟨k, rfl⟩ | ⟨j, hj⟩
        · right; refine ⟨(k : ℤ) + r₀ * (n₂ : ℤ), ?_⟩; rw [hφψ]; push_cast; ring
        · left; have := hψ_per_z r₀ u; rw [hj] at this
          have hval : ((j + r₀ * (n₁ : ℤ) : ℤ) : ℝ) = ψ (u + (r₀ : ℝ) * (n₂ : ℝ)) := by
            rw [this]; push_cast; ring
          have hnn : 0 ≤ j + r₀ * (n₁ : ℤ) := by exact_mod_cast hval ▸ ht_lo
          exact ⟨(j + r₀ * (n₁ : ℤ)).toNat,
            by rw [← hval]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm⟩
    · rintro (⟨y, ⟨⟨t, ht, rfl⟩, hyc⟩, rfl⟩ | ⟨y, ⟨⟨t, ht, rfl⟩, hyc⟩, rfl⟩)
      · rcases (hLp_mem t).mp ht with ⟨ht0, htn, ht_kind⟩
        have hlt : φ t < φ 0 + (n₂ : ℝ) := hper₀ ▸ hφm htn
        refine ⟨by linarith, by dsimp [c] at *; push_cast at *; linarith, ?_⟩
        rcases ht_kind with ⟨j, rfl⟩ | ⟨k, hk⟩
        · right; refine ⟨(j : ℤ) - (r₀ + 1) * (n₁ : ℤ), ?_⟩
          have := hψ_per_z (-(r₀ + 1)) (φ (j : ℝ)); rw [hψφ] at this
          rw [show φ (j : ℝ) - c = φ (j : ℝ) + ((-(r₀ + 1) : ℤ) : ℝ) * (n₂ : ℝ) by
            dsimp [c]; push_cast; ring, this]; push_cast; ring
        · left
          have hval : ((k - (r₀ + 1) * (n₂ : ℤ) : ℤ) : ℝ) = φ t - c := by
            rw [hk]; dsimp [c]; push_cast; ring
          have hnn : 0 ≤ k - (r₀ + 1) * (n₂ : ℤ) := by
            exact_mod_cast hval ▸ (show 0 ≤ φ t - c by linarith)
          exact ⟨(k - (r₀ + 1) * (n₂ : ℤ)).toNat,
            by rw [← hval]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm⟩
      · rcases (hLp_mem t).mp ht with ⟨ht0, htn, ht_kind⟩
        have hge : φ 0 ≤ φ t := hφm.monotone ht0
        refine ⟨by linarith, by dsimp [c] at hyc; push_cast at hyc; linarith, ?_⟩
        rcases ht_kind with ⟨j, rfl⟩ | ⟨k, hk⟩
        · right; refine ⟨(j : ℤ) - r₀ * (n₁ : ℤ), ?_⟩
          have := hψ_per_z (-r₀) (φ (j : ℝ)); rw [hψφ] at this
          rw [show φ (j : ℝ) - (r₀ : ℝ) * (n₂ : ℝ) =
            φ (j : ℝ) + ((-r₀ : ℤ) : ℝ) * (n₂ : ℝ) by push_cast; ring, this]; push_cast; ring
        · left
          have hval : ((k - r₀ * (n₂ : ℤ) : ℤ) : ℝ) = φ t - (r₀ : ℝ) * (n₂ : ℝ) := by
            rw [hk]; push_cast; ring
          have hnn : 0 ≤ k - r₀ * (n₂ : ℤ) := by
            exact_mod_cast hval ▸ (show 0 ≤ φ t - (r₀ : ℝ) * (n₂ : ℝ) by linarith)
          exact ⟨(k - r₀ * (n₂ : ℤ)).toNat,
            by rw [← hval]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm⟩
  let p' := subdivideAllEdgesSuffix p N₁ s₁ hs₁ n₁ le_rfl p le_rfl
  let q' := subdivideAllEdgesSuffix q N₂ s₂ hs₂ n₂ le_rfl q le_rfl
  obtain ⟨hp'_len, hp'_vert⟩ := subdivideAllEdgesSuffix_vertices p N₁ s₁ hs₁ n₁ le_rfl p le_rfl
    (by dsimp only [n₁]; simp [stepParams, List.drop_of_length_le])
    (fun l ↦ by
      have hv : p.toPolygon.vertices l = p.toPolygon.edgePath ℝ l 0 :=
        (AffineMap.lineMap_apply_zero _ _).symm
      rw [hv, ← boundaryParam_nat_add p l ⟨le_rfl, zero_le_one⟩, add_zero]
      congr 1; dsimp only [n₁]; simp [stepParams, List.drop_of_length_le]) fun _ _ _ ↦ rfl
  obtain ⟨hq'_len, hq'_vert⟩ := subdivideAllEdgesSuffix_vertices q N₂ s₂ hs₂ n₂ le_rfl q le_rfl
    (by dsimp only [n₂]; simp [stepParams, List.drop_of_length_le])
    (fun l ↦ by
      have hv : q.toPolygon.vertices l = q.toPolygon.edgePath ℝ l 0 :=
        (AffineMap.lineMap_apply_zero _ _).symm
      rw [hv, ← boundaryParam_nat_add q l ⟨le_rfl, zero_le_one⟩, add_zero]
      congr 1; dsimp only [n₂]; simp [stepParams, List.drop_of_length_le]) fun _ _ _ ↦ rfl
  have hp'_list : List.ofFn p'.toPolygon.vertices = L_p.map p.toPolygon.boundaryParam :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_map, hp'_len]) fun i hi₁ hi₂ ↦ by
      simp only [List.getElem_ofFn, List.getElem_map]
      exact hp'_vert ⟨i, by simp only [List.length_ofFn] at hi₁; exact hi₁⟩
  have hq'_list : List.ofFn q'.toPolygon.vertices = L_q.map q.toPolygon.boundaryParam :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_map, hq'_len]) fun i hi₁ hi₂ ↦ by
      simp only [List.getElem_ofFn, List.getElem_map]
      exact hq'_vert ⟨i, by simp only [List.length_ofFn] at hi₁; exact hi₁⟩
  have hmap_per : ∀ (m₀ : ℤ) (l : List ℝ),
      (l.map (· - (m₀ : ℝ) * (n₂ : ℝ))).map q.toPolygon.boundaryParam =
        l.map q.toPolygon.boundaryParam := fun m₀ l ↦ by
    rw [List.map_map]; apply List.map_congr_left; intro y _
    exact (polygon_boundaryParam_add_nat_mul' q.toPolygon m₀ _).symm.trans (by congr 1; ring)
  have hrot_list : List.ofFn q'.toPolygon.vertices =
      (List.ofFn p'.toPolygon.vertices).rotate A₁.length := by
    rw [hq'_list, hLq'_eq]; dsimp only [L_q']
    rw [List.map_append,
      show A₂.map (· - c) = A₂.map (· - ((r₀ + 1 : ℤ) : ℝ) * (n₂ : ℝ)) from rfl,
      hmap_per (r₀ + 1) A₂, hmap_per r₀ A₁]
    have hA_map : L_p.map p.toPolygon.boundaryParam =
        A₁.map q.toPolygon.boundaryParam ++ A₂.map q.toPolygon.boundaryParam := by
      rw [← List.map_append, ← hA_eq, show A = L_p.map φ from rfl, List.map_map]
      exact List.map_congr_left fun t _ ↦ by simpa using hφ_bd t
    rw [hp'_list, hA_map, show A₁.length = (A₁.map q.toPolygon.boundaryParam).length by simp,
      list_rotate_append]
  have hpq_rot : q' = SimplePolygon.rotate^[A₁.length] p' := by
    have hlen : q'.numVertices = (SimplePolygon.rotate^[A₁.length] p').numVertices := by
      rw [iterate_rotate_numVertices]; simpa using congrArg List.length hrot_list
    refine simplePolygon_ext hlen fun l ↦ ?_
    have hl₁ : (l : ℕ) < (List.ofFn q'.toPolygon.vertices).length := by simp
    have hl₂ : (l : ℕ) < ((List.ofFn p'.toPolygon.vertices).rotate A₁.length).length := by
      simp [← hrot_list]
    have hg := congrArg (fun xs : List P ↦ xs[l.1]?) hrot_list
    rw [List.getElem?_eq_getElem hl₁, List.getElem?_eq_getElem hl₂, List.getElem_rotate] at hg
    simp only [List.getElem_ofFn, List.length_ofFn, Option.some.injEq] at hg
    rw [hg, iterate_rotate_vertices]; rfl
  rcases deltaEquiv_replaceComponent_subdivideAllEdgesSuffix hV i₀ p N₁ s₁ hs₁ n₁ le_rfl p le_rfl
      K rfl with ⟨K₁, hK₁_i₀, hK₁_other, hΔ₁⟩
  let rotIter : ℕ → PolygonalLink ℝ P m := fun d ↦ (fun L ↦ L.rotateComponent i₀)^[d] K₁
  have hrot_iter : ∀ d, DeltaEquiv K₁ (rotIter d) ∧
      (rotIter d).component i₀ = SimplePolygon.rotate^[d] p' ∧
      ∀ j ≠ i₀, (rotIter d).component j = K.component j := fun d ↦ by
    induction d with
    | zero => exact ⟨DeltaEquiv.refl _, hK₁_i₀, hK₁_other⟩
    | succ d ih =>
      rcases ih with ⟨ihΔ, ih_i₀, ih_other⟩
      refine ⟨ihΔ.trans (by
          simpa [rotIter, Function.iterate_succ_apply'] using
            DeltaEquiv.rotateComponent (rotIter d) i₀),
        (by dsimp only [rotIter]; rw [Function.iterate_succ_apply',
              PolygonalLink.component_rotateComponent_self, ih_i₀]
            exact (Function.iterate_succ_apply' SimplePolygon.rotate d p').symm),
        fun j hj ↦ (by dsimp only [rotIter]; rw [Function.iterate_succ_apply',
          PolygonalLink.component_rotateComponent_of_ne _ hj, ih_other j hj])⟩
  rcases hrot_iter A₁.length with ⟨hΔ_rot, hK₂_i₀, hK₂_other⟩
  have hbd : q.toPolygon.boundary ℝ = p.toPolygon.boundary ℝ := by
    simpa using (MapsBoundaryOriented.image_boundary h).symm
  let J := replaceComponent K i₀ q hbd
  rcases deltaEquiv_replaceComponent_subdivideAllEdgesSuffix hV i₀ q N₂ s₂ hs₂ n₂ le_rfl q le_rfl
      J (by simp [J, replaceComponent]) with ⟨K₃, hK₃_i₀, hK₃_other, hΔ₃⟩
  have hK₂₃ : rotIter A₁.length = K₃ := PolygonalLink.ext (funext fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; rw [hK₂_i₀, hK₃_i₀, ← hpq_rot]
    · rw [hK₂_other j hj, hK₃_other j hj]; simp [J, replaceComponent, hj])
  refine ⟨J, by simp [J, replaceComponent], fun j hj ↦ by simp [J, replaceComponent, hj],
    hΔ₁.trans (hΔ_rot.trans (hK₂₃ ▸ hΔ₃.symm))⟩

/-- If `id` maps the oriented boundary of every component of `K` onto that of `J` in a real
normed affine space of dimension at least `2`, then `DeltaEquiv K J`. -/
theorem DeltaEquiv.of_mapsBoundaryOriented_id {m : ℕ} (hV : 2 ≤ Module.finrank ℝ V)
    {K J : PolygonalLink ℝ P m}
    (h : ∀ i : Fin m, MapsBoundaryOriented id (K.component i) (J.component i)) :
    DeltaEquiv K J := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m), ∃ L : PolygonalLink ℝ P m,
      (∀ j : Fin m, (j : ℕ) < k → L.component j = J.component j) ∧
      (∀ j : Fin m, k ≤ (j : ℕ) → L.component j = K.component j) ∧ DeltaEquiv K L := by
    intro k hk; induction k with
    | zero => exact ⟨K, fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ ↦ rfl, DeltaEquiv.refl K⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨L, hL_lt, hL_ge, hΔ₁⟩
      let i₀ : Fin m := ⟨k, hk⟩
      have hi₀ : MapsBoundaryOriented id (L.component i₀) (J.component i₀) := by
        rw [hL_ge i₀ le_rfl]; exact h i₀
      rcases deltaEquiv_of_mapsBoundaryOriented_single hV L i₀ (J.component i₀) hi₀ with
        ⟨L', hL'_i₀, hL'_other, hΔ₂⟩
      refine ⟨L', fun j hj ↦ ?_, fun j hj ↦ ?_, hΔ₁.trans hΔ₂⟩
      · by_cases hjk : (j : ℕ) = k
        · rw [show j = i₀ from Fin.ext hjk, hL'_i₀]
        · rw [hL'_other j (Fin.ne_of_val_ne (by change (j : ℕ) ≠ k; omega))]
          exact hL_lt j (by omega)
      · rw [hL'_other j (Fin.ne_of_val_ne (by change (j : ℕ) ≠ k; omega))]; exact hL_ge j (by omega)
  rcases hstep m le_rfl with ⟨L, hL_lt, _, hΔ⟩
  rwa [show L = J from PolygonalLink.ext (funext fun j ↦ hL_lt j j.isLt)] at hΔ
end CommonRefinement
end PaperLib.KnotTheory
