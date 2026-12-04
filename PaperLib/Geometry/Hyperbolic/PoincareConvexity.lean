/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.Analysis.Complex.Circle

/-!
# Metric Betweenness, Poincaré Geodesic Convexity, and Closed Ideal Convex Hulls

This module develops metric betweenness, metrically convex subsets, and metric convex hulls on
arbitrary pseudometric and metric spaces, specializes them to the Poincaré open unit ball
`Metric.PoincareBall E` via the Beltrami–Klein projective bridge
  `PaperLib.Geometry.Hyperbolic.poincareToKlein`, and
establishes ideal boundary accumulation sets and closed ideal geodesic convex hulls on the complex
Poincaré disc `Metric.PoincareBall ℂ`.

## Main definitions

- `PaperLib.Geometry.Hyperbolic.IsMetricBetween`: triangle-inequality equality
  `dist u w + dist w v = dist u v` on a pseudometric space.
- `PaperLib.Geometry.Hyperbolic.IsMetricConvex`: closure of a subset under metric betweenness.
- `PaperLib.Geometry.Hyperbolic.metricConvexHull`: intersection of all metrically convex supersets.
- `PaperLib.Geometry.Hyperbolic.IsPoincareBetween`,
  `PaperLib.Geometry.Hyperbolic.IsPoincareGeodesicallyConvex`,
  `PaperLib.Geometry.Hyperbolic.poincareGeodesicHull`: specializations to `Metric.PoincareBall E`.
- `PaperLib.Geometry.Hyperbolic.idealBoundaryPts`: unit-circle accumulation set of a subset of
  `Metric.PoincareBall ℂ` in the ambient Euclidean closure.
- `PaperLib.Geometry.Hyperbolic.poincareIdealHull`: closed Poincaré ideal geodesic convex hull of
  a subset `E : Set Circle`, defined as the intersection of all closed, Poincaré-geodesically
  convex subsets of `Metric.PoincareBall ℂ` accumulating at every point of `E`.

## Main results

- `PaperLib.Geometry.Hyperbolic.isMetricBetween_of_isometry`,
  `PaperLib.Geometry.Hyperbolic.isMetricConvex_sInter`,
  `PaperLib.Geometry.Hyperbolic.IsMetricConvex.preimage_of_isometry`,
  `PaperLib.Geometry.Hyperbolic.IsMetricConvex.image_of_isometryEquiv`,
  `PaperLib.Geometry.Hyperbolic.metricConvexHull_minimal`,
  `PaperLib.Geometry.Hyperbolic.metricConvexHull_idem`: general metric convexity and hull API.
- `PaperLib.Geometry.Hyperbolic.isPoincareBetween_poincareToKlein_iff`,
  `PaperLib.Geometry.Hyperbolic.kleinBall_convexCombo_isMetricBetween`,
  `PaperLib.Geometry.Hyperbolic.continuous_coe_poincareBall`: Beltrami–Klein transfer, projective
  chord betweenness, and continuity of the Euclidean inclusion.
- `PaperLib.Geometry.Hyperbolic.isClosed_poincareIdealHull`,
  `PaperLib.Geometry.Hyperbolic.isPoincareGeodesicallyConvex_poincareIdealHull`,
  `PaperLib.Geometry.Hyperbolic.poincareIdealHull_minimal`,
  `PaperLib.Geometry.Hyperbolic.poincareIdealHull_negOne_one_eq`: closed ideal geodesic convex hull
  API and exact identification of the ideal hull of `{-1, 1}` as the real diameter.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, 1999. DOI: 10.1007/978-3-662-12494-9.
- A. F. Beardon, *Iteration of Rational Functions*, Graduate Texts in Mathematics 132, Springer,
  1991. DOI: 10.1007/978-1-4612-4422-6.
- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Graduate Texts in Mathematics
  149, Springer, 2006. DOI: 10.1007/978-0-387-47322-2.
-/

public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open Filter Set
open scoped InnerProductSpace Topology

namespace PaperLib.Geometry.Hyperbolic

/-! ### Part 1: General Metric Betweenness, Convexity, and Hulls -/

section MetricBetweenness

variable {α : Type*} [PseudoMetricSpace α]

/-- Metric betweenness `dist u w + dist w v = dist u v` on a pseudometric space. -/
@[expose] def IsMetricBetween (u v w : α) : Prop :=
  dist u w + dist w v = dist u v

/-- Definitional unfolding of `IsMetricBetween`. -/
lemma isMetricBetween_def (u v w : α) :
    IsMetricBetween u v w = (dist u w + dist w v = dist u v) := rfl

/-- Characterization of `IsMetricBetween` as equality in the triangle inequality. -/
@[simp, grind =] lemma isMetricBetween_iff (u v w : α) :
    IsMetricBetween u v w ↔ dist u w + dist w v = dist u v := Iff.rfl

/-- Every left endpoint `u` lies metrically between `u` and `v`. -/
theorem isMetricBetween_self_left (u v : α) : IsMetricBetween u v u := by
  simp only [isMetricBetween_iff, dist_self, zero_add]

/-- Every right endpoint `v` lies metrically between `u` and `v`. -/
theorem isMetricBetween_self_right (u v : α) : IsMetricBetween u v v := by
  simp only [isMetricBetween_iff, dist_self, add_zero]

/-- Metric betweenness is symmetric in its endpoints `u` and `v`. -/
theorem isMetricBetween_comm (u v w : α) :
    IsMetricBetween u v w ↔ IsMetricBetween v u w := by
  simp only [isMetricBetween_iff, dist_comm u w, dist_comm w v, dist_comm u v, add_comm]

/-- Every isometry between pseudometric spaces preserves metric betweenness. -/
theorem isMetricBetween_of_isometry {β : Type*} [PseudoMetricSpace β] {f : α → β}
    (hf : Isometry f) {u v w : α} (h : IsMetricBetween u v w) :
    IsMetricBetween (f u) (f v) (f w) := by
  simpa only [isMetricBetween_iff, hf.dist_eq] using h

end MetricBetweenness

section MetricBetweennessStrict

variable {α : Type*} [MetricSpace α]

/-- In a metric space, the only point metrically between `u` and `u` is `u` itself. -/
theorem isMetricBetween_eq_of_eq {u w : α} (h : IsMetricBetween u u w) : w = u := by
  rw [isMetricBetween_iff, dist_self, dist_comm u w] at h
  exact eq_of_dist_eq_zero (by linarith [dist_nonneg (x := w) (y := u)])

end MetricBetweennessStrict

section MetricConvexity

variable {α : Type*} [PseudoMetricSpace α]

/-- A subset `S` of a pseudometric space is metrically convex if it contains every point lying
metrically between any two points of `S`. -/
@[expose] def IsMetricConvex (S : Set α) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w : α⦄, IsMetricBetween u v w → w ∈ S

/-- Definitional unfolding of `IsMetricConvex`. -/
lemma isMetricConvex_def (S : Set α) :
    IsMetricConvex S =
      (∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w : α⦄, IsMetricBetween u v w → w ∈ S) := rfl

/-- Logical characterization of `IsMetricConvex`. -/
lemma isMetricConvex_iff (S : Set α) :
    IsMetricConvex S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w : α⦄, IsMetricBetween u v w → w ∈ S := Iff.rfl

/-- The empty subset of a pseudometric space is metrically convex. -/
theorem isMetricConvex_empty : IsMetricConvex (∅ : Set α) := fun _ hu ↦ hu.elim

/-- The full space `Set.univ` is metrically convex. -/
theorem isMetricConvex_univ : IsMetricConvex (Set.univ : Set α) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Arbitrary `sInter` intersections of metrically convex sets are metrically convex. -/
theorem isMetricConvex_sInter {𝒞 : Set (Set α)} (h𝒞 : ∀ S ∈ 𝒞, IsMetricConvex S) :
    IsMetricConvex (⋂₀ 𝒞) :=
  fun _ hu _ hv _ hbw S hS ↦ h𝒞 S hS (hu S hS) (hv S hS) hbw

/-- Arbitrary indexed intersections of metrically convex sets are metrically convex. -/
theorem isMetricConvex_iInter {ι : Sort*} {S : ι → Set α} (hS : ∀ i, IsMetricConvex (S i)) :
    IsMetricConvex (⋂ i, S i) :=
  fun _ hu _ hv _ hbw ↦
    Set.mem_iInter.mpr fun i ↦ hS i (Set.mem_iInter.mp hu i) (Set.mem_iInter.mp hv i) hbw

/-- The binary intersection of two metrically convex sets is metrically convex. -/
theorem IsMetricConvex.inter {S T : Set α} (hS : IsMetricConvex S) (hT : IsMetricConvex T) :
    IsMetricConvex (S ∩ T) :=
  fun _ hu _ hv _ hbw ↦ ⟨hS hu.1 hv.1 hbw, hT hu.2 hv.2 hbw⟩

/-- The preimage of a metrically convex set under any isometry is metrically convex. -/
theorem IsMetricConvex.preimage_of_isometry {β : Type*} [PseudoMetricSpace β] {S : Set β}
    (hS : IsMetricConvex S) {f : α → β} (hf : Isometry f) : IsMetricConvex (f ⁻¹' S) :=
  fun _ hu _ hv _ hbw ↦ hS hu hv (isMetricBetween_of_isometry hf hbw)

/-- The image of a metrically convex set under any isometric equivalence is metrically convex. -/
theorem IsMetricConvex.image_of_isometryEquiv {β : Type*} [PseudoMetricSpace β] {S : Set α}
    (hS : IsMetricConvex S) (f : α ≃ᵢ β) : IsMetricConvex (f '' S) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w hbw
  have hbw' : IsMetricBetween u v (f.symm w) := by
    simpa only [f.symm_apply_apply] using isMetricBetween_of_isometry f.symm.isometry hbw
  exact ⟨f.symm w, hS hu hv hbw', f.apply_symm_apply w⟩

end MetricConvexity

section MetricConvexityStrict

variable {α : Type*} [MetricSpace α]

/-- Every singleton `{u}` in a metric space is metrically convex. -/
theorem isMetricConvex_singleton (u : α) : IsMetricConvex ({u} : Set α) := by
  rintro x rfl y rfl w hbw
  exact isMetricBetween_eq_of_eq hbw

end MetricConvexityStrict

section MetricConvexHull

variable {α : Type*} [PseudoMetricSpace α]

/-- Metric convex hull of `A`, defined as the intersection of all metrically convex supersets
of `A`. -/
@[expose] def metricConvexHull (A : Set α) : Set α :=
  ⋂₀ {S : Set α | A ⊆ S ∧ IsMetricConvex S}

/-- Definitional unfolding of `metricConvexHull`. -/
lemma metricConvexHull_def (A : Set α) :
    metricConvexHull A = ⋂₀ {S : Set α | A ⊆ S ∧ IsMetricConvex S} := rfl

/-- Membership characterization for `metricConvexHull`. -/
lemma mem_metricConvexHull_iff (A : Set α) (w : α) :
    w ∈ metricConvexHull A ↔ ∀ S : Set α, A ⊆ S → IsMetricConvex S → w ∈ S :=
  ⟨fun hw S hAS hS ↦ hw S ⟨hAS, hS⟩, fun h S ⟨hAS, hS⟩ ↦ h S hAS hS⟩

/-- Every subset `A` is contained in `metricConvexHull A`. -/
theorem subset_metricConvexHull (A : Set α) : A ⊆ metricConvexHull A :=
  fun _ hu ↦ (mem_metricConvexHull_iff A _).mpr fun _ hAS _ ↦ hAS hu

/-- For every subset `A`, `metricConvexHull A` is metrically convex. -/
theorem isMetricConvex_metricConvexHull (A : Set α) : IsMetricConvex (metricConvexHull A) :=
  isMetricConvex_sInter fun _ hS ↦ hS.2

/-- Minimality of `metricConvexHull A` among metrically convex supersets of `A`. -/
theorem metricConvexHull_minimal {A S : Set α} (hAS : A ⊆ S) (hS : IsMetricConvex S) :
    metricConvexHull A ⊆ S :=
  fun _ hw ↦ (mem_metricConvexHull_iff A _).mp hw S hAS hS

/-- Monotonicity of `metricConvexHull` with respect to subset inclusion. -/
@[gcongr] theorem metricConvexHull_mono {A B : Set α} (hAB : A ⊆ B) :
    metricConvexHull A ⊆ metricConvexHull B :=
  metricConvexHull_minimal (hAB.trans (subset_metricConvexHull B))
    (isMetricConvex_metricConvexHull B)

/-- A metrically convex subset equals its own metric convex hull. -/
theorem metricConvexHull_eq_self {S : Set α} (hS : IsMetricConvex S) :
    metricConvexHull S = S :=
  Set.Subset.antisymm (metricConvexHull_minimal Set.Subset.rfl hS) (subset_metricConvexHull S)

/-- Idempotence of `metricConvexHull`. -/
@[simp, grind =] theorem metricConvexHull_idem (A : Set α) :
    metricConvexHull (metricConvexHull A) = metricConvexHull A :=
  metricConvexHull_eq_self (isMetricConvex_metricConvexHull A)

/-- The metric convex hull of `∅` is `∅`. -/
@[simp, grind =] theorem metricConvexHull_empty : metricConvexHull (∅ : Set α) = ∅ :=
  metricConvexHull_eq_self isMetricConvex_empty

/-- The metric convex hull of `Set.univ` is `Set.univ`. -/
@[simp, grind =] theorem metricConvexHull_univ : metricConvexHull (Set.univ : Set α) = Set.univ :=
  metricConvexHull_eq_self isMetricConvex_univ

end MetricConvexHull

section MetricConvexHullStrict

variable {α : Type*} [MetricSpace α]

/-- In a metric space, the metric convex hull of a singleton is that singleton. -/
@[simp, grind =] theorem metricConvexHull_singleton (u : α) :
    metricConvexHull ({u} : Set α) = {u} :=
  metricConvexHull_eq_self (isMetricConvex_singleton u)

end MetricConvexHullStrict

/-! ### Part 2: Poincaré Ball Specialization and Beltrami–Klein Bridge -/

section PoincareBall

/-- Intrinsic Poincaré metric betweenness on `Metric.PoincareBall E`. -/
abbrev IsPoincareBetween {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  IsMetricBetween (α := Metric.PoincareBall E)

/-- Intrinsic Poincaré geodesic convexity on `Metric.PoincareBall E`. -/
abbrev IsPoincareGeodesicallyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  IsMetricConvex (α := Metric.PoincareBall E)

/-- Intrinsic Poincaré geodesic convex hull on `Metric.PoincareBall E`. -/
noncomputable abbrev poincareGeodesicHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  metricConvexHull (α := Metric.PoincareBall E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Logical characterization of `IsPoincareGeodesicallyConvex`. -/
lemma isPoincareGeodesicallyConvex_iff (S : Set (Metric.PoincareBall E)) :
    IsPoincareGeodesicallyConvex S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w : Metric.PoincareBall E⦄,
        IsPoincareBetween u v w → w ∈ S := Iff.rfl

/-- Membership characterization for `poincareGeodesicHull`. -/
lemma mem_poincareGeodesicHull_iff (A : Set (Metric.PoincareBall E)) (w : Metric.PoincareBall E) :
    w ∈ poincareGeodesicHull A ↔
      ∀ S : Set (Metric.PoincareBall E), A ⊆ S → IsPoincareGeodesicallyConvex S → w ∈ S :=
  mem_metricConvexHull_iff A w

/-- Metric betweenness in `Metric.PoincareBall E` is equivalent to Cayley–Klein metric betweenness
in `PaperLib.Geometry.Hyperbolic.KleinBall E` under
  `PaperLib.Geometry.Hyperbolic.poincareToKlein`. -/
theorem isPoincareBetween_poincareToKlein_iff (u v w : Metric.PoincareBall E) :
    IsPoincareBetween u v w ↔
      IsMetricBetween (PaperLib.Geometry.Hyperbolic.poincareToKlein u)
        (PaperLib.Geometry.Hyperbolic.poincareToKlein v)
        (PaperLib.Geometry.Hyperbolic.poincareToKlein w) := by
  dsimp only [IsPoincareBetween]
  rw [isMetricBetween_iff, isMetricBetween_iff, PaperLib.Geometry.Hyperbolic.dist_poincareToKlein,
    PaperLib.Geometry.Hyperbolic.dist_poincareToKlein,
      PaperLib.Geometry.Hyperbolic.dist_poincareToKlein]
  constructor <;> intro h <;> linarith

/-- Any Euclidean convex combination of two points of `PaperLib.Geometry.Hyperbolic.KleinBall E`
  lies in the open unit
ball `Metric.ball (0 : E) 1`. -/
theorem kleinBall_convexCombo_mem_ball (u v : PaperLib.Geometry.Hyperbolic.KleinBall E) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • u.toBall.1 + t • v.toBall.1 ∈ Metric.ball (0 : E) 1 := by
  rw [mem_ball_zero_iff]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hu : ‖u.toBall.1‖ < 1 := u.norm_lt_one
  have hv : ‖v.toBall.1‖ < 1 := v.norm_lt_one
  calc
    ‖(1 - t) • u.toBall.1 + t • v.toBall.1‖
      ≤ ‖(1 - t) • u.toBall.1‖ + ‖t • v.toBall.1‖ := norm_add_le _ _
    _ = (1 - t) * ‖u.toBall.1‖ + t * ‖v.toBall.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
    _ < (1 - t) * 1 + t * 1 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · linarith
          · nlinarith
    _ = 1 := by ring

/-- In the Beltrami–Klein ball `PaperLib.Geometry.Hyperbolic.KleinBall E`, any point on the
  Euclidean chord joining `u`
and `v` lies metrically between `u` and `v`. -/
theorem kleinBall_convexCombo_isMetricBetween {u v w : PaperLib.Geometry.Hyperbolic.KleinBall E}
  {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : w.toBall.1 = (1 - t) • u.toBall.1 + t • v.toBall.1) :
    IsMetricBetween u v w := by
  let p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
    PaperLib.Geometry.Hyperbolic.hyperboloidToKlein.symm u
  let q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
    PaperLib.Geometry.Hyperbolic.hyperboloidToKlein.symm v
  let r : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
    PaperLib.Geometry.Hyperbolic.hyperboloidToKlein.symm w
  have hsu : 0 < Real.sqrt (1 - ‖u.toBall.1‖ ^ 2) := Real.sqrt_pos.mpr u.one_sub_norm_sq_pos
  have hsv : 0 < Real.sqrt (1 - ‖v.toBall.1‖ ^ 2) := Real.sqrt_pos.mpr v.one_sub_norm_sq_pos
  have hsw : 0 < Real.sqrt (1 - ‖w.toBall.1‖ ^ 2) := Real.sqrt_pos.mpr w.one_sub_norm_sq_pos
  let a : ℝ := (1 - t) * Real.sqrt (1 - ‖u.toBall.1‖ ^ 2) / Real.sqrt (1 - ‖w.toBall.1‖ ^ 2)
  let b : ℝ := t * Real.sqrt (1 - ‖v.toBall.1‖ ^ 2) / Real.sqrt (1 - ‖w.toBall.1‖ ^ 2)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hsu.le) hsw.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg ht.1 hsv.le) hsw.le
  have hr_eq :
      (r.toHyperboloid : ℝ × E) =
        a • (p.toHyperboloid : ℝ × E) + b • (q.toHyperboloid : ℝ × E) := by
    apply Prod.ext
    · simp only [p, q, r, PaperLib.Geometry.Hyperbolic.val_hyperboloidToKlein_symm, Prod.fst_add,
      Prod.smul_fst,
        smul_eq_mul, a, b]
      field_simp [hsu.ne', hsv.ne', hsw.ne']
      ring
    · simp only [p, q, r, PaperLib.Geometry.Hyperbolic.val_hyperboloidToKlein_symm, Prod.snd_add,
      Prod.smul_snd,
        smul_smul]
      have ha' : a * (Real.sqrt (1 - ‖u.toBall.1‖ ^ 2))⁻¹ =
          (Real.sqrt (1 - ‖w.toBall.1‖ ^ 2))⁻¹ * (1 - t) := by
        dsimp only [a]
        field_simp [hsu.ne', hsw.ne']
      have hb' : b * (Real.sqrt (1 - ‖v.toBall.1‖ ^ 2))⁻¹ =
          (Real.sqrt (1 - ‖w.toBall.1‖ ^ 2))⁻¹ * t := by
        dsimp only [b]
        field_simp [hsv.ne', hsw.ne']
      rw [ha', hb', ← smul_smul, ← smul_smul, ← smul_add, ← hw]
  have hpp : TauCeti.lorentzForm (p.toHyperboloid : ℝ × E) (p.toHyperboloid : ℝ × E) = -1 :=
    p.lorentzForm_self_eq_neg_one
  have hqq : TauCeti.lorentzForm (q.toHyperboloid : ℝ × E) (q.toHyperboloid : ℝ × E) = -1 :=
    q.lorentzForm_self_eq_neg_one
  have hrr : TauCeti.lorentzForm (r.toHyperboloid : ℝ × E) (r.toHyperboloid : ℝ × E) = -1 :=
    r.lorentzForm_self_eq_neg_one
  have hpq : TauCeti.lorentzForm (p.toHyperboloid : ℝ × E) (q.toHyperboloid : ℝ × E) =
      -Real.cosh (dist p q) := by
    linarith [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist p q]
  have hqp : TauCeti.lorentzForm (q.toHyperboloid : ℝ × E) (p.toHyperboloid : ℝ × E) =
      -Real.cosh (dist p q) := by
    rw [TauCeti.lorentzForm_comm, hpq]
  have hquad : a ^ 2 + 2 * a * b * Real.cosh (dist p q) + b ^ 2 = 1 := by
    have hrr' := hrr
    rw [hr_eq] at hrr'
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hpp, hqq, hpq, hqp] at hrr'
    linarith
  have hpr : Real.cosh (dist p r) = a + b * Real.cosh (dist p q) := by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist, hr_eq]
    simp only [map_add, map_smul, smul_eq_mul, hpp, hpq]
    ring
  have hrq : Real.cosh (dist r q) = a * Real.cosh (dist p q) + b := by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist, hr_eq]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hqq, hpq]
    ring
  have hspr : Real.sinh (dist p r) = b * Real.sinh (dist p q) := by
    refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr dist_nonneg)
      (mul_nonneg hb (Real.sinh_nonneg_iff.mpr dist_nonneg))).mp ?_
    rw [Real.sinh_sq, hpr, mul_pow, Real.sinh_sq]
    linear_combination hquad
  have hsrq : Real.sinh (dist r q) = a * Real.sinh (dist p q) := by
    refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr dist_nonneg)
      (mul_nonneg ha (Real.sinh_nonneg_iff.mpr dist_nonneg))).mp ?_
    rw [Real.sinh_sq, hrq, mul_pow, Real.sinh_sq]
    linear_combination hquad
  have hcosh_sum : Real.cosh (dist p r + dist r q) = Real.cosh (dist p q) := by
    rw [Real.cosh_add, hpr, hrq, hspr, hsrq]
    have hs2 : Real.sinh (dist p q) ^ 2 = Real.cosh (dist p q) ^ 2 - 1 := Real.sinh_sq _
    linear_combination a * b * hs2 + Real.cosh (dist p q) * hquad
  have hdist : dist p r + dist r q = dist p q := by
    have h := congrArg Real.arcosh hcosh_sum
    rwa [Real.arcosh_cosh (add_nonneg dist_nonneg dist_nonneg),
      Real.arcosh_cosh dist_nonneg] at h
  rw [isMetricBetween_iff]
  simpa only [p, q, r, PaperLib.Geometry.Hyperbolic.hyperboloidToKlein.symm.isometry.dist_eq]
    using hdist

/-- The underlying Euclidean inclusion `Metric.PoincareBall E → E` is continuous. -/
@[fun_prop] theorem continuous_coe_poincareBall :
    Continuous (fun u : Metric.PoincareBall E ↦ (u.toBall : E)) := by
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨Real.arsinh ε, Real.arsinh_pos_iff.mpr hε, ?_⟩
  intro v hv
  have hprod_le : (1 - ‖v.1‖ ^ 2) * (1 - ‖u.1‖ ^ 2) ≤ 1 := by
    have hv_pos : 0 < 1 - ‖v.1‖ ^ 2 := v.one_sub_norm_sq_pos
    have hu_pos : 0 < 1 - ‖u.1‖ ^ 2 := u.one_sub_norm_sq_pos
    have hv_le : 1 - ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.1]
    have hu_le : 1 - ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt ((1 - ‖v.1‖ ^ 2) * (1 - ‖u.1‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos v.one_sub_norm_sq_pos u.one_sub_norm_sq_pos)
  have hsqrt_le : Real.sqrt ((1 - ‖v.1‖ ^ 2) * (1 - ‖u.1‖ ^ 2)) ≤ 1 :=
    Real.sqrt_le_one.mpr hprod_le
  have hdist_le : dist (v.toBall : E) (u.toBall : E) ≤ Real.sinh (dist v u) := by
    rw [Metric.PoincareBall.dist_eq, Real.sinh_arsinh, le_div_iff₀ hsqrt_pos]
    exact mul_le_of_le_one_right dist_nonneg hsqrt_le
  have hsinh_lt : Real.sinh (dist v u) < ε := by
    simpa only [Real.sinh_arsinh] using Real.sinh_strictMono hv
  exact hdist_le.trans_lt hsinh_lt

end PoincareBall

/-! ### Part 3: Ideal Boundary Accumulation and Closed Ideal Geodesic Convex Hulls -/

section PoincareIdealHull

/-- Ideal boundary accumulation set of `S : Set (Metric.PoincareBall ℂ)`, consisting of unit-circle
points in the ambient Euclidean closure of `S`. -/
@[expose] def idealBoundaryPts (S : Set (Metric.PoincareBall ℂ)) : Set Circle :=
  {ζ : Circle | (ζ : ℂ) ∈ closure ((fun u : Metric.PoincareBall ℂ ↦ (u.toBall : ℂ)) '' S)}

/-- Definitional unfolding of `idealBoundaryPts`. -/
lemma idealBoundaryPts_def (S : Set (Metric.PoincareBall ℂ)) :
    idealBoundaryPts S =
      {ζ : Circle | (ζ : ℂ) ∈ closure ((fun u : Metric.PoincareBall ℂ ↦ (u.toBall : ℂ)) '' S)} :=
  rfl

/-- Membership characterization for `idealBoundaryPts`. -/
@[simp, grind =] lemma mem_idealBoundaryPts_iff (S : Set (Metric.PoincareBall ℂ)) (ζ : Circle) :
    ζ ∈ idealBoundaryPts S ↔
      (ζ : ℂ) ∈ closure ((fun u : Metric.PoincareBall ℂ ↦ (u.toBall : ℂ)) '' S) := Iff.rfl

/-- The empty subset of `Metric.PoincareBall ℂ` has empty ideal boundary accumulation set. -/
@[simp, grind =] theorem idealBoundaryPts_empty :
    idealBoundaryPts (∅ : Set (Metric.PoincareBall ℂ)) = ∅ := by
  ext ζ
  simp only [mem_idealBoundaryPts_iff, Set.image_empty, closure_empty, Set.mem_empty_iff_false]

/-- Monotonicity of `idealBoundaryPts` under subset inclusion. -/
@[gcongr] theorem idealBoundaryPts_mono {S T : Set (Metric.PoincareBall ℂ)} (hST : S ⊆ T) :
    idealBoundaryPts S ⊆ idealBoundaryPts T :=
  fun _ hζ ↦ closure_mono (Set.image_mono hST) hζ

/-- `idealBoundaryPts` distributes over binary unions. -/
theorem idealBoundaryPts_union (S T : Set (Metric.PoincareBall ℂ)) :
    idealBoundaryPts (S ∪ T) = idealBoundaryPts S ∪ idealBoundaryPts T := by
  ext ζ
  simp only [mem_idealBoundaryPts_iff, Set.image_union, closure_union, Set.mem_union]

/-- The ideal boundary accumulation set of the entire Poincaré disc is `Set.univ`. -/
@[simp, grind =] theorem idealBoundaryPts_univ :
    idealBoundaryPts (Set.univ : Set (Metric.PoincareBall ℂ)) = Set.univ := by
  have himg :
      (fun u : Metric.PoincareBall ℂ ↦ (u.toBall : ℂ)) '' Set.univ = Metric.ball (0 : ℂ) 1 := by
    ext z
    exact ⟨fun ⟨u, _, hu⟩ ↦ hu ▸ u.toBall.2,
      fun hz ↦ ⟨Metric.PoincareBall.ofBall ⟨z, hz⟩, Set.mem_univ _, rfl⟩⟩
  ext ζ
  simp only [mem_idealBoundaryPts_iff, himg, closure_ball (0 : ℂ) one_ne_zero,
    Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_rfl, Set.mem_univ]

/-- Closed Poincaré ideal geodesic convex hull of `E : Set Circle`, defined as the intersection of
all closed, Poincaré-geodesically convex subsets of `Metric.PoincareBall ℂ` accumulating at every
point of `E`. -/
@[expose] def poincareIdealHull (E : Set Circle) : Set (Metric.PoincareBall ℂ) :=
  ⋂₀ {S : Set (Metric.PoincareBall ℂ) |
    IsClosed S ∧ IsPoincareGeodesicallyConvex S ∧ E ⊆ idealBoundaryPts S}

/-- Definitional unfolding of `poincareIdealHull`. -/
lemma poincareIdealHull_def (E : Set Circle) :
    poincareIdealHull E =
      ⋂₀ {S : Set (Metric.PoincareBall ℂ) |
        IsClosed S ∧ IsPoincareGeodesicallyConvex S ∧ E ⊆ idealBoundaryPts S} := rfl

/-- Membership characterization for `poincareIdealHull`. -/
lemma mem_poincareIdealHull_iff (E : Set Circle) (u : Metric.PoincareBall ℂ) :
    u ∈ poincareIdealHull E ↔
      ∀ S : Set (Metric.PoincareBall ℂ),
        IsClosed S → IsPoincareGeodesicallyConvex S → E ⊆ idealBoundaryPts S → u ∈ S :=
  ⟨fun hu S hclosed hconv hE ↦ hu S ⟨hclosed, hconv, hE⟩,
    fun h S ⟨hclosed, hconv, hE⟩ ↦ h S hclosed hconv hE⟩

/-- For every `E : Set Circle`, `poincareIdealHull E` is closed in `Metric.PoincareBall ℂ`. -/
theorem isClosed_poincareIdealHull (E : Set Circle) : IsClosed (poincareIdealHull E) :=
  isClosed_sInter fun _ hS ↦ hS.1

/-- For every `E : Set Circle`, `poincareIdealHull E` is Poincaré-geodesically convex. -/
theorem isPoincareGeodesicallyConvex_poincareIdealHull (E : Set Circle) :
    IsPoincareGeodesicallyConvex (poincareIdealHull E) :=
  isMetricConvex_sInter fun _ hS ↦ hS.2.1

/-- Monotonicity of `poincareIdealHull` with respect to ideal boundary inclusion. -/
@[gcongr] theorem poincareIdealHull_mono {E F : Set Circle} (hEF : E ⊆ F) :
    poincareIdealHull E ⊆ poincareIdealHull F :=
  fun _ hu ↦ (mem_poincareIdealHull_iff F _).mpr fun S hclosed hconv hF ↦
    (mem_poincareIdealHull_iff E _).mp hu S hclosed hconv (hEF.trans hF)

/-- Minimality of `poincareIdealHull E` among closed Poincaré-geodesically convex sets accumulating
at every point of `E`. -/
theorem poincareIdealHull_minimal {E : Set Circle} {S : Set (Metric.PoincareBall ℂ)}
    (hclosed : IsClosed S) (hS : IsPoincareGeodesicallyConvex S) (hES : E ⊆ idealBoundaryPts S) :
    poincareIdealHull E ⊆ S :=
  fun _ hu ↦ (mem_poincareIdealHull_iff E _).mp hu S hclosed hS hES

/-- The closed Poincaré ideal geodesic convex hull of `∅` is `∅`. -/
@[simp, grind =] theorem poincareIdealHull_empty :
    poincareIdealHull (∅ : Set Circle) = ∅ :=
  Set.eq_empty_of_subset
    (poincareIdealHull_minimal isClosed_empty isMetricConvex_empty (Set.empty_subset _)) rfl

end PoincareIdealHull

/-! ### Part 4: Explicit Radial and Ideal Hull Witnesses on `Metric.PoincareBall ℂ` -/

section PoincareWitnesses

/-- The origin `0` in `Metric.PoincareBall ℂ`. -/
@[expose] noncomputable def poincareZero : Metric.PoincareBall ℂ :=
  Metric.PoincareBall.ofBall ⟨0, by simp⟩

/-- Definitional unfolding of `poincareZero`. -/
lemma poincareZero_def :
    poincareZero = Metric.PoincareBall.ofBall ⟨(0 : ℂ), by simp⟩ := rfl

/-- Underlying complex coordinate of `poincareZero`. -/
@[simp, grind =] lemma val_poincareZero : poincareZero.1 = 0 := rfl

/-- The positive radial point `1 / 2` in `Metric.PoincareBall ℂ`. -/
@[expose] noncomputable def poincarePosHalf : Metric.PoincareBall ℂ :=
  Metric.PoincareBall.ofBall ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩

/-- Definitional unfolding of `poincarePosHalf`. -/
lemma poincarePosHalf_def :
    poincarePosHalf =
      Metric.PoincareBall.ofBall ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩ := rfl

/-- Underlying complex coordinate of `poincarePosHalf`. -/
@[simp, grind =] lemma val_poincarePosHalf : poincarePosHalf.1 = 1 / 2 := rfl

/-- The negative radial point `-1 / 2` in `Metric.PoincareBall ℂ`. -/
@[expose] noncomputable def poincareNegHalf : Metric.PoincareBall ℂ :=
  Metric.PoincareBall.ofBall ⟨(-(1 / 2) : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩

/-- Definitional unfolding of `poincareNegHalf`. -/
lemma poincareNegHalf_def :
    poincareNegHalf =
      Metric.PoincareBall.ofBall ⟨(-(1 / 2) : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩ := rfl

/-- Underlying complex coordinate of `poincareNegHalf`. -/
@[simp, grind =] lemma val_poincareNegHalf : poincareNegHalf.1 = -(1 / 2) := rfl

/-- Non-triviality witness: `poincareZero ≠ poincarePosHalf`. -/
theorem poincareZero_ne_poincarePosHalf : poincareZero ≠ poincarePosHalf := by
  intro h
  have hv := congrArg Subtype.val h
  simp only [val_poincareZero, val_poincarePosHalf] at hv
  norm_num at hv

/-- Negative betweenness witness: `poincarePosHalf` does not lie between `poincareZero` and
itself. -/
theorem not_isPoincareBetween_zero_zero_posHalf :
    ¬ IsPoincareBetween poincareZero poincareZero poincarePosHalf :=
  fun h ↦ poincareZero_ne_poincarePosHalf (isMetricBetween_eq_of_eq h).symm

private lemma dist_poincareZero_of_norm_half {u : Metric.PoincareBall ℂ} (hu : ‖u.1‖ = 1 / 2) :
    dist u poincareZero = Real.arsinh (1 / Real.sqrt 3) := by
  rw [Metric.PoincareBall.dist_eq, val_poincareZero, dist_zero_right, hu, norm_zero]
  congr 1
  have hsq : (1 - (1 / 2 : ℝ) ^ 2) * (1 - (0 : ℝ) ^ 2) = 3 / 4 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), hsqrt4]
  field_simp

/-- Positive Poincaré betweenness witness: `0` lies on the hyperbolic geodesic segment joining
`-1/2` to `1/2` in `Metric.PoincareBall ℂ`. -/
theorem isPoincareBetween_negHalf_posHalf_zero :
    IsPoincareBetween poincareNegHalf poincarePosHalf poincareZero := by
  have h1 : dist poincareNegHalf poincareZero = Real.arsinh (1 / Real.sqrt 3) :=
    dist_poincareZero_of_norm_half (by rw [val_poincareNegHalf]; norm_num)
  have h2 : dist poincareZero poincarePosHalf = Real.arsinh (1 / Real.sqrt 3) := by
    rw [dist_comm]
    exact dist_poincareZero_of_norm_half (by rw [val_poincarePosHalf]; norm_num)
  have h3 : dist poincareNegHalf poincarePosHalf = Real.arsinh (4 / 3) := by
    rw [Metric.PoincareBall.dist_eq, val_poincareNegHalf, val_poincarePosHalf]
    congr 1
    have hd : dist (-(1 / 2) : ℂ) (1 / 2 : ℂ) = 1 := by
      rw [dist_eq_norm, show (-(1 / 2) : ℂ) - (1 / 2 : ℂ) = -1 by ring, norm_neg, norm_one]
    have hn1 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hsq : (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) = (3 / 4 : ℝ) ^ 2 := by norm_num
    rw [hd, hn1, hn2, hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  change dist poincareNegHalf poincareZero + dist poincareZero poincarePosHalf =
    dist poincareNegHalf poincarePosHalf
  rw [h1, h2, h3, ← two_mul]
  apply Real.sinh_injective
  rw [Real.sinh_two_mul, Real.sinh_arsinh, Real.cosh_arsinh, Real.sinh_arsinh]
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs : 1 + (1 / Real.sqrt 3) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hs, Real.sqrt_sq (by positivity)]
  field_simp [hsqrt3_pos.ne']
  linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Negative geodesic-convexity witness: `{-1/2, 1/2}` omits its midpoint `0` and is not
Poincaré-geodesically convex. -/
theorem not_isPoincareGeodesicallyConvex_pair :
    ¬ IsPoincareGeodesicallyConvex ({poincareNegHalf, poincarePosHalf} :
      Set (Metric.PoincareBall ℂ)) := by
  intro hconv
  rcases hconv (Or.inl rfl) (Or.inr rfl) isPoincareBetween_negHalf_posHalf_zero with h0 | h1
  · have hv := congrArg Subtype.val h0
    simp only [val_poincareZero, val_poincareNegHalf] at hv
    norm_num at hv
  · have hv := congrArg Subtype.val h1
    simp only [val_poincareZero, val_poincarePosHalf] at hv
    norm_num at hv

/-- The origin `0` belongs to the Poincaré geodesic convex hull of `{-1/2, 1/2}`. -/
theorem poincareZero_mem_poincareGeodesicHull_pair :
    poincareZero ∈ poincareGeodesicHull ({poincareNegHalf, poincarePosHalf} :
      Set (Metric.PoincareBall ℂ)) :=
  (mem_poincareGeodesicHull_iff _ _).mpr fun _ hsub hconv ↦
    hconv (hsub (Or.inl rfl)) (hsub (Or.inr rfl)) isPoincareBetween_negHalf_posHalf_zero

private lemma isClosed_realDiameter :
    IsClosed {u : Metric.PoincareBall ℂ | u.1.im = 0} := by
  have hcont : Continuous (fun u : Metric.PoincareBall ℂ ↦ u.1.im) :=
    Complex.continuous_im.comp continuous_coe_poincareBall
  exact isClosed_singleton.preimage hcont

private lemma negOne_one_subset_idealBoundaryPts_realDiameter :
    ({(-1 : Circle), (1 : Circle)} : Set Circle) ⊆
      idealBoundaryPts {u : Metric.PoincareBall ℂ | u.1.im = 0} := by
  intro ζ hζ
  rw [mem_idealBoundaryPts_iff, Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_pos : 0 < 1 - δ := by linarith
  have hr_lt_one : 1 - δ < 1 := by linarith
  rcases hζ with rfl | rfl
  · have hmem : (-(1 - δ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt_one
    refine ⟨(-(1 - δ : ℝ) : ℂ),
      ⟨Metric.PoincareBall.ofBall ⟨(-(1 - δ : ℝ) : ℂ), hmem⟩, by simp, rfl⟩, ?_⟩
    rw [Circle.coe_neg, Circle.coe_one, dist_eq_norm]
    have hsub : (-1 : ℂ) - (-(1 - δ : ℝ) : ℂ) = (-(δ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt_ε
  · have hmem : ((1 - δ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt_one
    refine ⟨((1 - δ : ℝ) : ℂ),
      ⟨Metric.PoincareBall.ofBall ⟨((1 - δ : ℝ) : ℂ), hmem⟩, by simp, rfl⟩, ?_⟩
    rw [Circle.coe_one, dist_eq_norm]
    have hsub : (1 : ℂ) - ((1 - δ : ℝ) : ℂ) = (δ : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt_ε

private lemma dist_realPart_lt_of_im_ne_zero {z w : Metric.PoincareBall ℂ} (hz : z.1.im = 0)
    (hw : w.1.im ≠ 0) :
    let hw0 : (w.1.re : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm w.1).trans_lt w.norm_lt_one
    dist z (Metric.PoincareBall.ofBall ⟨(w.1.re : ℂ), hw0⟩) < dist z w := by
  intro hw0
  set w0 : Metric.PoincareBall ℂ := Metric.PoincareBall.ofBall ⟨(w.1.re : ℂ), hw0⟩
  have him_pos : 0 < w.1.im ^ 2 := sq_pos_of_ne_zero hw
  have hnorm_lt : ‖w0.1‖ ^ 2 < ‖w.1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [w0, Metric.PoincareBall.val_ofBall, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have hd_sq_lt : dist z.1 w0.1 ^ 2 < dist z.1 w.1 ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [w0, Metric.PoincareBall.val_ofBall, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, hz]
    nlinarith
  have hd_lt : dist z.1 w0.1 < dist z.1 w.1 := by
    nlinarith [dist_nonneg (x := z.1) (y := w0.1), dist_nonneg (x := z.1) (y := w.1)]
  have hden_lt :
      Real.sqrt ((1 - ‖z.1‖ ^ 2) * (1 - ‖w.1‖ ^ 2)) <
        Real.sqrt ((1 - ‖z.1‖ ^ 2) * (1 - ‖w0.1‖ ^ 2)) := by
    refine Real.sqrt_lt_sqrt (mul_pos z.one_sub_norm_sq_pos w.one_sub_norm_sq_pos).le ?_
    exact mul_lt_mul_of_pos_left (by linarith) z.one_sub_norm_sq_pos
  have hden1_pos : 0 < Real.sqrt ((1 - ‖z.1‖ ^ 2) * (1 - ‖w.1‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos z.one_sub_norm_sq_pos w.one_sub_norm_sq_pos)
  have hden0_pos : 0 < Real.sqrt ((1 - ‖z.1‖ ^ 2) * (1 - ‖w0.1‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos z.one_sub_norm_sq_pos w0.one_sub_norm_sq_pos)
  rw [Metric.PoincareBall.dist_eq, Metric.PoincareBall.dist_eq]
  refine Real.arsinh_strictMono ?_
  rw [div_lt_div_iff₀ hden0_pos hden1_pos]
  nlinarith [dist_nonneg (x := z.1) (y := w0.1)]

private lemma isPoincareGeodesicallyConvex_realDiameter :
    IsPoincareGeodesicallyConvex {u : Metric.PoincareBall ℂ | u.1.im = 0} := by
  intro u hu v hv w hbw
  by_contra hw
  have hw0 : (w.1.re : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm w.1).trans_lt w.norm_lt_one
  let w0 : Metric.PoincareBall ℂ := Metric.PoincareBall.ofBall ⟨(w.1.re : ℂ), hw0⟩
  have h1 : dist u w0 < dist u w := dist_realPart_lt_of_im_ne_zero hu hw
  have h2 : dist w0 v < dist w v := by
    rw [dist_comm w0 v, dist_comm w v]
    exact dist_realPart_lt_of_im_ne_zero hv hw
  have htri : dist u v ≤ dist u w0 + dist w0 v := dist_triangle u w0 v
  rw [isMetricBetween_iff] at hbw
  linarith

private lemma tendsto_poincareBall_of_tendsto_val {c : ℕ → Metric.PoincareBall ℂ}
    {u : Metric.PoincareBall ℂ} (hc : Tendsto (fun n ↦ (c n).1) atTop (𝓝 u.1)) :
    Tendsto c atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hnum : Tendsto (fun n ↦ dist (c n).1 u.1) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hc
  have hden :
      Tendsto (fun n ↦ Real.sqrt ((1 - ‖(c n).1‖ ^ 2) * (1 - ‖u.1‖ ^ 2))) atTop
        (𝓝 (Real.sqrt ((1 - ‖u.1‖ ^ 2) * (1 - ‖u.1‖ ^ 2)))) :=
    (((tendsto_const_nhds.sub (hc.norm.pow 2)).mul_const (1 - ‖u.1‖ ^ 2)).sqrt)
  have hden_ne : Real.sqrt ((1 - ‖u.1‖ ^ 2) * (1 - ‖u.1‖ ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos u.one_sub_norm_sq_pos u.one_sub_norm_sq_pos)).ne'
  have hquot :
      Tendsto (fun n ↦ dist (c n).1 u.1 / Real.sqrt ((1 - ‖(c n).1‖ ^ 2) * (1 - ‖u.1‖ ^ 2))) atTop
        (𝓝 0) := by
    have h := hnum.div hden hden_ne
    rw [zero_div] at h
    exact h
  simpa only [Metric.PoincareBall.dist_eq, Real.arsinh_zero] using hquot.arsinh

/-- The closed Poincaré ideal geodesic convex hull of `{-1, 1} ⊆ Circle` equals the real diameter
`{u : Metric.PoincareBall ℂ | u.1.im = 0}`. -/
theorem poincareIdealHull_negOne_one_eq :
    poincareIdealHull ({(-1 : Circle), (1 : Circle)} : Set Circle) =
      {u : Metric.PoincareBall ℂ | u.1.im = 0} := by
  apply Set.Subset.antisymm
  · exact poincareIdealHull_minimal isClosed_realDiameter
      isPoincareGeodesicallyConvex_realDiameter negOne_one_subset_idealBoundaryPts_realDiameter
  · intro u hu
    refine (mem_poincareIdealHull_iff _ u).mpr fun S hS_closed hS_conv hE ↦ ?_
    have hneg1 : (-1 : ℂ) ∈ closure ((fun z : Metric.PoincareBall ℂ ↦ (z.toBall : ℂ)) '' S) := by
      have h := hE (Or.inl rfl)
      rwa [mem_idealBoundaryPts_iff, Circle.coe_neg, Circle.coe_one] at h
    have hpos1 : (1 : ℂ) ∈ closure ((fun z : Metric.PoincareBall ℂ ↦ (z.toBall : ℂ)) '' S) := by
      have h := hE (Or.inr rfl)
      rwa [mem_idealBoundaryPts_iff, Circle.coe_one] at h
    obtain ⟨za, hza_mem, hza_tend⟩ := mem_closure_iff_seq_limit.mp hneg1
    obtain ⟨zb, hzb_mem, hzb_tend⟩ := mem_closure_iff_seq_limit.mp hpos1
    choose a ha_mem ha_eq using hza_mem
    choose b hb_mem hb_eq using hzb_mem
    have ha_tend : Tendsto (fun n ↦ (a n).1) atTop (𝓝 (-1 : ℂ)) := by
      have hfun : (fun n ↦ (a n).1) = za := funext fun n ↦ ha_eq n
      rwa [hfun]
    have hb_tend : Tendsto (fun n ↦ (b n).1) atTop (𝓝 (1 : ℂ)) := by
      have hfun : (fun n ↦ (b n).1) = zb := funext fun n ↦ hb_eq n
      rwa [hfun]
    let aK : ℕ → PaperLib.Geometry.Hyperbolic.KleinBall ℂ := fun n ↦
      PaperLib.Geometry.Hyperbolic.poincareToKlein (a n)
    let bK : ℕ → PaperLib.Geometry.Hyperbolic.KleinBall ℂ := fun n ↦
      PaperLib.Geometry.Hyperbolic.poincareToKlein (b n)
    have haK_tend : Tendsto (fun n ↦ (aK n).toBall.1) atTop (𝓝 (-1 : ℂ)) := by
      have hsc : Tendsto (fun n ↦ (2 : ℝ) / (1 + ‖(a n).1‖ ^ 2)) atTop (𝓝 (1 : ℝ)) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (ha_tend.norm.pow 2)) (by norm_num)
        have hlim : (2 : ℝ) / (1 + ‖(-1 : ℂ)‖ ^ 2) = 1 := by norm_num
        rw [hlim] at h
        exact h
      simpa only [aK, PaperLib.Geometry.Hyperbolic.poincareToKlein_apply_eq,
        Metric.PoincareBall.val_toBall,
        one_smul] using hsc.smul ha_tend
    have hbK_tend : Tendsto (fun n ↦ (bK n).toBall.1) atTop (𝓝 (1 : ℂ)) := by
      have hsc : Tendsto (fun n ↦ (2 : ℝ) / (1 + ‖(b n).1‖ ^ 2)) atTop (𝓝 (1 : ℝ)) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hb_tend.norm.pow 2)) (by norm_num)
        have hlim : (2 : ℝ) / (1 + ‖(1 : ℂ)‖ ^ 2) = 1 := by norm_num
        rw [hlim] at h
        exact h
      simpa only [bK, PaperLib.Geometry.Hyperbolic.poincareToKlein_apply_eq,
        Metric.PoincareBall.val_toBall,
        one_smul] using hsc.smul hb_tend
    let wStar : PaperLib.Geometry.Hyperbolic.KleinBall ℂ :=
      PaperLib.Geometry.Hyperbolic.poincareToKlein u
    let s : ℝ := wStar.toBall.1.re
    let t : ℝ := (1 + s) / 2
    have hwStar_im : wStar.toBall.1.im = 0 := by
      change (PaperLib.Geometry.Hyperbolic.poincareToKlein u).toBall.1.im = 0
      rw [PaperLib.Geometry.Hyperbolic.poincareToKlein_apply_eq, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Metric.PoincareBall.val_toBall, hu]
      ring
    have hwStar_eq : wStar.toBall.1 = (s : ℂ) := Complex.ext rfl (by simp [hwStar_im])
    have hs_abs : |s| < 1 := by
      have h := wStar.norm_lt_one
      rwa [hwStar_eq, Complex.norm_real, Real.norm_eq_abs] at h
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      have habs := abs_lt.mp hs_abs
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hcombo_eq : (1 - t) • (-1 : ℂ) + t • (1 : ℂ) = wStar.toBall.1 := by
      rw [hwStar_eq, Complex.real_smul, Complex.real_smul]
      dsimp only [t]
      push_cast
      ring
    let cK : ℕ → PaperLib.Geometry.Hyperbolic.KleinBall ℂ := fun n ↦
      PaperLib.Geometry.Hyperbolic.KleinBall.ofBall
        ⟨(1 - t) • (aK n).toBall.1 + t • (bK n).toBall.1,
          kleinBall_convexCombo_mem_ball (aK n) (bK n) ht⟩
    let c : ℕ → Metric.PoincareBall ℂ := fun n ↦ PaperLib.Geometry.Hyperbolic.poincareToKlein.symm
      (cK n)
    have hc_mem : ∀ n, c n ∈ S := by
      intro n
      have hbwK : IsMetricBetween (aK n) (bK n) (cK n) :=
        kleinBall_convexCombo_isMetricBetween ht rfl
      have hbwP : IsPoincareBetween (a n) (b n) (c n) := by
        rw [isPoincareBetween_poincareToKlein_iff]
        simpa only [aK, bK, c, Equiv.apply_symm_apply] using hbwK
      exact hS_conv (ha_mem n) (hb_mem n) hbwP
    have hcK_tend : Tendsto (fun n ↦ (cK n).toBall.1) atTop (𝓝 wStar.toBall.1) := by
      have h := (haK_tend.const_smul (1 - t)).add (hbK_tend.const_smul t)
      simpa only [cK, PaperLib.Geometry.Hyperbolic.KleinBall.toBall_ofBall, hcombo_eq] using h
    have hc_val_tend : Tendsto (fun n ↦ (c n).1) atTop (𝓝 u.1) := by
      have hsc :
          Tendsto (fun n ↦ (1 + Real.sqrt (1 - ‖(cK n).toBall.1‖ ^ 2))⁻¹) atTop
            (𝓝 ((1 + Real.sqrt (1 - ‖wStar.toBall.1‖ ^ 2))⁻¹)) := by
        have hden :
            Tendsto (fun n ↦ 1 + Real.sqrt (1 - ‖(cK n).toBall.1‖ ^ 2)) atTop
              (𝓝 (1 + Real.sqrt (1 - ‖wStar.toBall.1‖ ^ 2))) :=
          tendsto_const_nhds.add ((tendsto_const_nhds.sub (hcK_tend.norm.pow 2)).sqrt)
        exact hden.inv₀ (by positivity)
      have hlim :
          (1 + Real.sqrt (1 - ‖wStar.toBall.1‖ ^ 2))⁻¹ • wStar.toBall.1 = u.1 := by
        rw [← PaperLib.Geometry.Hyperbolic.poincareToKlein_symm_apply_eq wStar]
        simp only [wStar, Equiv.symm_apply_apply]
      simpa only [c, PaperLib.Geometry.Hyperbolic.poincareToKlein_symm_apply_eq, hlim] using
        hsc.smul hcK_tend
    exact hS_closed.mem_of_tendsto (tendsto_poincareBall_of_tendsto_val hc_val_tend)
      (Eventually.of_forall hc_mem)

/-- The origin `0` belongs to `poincareIdealHull {-1, 1}`. -/
theorem poincareZero_mem_poincareIdealHull_negOne_one :
    poincareZero ∈ poincareIdealHull ({(-1 : Circle), (1 : Circle)} : Set Circle) := by
  rw [poincareIdealHull_negOne_one_eq]
  change poincareZero.1.im = 0
  rw [val_poincareZero, Complex.zero_im]

/-- The closed ideal geodesic convex hull of `{-1, 1}` in `Metric.PoincareBall ℂ` is nonempty. -/
theorem poincareIdealHull_negOne_one_nonempty :
    (poincareIdealHull ({(-1 : Circle), (1 : Circle)} : Set Circle)).Nonempty :=
  ⟨poincareZero, poincareZero_mem_poincareIdealHull_negOne_one⟩

end PoincareWitnesses

end PaperLib.Geometry.Hyperbolic
