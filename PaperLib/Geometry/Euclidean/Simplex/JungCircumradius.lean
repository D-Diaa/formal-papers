/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.BorsukCovering.Basic
public import PaperLib.Geometry.Euclidean.CevianSimplex.Basic
public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic

import PaperLib.Geometry.Convex.GaleInscribing
import PaperLib.Geometry.Convex.Jung
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Chebyshev Balls, Jung's Circumradius Theorem, and the Simplex Euler Inequality

This module develops the unified Euclidean simplex toolkit connecting minimal enclosing balls
(Chebyshev balls), contact-point convex-hull optimality, barycentric criteria for a simplex's
circumsphere to be its minimal enclosing ball, Jung's high-dimensional circumradius--diameter
inequality with sharpness on the canonical regular `n`-simplex, and the `n`-dimensional simplex
Euler inequality `n * r ≤ R` with equality characterization and concrete non-degenerate witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Geometry.Euclidean.Simplex.IsMinEnclosingBall`: minimal enclosing closed-ball
  predicate.
* `PaperLib.Geometry.Euclidean.Simplex.chebyshevCenter`,
  `PaperLib.Geometry.Euclidean.Simplex.chebyshevRadius`: unique center and radius of the minimal
  enclosing ball of a nonempty bounded set in a complete real inner product space.
* `PaperLib.Geometry.Euclidean.Simplex.regularSimplex`: canonical regular `n`-simplex in
  `EuclideanSpace ℝ (Fin n)` for `n ≥ 1` with edge length `√2`.

## Main results

* `PaperLib.Geometry.Euclidean.Simplex.isMinEnclosingBall_iff_isCircumcenter`,
  `PaperLib.Geometry.Euclidean.Simplex.existsUnique_minEnclosingBall`,
  `PaperLib.Geometry.Euclidean.Simplex.chebyshevRadius_closure`,
  `PaperLib.Geometry.Euclidean.Simplex.chebyshevRadius_convexHull`,
  `PaperLib.Geometry.Euclidean.Simplex.chebyshevCenter_mem_convexHull`: equivalence with metric
  circumcenters, existence and uniqueness of Chebyshev balls in Hilbert spaces, and invariance
  properties.
* `PaperLib.Geometry.Euclidean.Simplex.isMinEnclosingBall_iff_mem_convexHull_inter_sphere`,
  `PaperLib.Geometry.Euclidean.Simplex.exists_finset_contact_mem_convexHull`: contact-point
  convex-hull optimality and Carathéodory support for compact subsets of `ℝ^n`.
* `PaperLib.Geometry.Euclidean.Simplex.mem_closedInterior_iff_barycentricCoord_nonneg`,
  `PaperLib.Geometry.Euclidean.Simplex.simplex_circumsphere_isMinEnclosingBall_iff`,
  `PaperLib.Geometry.Euclidean.Simplex.simplex_circumsphere_isMinEnclosingBall_iff_barycentric`,
  `PaperLib.Geometry.Euclidean.Simplex.equilateral_isMinEnclosingBall`: barycentric criteria for a
  simplex's circumsphere to be its minimal enclosing ball.
* `PaperLib.Geometry.Euclidean.Simplex.jung_circumradius_le`,
  `PaperLib.Geometry.Euclidean.Simplex.jung_exists_closedBall`,
  `PaperLib.Geometry.Euclidean.Simplex.jung_regularSimplex_sharp`,
  `PaperLib.Geometry.Euclidean.Simplex.jung_regularSimplex_canonical_sharp`: Jung's circumradius
  inequality in `ℝ^n` and sharpness on equilateral and canonical regular simplices.
* `PaperLib.Geometry.Euclidean.Simplex.euler_simplex_inequality`,
  `PaperLib.Geometry.Euclidean.Simplex.euler_simplex_sq_inequality`,
  `PaperLib.Geometry.Euclidean.Simplex.euler_equilateral_eq`,
  `PaperLib.Geometry.Euclidean.Simplex.euler_regularSimplex_sharp`,
  `PaperLib.Geometry.Euclidean.Simplex.exists_triangle_two_mul_inradius_lt_circumradius`,
  `PaperLib.Geometry.Euclidean.Simplex.exists_triangle_circumcenter_not_isMinEnclosingBall`:
  `n`-dimensional simplex Euler inequality `n * r ≤ R`, equilateral equality, and strict/negative
  planar triangle witnesses.

## References

* H. W. E. Jung, *Über die kleinste Kugel, die eine räumliche Figur einschließt* (1901), Journal
  für die reine und angewandte Mathematik 123, 241–257.
* I. J. Schoenberg, *Remarks to Maurice Fréchet's article "Sur la définition axiomatique d'une
  classe d'espaces distanciés vectoriellement applicable sur l'espace de Hilbert"* (1935), Annals
  of Mathematics 36(3), 724–732, doi:10.2307/1968654.
* L. Gerber, *The orthocentric simplex as an extreme simplex* (1975), Pacific Journal of
  Mathematics 56(1), 97–111, doi:10.2140/pjm.1975.56.97.
* M. Berger, *Geometry I* (1987), Universitext, Springer, Chapter 9,
  doi:10.1007/978-3-540-93815-6, ISBN 978-3-540-11658-5.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Graduate Texts in Mathematics 212,
  Springer, Chapters 1 and 8, doi:10.1007/978-1-4613-0039-7, ISBN 978-0-387-95373-1.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory* (2013), 2nd expanded ed.,
  Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, Chapter 1,
  doi:10.1017/cbo9781139003858, ISBN 978-1-107-60101-7.

## Tags

Chebyshev ball, minimal enclosing ball, circumsphere, barycentric coordinates, Jung theorem,
regular simplex, Euler inequality
-/

public section

namespace PaperLib.Geometry.Euclidean.Simplex

open scoped RealInnerProductSpace

/-! ### 1. Unique Minimal Enclosing Euclidean Ball (Chebyshev Ball) -/

section Chebyshev

/-- A closed ball `Metric.closedBall c R` is a minimal enclosing ball (Chebyshev ball) of `K` if
`0 ≤ R`, `K ⊆ Metric.closedBall c R`, and every enclosing closed ball of `K` has radius at least
`R`. -/
def IsMinEnclosingBall {E : Type*} [PseudoMetricSpace E] (K : Set E) (c : E) (R : ℝ) : Prop :=
  0 ≤ R ∧ K ⊆ Metric.closedBall c R ∧
    ∀ c' : E, ∀ R' : ℝ, K ⊆ Metric.closedBall c' R' → R ≤ R'

/-- Characterization of `IsMinEnclosingBall`. -/
theorem isMinEnclosingBall_iff {E : Type*} [PseudoMetricSpace E] (K : Set E) (c : E) (R : ℝ) :
    IsMinEnclosingBall K c R ↔
      0 ≤ R ∧ K ⊆ Metric.closedBall c R ∧
        ∀ c' : E, ∀ R' : ℝ, K ⊆ Metric.closedBall c' R' → R ≤ R' := by
  rfl

/-- The radius of a minimal enclosing ball is nonnegative. -/
theorem IsMinEnclosingBall.nonneg {E : Type*} [PseudoMetricSpace E] {K : Set E} {c : E} {R : ℝ}
    (hB : IsMinEnclosingBall K c R) : 0 ≤ R :=
  hB.1

/-- A set is contained in any of its minimal enclosing closed balls. -/
theorem IsMinEnclosingBall.subset_closedBall {E : Type*} [PseudoMetricSpace E] {K : Set E}
    {c : E} {R : ℝ} (hB : IsMinEnclosingBall K c R) : K ⊆ Metric.closedBall c R :=
  hB.2.1

/-- Every closed ball enclosing `K` has radius at least that of any minimal enclosing ball of
`K`. -/
theorem IsMinEnclosingBall.le_radius_of_subset_closedBall {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {c : E} {R : ℝ} (hB : IsMinEnclosingBall K c R) (c' : E) (R' : ℝ)
    (hsub : K ⊆ Metric.closedBall c' R') : R ≤ R' :=
  hB.2.2 c' R' hsub

/-- Every point of `K` lies at distance at most `R` from the center of a minimal enclosing ball
`Metric.closedBall c R`. -/
theorem IsMinEnclosingBall.dist_le {E : Type*} [PseudoMetricSpace E] {K : Set E} {c : E} {R : ℝ}
    (hB : IsMinEnclosingBall K c R) {x : E} (hx : x ∈ K) : dist x c ≤ R :=
  Metric.mem_closedBall.mp (hB.2.1 hx)

/-- For a nonempty bounded subset `K` of a pseudometric space, `(c, R)` defines a minimal enclosing
ball of `K` if and only if `c` is a metric circumcenter of `K` and `R = Metric.circumradius K c`. -/
theorem isMinEnclosingBall_iff_isCircumcenter {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) {c : E} {R : ℝ} :
    IsMinEnclosingBall K c R ↔ Metric.IsCircumcenter K c ∧ R = Metric.circumradius K c := by
  constructor
  · rintro ⟨_, hsub, hmin⟩
    have hle : Metric.circumradius K c ≤ R :=
      (Metric.circumradius_le_iff hK hbdd).mpr fun a ha ↦ by
        simpa [Metric.mem_closedBall, dist_comm] using hsub ha
    have hR_le : ∀ x : E, R ≤ Metric.circumradius K x := fun x ↦
      hmin x (Metric.circumradius K x) fun a ha ↦ by
        simpa [Metric.mem_closedBall, dist_comm] using Metric.dist_le_circumradius hbdd ha x
    have hReq : R = Metric.circumradius K c := le_antisymm (hR_le c) hle
    refine ⟨Metric.isCircumcenter_iff.mpr fun x ↦ ?_, hReq⟩
    rw [← hReq]
    exact hR_le x
  · rintro ⟨hc, rfl⟩
    refine ⟨Metric.circumradius_nonneg K c, ?_, ?_⟩
    · intro a ha
      simpa [Metric.mem_closedBall, dist_comm] using Metric.dist_le_circumradius hbdd ha c
    · intro c' R' hsub'
      have hle' : Metric.circumradius K c' ≤ R' :=
        (Metric.circumradius_le_iff hK hbdd).mpr fun a ha ↦ by
          simpa [Metric.mem_closedBall, dist_comm] using hsub' ha
      exact le_trans (Metric.isCircumcenter_iff.mp hc c') hle'

/-- Every nonempty bounded subset of a complete real inner product space admits a unique minimal
enclosing closed ball. -/
theorem existsUnique_minEnclosingBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    ∃! p : E × ℝ, IsMinEnclosingBall K p.1 p.2 := by
  refine ⟨(Metric.circumcenter hK hbdd, Metric.circumradius K (Metric.circumcenter hK hbdd)),
    (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mpr
      ⟨Metric.isCircumcenter_circumcenter hK hbdd, rfl⟩, ?_⟩
  rintro ⟨c, R⟩ hB
  rcases (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mp hB with ⟨hc, hR⟩
  have hceq : c = Metric.circumcenter hK hbdd := Metric.eq_circumcenter_of_isCircumcenter hK hbdd hc
  exact Prod.ext hceq (by rw [hR, hceq])

/-- The unique Chebyshev center (center of the minimal enclosing closed ball) of a nonempty bounded
subset of a complete real inner product space. -/
noncomputable def chebyshevCenter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) : E :=
  Metric.circumcenter hK hbdd

/-- The unique Chebyshev radius (radius of the minimal enclosing closed ball) of a nonempty bounded
subset of a complete real inner product space. -/
noncomputable def chebyshevRadius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) : ℝ :=
  Metric.circumradius K (Metric.circumcenter hK hbdd)

/-- Definitional unfolding of `chebyshevCenter`. -/
theorem chebyshevCenter_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    chebyshevCenter hK hbdd = Metric.circumcenter hK hbdd := by
  rfl

/-- Definitional unfolding of `chebyshevRadius`. -/
theorem chebyshevRadius_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    chebyshevRadius hK hbdd = Metric.circumradius K (Metric.circumcenter hK hbdd) := by
  rfl

/-- The Chebyshev center and Chebyshev radius form the minimal enclosing closed ball of `K`. -/
theorem isMinEnclosingBall_chebyshev {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    IsMinEnclosingBall K (chebyshevCenter hK hbdd) (chebyshevRadius hK hbdd) :=
  (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mpr
    ⟨Metric.isCircumcenter_circumcenter hK hbdd, rfl⟩

/-- The Chebyshev radius of any nonempty bounded set is nonnegative. -/
theorem chebyshevRadius_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    0 ≤ chebyshevRadius hK hbdd :=
  (isMinEnclosingBall_chebyshev hK hbdd).nonneg

/-- Every nonempty bounded set is contained in its Chebyshev closed ball. -/
theorem subset_closedBall_chebyshev {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    K ⊆ Metric.closedBall (chebyshevCenter hK hbdd) (chebyshevRadius hK hbdd) :=
  (isMinEnclosingBall_chebyshev hK hbdd).subset_closedBall

/-- Any closed ball enclosing `K` has radius at least `chebyshevRadius hK hbdd`. -/
theorem chebyshevRadius_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) {c' : E} {R' : ℝ}
    (hsub : K ⊆ Metric.closedBall c' R') :
    chebyshevRadius hK hbdd ≤ R' :=
  (isMinEnclosingBall_chebyshev hK hbdd).le_radius_of_subset_closedBall c' R' hsub

/-- Any minimal enclosing ball of `K` has center equal to `chebyshevCenter hK hbdd`. -/
theorem eq_chebyshevCenter_of_isMinEnclosingBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) {c : E} {R : ℝ}
    (hB : IsMinEnclosingBall K c R) :
    c = chebyshevCenter hK hbdd := by
  rcases (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mp hB with ⟨hc, _⟩
  exact Metric.eq_circumcenter_of_isCircumcenter hK hbdd hc

/-- Any minimal enclosing ball of `K` has radius equal to `chebyshevRadius hK hbdd`. -/
theorem eq_chebyshevRadius_of_isMinEnclosingBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) {c : E} {R : ℝ}
    (hB : IsMinEnclosingBall K c R) :
    R = chebyshevRadius hK hbdd := by
  rcases (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mp hB with ⟨hc, hR⟩
  have hceq : c = chebyshevCenter hK hbdd :=
    Metric.eq_circumcenter_of_isCircumcenter hK hbdd hc
  rw [hR, hceq, chebyshevCenter_def, chebyshevRadius_def]

/-- Taking the closure of a nonempty bounded set preserves its Chebyshev radius. -/
theorem chebyshevRadius_closure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    chebyshevRadius hK.closure hbdd.closure = chebyshevRadius hK hbdd := by
  have hc : Metric.IsCircumcenter (closure K) (Metric.circumcenter hK hbdd) :=
    (Metric.isCircumcenter_closure_iff hbdd).mpr (Metric.isCircumcenter_circumcenter hK hbdd)
  have hceq : Metric.circumcenter hK hbdd = Metric.circumcenter hK.closure hbdd.closure :=
    Metric.eq_circumcenter_of_isCircumcenter hK.closure hbdd.closure hc
  rw [chebyshevRadius_def, chebyshevRadius_def, ← hceq, Metric.circumradius_closure hbdd]

/-- Taking the convex hull of a nonempty bounded set preserves its Chebyshev radius. -/
theorem chebyshevRadius_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    chebyshevRadius (hK.mono (subset_convexHull ℝ K)) (isBounded_convexHull.mpr hbdd) =
      chebyshevRadius hK hbdd := by
  have hK' : (convexHull ℝ K).Nonempty := hK.mono (subset_convexHull ℝ K)
  have hbdd' : Bornology.IsBounded (convexHull ℝ K) := isBounded_convexHull.mpr hbdd
  have hc : Metric.IsCircumcenter (convexHull ℝ K) (Metric.circumcenter hK hbdd) :=
    (Metric.isCircumcenter_convexHull_iff hbdd).mpr (Metric.isCircumcenter_circumcenter hK hbdd)
  have hceq : Metric.circumcenter hK hbdd = Metric.circumcenter hK' hbdd' :=
    Metric.eq_circumcenter_of_isCircumcenter hK' hbdd' hc
  rw [chebyshevRadius_def, chebyshevRadius_def, ← hceq, Metric.circumradius_convexHull hbdd]

/-- The Chebyshev center of a nonempty compact subset of a finite-dimensional real inner product
space lies in its convex hull. -/
theorem chebyshevCenter_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) :
    chebyshevCenter hK hcomp.isBounded ∈ convexHull ℝ K := by
  have hmem : Metric.circumcenter hK hcomp.isBounded ∈ closure (convexHull ℝ K) :=
    Metric.circumcenter_mem_closure_convexHull hK hcomp.isBounded
  have hcl : closure (convexHull ℝ K) = convexHull ℝ K := hcomp.convexHull.isClosed.closure_eq
  rw [chebyshevCenter_def, ← hcl]
  exact hmem

end Chebyshev

/-! ### 2. Contact-Point Convex-Hull Characterization & Carathéodory Support -/

section ContactSupport

/-- A closed ball `Metric.closedBall c R` is the minimal enclosing ball of a nonempty compact
subset `K` of a finite-dimensional real inner product space if and only if `0 ≤ R`,
`K ⊆ Metric.closedBall c R`, and `c` belongs to the convex hull of the boundary contact set
`K ∩ Metric.sphere c R`. -/
theorem isMinEnclosingBall_iff_mem_convexHull_inter_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {R : ℝ} :
    IsMinEnclosingBall K c R ↔
      0 ≤ R ∧ K ⊆ Metric.closedBall c R ∧ c ∈ convexHull ℝ (K ∩ Metric.sphere c R) := by
  have hbdd : Bornology.IsBounded K := hcomp.isBounded
  constructor
  · intro hB
    have hcc := (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mp hB
    have hcontact : Metric.circumcenterContactSet K c = K ∩ Metric.sphere c R := by
      ext a
      simp only [Metric.mem_circumcenterContactSet, Set.mem_inter_iff, Metric.mem_sphere,
        dist_comm, hcc.2]
    refine ⟨hB.nonneg, hB.subset_closedBall, ?_⟩
    rw [← hcontact]
    exact (Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet hK hcomp).mp hcc.1
  · rintro ⟨_, hsub, hc_hull⟩
    have hne : (K ∩ Metric.sphere c R).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, convexHull_empty] at hc_hull
      exact hc_hull
    rcases hne with ⟨a₀, ha₀K, ha₀S⟩
    have hle : Metric.circumradius K c ≤ R :=
      (Metric.circumradius_le_iff hK hbdd).mpr fun a ha ↦ by
        simpa [Metric.mem_closedBall, dist_comm] using hsub ha
    have hge : R ≤ Metric.circumradius K c := by
      have hdist : dist c a₀ = R := by
        rw [dist_comm]
        exact Metric.mem_sphere.mp ha₀S
      rw [← hdist]
      exact Metric.dist_le_circumradius hbdd ha₀K c
    have hReq : R = Metric.circumradius K c := le_antisymm hge hle
    have hcontact : K ∩ Metric.sphere c R = Metric.circumcenterContactSet K c := by
      ext a
      simp only [Metric.mem_circumcenterContactSet, Set.mem_inter_iff, Metric.mem_sphere,
        dist_comm, hReq]
    have hc : Metric.IsCircumcenter K c :=
      (Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet hK hcomp).mpr
        (by rwa [← hcontact])
    exact (isMinEnclosingBall_iff_isCircumcenter hK hbdd).mpr ⟨hc, hReq⟩

/-- The Chebyshev center of a nonempty compact subset `K` of a finite-dimensional real inner
product space belongs to the convex hull of the contact set of `K` on its Chebyshev sphere. -/
theorem chebyshevCenter_mem_convexHull_contact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) :
    chebyshevCenter hK hcomp.isBounded ∈
      convexHull ℝ
        (K ∩ Metric.sphere (chebyshevCenter hK hcomp.isBounded)
          (chebyshevRadius hK hcomp.isBounded)) :=
  ((isMinEnclosingBall_iff_mem_convexHull_inter_sphere hK hcomp).mp
    (isMinEnclosingBall_chebyshev hK hcomp.isBounded)).2.2

/-- Carathéodory support theorem for Chebyshev balls: for every nonempty compact set
`K ⊆ ℝ^n`, there is a nonempty finite subset `S ⊆ K ∩ S(c, R)` of cardinality at most `n + 1`
whose convex hull contains the Chebyshev center `c`. -/
theorem exists_finset_contact_mem_convexHull {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : K.Nonempty) (hcomp : IsCompact K) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      S.Nonempty ∧ S.card ≤ n + 1 ∧
      (S : Set (EuclideanSpace ℝ (Fin n))) ⊆
        K ∩ Metric.sphere (chebyshevCenter hK hcomp.isBounded)
          (chebyshevRadius hK hcomp.isBounded) ∧
      chebyshevCenter hK hcomp.isBounded ∈
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := by
  have hc := chebyshevCenter_mem_convexHull_contact hK hcomp
  rw [convexHull_eq_union] at hc
  simp only [Set.mem_iUnion] at hc
  rcases hc with ⟨S, hS_sub, hS_ind, hcS⟩
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty] at hcS
    exact hcS
  have hcard : S.card ≤ n + 1 := by
    have h1 := hS_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : S → EuclideanSpace ℝ (Fin n)))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h2
    omega
  exact ⟨S, hS_ne, hcard, hS_sub, hcS⟩

end ContactSupport

/-! ### 3. Barycentric Characterization of Simplex Circumsphere as Chebyshev Ball -/

section Barycentric

open PaperLib.Affine.Simplex

/-- A point belongs to the closed simplex `s.closedInterior` if and only if it lies in the affine
span of the vertices of `s` and all of its barycentric coordinates are nonnegative. -/
theorem mem_closedInterior_iff_barycentricCoord_nonneg {V P : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}
    (s : Affine.Simplex ℝ P n) {p : P} :
    p ∈ s.closedInterior ↔
      p ∈ affineSpan ℝ (Set.range s.points) ∧
        ∀ i : Fin (n + 1), 0 ≤ barycentricCoord s p i := by
  constructor
  · intro hp
    exact ⟨s.closedInterior_subset_affineSpan hp,
      barycentricCoord_nonneg_of_mem_closedInterior s hp⟩
  · rintro ⟨hp_span, hnn⟩
    have hsum : ∑ i, barycentricCoord s p i = 1 := sum_barycentricCoord_eq_one s hp_span
    have hcomb : Finset.univ.affineCombination ℝ s.points (barycentricCoord s p) = p :=
      affineCombination_barycentricCoord s hp_span
    rw [← hcomb, s.affineCombination_mem_closedInterior_iff hsum]
    intro i
    refine ⟨hnn i, ?_⟩
    calc barycentricCoord s p i
        ≤ ∑ j : Fin (n + 1), barycentricCoord s p j :=
          Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
      _ = 1 := hsum

/-- The circumsphere of an `n`-simplex `s` in a finite-dimensional real inner product space is the
minimal enclosing ball of `s.closedInterior` if and only if `s.circumcenter ∈ s.closedInterior`. -/
theorem simplex_circumsphere_isMinEnclosingBall_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (s : Affine.Simplex ℝ E n) :
    IsMinEnclosingBall s.closedInterior s.circumcenter s.circumradius ↔
      s.circumcenter ∈ s.closedInterior := by
  rw [isMinEnclosingBall_iff_mem_convexHull_inter_sphere s.nonempty_closedInterior
    s.isCompact_closedInterior]
  have hconv : convexHull ℝ (s.closedInterior ∩ Metric.sphere s.circumcenter s.circumradius) =
      s.closedInterior := by
    apply Set.Subset.antisymm
    · exact convexHull_min Set.inter_subset_left
        (by rw [← s.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _)
    · have hverts : Set.range s.points ⊆
          s.closedInterior ∩ Metric.sphere s.circumcenter s.circumradius := by
        rintro _ ⟨i, rfl⟩
        exact ⟨s.point_mem_closedInterior i,
          Metric.mem_sphere.mpr (s.dist_circumcenter_eq_circumradius i)⟩
      calc s.closedInterior
          = convexHull ℝ (Set.range s.points) := s.convexHull_eq_closedInterior.symm
        _ ⊆ convexHull ℝ (s.closedInterior ∩ Metric.sphere s.circumcenter s.circumradius) :=
          convexHull_mono hverts
  rw [hconv]
  have hsub : s.closedInterior ⊆ Metric.closedBall s.circumcenter s.circumradius := fun x hx ↦ by
    simpa [Metric.mem_closedBall] using
      PaperLib.Affine.Simplex.dist_le_circumradius_of_mem_closedInterior s hx
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨s.circumradius_nonneg, hsub, h⟩⟩

/-- Barycentric criterion: the circumsphere of an `n`-simplex `s` is its minimal enclosing ball if
and only if all barycentric coordinates of `s.circumcenter` are nonnegative. -/
theorem simplex_circumsphere_isMinEnclosingBall_iff_barycentric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (s : Affine.Simplex ℝ E n) :
    IsMinEnclosingBall s.closedInterior s.circumcenter s.circumradius ↔
      ∀ i : Fin (n + 1), 0 ≤ barycentricCoord s s.circumcenter i := by
  rw [simplex_circumsphere_isMinEnclosingBall_iff, mem_closedInterior_iff_barycentricCoord_nonneg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨s.circumcenter_mem_affineSpan, h⟩⟩

/-- The circumsphere of every equilateral simplex is its minimal enclosing ball. -/
theorem equilateral_isMinEnclosingBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {s : Affine.Simplex ℝ E n}
    (hs : s.Equilateral) :
    IsMinEnclosingBall s.closedInterior s.circumcenter s.circumradius := by
  rw [simplex_circumsphere_isMinEnclosingBall_iff, hs.circumcenter_eq_centroid,
    ← s.closedSimplex_eq_closedInterior]
  exact s.centroid_mem_closedSimplex

end Barycentric

/-! ### 4. Jung's High-Dimensional Theorem & Regular `n`-Simplex Sharpness -/

section Jung

/-- Jung's circumradius--diameter inequality in `ℝ^n`: the Chebyshev radius of any nonempty
bounded subset `K ⊆ ℝ^n` is at most `√(n / (2 (n + 1))) * diam K`. -/
theorem jung_circumradius_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    chebyshevRadius hK hbdd ≤ Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Metric.diam K := by
  have h := Metric.jung_circumradius_le hK hbdd
  rw [finrank_euclideanSpace_fin] at h
  simpa [chebyshevRadius_def] using h

/-- Jung's inequality phrased directly for any minimal enclosing closed ball of a nonempty bounded
subset `K ⊆ ℝ^n`. -/
theorem jung_circumradius_le_of_isMinEnclosingBall {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hK : K.Nonempty) (hbdd : Bornology.IsBounded K)
    (hB : IsMinEnclosingBall K c R) :
    R ≤ Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Metric.diam K := by
  rw [eq_chebyshevRadius_of_isMinEnclosingBall hK hbdd hB]
  exact jung_circumradius_le hK hbdd

/-- Jung's enclosing ball theorem in `ℝ^n`: every nonempty bounded subset `K ⊆ ℝ^n` is contained
in a closed ball of radius `√(n / (2 (n + 1))) * diam K`. -/
theorem jung_exists_closedBall {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    ∃ c : EuclideanSpace ℝ (Fin n),
      K ⊆ Metric.closedBall c (Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Metric.diam K) :=
  ⟨chebyshevCenter hK hbdd,
    (subset_closedBall_chebyshev hK hbdd).trans
      (Metric.closedBall_subset_closedBall (jung_circumradius_le hK hbdd))⟩

/-- Squared-norm identity for a zero-sum linear combination of equidistant points at pairwise
distance `√2`. -/
private lemma two_mul_norm_sum_smul_sq_of_dist_eq_sqrt_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : ∀ i j : ι, i ≠ j → dist (v i) (v j) = Real.sqrt 2)
    {u : ι → ℝ} (hu_sum : ∑ j : ι, u j = 0) :
    2 * ‖∑ j : ι, u j • v j‖ ^ 2 = 2 * ∑ j : ι, u j ^ 2 := by
  classical
  have hinner : ∀ a b : ι, 2 * ⟪v a, v b⟫ =
      ‖v a‖ ^ 2 + ‖v b‖ ^ 2 - 2 + if a = b then (2 : ℝ) else 0 := fun a b ↦ by
    have hpol : 2 * ⟪v a, v b⟫ = ‖v a‖ ^ 2 + ‖v b‖ ^ 2 - dist (v a) (v b) ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real]
      ring
    by_cases hab : a = b
    · subst hab
      rw [hpol]
      simp
    · have hsq : dist (v a) (v b) ^ 2 = 2 := by rw [hv a b hab]; norm_num
      simp [hab, hpol, hsq]
  have hexp : 2 * ‖∑ j : ι, u j • v j‖ ^ 2 =
      ∑ a : ι, ∑ b : ι, u a * u b * (2 * ⟪v a, v b⟫) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hzero_cross : ∑ a : ι, ∑ b : ι, u a * u b * (‖v a‖ ^ 2 + ‖v b‖ ^ 2 - 2) = 0 := by
    have hterm : ∀ a b : ι, u a * u b * (‖v a‖ ^ 2 + ‖v b‖ ^ 2 - 2) =
        (u a * ‖v a‖ ^ 2) * u b + u a * (u b * ‖v b‖ ^ 2) - 2 * (u a * u b) := fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hu_sum, mul_zero, zero_mul, add_zero, sub_zero]
  have hdiag : ∑ a : ι, ∑ b : ι, u a * u b * (if a = b then (2 : ℝ) else 0) =
      2 * ∑ a : ι, u a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexp]
  calc ∑ a : ι, ∑ b : ι, u a * u b * (2 * ⟪v a, v b⟫)
      = ∑ a : ι, ∑ b : ι, (u a * u b * (‖v a‖ ^ 2 + ‖v b‖ ^ 2 - 2) +
          u a * u b * (if a = b then (2 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hinner a b, mul_add]
    _ = 0 + 2 * ∑ a : ι, u a ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        rw [hzero_cross, hdiag]
    _ = 2 * ∑ a : ι, u a ^ 2 := zero_add _

/-- Any equidistant family of `n + 1` points at mutual distance `√2` in a real inner product space
is affinely independent. -/
private theorem affineIndependent_of_dist_eq_sqrt_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Finite ι] {v : ι → E}
    (hv : ∀ i j : ι, i ≠ j → dist (v i) (v j) = Real.sqrt 2) :
    AffineIndependent ℝ v := by
  have := Fintype.ofFinite ι
  rw [affineIndependent_iff]
  intro s w hw hsum i hi
  classical
  let u : ι → ℝ := fun j ↦ if j ∈ s then w j else 0
  have hu_sum : ∑ j : ι, u j = 0 := by
    simpa [u, Finset.sum_ite_mem, Finset.univ_inter] using hw
  have hu_vec : ∑ j : ι, u j • v j = 0 := by
    simpa [u, Finset.sum_ite_mem, Finset.univ_inter] using hsum
  have hnorm_sq := two_mul_norm_sum_smul_sq_of_dist_eq_sqrt_two hv hu_sum
  rw [hu_vec, norm_zero, sq, mul_zero, mul_zero] at hnorm_sq
  have hsum_sq : ∑ j : ι, u j ^ 2 = 0 := by linarith
  have hu_zero : u i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (u j))).mp hsum_sq i (Finset.mem_univ i)
  have hui : u i = 0 := sq_eq_zero_iff.mp hu_zero
  simpa [u, hi] using hui

/-- The `n + 1` canonical regular simplex vertices `PaperLib.EuclideanSpace.regularSimplexVertex n`
in `ℝ^n` are affinely independent for every `n ≥ 1`. -/
theorem affineIndependent_regularSimplexVertex (n : ℕ) (hn : 1 ≤ n) :
    AffineIndependent ℝ (PaperLib.EuclideanSpace.regularSimplexVertex n) :=
  affineIndependent_of_dist_eq_sqrt_two fun _ _ hij ↦
    PaperLib.EuclideanSpace.dist_regularSimplexVertex_eq_sqrt_two hn hij

/-- The canonical regular `n`-simplex in `ℝ^n` (for `n ≥ 1`) with edge length `√2`. -/
noncomputable def regularSimplex (n : ℕ) (hn : 1 ≤ n) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
  ⟨PaperLib.EuclideanSpace.regularSimplexVertex n, affineIndependent_regularSimplexVertex n hn⟩

/-- The vertices of `regularSimplex n hn` are `PaperLib.EuclideanSpace.regularSimplexVertex n`. -/
@[simp]
theorem regularSimplex_points (n : ℕ) (hn : 1 ≤ n) :
    (regularSimplex n hn).points = PaperLib.EuclideanSpace.regularSimplexVertex n := by
  rfl

/-- The canonical `regularSimplex n hn` is equilateral. -/
theorem regularSimplex_equilateral (n : ℕ) (hn : 1 ≤ n) :
    (regularSimplex n hn).Equilateral :=
  ⟨Real.sqrt 2, fun _ _ hij ↦
    PaperLib.EuclideanSpace.dist_regularSimplexVertex_eq_sqrt_two hn hij⟩

/-- The diameter of the closed canonical regular `n`-simplex is `√2`. -/
theorem regularSimplex_diam_eq (n : ℕ) (hn : 1 ≤ n) :
    Metric.diam (regularSimplex n hn).closedInterior = Real.sqrt 2 := by
  rw [← (regularSimplex n hn).closedSimplex_eq_closedInterior,
    (regularSimplex n hn).diam_closedSimplex_eq_maxEdgeLength]
  have hne : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have heq := (regularSimplex_equilateral n hn).dist_eq_maxEdgeLength hne
  rw [← heq, regularSimplex_points]
  exact PaperLib.EuclideanSpace.dist_regularSimplexVertex_eq_sqrt_two hn hne

private lemma regularSimplex_maxEdgeLength (n : ℕ) (hn : 1 ≤ n) :
    (regularSimplex n hn).maxEdgeLength = Real.sqrt 2 := by
  rw [← (regularSimplex n hn).diam_closedSimplex_eq_maxEdgeLength,
    (regularSimplex n hn).closedSimplex_eq_closedInterior]
  exact regularSimplex_diam_eq n hn

/-- The circumradius of the canonical regular `n`-simplex of edge length `√2` is
`√(n / (n + 1))`. -/
theorem regularSimplex_circumradius_eq (n : ℕ) (hn : 1 ≤ n) :
    (regularSimplex n hn).circumradius = Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) := by
  have hs := regularSimplex_equilateral n hn
  rw [hs.circumradius_eq, regularSimplex_maxEdgeLength n hn]
  have hnonneg : 0 ≤ (n : ℝ) / (2 * (n : ℝ) + 2) := by positivity
  rw [← Real.sqrt_mul hnonneg]
  congr 1
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

/-- The inradius of the canonical regular `n`-simplex of edge length `√2` is
`1 / √(n (n + 1))`. -/
theorem regularSimplex_inradius_eq (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    (regularSimplex n hn).inradius = 1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hs := regularSimplex_equilateral n hn
  rw [hs.inradius_eq, regularSimplex_maxEdgeLength n hn]
  have hfac : 2 * (n : ℝ) * ((n : ℝ) + 1) = 2 * ((n : ℝ) * ((n : ℝ) + 1)) := by ring
  rw [hfac, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrtN : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (by positivity))).ne'
  field_simp [hsqrt2, hsqrtN]

/-- Sharpness of Jung's bound on every equilateral `n`-simplex in `ℝ^n`. -/
theorem jung_regularSimplex_sharp {n : ℕ} {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (hs : s.Equilateral) :
    chebyshevRadius s.nonempty_closedInterior s.isCompact_closedInterior.isBounded =
      Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Metric.diam s.closedInterior := by
  have hB : IsMinEnclosingBall s.closedInterior s.circumcenter s.circumradius :=
    equilateral_isMinEnclosingBall hs
  rw [← eq_chebyshevRadius_of_isMinEnclosingBall s.nonempty_closedInterior
    s.isCompact_closedInterior.isBounded hB]
  rw [hs.circumradius_eq, ← s.closedSimplex_eq_closedInterior,
    s.diam_closedSimplex_eq_maxEdgeLength]
  congr 2
  ring

/-- Canonical sharpness witness for Jung's theorem in every dimension `n ≥ 1`: the closed regular
`n`-simplex has strictly positive diameter and attains exact equality in Jung's inequality. -/
theorem jung_regularSimplex_canonical_sharp (n : ℕ) (hn : 1 ≤ n) :
    0 < Metric.diam (regularSimplex n hn).closedInterior ∧
      chebyshevRadius (regularSimplex n hn).nonempty_closedInterior
        (regularSimplex n hn).isCompact_closedInterior.isBounded =
      Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        Metric.diam (regularSimplex n hn).closedInterior := by
  refine ⟨?_, jung_regularSimplex_sharp (regularSimplex_equilateral n hn)⟩
  rw [regularSimplex_diam_eq n hn]
  exact Real.sqrt_pos.mpr (by norm_num)

end Jung

/-! ### 5. `n`-Dimensional Simplex Euler Inequality (`R ≥ n · r`) & Witnesses -/

section EulerAndWitnesses

/-- The `n`-dimensional simplex Euler inequality: for every non-degenerate `n`-simplex (`n ≥ 1`),
`n * r ≤ R`. -/
theorem euler_simplex_inequality {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    (n : ℝ) * s.inradius ≤ s.circumradius :=
  PaperLib.Affine.Simplex.mul_inradius_le_circumradius s

/-- Strengthened quadratic `n`-dimensional Euler inequality:
`dist I O ^ 2 + n ^ 2 * r ^ 2 ≤ R ^ 2`. -/
theorem euler_simplex_sq_inequality {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    dist s.incenter s.circumcenter ^ 2 + (n : ℝ) ^ 2 * s.inradius ^ 2 ≤ s.circumradius ^ 2 :=
  PaperLib.Affine.Simplex.dist_incenter_circumcenter_sq_add_mul_inradius_sq_le_circumradius_sq s

/-- Equality in the `n`-dimensional simplex Euler inequality for every equilateral `n`-simplex:
`R = n * r` and the incenter coincides with the circumcenter. -/
theorem euler_equilateral_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] {s : Affine.Simplex ℝ E n} (hs : s.Equilateral) :
    s.circumradius = (n : ℝ) * s.inradius ∧ s.incenter = s.circumcenter := by
  have hReq : s.circumradius = (n : ℝ) * s.inradius := by
    rw [hs.circumradius_eq, hs.inradius_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hsqrt_eq : Real.sqrt ((n : ℝ) / (2 * (n : ℝ) + 2)) =
        (n : ℝ) / Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne',
        ← Real.sqrt_mul (by positivity)]
      have hval :
          (n : ℝ) / (2 * (n : ℝ) + 2) * (2 * (n : ℝ) * ((n : ℝ) + 1)) = (n : ℝ) ^ 2 := by
        have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne2]
      rw [hval, Real.sqrt_sq hn_pos.le]
    rw [hsqrt_eq]
    ring
  have hsq := euler_simplex_sq_inequality s
  rw [hReq, mul_pow] at hsq
  have hdist_sq : dist s.incenter s.circumcenter ^ 2 ≤ 0 := by linarith
  have hdist_zero : dist s.incenter s.circumcenter = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hdist_sq (sq_nonneg _))
  exact ⟨hReq, dist_eq_zero.mp hdist_zero⟩

/-- Exact equality in the `n`-dimensional Euler inequality on the canonical regular `n`-simplex. -/
theorem euler_regularSimplex_sharp (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    (regularSimplex n hn).circumradius = (n : ℝ) * (regularSimplex n hn).inradius ∧
      (regularSimplex n hn).incenter = (regularSimplex n hn).circumcenter :=
  euler_equilateral_eq (regularSimplex_equilateral n hn)

private lemma affineIndependent_fin3_of_coords {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hcoord : ∀ w : Fin 3 → ℝ, w 0 + w 1 + w 2 = 0 →
      (∑ j : Fin 3, w j • v j) 0 = 0 → (∑ j : Fin 3, w j • v j) 1 = 0 →
      w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  have hvec : ∑ j : Fin 3, w j • v j = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : _)] at hsum
    simpa [Finset.weightedVSubOfPoint_apply] using hsum
  have hw' : w 0 + w 1 + w 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hw
  obtain ⟨hw0, hw1, hw2⟩ := hcoord w hw'
    (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hvec)
    (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hvec)
  fin_cases i <;> assumption

private noncomputable def rightTriangle2DVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

private theorem affineIndependent_rightTriangle2DVertices :
    AffineIndependent ℝ rightTriangle2DVertices := by
  refine affineIndependent_fin3_of_coords fun w hw' h0 h1 ↦ ?_
  have hw1 : w 1 = 0 := by simpa [Fin.sum_univ_three, rightTriangle2DVertices] using h0
  have hw2 : w 2 = 0 := by simpa [Fin.sum_univ_three, rightTriangle2DVertices] using h1
  exact ⟨by linarith, hw1, hw2⟩

private noncomputable def rightTriangle2D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨rightTriangle2DVertices, affineIndependent_rightTriangle2DVertices⟩

private lemma rightTriangle2D_points : rightTriangle2D.points = rightTriangle2DVertices := by
  rfl

/-- Strictness of Euler's inequality in `ℝ²`: there exists a non-degenerate triangle satisfying
`2 * r < R`. -/
theorem exists_triangle_two_mul_inradius_lt_circumradius :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), 2 * t.inradius < t.circumradius := by
  refine ⟨rightTriangle2D, ?_⟩
  have hmem_face : !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] ∈
      affineSpan ℝ (Set.range (rightTriangle2D.faceOpposite 0).points) := by
    have hw : ∑ j : Fin 2, (![(1 / 2 : ℝ), 1 / 2] j) = 1 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ (rightTriangle2D.faceOpposite 0).points
        ![(1 / 2 : ℝ), 1 / 2] = !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] := by
      rw [(rightTriangle2D.faceOpposite 0).affineCombination_univ_eq_sum_smul hw]
      ext k
      fin_cases k <;>
        simp [Fin.sum_univ_two, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
          rightTriangle2D_points, rightTriangle2DVertices]
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw _
  have hcc : !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] = rightTriangle2D.circumcenter := by
    have hmem_span : !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] ∈
        affineSpan ℝ (Set.range rightTriangle2D.points) :=
      rightTriangle2D.affineSpan_faceOpposite_le 0 hmem_face
    apply rightTriangle2D.eq_circumcenter_of_dist_eq hmem_span (r := Real.sqrt (1 / 2))
    intro i
    fin_cases i <;>
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, rightTriangle2D_points, rightTriangle2DVertices,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq]
      norm_num
  have hcc_face : rightTriangle2D.circumcenter ∈
      affineSpan ℝ (Set.range (rightTriangle2D.faceOpposite 0).points) :=
    hcc ▸ hmem_face
  have hne : rightTriangle2D.incenter ≠ rightTriangle2D.circumcenter := fun heq ↦
    rightTriangle2D.incenter_notMem_affineSpan_faceOpposite 0 (heq ▸ hcc_face)
  have hdist_pos : 0 < dist rightTriangle2D.incenter rightTriangle2D.circumcenter ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr hne)
  have hsq := euler_simplex_sq_inequality rightTriangle2D
  have hlt_sq : (2 * rightTriangle2D.inradius) ^ 2 < rightTriangle2D.circumradius ^ 2 := by
    have : (2 : ℝ) ^ 2 * rightTriangle2D.inradius ^ 2 < rightTriangle2D.circumradius ^ 2 := by
      norm_num at hsq ⊢
      linarith
    linarith
  nlinarith [rightTriangle2D.inradius_pos, rightTriangle2D.circumradius_nonneg]

private noncomputable def obtuseTriangle2DVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[2, 0], !₂[1, 1 / 2]]

private theorem affineIndependent_obtuseTriangle2DVertices :
    AffineIndependent ℝ obtuseTriangle2DVertices := by
  refine affineIndependent_fin3_of_coords fun w hw' h0 h1 ↦ ?_
  have hw0 : w 1 * 2 + w 2 = 0 := by simpa [Fin.sum_univ_three, obtuseTriangle2DVertices] using h0
  have hw1 : w 2 * (1 / 2) = 0 := by simpa [Fin.sum_univ_three, obtuseTriangle2DVertices] using h1
  have hw2 : w 2 = 0 := by linarith
  exact ⟨by linarith, by linarith, hw2⟩

private noncomputable def obtuseTriangle2D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨obtuseTriangle2DVertices, affineIndependent_obtuseTriangle2DVertices⟩

private lemma obtuseTriangle2D_points : obtuseTriangle2D.points = obtuseTriangle2DVertices := by
  rfl

/-- Counterexample showing circumspheres need not be minimal enclosing balls: there exists a
non-degenerate triangle in `ℝ²` whose circumsphere is not a minimal enclosing ball of its closed
simplex and whose Chebyshev radius is strictly smaller than its circumradius. -/
theorem exists_triangle_circumcenter_not_isMinEnclosingBall :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ IsMinEnclosingBall t.closedInterior t.circumcenter t.circumradius ∧
        chebyshevRadius t.nonempty_closedInterior t.isCompact_closedInterior.isBounded <
          t.circumradius := by
  refine ⟨obtuseTriangle2D, ?_⟩
  have hsqrt_54 : Real.sqrt (25 / 16 : ℝ) = 5 / 4 := by
    rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcc : !₂[(1 : ℝ), -(3 / 4 : ℝ)] = obtuseTriangle2D.circumcenter := by
    have hw : ∑ i : Fin 3, (![(5 / 4 : ℝ), 5 / 4, -(3 / 2)] i) = 1 := by
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ obtuseTriangle2D.points
        ![(5 / 4 : ℝ), 5 / 4, -(3 / 2)] = !₂[(1 : ℝ), -(3 / 4 : ℝ)] := by
      rw [obtuseTriangle2D.affineCombination_univ_eq_sum_smul hw]
      ext k
      fin_cases k <;>
        · simp only [obtuseTriangle2D_points, obtuseTriangle2DVertices, WithLp.ofLp_sum,
            Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
          rw [Fin.sum_univ_three]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          norm_num
    have hmem_span : !₂[(1 : ℝ), -(3 / 4 : ℝ)] ∈
        affineSpan ℝ (Set.range obtuseTriangle2D.points) := by
      rw [← hcomb]
      exact affineCombination_mem_affineSpan hw _
    apply obtuseTriangle2D.eq_circumcenter_of_dist_eq hmem_span (r := 5 / 4)
    intro i
    fin_cases i <;>
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, obtuseTriangle2D_points, obtuseTriangle2DVertices,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq]
      norm_num [hsqrt_54]
  have hcr : obtuseTriangle2D.circumradius = 5 / 4 := by
    rw [← obtuseTriangle2D.dist_circumcenter_eq_circumradius 0, ← hcc,
      EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, obtuseTriangle2D_points, obtuseTriangle2DVertices,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq]
    norm_num [hsqrt_54]
  have hsub_unit : obtuseTriangle2D.closedInterior ⊆ Metric.closedBall !₂[(1 : ℝ), 0] 1 := by
    rw [← obtuseTriangle2D.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    fin_cases i <;>
    · simp only [Fin.isValue, obtuseTriangle2D_points, obtuseTriangle2DVertices,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq]
      norm_num [hsqrt_4]
  have hcheb_le :
      chebyshevRadius obtuseTriangle2D.nonempty_closedInterior
        obtuseTriangle2D.isCompact_closedInterior.isBounded ≤ 1 :=
    chebyshevRadius_le_of_subset_closedBall _ _ hsub_unit
  have hlt :
      chebyshevRadius obtuseTriangle2D.nonempty_closedInterior
        obtuseTriangle2D.isCompact_closedInterior.isBounded <
        obtuseTriangle2D.circumradius := by
    rw [hcr]
    linarith
  refine ⟨fun hB ↦ ?_, hlt⟩
  have hle : obtuseTriangle2D.circumradius ≤ 1 :=
    hB.le_radius_of_subset_closedBall !₂[(1 : ℝ), 0] 1 hsub_unit
  rw [hcr] at hle
  linarith

end EulerAndWitnesses

end PaperLib.Geometry.Euclidean.Simplex
