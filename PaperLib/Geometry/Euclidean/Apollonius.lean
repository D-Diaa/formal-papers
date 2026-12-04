/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Apollonius Spheres, Bisector Frames, and Planar Hyperbolas

Foundational Euclidean and planar coordinate geometry for Apollonius distance-ratio loci,
equidistant bisector hyperplanes and canonical planar frames, and the planar right-branch
hyperbola governing $y$-axis intersection and tangency. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EuclideanGeometry.apollonianSphere`, `EuclideanGeometry.apollonianBall`,
  `EuclideanGeometry.apollonianClosedBall`, `EuclideanGeometry.apollonianCenter`,
  `EuclideanGeometry.apollonianRadius`: Apollonius spheres, open and closed balls, centers, and
  radii in metric and real vector spaces.
* `EuclideanGeometry.bisectorHyperplane`, `EuclideanGeometry.bisectorLeftHalfSpace`,
  `EuclideanGeometry.bisectorRightHalfSpace`: equidistant bisector hyperplane and open half-spaces.
* `EuclideanGeometry.bisectorFrame`, `EuclideanGeometry.reflectXAxis`: canonical planar affine
  isometry mapping `(a₀, d₀)` to `(±dist a₀ d₀ / 2, 0)` and the bisector to the $y$-axis, together
  with reflection across the $x$-axis.
* `EuclideanGeometry.hyperbolaRightBranch`, `EuclideanGeometry.hyperbolaInterior`: right branch
  and focus-containing interior of an axis-aligned planar hyperbola.

## Main results

* `EuclideanGeometry.apollonianCenter_eq_add`, `EuclideanGeometry.collinear_apollonianCenter`,
  `EuclideanGeometry.apollonianSphere_eq_sphere`, `EuclideanGeometry.apollonianBall_eq_ball`,
  `EuclideanGeometry.apollonianClosedBall_eq_closedBall`,
  `EuclideanGeometry.convex_apollonianBall`, `EuclideanGeometry.convex_apollonianClosedBall`,
  `EuclideanGeometry.mem_apollonianBall_self`, `EuclideanGeometry.dist_apollonianCenter_right`,
  `EuclideanGeometry.dist_apollonianCenter_left`, `EuclideanGeometry.apollonianCenter_map`:
  exact metric-sphere/ball identifications for `0 ≤ α < 1`, convexity, collinearity, focal
  distances, and affine-isometry equivariance.
* `EuclideanGeometry.dist_sq_sub_dist_sq_eq_two_mul_inner_midpoint`,
  `EuclideanGeometry.mem_bisectorHyperplane_iff_inner_eq_zero`,
  `EuclideanGeometry.mem_bisectorLeftHalfSpace_iff_inner_neg`,
  `EuclideanGeometry.mem_bisectorRightHalfSpace_iff_inner_pos`,
  `EuclideanGeometry.exists_mem_bisectorHyperplane_of_continuousOn`: polarization identity,
  inner-product characterizations, and intermediate-value bisector crossing for continuous curves.
* `EuclideanGeometry.bisectorFrame_apply_left`, `EuclideanGeometry.bisectorFrame_apply_right`,
  `EuclideanGeometry.bisectorFrame_zero_eq_zero_iff`,
  `EuclideanGeometry.bisectorFrame_zero_pos_iff`,
  `EuclideanGeometry.bisectorFrame_zero_neg_iff`, `EuclideanGeometry.reflectXAxis_symm`:
  canonical planar bisector-frame coordinates and $x$-axis reflection properties.
* `EuclideanGeometry.apollonianBall_inter_yAxis_iff_mem_hyperbolaInterior`,
  `EuclideanGeometry.apollonianSphere_unique_yAxis_iff_mem_hyperbolaRightBranch`,
  `EuclideanGeometry.abs_lt_slope_mul_of_mem_hyperbolaRightBranch`,
  `EuclideanGeometry.slope_mul_sub_abs_eq`: necessary and sufficient hyperbola criteria for
  $y$-axis intersection and unique tangency of planar Apollonius loci, asymptotic slope bound, and
  exact asymptotic gap identity.

## References

* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America,
  1967, `doi:10.5948/upo9780883859346`, ISBN `9780883856192`.
* M. Berger, *Geometry II*, Springer, 1987, `doi:10.1007/978-3-540-93816-3`.
* J. C. Lagarias, C. L. Mallows, and A. R. Wilks, *Beyond the Descartes Circle Theorem*,
  Amer. Math. Monthly **109** (2002), 338–361, `doi:10.1080/00029890.2002.11920896`.

## Tags

Apollonius sphere, Apollonius ball, perpendicular bisector, affine isometry, planar hyperbola,
Euclidean geometry
-/

public section

namespace EuclideanGeometry

/-! ### Section 1: Apollonius Spheres & Balls in Real Inner Product Spaces -/

section ApolloniusMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- The Apollonius sphere of points $p$ satisfying $d(p, b) = \alpha\,d(p, a)$ in a pseudometric
space. -/
@[expose] def apollonianSphere (a b : E) (α : ℝ) : Set E :=
  {p | dist p b = α * dist p a}

/-- Definitional set-builder unfolding of `EuclideanGeometry.apollonianSphere`. -/
theorem apollonianSphere_def (a b : E) (α : ℝ) :
    apollonianSphere a b α = {p | dist p b = α * dist p a} := rfl

/-- Membership characterization of `EuclideanGeometry.apollonianSphere`. -/
@[simp, grind =]
theorem mem_apollonianSphere_iff {a b p : E} {α : ℝ} :
    p ∈ apollonianSphere a b α ↔ dist p b = α * dist p a := Iff.rfl

/-- The open Apollonius ball of points $p$ satisfying $d(p, b) < \alpha\,d(p, a)$ in a
pseudometric space. -/
@[expose] def apollonianBall (a b : E) (α : ℝ) : Set E :=
  {p | dist p b < α * dist p a}

/-- Definitional set-builder unfolding of `EuclideanGeometry.apollonianBall`. -/
theorem apollonianBall_def (a b : E) (α : ℝ) :
    apollonianBall a b α = {p | dist p b < α * dist p a} := rfl

/-- Membership characterization of `EuclideanGeometry.apollonianBall`. -/
@[simp, grind =]
theorem mem_apollonianBall_iff {a b p : E} {α : ℝ} :
    p ∈ apollonianBall a b α ↔ dist p b < α * dist p a := Iff.rfl

/-- The closed Apollonius ball of points $p$ satisfying $d(p, b) \le \alpha\,d(p, a)$ in a
pseudometric space. -/
@[expose] def apollonianClosedBall (a b : E) (α : ℝ) : Set E :=
  {p | dist p b ≤ α * dist p a}

/-- Definitional set-builder unfolding of `EuclideanGeometry.apollonianClosedBall`. -/
theorem apollonianClosedBall_def (a b : E) (α : ℝ) :
    apollonianClosedBall a b α = {p | dist p b ≤ α * dist p a} := rfl

/-- Membership characterization of `EuclideanGeometry.apollonianClosedBall`. -/
@[simp, grind =]
theorem mem_apollonianClosedBall_iff {a b p : E} {α : ℝ} :
    p ∈ apollonianClosedBall a b α ↔ dist p b ≤ α * dist p a := Iff.rfl

/-- The open Apollonius ball is contained in the closed Apollonius ball. -/
theorem apollonianBall_subset_apollonianClosedBall (a b : E) (α : ℝ) :
    apollonianBall a b α ⊆ apollonianClosedBall a b α := fun _ hp ↦
  (mem_apollonianBall_iff.mp hp).le

/-- The Apollonius sphere is contained in the closed Apollonius ball. -/
theorem apollonianSphere_subset_apollonianClosedBall (a b : E) (α : ℝ) :
    apollonianSphere a b α ⊆ apollonianClosedBall a b α := fun _ hp ↦
  (mem_apollonianSphere_iff.mp hp).le

/-- The Apollonius radius $(\alpha / (1 - \alpha^2))\,d(a, b)$ associated with foci $a, b$ and
ratio $\alpha$ (for $0 \le \alpha < 1$). -/
@[expose] noncomputable def apollonianRadius (a b : E) (α : ℝ) : ℝ :=
  (α / (1 - α ^ 2)) * dist a b

/-- Definitional unfolding of `EuclideanGeometry.apollonianRadius`. -/
theorem apollonianRadius_def (a b : E) (α : ℝ) :
    apollonianRadius a b α = (α / (1 - α ^ 2)) * dist a b := rfl

/-- For $0 \le \alpha < 1$, `apollonianRadius a b α` is nonnegative. -/
theorem apollonianRadius_nonneg (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 ≤ apollonianRadius a b α := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  rw [apollonianRadius_def]
  exact mul_nonneg (div_nonneg hα₀ hden.le) dist_nonneg

end ApolloniusMetric

section ApolloniusCenter

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Apollonius center $(1 / (1 - \alpha^2)) \cdot b - (\alpha^2 / (1 - \alpha^2)) \cdot a$
for foci $a, b$ and ratio $\alpha$ ($\alpha^2 \ne 1$). -/
@[expose] noncomputable def apollonianCenter (a b : E) (α : ℝ) : E :=
  (1 / (1 - α ^ 2)) • b - (α ^ 2 / (1 - α ^ 2)) • a

/-- Definitional unfolding of `EuclideanGeometry.apollonianCenter`. -/
theorem apollonianCenter_def (a b : E) (α : ℝ) :
    apollonianCenter a b α = (1 / (1 - α ^ 2)) • b - (α ^ 2 / (1 - α ^ 2)) • a := rfl

/-- Equivalent offset representation `apollonianCenter a b α = b + (α ^ 2 / (1 - α ^ 2)) • (b - a)`
whenever `α ^ 2 ≠ 1`. -/
theorem apollonianCenter_eq_add (a b : E) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    apollonianCenter a b α = b + (α ^ 2 / (1 - α ^ 2)) • (b - a) := by
  have hden : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα.symm
  have h1 : 1 / (1 - α ^ 2) = 1 + α ^ 2 / (1 - α ^ 2) := by
    field_simp [hden]
    ring
  rw [apollonianCenter_def, h1, add_smul, one_smul, smul_sub]
  abel

/-- Collinearity of `{a, b, apollonianCenter a b α}` in any real vector space whenever `α ^ 2 ≠ 1`.
-/
theorem collinear_apollonianCenter (a b : E) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    Collinear ℝ ({a, b, apollonianCenter a b α} : Set E) := by
  rw [collinear_iff_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b _))]
  refine ⟨b - a, fun p hp ↦ ?_⟩
  rcases hp with rfl | rfl | rfl
  · refine ⟨-1, ?_⟩
    simp [vadd_eq_add]
  · refine ⟨0, ?_⟩
    simp [vadd_eq_add]
  · refine ⟨α ^ 2 / (1 - α ^ 2), ?_⟩
    rw [vadd_eq_add, add_comm, apollonianCenter_eq_add a b hα]

end ApolloniusCenter

section ApolloniusCenterFin

/-- Coordinate evaluation of `apollonianCenter` in `EuclideanSpace ℝ (Fin d)`. -/
theorem apollonianCenter_apply {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (α : ℝ) (i : Fin d) :
    apollonianCenter a b α i = (1 / (1 - α ^ 2)) * b i - (α ^ 2 / (1 - α ^ 2)) * a i := by
  simp [apollonianCenter_def]

/-- Zeroth coordinate of `apollonianCenter a b α` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem apollonianCenter_apply_zero (a b : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    apollonianCenter a b α 0 = (1 / (1 - α ^ 2)) * b 0 - (α ^ 2 / (1 - α ^ 2)) * a 0 :=
  apollonianCenter_apply a b α 0

/-- First coordinate of `apollonianCenter a b α` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem apollonianCenter_apply_one (a b : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    apollonianCenter a b α 1 = (1 / (1 - α ^ 2)) * b 1 - (α ^ 2 / (1 - α ^ 2)) * a 1 :=
  apollonianCenter_apply a b α 1

end ApolloniusCenterFin

section ApolloniusMetricSelf

/-- In any metric space, `b ∈ apollonianBall a b α` whenever `0 < α` and `a ≠ b`. -/
theorem mem_apollonianBall_self {E : Type*} [MetricSpace E] {a b : E} {α : ℝ}
    (hα : 0 < α) (hab : a ≠ b) : b ∈ apollonianBall a b α := by
  rw [mem_apollonianBall_iff, dist_self]
  exact mul_pos hα (dist_pos.mpr hab.symm)

/-- For $0 < \alpha < 1$ and $a \ne b$ in a metric space, `0 < apollonianRadius a b α`. -/
theorem apollonianRadius_pos {E : Type*} [MetricSpace E] {a b : E} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hab : a ≠ b) :
    0 < apollonianRadius a b α := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  rw [apollonianRadius_def]
  exact mul_pos (div_pos hα₀ hden) (dist_pos.mpr hab)

end ApolloniusMetricSelf

section ApolloniusInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma apollonian_center_dist_sq_identity (a b p : E) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    (1 - α ^ 2) * (dist p (apollonianCenter a b α) ^ 2 - apollonianRadius a b α ^ 2) =
      dist p b ^ 2 - (α * dist p a) ^ 2 := by
  have hden : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα.symm
  have hsub : (1 - α ^ 2) • (p - apollonianCenter a b α) = (p - b) - α ^ 2 • (p - a) := by
    rw [apollonianCenter_eq_add a b hα, smul_sub, smul_add, smul_smul,
      mul_div_cancel₀ _ hden, smul_sub]
    module
  have hnorm_ab : α ^ 2 * ‖a - b‖ ^ 2 = α ^ 2 * ‖(p - b) - (p - a)‖ ^ 2 := by
    rw [show (p - b) - (p - a) = a - b by abel]
  have hsq : (1 - α ^ 2) ^ 2 * dist p (apollonianCenter a b α) ^ 2 - α ^ 2 * dist a b ^ 2 =
      (1 - α ^ 2) * (dist p b ^ 2 - (α * dist p a) ^ 2) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have h1 : (1 - α ^ 2) ^ 2 * ‖p - apollonianCenter a b α‖ ^ 2 =
        ‖(1 - α ^ 2) • (p - apollonianCenter a b α)‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1, hsub, hnorm_ab, norm_sub_sq_real (p - b) (α ^ 2 • (p - a)),
      norm_sub_sq_real (p - b) (p - a), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    ring
  have hr : (1 - α ^ 2) ^ 2 * apollonianRadius a b α ^ 2 = α ^ 2 * dist a b ^ 2 := by
    rw [apollonianRadius_def]
    field_simp [hden]
  have hmul : (1 - α ^ 2) *
      ((1 - α ^ 2) * (dist p (apollonianCenter a b α) ^ 2 - apollonianRadius a b α ^ 2) -
        (dist p b ^ 2 - (α * dist p a) ^ 2)) = 0 := by
    linarith
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left hden)

/-- For $0 \le \alpha < 1$, the Apollonius sphere `{p | dist p b = α * dist p a}` equals the
metric sphere centered at `apollonianCenter a b α` with radius `apollonianRadius a b α`. -/
theorem apollonianSphere_eq_sphere (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    apollonianSphere a b α = Metric.sphere (apollonianCenter a b α) (apollonianRadius a b α) := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hα : α ^ 2 ≠ 1 := by nlinarith
  have hr : 0 ≤ apollonianRadius a b α := apollonianRadius_nonneg a b hα₀ hα₁
  ext p
  rw [mem_apollonianSphere_iff, Metric.mem_sphere]
  have hid := apollonian_center_dist_sq_identity a b p hα
  have hsq_b : dist p b = α * dist p a ↔ dist p b ^ 2 = (α * dist p a) ^ 2 :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg hα₀ dist_nonneg)).symm
  have hsq_c : dist p (apollonianCenter a b α) = apollonianRadius a b α ↔
      dist p (apollonianCenter a b α) ^ 2 = apollonianRadius a b α ^ 2 :=
    (sq_eq_sq₀ dist_nonneg hr).symm
  rw [hsq_b, hsq_c]
  constructor <;> intro h
  · have hmul : (1 - α ^ 2) *
        (dist p (apollonianCenter a b α) ^ 2 - apollonianRadius a b α ^ 2) = 0 := by
      rw [hid, h, sub_self]
    linarith [(mul_eq_zero.mp hmul).resolve_left hden.ne']
  · have hmul : dist p b ^ 2 - (α * dist p a) ^ 2 = 0 := by
      rw [← hid, h, sub_self, mul_zero]
    linarith

/-- For $0 \le \alpha < 1$, the open Apollonius ball `{p | dist p b < α * dist p a}` equals the
open metric ball centered at `apollonianCenter a b α` with radius `apollonianRadius a b α`. -/
theorem apollonianBall_eq_ball (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    apollonianBall a b α = Metric.ball (apollonianCenter a b α) (apollonianRadius a b α) := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hα : α ^ 2 ≠ 1 := by nlinarith
  have hr : 0 ≤ apollonianRadius a b α := apollonianRadius_nonneg a b hα₀ hα₁
  ext p
  rw [mem_apollonianBall_iff, Metric.mem_ball]
  have hid := apollonian_center_dist_sq_identity a b p hα
  have hsq_b : dist p b < α * dist p a ↔ dist p b ^ 2 < (α * dist p a) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (mul_nonneg hα₀ dist_nonneg)).symm
  have hsq_c : dist p (apollonianCenter a b α) < apollonianRadius a b α ↔
      dist p (apollonianCenter a b α) ^ 2 < apollonianRadius a b α ^ 2 :=
    (sq_lt_sq₀ dist_nonneg hr).symm
  rw [hsq_b, hsq_c]
  constructor <;> intro h
  · have hneg : (1 - α ^ 2) *
        (dist p (apollonianCenter a b α) ^ 2 - apollonianRadius a b α ^ 2) < 0 := by
      rw [hid]; linarith
    have := neg_of_mul_neg_right hneg hden.le
    linarith
  · have hneg : dist p b ^ 2 - (α * dist p a) ^ 2 < 0 := by
      rw [← hid]
      exact mul_neg_of_pos_of_neg hden (sub_neg.mpr h)
    linarith

/-- For $0 \le \alpha < 1$, the closed Apollonius ball `{p | dist p b ≤ α * dist p a}` equals
the closed metric ball centered at `apollonianCenter a b α` with radius `apollonianRadius a b α`.
-/
theorem apollonianClosedBall_eq_closedBall (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    apollonianClosedBall a b α =
      Metric.closedBall (apollonianCenter a b α) (apollonianRadius a b α) := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hα : α ^ 2 ≠ 1 := by nlinarith
  have hr : 0 ≤ apollonianRadius a b α := apollonianRadius_nonneg a b hα₀ hα₁
  ext p
  rw [mem_apollonianClosedBall_iff, Metric.mem_closedBall]
  have hid := apollonian_center_dist_sq_identity a b p hα
  have hsq_b : dist p b ≤ α * dist p a ↔ dist p b ^ 2 ≤ (α * dist p a) ^ 2 :=
    (sq_le_sq₀ dist_nonneg (mul_nonneg hα₀ dist_nonneg)).symm
  have hsq_c : dist p (apollonianCenter a b α) ≤ apollonianRadius a b α ↔
      dist p (apollonianCenter a b α) ^ 2 ≤ apollonianRadius a b α ^ 2 :=
    (sq_le_sq₀ dist_nonneg hr).symm
  rw [hsq_b, hsq_c]
  constructor <;> intro h
  · have hnonpos : (1 - α ^ 2) *
        (dist p (apollonianCenter a b α) ^ 2 - apollonianRadius a b α ^ 2) ≤ 0 := by
      rw [hid]; linarith
    have := nonpos_of_mul_nonpos_right hnonpos hden
    linarith
  · have hnonpos : dist p b ^ 2 - (α * dist p a) ^ 2 ≤ 0 := by
      rw [← hid]
      exact mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr h)
    linarith

/-- For $0 \le \alpha < 1$, the open Apollonius ball `apollonianBall a b α` is convex. -/
theorem convex_apollonianBall (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Convex ℝ (apollonianBall a b α) := by
  rw [apollonianBall_eq_ball a b hα₀ hα₁]
  exact convex_ball _ _

/-- For $0 \le \alpha < 1$, the closed Apollonius ball `apollonianClosedBall a b α` is convex. -/
theorem convex_apollonianClosedBall (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Convex ℝ (apollonianClosedBall a b α) := by
  rw [apollonianClosedBall_eq_closedBall a b hα₀ hα₁]
  exact convex_closedBall _ _

/-- Distance from `apollonianCenter a b α` to the focus `b` for $0 \le \alpha < 1$:
`dist (apollonianCenter a b α) b = (α ^ 2 / (1 - α ^ 2)) * dist a b`. -/
theorem dist_apollonianCenter_right (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    dist (apollonianCenter a b α) b = (α ^ 2 / (1 - α ^ 2)) * dist a b := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hα : α ^ 2 ≠ 1 := by nlinarith
  rw [apollonianCenter_eq_add a b hα, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg α) hden.le), dist_comm, dist_eq_norm]

/-- Distance from `apollonianCenter a b α` to the focus `a` for $0 \le \alpha < 1$:
`dist (apollonianCenter a b α) a = (1 / (1 - α ^ 2)) * dist a b`. -/
theorem dist_apollonianCenter_left (a b : E) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    dist (apollonianCenter a b α) a = (1 / (1 - α ^ 2)) * dist a b := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hα : α ^ 2 ≠ 1 := by nlinarith
  have hdiff : apollonianCenter a b α - a = (1 / (1 - α ^ 2)) • (b - a) := by
    have h1 : 1 + α ^ 2 / (1 - α ^ 2) = 1 / (1 - α ^ 2) := by
      field_simp [hden.ne']
      ring
    rw [apollonianCenter_eq_add a b hα, ← h1]
    module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hden.le),
    dist_comm, dist_eq_norm]

end ApolloniusInnerProduct

section ApolloniusEquivariance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every affine isometry equivalence preserves membership in `apollonianSphere`. -/
theorem map_mem_apollonianSphere_iff (e : E ≃ᵃⁱ[ℝ] F) (a b p : E) (α : ℝ) :
    e p ∈ apollonianSphere (e a) (e b) α ↔ p ∈ apollonianSphere a b α := by
  simp [mem_apollonianSphere_iff]

/-- Every affine isometry equivalence preserves membership in `apollonianBall`. -/
theorem map_mem_apollonianBall_iff (e : E ≃ᵃⁱ[ℝ] F) (a b p : E) (α : ℝ) :
    e p ∈ apollonianBall (e a) (e b) α ↔ p ∈ apollonianBall a b α := by
  simp [mem_apollonianBall_iff]

/-- Every affine isometry equivalence preserves membership in `apollonianClosedBall`. -/
theorem map_mem_apollonianClosedBall_iff (e : E ≃ᵃⁱ[ℝ] F) (a b p : E) (α : ℝ) :
    e p ∈ apollonianClosedBall (e a) (e b) α ↔ p ∈ apollonianClosedBall a b α := by
  simp [mem_apollonianClosedBall_iff]

/-- Every affine isometry equivalence preserves `apollonianRadius`. -/
@[simp]
theorem apollonianRadius_map (e : E ≃ᵃⁱ[ℝ] F) (a b : E) (α : ℝ) :
    apollonianRadius (e a) (e b) α = apollonianRadius a b α := by
  simp [apollonianRadius_def]

/-- Every affine isometry equivalence commutes with `apollonianCenter` whenever `α ^ 2 ≠ 1`. -/
theorem apollonianCenter_map (e : E ≃ᵃⁱ[ℝ] F) (a b : E) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    apollonianCenter (e a) (e b) α = e (apollonianCenter a b α) := by
  rw [apollonianCenter_eq_add _ _ hα, apollonianCenter_eq_add _ _ hα]
  have h := e.map_vadd b ((α ^ 2 / (1 - α ^ 2)) • (b - a))
  simp only [vadd_eq_add, map_smul] at h
  have hv : e.linearIsometryEquiv (b - a) = e b - e a := by
    simpa [vsub_eq_sub] using e.map_vsub b a
  rw [hv] at h
  rw [add_comm (e b) _, ← h, add_comm]

end ApolloniusEquivariance

/-! ### Section 2: Bisector Hyperplane, Half-Spaces, and Planar Frame Reduction -/

section BisectorMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- The perpendicular bisector hyperplane `{p | dist p d = dist p a}` equidistant from `d` and `a`.
-/
@[expose] def bisectorHyperplane (d a : E) : Set E :=
  {p | dist p d = dist p a}

/-- Definitional set-builder unfolding of `EuclideanGeometry.bisectorHyperplane`. -/
theorem bisectorHyperplane_def (d a : E) :
    bisectorHyperplane d a = {p | dist p d = dist p a} := rfl

/-- Membership characterization of `EuclideanGeometry.bisectorHyperplane`. -/
@[simp, grind =]
theorem mem_bisectorHyperplane_iff {d a p : E} :
    p ∈ bisectorHyperplane d a ↔ dist p d = dist p a := Iff.rfl

/-- Symmetry of `EuclideanGeometry.bisectorHyperplane` in its two focus arguments. -/
theorem bisectorHyperplane_comm (d a : E) :
    bisectorHyperplane d a = bisectorHyperplane a d := by
  ext p
  simp [eq_comm]

/-- The open bisector half-space `{p | dist p d < dist p a}` strictly closer to `d` than to `a`.
-/
@[expose] def bisectorLeftHalfSpace (d a : E) : Set E :=
  {p | dist p d < dist p a}

/-- Definitional set-builder unfolding of `EuclideanGeometry.bisectorLeftHalfSpace`. -/
theorem bisectorLeftHalfSpace_def (d a : E) :
    bisectorLeftHalfSpace d a = {p | dist p d < dist p a} := rfl

/-- Membership characterization of `EuclideanGeometry.bisectorLeftHalfSpace`. -/
@[simp, grind =]
theorem mem_bisectorLeftHalfSpace_iff {d a p : E} :
    p ∈ bisectorLeftHalfSpace d a ↔ dist p d < dist p a := Iff.rfl

/-- The open bisector half-space `{p | dist p a < dist p d}` strictly closer to `a` than to `d`.
-/
@[expose] def bisectorRightHalfSpace (d a : E) : Set E :=
  {p | dist p a < dist p d}

/-- Definitional set-builder unfolding of `EuclideanGeometry.bisectorRightHalfSpace`. -/
theorem bisectorRightHalfSpace_def (d a : E) :
    bisectorRightHalfSpace d a = {p | dist p a < dist p d} := rfl

/-- Membership characterization of `EuclideanGeometry.bisectorRightHalfSpace`. -/
@[simp, grind =]
theorem mem_bisectorRightHalfSpace_iff {d a p : E} :
    p ∈ bisectorRightHalfSpace d a ↔ dist p a < dist p d := Iff.rfl

/-- Swapping `d` and `a` exchanges `bisectorLeftHalfSpace` and `bisectorRightHalfSpace`. -/
theorem bisectorLeftHalfSpace_comm (d a : E) :
    bisectorLeftHalfSpace d a = bisectorRightHalfSpace a d := rfl

/-- Every continuous curve `γ : ℝ → E` on `Set.Icc t₀ t₁` (`t₀ ≤ t₁`) satisfying
`dist (γ t₀) a ≤ dist (γ t₀) d` and `dist (γ t₁) d ≤ dist (γ t₁) a` intersects
`bisectorHyperplane d a` at some `t ∈ Set.Icc t₀ t₁`. -/
theorem exists_mem_bisectorHyperplane_of_continuousOn {d a : E} {γ : ℝ → E} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hγ : ContinuousOn γ (Set.Icc t₀ t₁))
    (h₀ : dist (γ t₀) a ≤ dist (γ t₀) d) (h₁ : dist (γ t₁) d ≤ dist (γ t₁) a) :
    ∃ t ∈ Set.Icc t₀ t₁, γ t ∈ bisectorHyperplane d a := by
  let f : ℝ → ℝ := fun t ↦ dist (γ t) d - dist (γ t) a
  have hf : ContinuousOn f (Set.Icc t₀ t₁) :=
    (continuous_dist.comp_continuousOn (hγ.prodMk continuousOn_const)).sub
      (continuous_dist.comp_continuousOn (hγ.prodMk continuousOn_const))
  have hf₀ : 0 ≤ f t₀ := sub_nonneg.mpr h₀
  have hf₁ : f t₁ ≤ 0 := sub_nonpos.mpr h₁
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc' ht hf ⟨hf₁, hf₀⟩
  exact ⟨t, ht_mem, mem_bisectorHyperplane_iff.mpr (sub_eq_zero.mp hft)⟩

end BisectorMetric

section BisectorInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization identity for the squared-distance difference to two points `d` and `a` in terms
of the midpoint `midpoint ℝ a d`: `dist p d ^ 2 - dist p a ^ 2 = 2 * ⟨p - midpoint ℝ a d, a - d⟩`.
-/
theorem dist_sq_sub_dist_sq_eq_two_mul_inner_midpoint (d a p : E) :
    dist p d ^ 2 - dist p a ^ 2 = 2 * inner ℝ (p - midpoint ℝ a d) (a - d) := by
  have hmid : midpoint ℝ a d = (1 / 2 : ℝ) • (a + d) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  have hpd : p - d = p - midpoint ℝ a d + (1 / 2 : ℝ) • (a - d) := by
    rw [hmid]
    module
  have hpa : p - a = p - midpoint ℝ a d - (1 / 2 : ℝ) • (a - d) := by
    rw [hmid]
    module
  rw [dist_eq_norm, dist_eq_norm, hpd, hpa,
    norm_add_sq_real (p - midpoint ℝ a d) ((1 / 2 : ℝ) • (a - d)),
    norm_sub_sq_real (p - midpoint ℝ a d) ((1 / 2 : ℝ) • (a - d)), inner_smul_right]
  ring

/-- Inner-product characterization of `bisectorHyperplane d a`. -/
theorem mem_bisectorHyperplane_iff_inner_eq_zero {d a p : E} :
    p ∈ bisectorHyperplane d a ↔ inner ℝ (p - midpoint ℝ a d) (a - d) = 0 := by
  rw [mem_bisectorHyperplane_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sub_eq_zero,
    dist_sq_sub_dist_sq_eq_two_mul_inner_midpoint]
  simp

/-- Inner-product characterization of `bisectorLeftHalfSpace d a`. -/
theorem mem_bisectorLeftHalfSpace_iff_inner_neg {d a p : E} :
    p ∈ bisectorLeftHalfSpace d a ↔ inner ℝ (p - midpoint ℝ a d) (a - d) < 0 := by
  rw [mem_bisectorLeftHalfSpace_iff, ← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sub_neg,
    dist_sq_sub_dist_sq_eq_two_mul_inner_midpoint]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of `bisectorRightHalfSpace d a`. -/
theorem mem_bisectorRightHalfSpace_iff_inner_pos {d a p : E} :
    p ∈ bisectorRightHalfSpace d a ↔ 0 < inner ℝ (p - midpoint ℝ a d) (a - d) := by
  rw [mem_bisectorRightHalfSpace_iff, ← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sub_pos,
    dist_sq_sub_dist_sq_eq_two_mul_inner_midpoint]
  constructor <;> intro h <;> linarith

/-- The midpoint `midpoint ℝ a d` belongs to `bisectorHyperplane d a`. -/
theorem midpoint_mem_bisectorHyperplane (d a : E) :
    midpoint ℝ a d ∈ bisectorHyperplane d a := by
  rw [mem_bisectorHyperplane_iff_inner_eq_zero, sub_self, inner_zero_left]

end BisectorInnerProduct

section PlanarFrames

/-- Canonical planar affine isometry equivalence mapping the midpoint of `a₀` and `d₀` to the
origin, the unit vector `(1 / dist a₀ d₀) • (a₀ - d₀)` to the positive $x$-axis, and its
quarter-turn `rot90 u` to the positive $y$-axis. -/
@[expose] noncomputable def bisectorFrame (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let u := (1 / dist a₀ d₀) • (a₀ - d₀)
  have hu : ‖u‖ = 1 := by
    have hd : 0 < dist a₀ d₀ := dist_pos.mpr ha
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le), ← dist_eq_norm,
      one_div_mul_cancel hd.ne']
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![inner ℝ v u, inner ℝ v (rot90 u)]
      invFun := fun w ↦ w 0 • u + w 1 • rot90 u
      left_inv := fun v ↦ (eq_inner_smul_add_rot90_of_norm_eq_one hu v).symm
      right_inv := fun w ↦ by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, inner_add_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
            inner_rot90_self, mul_zero, add_zero]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            inner_add_left, real_inner_smul_left, inner_self_rot90, mul_zero, zero_add,
            real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow, mul_one]
      map_add' := fun v w ↦ by
        ext i
        fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp [real_inner_smul_left]
      norm_map' := fun v ↦ by
        change ‖WithLp.toLp 2 ![inner ℝ v u, inner ℝ v (rot90 u)]‖ = ‖v‖
        have hsq : ‖WithLp.toLp 2 ![inner ℝ v u, inner ℝ v (rot90 u)]‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            norm_sq_eq_inner_sq_add_inner_rot90_sq hu v]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![inner ℝ v u, inner ℝ v (rot90 u)]),
          norm_nonneg v] }
  AffineIsometryEquiv.mk'
    (fun p ↦ WithLp.toLp 2 ![inner ℝ (p - midpoint ℝ a₀ d₀) u,
      inner ℝ (p - midpoint ℝ a₀ d₀) (rot90 u)])
    L
    (midpoint ℝ a₀ d₀)
    fun p ↦ by
      rw [vsub_eq_sub, vadd_eq_add]
      ext i
      fin_cases i
      · change inner ℝ (p - midpoint ℝ a₀ d₀) u =
          inner ℝ (p - midpoint ℝ a₀ d₀) u + inner ℝ (midpoint ℝ a₀ d₀ - midpoint ℝ a₀ d₀) u
        simp
      · change inner ℝ (p - midpoint ℝ a₀ d₀) (rot90 u) =
          inner ℝ (p - midpoint ℝ a₀ d₀) (rot90 u) +
            inner ℝ (midpoint ℝ a₀ d₀ - midpoint ℝ a₀ d₀) (rot90 u)
        simp

/-- Zeroth coordinate of `bisectorFrame a₀ d₀ ha p`. -/
@[simp, grind =]
theorem bisectorFrame_apply_zero (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀)
    (p : EuclideanSpace ℝ (Fin 2)) :
    bisectorFrame a₀ d₀ ha p 0 =
      (1 / dist a₀ d₀) * inner ℝ (p - midpoint ℝ a₀ d₀) (a₀ - d₀) := by
  change (WithLp.toLp 2 ![inner ℝ (p - midpoint ℝ a₀ d₀) ((1 / dist a₀ d₀) • (a₀ - d₀)),
    inner ℝ (p - midpoint ℝ a₀ d₀) (rot90 ((1 / dist a₀ d₀) • (a₀ - d₀)))]) 0 = _
  simp [inner_smul_right]

/-- First coordinate of `bisectorFrame a₀ d₀ ha p`. -/
@[simp, grind =]
theorem bisectorFrame_apply_one (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀)
    (p : EuclideanSpace ℝ (Fin 2)) :
    bisectorFrame a₀ d₀ ha p 1 =
      (1 / dist a₀ d₀) * inner ℝ (p - midpoint ℝ a₀ d₀) (rot90 (a₀ - d₀)) := by
  change (WithLp.toLp 2 ![inner ℝ (p - midpoint ℝ a₀ d₀) ((1 / dist a₀ d₀) • (a₀ - d₀)),
    inner ℝ (p - midpoint ℝ a₀ d₀) (rot90 ((1 / dist a₀ d₀) • (a₀ - d₀)))]) 1 = _
  simp [rot90_smul, inner_smul_right]

/-- Inverse coordinate reconstruction formula for `(bisectorFrame a₀ d₀ ha).symm`. -/
theorem bisectorFrame_symm_apply (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (bisectorFrame a₀ d₀ ha).symm w =
      midpoint ℝ a₀ d₀ + w 0 • ((1 / dist a₀ d₀) • (a₀ - d₀)) +
        w 1 • rot90 ((1 / dist a₀ d₀) • (a₀ - d₀)) := by
  rw [AffineIsometryEquiv.symm_apply_eq]
  have h1 : ‖a₀ - d₀‖ ^ 2 = dist a₀ d₀ ^ 2 := by rw [dist_eq_norm]
  have hd : dist a₀ d₀ ≠ 0 := (dist_pos.mpr ha).ne'
  ext i
  fin_cases i
  · change w 0 = bisectorFrame a₀ d₀ ha _ 0
    rw [bisectorFrame_apply_zero]
    simp only [add_sub_cancel_left, add_assoc, inner_add_left, real_inner_smul_left,
      rot90_smul, real_inner_self_eq_norm_sq, inner_rot90_self, h1]
    field_simp [hd]
    ring
  · change w 1 = bisectorFrame a₀ d₀ ha _ 1
    rw [bisectorFrame_apply_one]
    simp only [add_sub_cancel_left, add_assoc, inner_add_left, real_inner_smul_left,
      rot90_smul, inner_self_rot90, real_inner_self_eq_norm_sq, norm_rot90, h1]
    field_simp [hd]
    ring

/-- `bisectorFrame a₀ d₀ ha` sends `a₀` to `(dist a₀ d₀ / 2, 0)`. -/
@[simp]
theorem bisectorFrame_apply_left (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀) :
    bisectorFrame a₀ d₀ ha a₀ = WithLp.toLp 2 ![dist a₀ d₀ / 2, 0] := by
  have hd : 0 < dist a₀ d₀ := dist_pos.mpr ha
  have hsub : a₀ - midpoint ℝ a₀ d₀ = (1 / 2 : ℝ) • (a₀ - d₀) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
    module
  ext i
  fin_cases i
  · change bisectorFrame a₀ d₀ ha a₀ 0 = (WithLp.toLp 2 ![dist a₀ d₀ / 2, 0]) 0
    rw [bisectorFrame_apply_zero, hsub, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← dist_eq_norm]
    simp only [Matrix.cons_val_zero]
    field_simp [hd.ne']
  · change bisectorFrame a₀ d₀ ha a₀ 1 = (WithLp.toLp 2 ![dist a₀ d₀ / 2, 0]) 1
    rw [bisectorFrame_apply_one, hsub, real_inner_smul_left, inner_self_rot90, mul_zero,
      mul_zero]
    simp

/-- `bisectorFrame a₀ d₀ ha` sends `d₀` to `(-(dist a₀ d₀ / 2), 0)`. -/
@[simp]
theorem bisectorFrame_apply_right (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀) :
    bisectorFrame a₀ d₀ ha d₀ = WithLp.toLp 2 ![-(dist a₀ d₀ / 2), 0] := by
  have hd : 0 < dist a₀ d₀ := dist_pos.mpr ha
  have hsub : d₀ - midpoint ℝ a₀ d₀ = -(1 / 2 : ℝ) • (a₀ - d₀) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
    module
  ext i
  fin_cases i
  · change bisectorFrame a₀ d₀ ha d₀ 0 = (WithLp.toLp 2 ![-(dist a₀ d₀ / 2), 0]) 0
    rw [bisectorFrame_apply_zero, hsub, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← dist_eq_norm]
    simp only [Matrix.cons_val_zero]
    field_simp [hd.ne']
  · change bisectorFrame a₀ d₀ ha d₀ 1 = (WithLp.toLp 2 ![-(dist a₀ d₀ / 2), 0]) 1
    rw [bisectorFrame_apply_one, hsub, real_inner_smul_left, inner_self_rot90, mul_zero,
      mul_zero]
    simp

/-- The zeroth coordinate in `bisectorFrame a₀ d₀ ha` vanishes if and only if `p` lies on
`bisectorHyperplane d₀ a₀`. -/
theorem bisectorFrame_zero_eq_zero_iff (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (bisectorFrame a₀ d₀ ha p) 0 = 0 ↔ p ∈ bisectorHyperplane d₀ a₀ := by
  have hinv : 0 < 1 / dist a₀ d₀ := one_div_pos.mpr (dist_pos.mpr ha)
  rw [bisectorFrame_apply_zero, mul_eq_zero, or_iff_right hinv.ne',
    mem_bisectorHyperplane_iff_inner_eq_zero]

/-- The zeroth coordinate in `bisectorFrame a₀ d₀ ha` is strictly positive if and only if `p`
lies in `bisectorRightHalfSpace d₀ a₀`. -/
theorem bisectorFrame_zero_pos_iff (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀)
    (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (bisectorFrame a₀ d₀ ha p) 0 ↔ p ∈ bisectorRightHalfSpace d₀ a₀ := by
  have hinv : 0 < 1 / dist a₀ d₀ := one_div_pos.mpr (dist_pos.mpr ha)
  rw [bisectorFrame_apply_zero, mul_pos_iff_of_pos_left hinv,
    mem_bisectorRightHalfSpace_iff_inner_pos]

/-- The zeroth coordinate in `bisectorFrame a₀ d₀ ha` is strictly negative if and only if `p`
lies in `bisectorLeftHalfSpace d₀ a₀`. -/
theorem bisectorFrame_zero_neg_iff (a₀ d₀ : EuclideanSpace ℝ (Fin 2)) (ha : a₀ ≠ d₀)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (bisectorFrame a₀ d₀ ha p) 0 < 0 ↔ p ∈ bisectorLeftHalfSpace d₀ a₀ := by
  have hinv : 0 < 1 / dist a₀ d₀ := one_div_pos.mpr (dist_pos.mpr ha)
  rw [bisectorFrame_apply_zero, mem_bisectorLeftHalfSpace_iff_inner_neg]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hinv h⟩

/-- Reflection across the horizontal $x$-axis on `EuclideanSpace ℝ (Fin 2)`, mapping
`(x, y) ↦ (x, -y)`. -/
@[expose] noncomputable def reflectXAxis :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p 0, -p 1]
  invFun p := WithLp.toLp 2 ![p 0, -p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    change ‖WithLp.toLp 2 ![p 0, -p 1]‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 ![p 0, -p 1]‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p 0, -p 1]), norm_nonneg p]

/-- Definitional coordinate formula for `EuclideanGeometry.reflectXAxis`. -/
theorem reflectXAxis_apply (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis p = WithLp.toLp 2 ![p 0, -p 1] := rfl

/-- Zeroth coordinate of `reflectXAxis p`. -/
@[simp, grind =]
theorem reflectXAxis_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis p 0 = p 0 := rfl

/-- First coordinate of `reflectXAxis p`. -/
@[simp, grind =]
theorem reflectXAxis_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis p 1 = -p 1 := rfl

/-- `reflectXAxis` is self-inverse. -/
@[simp, grind =]
theorem reflectXAxis_symm : reflectXAxis.symm = reflectXAxis := by
  apply LinearIsometryEquiv.ext
  intro p
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [reflectXAxis_apply_zero, reflectXAxis_apply_one]

end PlanarFrames

/-! ### Section 3: Planar Right-Branch Hyperbola, Asymptotes & Bisector Intersection -/

section PlanarHyperbola

/-- The right branch of the axis-aligned planar hyperbola with semi-axes `a, b`:
`{p | 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 = 1}`. -/
@[expose] def hyperbolaRightBranch (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 = 1}

/-- Definitional set-builder unfolding of `EuclideanGeometry.hyperbolaRightBranch`. -/
theorem hyperbolaRightBranch_def (a b : ℝ) :
    hyperbolaRightBranch a b = {p | 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 = 1} := rfl

/-- Membership characterization of `EuclideanGeometry.hyperbolaRightBranch`. -/
@[simp, grind =]
theorem mem_hyperbolaRightBranch_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hyperbolaRightBranch a b ↔ 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 = 1 := Iff.rfl

/-- The interior (focus-containing) region of the right branch of the planar hyperbola:
`{p | 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 < 1}`. -/
@[expose] def hyperbolaInterior (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 < 1}

/-- Definitional set-builder unfolding of `EuclideanGeometry.hyperbolaInterior`. -/
theorem hyperbolaInterior_def (a b : ℝ) :
    hyperbolaInterior a b = {p | 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 < 1} := rfl

/-- Membership characterization of `EuclideanGeometry.hyperbolaInterior`. -/
@[simp, grind =]
theorem mem_hyperbolaInterior_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hyperbolaInterior a b ↔ 0 < p 0 ∧ p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 < 1 := Iff.rfl

/-- Symmetry of `hyperbolaRightBranch` under `reflectXAxis`. -/
theorem reflectXAxis_mem_hyperbolaRightBranch_iff (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis p ∈ hyperbolaRightBranch a b ↔ p ∈ hyperbolaRightBranch a b := by
  simp [mem_hyperbolaRightBranch_iff]

/-- Symmetry of `hyperbolaInterior` under `reflectXAxis`. -/
theorem reflectXAxis_mem_hyperbolaInterior_iff (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis p ∈ hyperbolaInterior a b ↔ p ∈ hyperbolaInterior a b := by
  simp [mem_hyperbolaInterior_iff]

private lemma dist_toLp_finTwo_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma yAxis_apollonian_quad_identity {xA xT yT α : ℝ} (hxA : 0 < xA) (hα₀ : 0 < α)
    (hα₁ : α < 1) (y : ℝ) :
    dist (WithLp.toLp 2 ![0, y]) (WithLp.toLp 2 ![xT, yT]) ^ 2 -
        (α * dist (WithLp.toLp 2 ![0, y]) (WithLp.toLp 2 ![xA, 0])) ^ 2 =
      (1 - α ^ 2) * (y - yT / (1 - α ^ 2)) ^ 2 +
        α ^ 2 * xA ^ 2 *
          (xT ^ 2 / (α * xA) ^ 2 - yT ^ 2 / (Real.sqrt (1 - α ^ 2) * xA) ^ 2 - 1) := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hsqrt_sq : (Real.sqrt (1 - α ^ 2) * xA) ^ 2 = (1 - α ^ 2) * xA ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hden.le]
  rw [dist_toLp_finTwo_sq, mul_pow, dist_toLp_finTwo_sq, hsqrt_sq]
  have ha : α * xA ≠ 0 := (mul_pos hα₀ hxA).ne'
  have hxA_ne : xA ≠ 0 := hxA.ne'
  field_simp [hden.ne', ha, hxA_ne]
  ring

/-- For $x_A, x_T > 0$ and $0 < \alpha < 1$, the open Apollonius ball of `WithLp.toLp 2 ![xA, 0]`
and `WithLp.toLp 2 ![xT, yT]` meets the $y$-axis if and only if `WithLp.toLp 2 ![xT, yT]` lies in
`hyperbolaInterior (α * xA) (Real.sqrt (1 - α ^ 2) * xA)`. -/
theorem apollonianBall_inter_yAxis_iff_mem_hyperbolaInterior
    {xA xT yT α : ℝ} (hxA : 0 < xA) (hxT : 0 < xT) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∃ y : ℝ, WithLp.toLp 2 ![0, y] ∈
        apollonianBall (WithLp.toLp 2 ![xA, 0]) (WithLp.toLp 2 ![xT, yT]) α) ↔
      WithLp.toLp 2 ![xT, yT] ∈
        hyperbolaInterior (α * xA) (Real.sqrt (1 - α ^ 2) * xA) := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hc : 0 < α ^ 2 * xA ^ 2 := mul_pos (sq_pos_of_pos hα₀) (sq_pos_of_pos hxA)
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_apollonianBall_iff, ← sq_lt_sq₀ dist_nonneg (mul_nonneg hα₀.le dist_nonneg),
      ← sub_neg, yAxis_apollonian_quad_identity hxA hα₀ hα₁ y] at hy
    have hsq_nonneg : 0 ≤ (1 - α ^ 2) * (y - yT / (1 - α ^ 2)) ^ 2 :=
      mul_nonneg hden.le (sq_nonneg _)
    have hprod_neg : α ^ 2 * xA ^ 2 *
        (xT ^ 2 / (α * xA) ^ 2 - yT ^ 2 / (Real.sqrt (1 - α ^ 2) * xA) ^ 2 - 1) < 0 := by
      linarith
    have hhyp : xT ^ 2 / (α * xA) ^ 2 - yT ^ 2 / (Real.sqrt (1 - α ^ 2) * xA) ^ 2 < 1 := by
      linarith [neg_of_mul_neg_right hprod_neg hc.le]
    simpa [mem_hyperbolaInterior_iff, hxT] using hhyp
  · intro hp
    simp only [mem_hyperbolaInterior_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    refine ⟨yT / (1 - α ^ 2), ?_⟩
    rw [mem_apollonianBall_iff, ← sq_lt_sq₀ dist_nonneg (mul_nonneg hα₀.le dist_nonneg),
      ← sub_neg, yAxis_apollonian_quad_identity hxA hα₀ hα₁ (yT / (1 - α ^ 2)), sub_self,
      zero_pow two_ne_zero, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hp.2)

/-- For $x_A, x_T > 0$ and $0 < \alpha < 1$, the Apollonius sphere of `WithLp.toLp 2 ![xA, 0]`
and `WithLp.toLp 2 ![xT, yT]` intersects the $y$-axis in a unique point if and only if
`WithLp.toLp 2 ![xT, yT]` lies on `hyperbolaRightBranch (α * xA) (Real.sqrt (1 - α ^ 2) * xA)`.
-/
theorem apollonianSphere_unique_yAxis_iff_mem_hyperbolaRightBranch
    {xA xT yT α : ℝ} (hxA : 0 < xA) (hxT : 0 < xT) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∃! y : ℝ, WithLp.toLp 2 ![0, y] ∈
        apollonianSphere (WithLp.toLp 2 ![xA, 0]) (WithLp.toLp 2 ![xT, yT]) α) ↔
      WithLp.toLp 2 ![xT, yT] ∈
        hyperbolaRightBranch (α * xA) (Real.sqrt (1 - α ^ 2) * xA) := by
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  have hc : 0 < α ^ 2 * xA ^ 2 := mul_pos (sq_pos_of_pos hα₀) (sq_pos_of_pos hxA)
  set D := xT ^ 2 / (α * xA) ^ 2 - yT ^ 2 / (Real.sqrt (1 - α ^ 2) * xA) ^ 2 - 1
  have hmem_iff : ∀ y : ℝ,
      WithLp.toLp 2 ![0, y] ∈
          apollonianSphere (WithLp.toLp 2 ![xA, 0]) (WithLp.toLp 2 ![xT, yT]) α ↔
        (1 - α ^ 2) * (y - yT / (1 - α ^ 2)) ^ 2 + α ^ 2 * xA ^ 2 * D = 0 := fun y ↦ by
    rw [mem_apollonianSphere_iff, ← sq_eq_sq₀ dist_nonneg (mul_nonneg hα₀.le dist_nonneg),
      ← sub_eq_zero, yAxis_apollonian_quad_identity hxA hα₀ hα₁ y]
  constructor
  · rintro ⟨y, hy, hy_uniq⟩
    have hy0 := (hmem_iff y).mp hy
    rcases lt_trichotomy D 0 with hD | hD | hD
    · let r := Real.sqrt (-(α ^ 2 * xA ^ 2 * D) / (1 - α ^ 2))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hc hD))
        hden)
      have hr_sq : (1 - α ^ 2) * r ^ 2 = -(α ^ 2 * xA ^ 2 * D) := by
        rw [Real.sq_sqrt (div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hD.le))
          hden.le)]
        field_simp [hden.ne']
      have hy_pos : yT / (1 - α ^ 2) + r = y := hy_uniq (yT / (1 - α ^ 2) + r)
        ((hmem_iff _).mpr (by rw [add_sub_cancel_left, hr_sq]; ring))
      have hy_neg : yT / (1 - α ^ 2) - r = y := hy_uniq (yT / (1 - α ^ 2) - r)
        ((hmem_iff _).mpr (by rw [sub_sub_cancel_left, neg_sq, hr_sq]; ring))
      linarith
    · simpa [mem_hyperbolaRightBranch_iff, hxT, D, sub_eq_zero] using hD
    · have hpos : 0 < (1 - α ^ 2) * (y - yT / (1 - α ^ 2)) ^ 2 + α ^ 2 * xA ^ 2 * D :=
        add_pos_of_nonneg_of_pos (mul_nonneg hden.le (sq_nonneg _)) (mul_pos hc hD)
      linarith
  · intro hp
    simp only [mem_hyperbolaRightBranch_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    have hD : D = 0 := sub_eq_zero.mpr hp.2
    refine ⟨yT / (1 - α ^ 2), (hmem_iff _).mpr (by simp [hD]), fun y hy ↦ ?_⟩
    have hy0 := (hmem_iff y).mp hy
    rw [hD, mul_zero, add_zero, mul_eq_zero, or_iff_right hden.ne', sq_eq_zero_iff,
      sub_eq_zero] at hy0
    exact hy0

private lemma hyperbolaRightBranch_slope_sq_sub_sq {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (hp : p ∈ hyperbolaRightBranch a b) :
    ((b / a) * p 0) ^ 2 - |p 1| ^ 2 = b ^ 2 := by
  have h1 := congr_arg (fun t ↦ b ^ 2 * t) (mem_hyperbolaRightBranch_iff.mp hp).2
  rw [sq_abs]
  field_simp [ha.ne', hb.ne'] at h1 ⊢
  linarith

/-- Every point `p` on the right branch `hyperbolaRightBranch a b` with `0 < a` and `0 < b` lies
strictly inside the asymptotic cone: `|p 1| < (b / a) * p 0`. -/
theorem abs_lt_slope_mul_of_mem_hyperbolaRightBranch {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (hp : p ∈ hyperbolaRightBranch a b) :
    |p 1| < (b / a) * p 0 := by
  have hsq := hyperbolaRightBranch_slope_sq_sub_sq ha hb hp
  have hpos_rhs : 0 < (b / a) * p 0 :=
    mul_pos (div_pos hb ha) (mem_hyperbolaRightBranch_iff.mp hp).1
  have hsq_lt : |p 1| ^ 2 < ((b / a) * p 0) ^ 2 := by
    have hb_sq : 0 < b ^ 2 := sq_pos_of_pos hb
    linarith
  exact (sq_lt_sq₀ (abs_nonneg _) hpos_rhs.le).mp hsq_lt

/-- Exact asymptotic gap identity for `p ∈ hyperbolaRightBranch a b` (`0 < a`, `0 < b`):
`(b / a) * p 0 - |p 1| = b ^ 2 / ((b / a) * p 0 + |p 1|)`. -/
theorem slope_mul_sub_abs_eq {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (hp : p ∈ hyperbolaRightBranch a b) :
    (b / a) * p 0 - |p 1| = b ^ 2 / ((b / a) * p 0 + |p 1|) := by
  have hsum_pos : 0 < (b / a) * p 0 + |p 1| :=
    add_pos_of_pos_of_nonneg (mul_pos (div_pos hb ha) (mem_hyperbolaRightBranch_iff.mp hp).1)
      (abs_nonneg _)
  have hprod : ((b / a) * p 0 - |p 1|) * ((b / a) * p 0 + |p 1|) = b ^ 2 := by
    rw [mul_comm, ← sq_sub_sq]
    exact hyperbolaRightBranch_slope_sq_sub_sq ha hb hp
  exact eq_div_of_mul_eq hsum_pos.ne' hprod

end PlanarHyperbola

/-! ### Section 4: Planar Witnesses and Sharpness -/

section PlanarWitnesses

private lemma sqrt_three_fifths_mul_five : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) * 5 = 4 := by
  have h16 : (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 := by norm_num
  rw [h16, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Positive witness for `hyperbolaInterior`: `(3, 2) ∈ hyperbolaInterior 3 4`. -/
theorem mem_hyperbolaInterior_witness :
    WithLp.toLp 2 ![3, 2] ∈ hyperbolaInterior (3 : ℝ) 4 := by
  rw [mem_hyperbolaInterior_iff]
  norm_num

/-- Positive witness for `hyperbolaRightBranch`: `(5, 16 / 3) ∈ hyperbolaRightBranch 3 4`. -/
theorem mem_hyperbolaRightBranch_witness :
    WithLp.toLp 2 ![5, 16 / 3] ∈ hyperbolaRightBranch (3 : ℝ) 4 := by
  rw [mem_hyperbolaRightBranch_iff]
  norm_num

/-- Negative witness for `hyperbolaInterior`: `(5, 0) ∉ hyperbolaInterior 3 4`. -/
theorem not_mem_hyperbolaInterior_witness :
    WithLp.toLp 2 ![5, 0] ∉ hyperbolaInterior (3 : ℝ) 4 := by
  rw [mem_hyperbolaInterior_iff]
  norm_num

/-- Negative witness for `hyperbolaRightBranch` illustrating the `0 < p 0` branch guard:
`(-3, 0) ∉ hyperbolaRightBranch 3 4` even though `(-3)^2 / 3^2 - 0^2 / 4^2 = 1`. -/
theorem not_mem_hyperbolaRightBranch_neg_witness :
    WithLp.toLp 2 ![-3, 0] ∉ hyperbolaRightBranch (3 : ℝ) 4 := by
  rw [mem_hyperbolaRightBranch_iff]
  norm_num

/-- Concrete positive and negative $y$-axis intersection witness for `apollonianBall` via
`apollonianBall_inter_yAxis_iff_mem_hyperbolaInterior` at `xA = 5`, `α = 3 / 5`, `T = (3, 2)`. -/
theorem exists_mem_apollonianBall_yAxis_witness :
    (∃ y : ℝ, WithLp.toLp 2 ![0, y] ∈
        apollonianBall (WithLp.toLp 2 ![(5 : ℝ), 0]) (WithLp.toLp 2 ![(3 : ℝ), 2]) (3 / 5)) ∧
      WithLp.toLp 2 ![(0 : ℝ), 0] ∉
        apollonianBall (WithLp.toLp 2 ![(5 : ℝ), 0]) (WithLp.toLp 2 ![(3 : ℝ), 2]) (3 / 5) := by
  refine ⟨?_, ?_⟩
  · have ha : (3 / 5 : ℝ) * 5 = 3 := by norm_num
    rw [apollonianBall_inter_yAxis_iff_mem_hyperbolaInterior (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), ha, sqrt_three_fifths_mul_five]
    exact mem_hyperbolaInterior_witness
  · rw [mem_apollonianBall_iff, not_lt, ← sq_le_sq₀ (by positivity) dist_nonneg, mul_pow,
      dist_toLp_finTwo_sq, dist_toLp_finTwo_sq]
    norm_num

/-- Concrete unique $y$-axis tangency witness for `apollonianSphere` via
`apollonianSphere_unique_yAxis_iff_mem_hyperbolaRightBranch` at `xA = 5`, `α = 3 / 5`,
`T = (5, 16 / 3)`. -/
theorem existsUnique_mem_apollonianSphere_yAxis_witness :
    ∃! y : ℝ, WithLp.toLp 2 ![0, y] ∈
      apollonianSphere (WithLp.toLp 2 ![(5 : ℝ), 0])
        (WithLp.toLp 2 ![(5 : ℝ), 16 / 3]) (3 / 5) := by
  have ha : (3 / 5 : ℝ) * 5 = 3 := by norm_num
  rw [apollonianSphere_unique_yAxis_iff_mem_hyperbolaRightBranch (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ha, sqrt_three_fifths_mul_five]
  exact mem_hyperbolaRightBranch_witness

/-- Concrete center and radius witness for `apollonianCenter` and `apollonianRadius` on
`EuclideanSpace ℝ (Fin 2)` with foci `(5, 0)`, `(0, 0)` and ratio `1 / 2`. -/
theorem apollonianCenter_radius_witness :
    apollonianCenter (WithLp.toLp 2 ![(5 : ℝ), 0]) (WithLp.toLp 2 ![(0 : ℝ), 0]) (1 / 2) =
        WithLp.toLp 2 ![(-5 / 3 : ℝ), 0] ∧
      apollonianRadius (WithLp.toLp 2 ![(5 : ℝ), 0]) (WithLp.toLp 2 ![(0 : ℝ), 0]) (1 / 2) =
        10 / 3 := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · change apollonianCenter (WithLp.toLp 2 ![(5 : ℝ), 0])
        (WithLp.toLp 2 ![(0 : ℝ), 0]) (1 / 2) 0 = (WithLp.toLp 2 ![(-5 / 3 : ℝ), 0]) 0
      rw [apollonianCenter_apply_zero]
      norm_num
    · change apollonianCenter (WithLp.toLp 2 ![(5 : ℝ), 0])
        (WithLp.toLp 2 ![(0 : ℝ), 0]) (1 / 2) 1 = (WithLp.toLp 2 ![(-5 / 3 : ℝ), 0]) 1
      rw [apollonianCenter_apply_one]
      norm_num
  · rw [apollonianRadius_def]
    have hd : dist (WithLp.toLp 2 ![(5 : ℝ), 0]) (WithLp.toLp 2 ![(0 : ℝ), 0]) = 5 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_toLp_finTwo_sq]
      norm_num
    rw [hd]
    norm_num

/-- Concrete positive and negative witnesses for `bisectorHyperplane`, `bisectorLeftHalfSpace`,
and `bisectorRightHalfSpace` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bisector_witnesses :
    WithLp.toLp 2 ![(0 : ℝ), 2] ∈
        bisectorHyperplane (WithLp.toLp 2 ![(-1 : ℝ), 0]) (WithLp.toLp 2 ![(1 : ℝ), 0]) ∧
      WithLp.toLp 2 ![(1 : ℝ), 0] ∈
        bisectorRightHalfSpace (WithLp.toLp 2 ![(-1 : ℝ), 0]) (WithLp.toLp 2 ![(1 : ℝ), 0]) ∧
      WithLp.toLp 2 ![(1 : ℝ), 0] ∉
        bisectorLeftHalfSpace (WithLp.toLp 2 ![(-1 : ℝ), 0]) (WithLp.toLp 2 ![(1 : ℝ), 0]) ∧
      WithLp.toLp 2 ![(-1 : ℝ), 0] ∈
        bisectorLeftHalfSpace (WithLp.toLp 2 ![(-1 : ℝ), 0]) (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_bisectorHyperplane_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      dist_toLp_finTwo_sq, dist_toLp_finTwo_sq]
    norm_num
  · rw [mem_bisectorRightHalfSpace_iff, dist_self, dist_pos]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  · rw [mem_bisectorLeftHalfSpace_iff, dist_self, not_lt]
    exact dist_nonneg
  · rw [mem_bisectorLeftHalfSpace_iff, dist_self, dist_pos]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0

end PlanarWitnesses

end EuclideanGeometry
