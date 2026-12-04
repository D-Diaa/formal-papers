module

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Open Directional Half-Spaces and Closed Symmetric Two-Fold Cones

Open directional half-spaces `{x : E | 0 < ⟪x, η⟫_ℝ}` and closed symmetric two-fold cones
`{y : E | (1 - τ) * ‖y - x‖ ≤ |⟪y - x, ν⟫_ℝ|}` in real inner product spaces, together with their
closure and frontier characterizations, symmetry and ray-scaling laws, decomposition into opposing
`EuclideanGeometry.directionalCone`s, inscribed axial balls, tilted-axis cone inclusions,
transverse cone-slab and sphere/shifted-ball open-ball caps, countable hyperplane cone coverings,
and positive Haar-volume and weighted integral estimates in finite-dimensional Euclidean spaces.

## Main definitions
- `PaperLib.EuclideanGeometry.halfSpace`: open directional half-space `{x : E | 0 < ⟪x, η⟫_ℝ}`.
- `PaperLib.EuclideanGeometry.twoFoldCone`: closed symmetric two-fold cone
  `{y : E | (1 - τ) * ‖y - x‖ ≤ |⟪y - x, ν⟫_ℝ|}`.

## Main results
- `PaperLib.EuclideanGeometry.isOpen_halfSpace`,
  `PaperLib.EuclideanGeometry.convex_halfSpace`,
  `PaperLib.EuclideanGeometry.closure_halfSpace_eq`,
  `PaperLib.EuclideanGeometry.frontier_halfSpace_eq`: topological and convexity properties of
  open directional half-spaces.
- `PaperLib.EuclideanGeometry.isClosed_twoFoldCone`,
  `PaperLib.EuclideanGeometry.twoFoldCone_mono`,
  `PaperLib.EuclideanGeometry.twoFoldCone_subset_of_zero`,
  `PaperLib.EuclideanGeometry.reflect_mem_twoFoldCone`,
  `PaperLib.EuclideanGeometry.add_smul_sub_mem_twoFoldCone`,
  `PaperLib.EuclideanGeometry.twoFoldCone_eq_union_directionalCone`,
  `PaperLib.EuclideanGeometry.twoFoldCone_eq_singleton_of_neg`: two-fold cone structure lemmas.
- `PaperLib.EuclideanGeometry.ball_add_smul_subset_directionalCone`,
  `PaperLib.EuclideanGeometry.ball_axis_subset_twoFoldCone_zero`,
  `PaperLib.EuclideanGeometry.ball_add_smul_subset_twoFoldCone`,
  `PaperLib.EuclideanGeometry.exists_unit_inner_pos_twoFoldCone_subset`: inscribed axial balls and
  tilted unit-axis cone inclusion `twoFoldCone 0 ν' (τ / 2) ⊆ twoFoldCone 0 ν τ` with
  `τ / 8 ≤ ⟪ν', η⟫_ℝ`.
- `PaperLib.EuclideanGeometry.exists_ball_subset_twoFoldCone_inter_slab`,
  `PaperLib.EuclideanGeometry.exists_ball_subset_twoFoldCone_zero_inter_ball_abs_inner_ge`,
  `PaperLib.EuclideanGeometry.exists_ball_subset_twoFoldCone_inter_ball_of_mem_sphere`,
  `PaperLib.EuclideanGeometry.exists_shift_ball_subset_twoFoldCone_inter_ball_inter_halfSpace`,
  `PaperLib.EuclideanGeometry.exists_seq_hyperplane_twoFoldCone_cover`: open-ball intersection
  caps (slabs, origin balls, sphere points, shifted balls) and countable hyperplane cone
  coverings.
- `PaperLib.EuclideanGeometry.measure_twoFoldCone_zero_inter_ball_pos`,
  `PaperLib.EuclideanGeometry.setIntegral_twoFoldCone_zero_inter_ball_abs_inner_rpow_pos`,
  `PaperLib.EuclideanGeometry.measure_twoFoldCone_inter_slab_pos`,
  `PaperLib.EuclideanGeometry.measure_twoFoldCone_inter_ball_pos_of_mem_sphere`,
  `PaperLib.EuclideanGeometry.exists_shift_measure_twoFoldCone_inter_ball_inter_halfSpace_pos`,
  `PaperLib.EuclideanGeometry.ae_eq_zero_of_ae_eq_zero_twoFoldCone_hyperplane`: Haar-volume and
  weighted power-integral positivity, shifted-ball visibility, and ae-vanishing from hyperplane
  cones.
- `PaperLib.EuclideanGeometry.exists_mem_halfSpace_euclideanSpace_fin_two`,
  `PaperLib.EuclideanGeometry.exists_notMem_halfSpace_euclideanSpace_fin_two`,
  `PaperLib.EuclideanGeometry.exists_ne_zero_mem_twoFoldCone_zero_euclideanSpace_fin_two`,
  `PaperLib.EuclideanGeometry.exists_notMem_twoFoldCone_zero_euclideanSpace_fin_two`: non-vacuity
  and separation witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References
- C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Lecture Notes of the Unione
  Matematica Italiana 20, Springer, Cham, 2016, DOI `10.1007/978-3-319-28739-3`.
- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, Princeton, NJ, 1971, DOI `10.1515/9781400883882`.
- X. Ros-Oton and J. Serra, *Regularity theory for general stable operators*, J. Differential
  Equations 260 (2016), no. 12, 8675–8715, DOI `10.1016/j.jde.2016.02.033`.
- L. Caffarelli and L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), no. 5, 597–638, DOI `10.1002/cpa.20274`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry (directionalCone mem_directionalCone_iff)

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open directional half-space `{x : E | 0 < ⟪x, η⟫_ℝ}` in a real inner product space `E`
with inward normal vector `η`. -/
def halfSpace (η : E) : Set E :=
  {x : E | 0 < ⟪x, η⟫_ℝ}

/-- Definitional set-builder unfolding of `PaperLib.EuclideanGeometry.halfSpace`. -/
theorem halfSpace_def (η : E) : halfSpace η = {x : E | 0 < ⟪x, η⟫_ℝ} := by
  rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.halfSpace`. -/
@[simp, grind =]
theorem mem_halfSpace_iff {η x : E} : x ∈ halfSpace η ↔ 0 < ⟪x, η⟫_ℝ := by
  rfl

/-- The open half-space associated with the zero normal vector is empty. -/
@[simp]
theorem halfSpace_zero : halfSpace (0 : E) = ∅ := by
  ext x
  simp

/-- Rescaling the normal vector by a positive scalar leaves `halfSpace` unchanged. -/
theorem halfSpace_smul_pos {η : E} {c : ℝ} (hc : 0 < c) :
    halfSpace (c • η) = halfSpace η := by
  ext x
  simp only [mem_halfSpace_iff, real_inner_smul_right, mul_pos_iff_of_pos_left hc]

/-- Every directional open half-space `halfSpace η` is topologically open. -/
theorem isOpen_halfSpace (η : E) : IsOpen (halfSpace η) :=
  isOpen_lt continuous_const (by fun_prop)

/-- Every directional open half-space `halfSpace η` is convex over `ℝ`. -/
theorem convex_halfSpace (η : E) : Convex ℝ (halfSpace η) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfSpace_iff] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- For a nonzero normal vector `η`, the closure of `halfSpace η` is the closed half-space
`{x : E | 0 ≤ ⟪x, η⟫_ℝ}`. -/
theorem closure_halfSpace_eq {η : E} (hη : η ≠ 0) :
    closure (halfSpace η) = {x : E | 0 ≤ ⟪x, η⟫_ℝ} := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ (hx : 0 < ⟪_, η⟫_ℝ) ↦ hx.le)
      (isClosed_le continuous_const (by fun_prop))
  · intro x (hx : 0 ≤ ⟪x, η⟫_ℝ)
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hnorm : 0 < ‖η‖ := norm_pos_iff.mpr hη
    let t : ℝ := ε / (2 * ‖η‖)
    have ht : 0 < t := div_pos hε (mul_pos zero_lt_two hnorm)
    refine ⟨x + t • η, ?_, ?_⟩
    · rw [mem_halfSpace_iff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact add_pos_of_nonneg_of_pos hx (mul_pos ht (sq_pos_of_pos hnorm))
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      have hprod : t * ‖η‖ = ε / 2 := by
        dsimp only [t]
        field_simp [hnorm.ne']
      linarith

/-- For a nonzero normal vector `η`, the topological frontier of `halfSpace η` is the orthogonal
hyperplane `{x : E | ⟪x, η⟫_ℝ = 0}`. -/
theorem frontier_halfSpace_eq {η : E} (hη : η ≠ 0) :
    frontier (halfSpace η) = {x : E | ⟪x, η⟫_ℝ = 0} := by
  rw [frontier, closure_halfSpace_eq hη, (isOpen_halfSpace η).interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_halfSpace_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Positive scalar multiplication preserves membership in `halfSpace η`. -/
theorem smul_mem_halfSpace {η x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ halfSpace η) :
    r • x ∈ halfSpace η := by
  rw [mem_halfSpace_iff] at hx ⊢
  rw [real_inner_smul_left]
  exact mul_pos hr hx

/-- Translating a point of `halfSpace η` by a vector with nonnegative `η`-component stays inside
`halfSpace η`. -/
theorem add_mem_halfSpace {η x y : E} (hx : x ∈ halfSpace η) (hy : 0 ≤ ⟪y, η⟫_ℝ) :
    x + y ∈ halfSpace η := by
  rw [mem_halfSpace_iff] at hx ⊢
  rw [inner_add_left]
  linarith

/-- Every nonzero normal vector `η` belongs to its own open half-space `halfSpace η`. -/
theorem self_mem_halfSpace {η : E} (hη : η ≠ 0) : η ∈ halfSpace η := by
  rw [mem_halfSpace_iff, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hη)

/-- Non-vacuity of `halfSpace η` for any nonzero normal vector `η`. -/
theorem exists_mem_halfSpace {η : E} (hη : η ≠ 0) : ∃ x : E, x ∈ halfSpace η :=
  ⟨η, self_mem_halfSpace hη⟩

/-- Non-tautology of `halfSpace η` for any nonzero normal vector `η`: `-η` is nonzero and lies
outside `halfSpace η`. -/
theorem exists_ne_zero_notMem_halfSpace {η : E} (hη : η ≠ 0) :
    ∃ x : E, x ≠ 0 ∧ x ∉ halfSpace η := by
  refine ⟨-η, neg_ne_zero.mpr hη, ?_⟩
  rw [mem_halfSpace_iff, inner_neg_left, real_inner_self_eq_norm_sq, not_lt]
  exact neg_nonpos.mpr (sq_nonneg ‖η‖)

end HalfSpace

section TwoFoldCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed symmetric two-fold cone `{y : E | (1 - τ) * ‖y - x‖ ≤ |⟪y - x, ν⟫_ℝ|}` in a real
inner product space `E` with apex `x`, axis vector `ν`, and aperture parameter `τ`. -/
def twoFoldCone (x ν : E) (τ : ℝ) : Set E :=
  {y : E | (1 - τ) * ‖y - x‖ ≤ |⟪y - x, ν⟫_ℝ|}

/-- Definitional set-builder unfolding of `PaperLib.EuclideanGeometry.twoFoldCone`. -/
theorem twoFoldCone_def (x ν : E) (τ : ℝ) :
    twoFoldCone x ν τ = {y : E | (1 - τ) * ‖y - x‖ ≤ |⟪y - x, ν⟫_ℝ|} := by
  rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.twoFoldCone`. -/
@[simp, grind =]
theorem mem_twoFoldCone_iff {x ν y : E} {τ : ℝ} :
    y ∈ twoFoldCone x ν τ ↔ (1 - τ) * ‖y - x‖ ≤ |⟪y - x, ν⟫_ℝ| := by
  rfl

/-- Every closed two-fold cone contains its apex `x`. -/
theorem self_mem_twoFoldCone (x ν : E) (τ : ℝ) : x ∈ twoFoldCone x ν τ := by
  simp

/-- Reversing the axis direction leaves `twoFoldCone` unchanged. -/
@[simp]
theorem twoFoldCone_neg_axis (x ν : E) (τ : ℝ) :
    twoFoldCone x (-ν) τ = twoFoldCone x ν τ := by
  ext y
  simp [inner_neg_right]

/-- Enlarging the aperture parameter `τ` enlarges `twoFoldCone x ν τ`. -/
theorem twoFoldCone_mono {x ν : E} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    twoFoldCone x ν τ₁ ⊆ twoFoldCone x ν τ₂ := by
  intro y hy
  rw [mem_twoFoldCone_iff] at hy ⊢
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hτ 1) (norm_nonneg _)).trans hy

/-- When `1 ≤ τ`, the two-fold cone `twoFoldCone x ν τ` is the entire space `Set.univ`. -/
theorem twoFoldCone_eq_univ_of_one_le {x ν : E} {τ : ℝ} (hτ : 1 ≤ τ) :
    twoFoldCone x ν τ = Set.univ := by
  ext y
  simp only [mem_twoFoldCone_iff, Set.mem_univ, iff_true]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ) (norm_nonneg _)).trans (abs_nonneg _)

/-- When `‖ν‖ = 1` and `τ < 0`, `twoFoldCone x ν τ` collapses to the singleton `{x}`. -/
theorem twoFoldCone_eq_singleton_of_neg {x ν : E} {τ : ℝ} (hν : ‖ν‖ = 1) (hτ : τ < 0) :
    twoFoldCone x ν τ = {x} := by
  ext y
  rw [mem_twoFoldCone_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ by simp [hy]⟩
  have hcs : |⟪y - x, ν⟫_ℝ| ≤ ‖y - x‖ := by
    simpa [hν, mul_one] using abs_real_inner_le_norm (y - x) ν
  have h0 : (-τ) * ‖y - x‖ ≤ 0 := by linarith
  have hnorm : ‖y - x‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 (neg_pos.mpr hτ)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Every two-fold cone `twoFoldCone x ν τ` is topologically closed. -/
theorem isClosed_twoFoldCone (x ν : E) (τ : ℝ) : IsClosed (twoFoldCone x ν τ) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- Translation reduction of `twoFoldCone x ν τ` to the origin-centered cone `twoFoldCone 0 ν τ`
via subtraction. -/
theorem sub_mem_twoFoldCone_zero_iff {x ν y : E} {τ : ℝ} :
    y - x ∈ twoFoldCone 0 ν τ ↔ y ∈ twoFoldCone x ν τ := by
  simp

/-- Translation invariance of cone inclusions from apex `0` to any apex `x : E`. -/
theorem twoFoldCone_subset_of_zero {ν₁ ν₂ : E} {τ₁ τ₂ : ℝ}
    (hsub : twoFoldCone 0 ν₁ τ₁ ⊆ twoFoldCone 0 ν₂ τ₂) (x : E) :
    twoFoldCone x ν₁ τ₁ ⊆ twoFoldCone x ν₂ τ₂ :=
  fun _ hy ↦ sub_mem_twoFoldCone_zero_iff.mp (hsub (sub_mem_twoFoldCone_zero_iff.mpr hy))

/-- Translation reduction of `x + z ∈ twoFoldCone x ν τ` to `z ∈ twoFoldCone 0 ν τ`. -/
theorem add_mem_twoFoldCone_iff {x ν z : E} {τ : ℝ} :
    x + z ∈ twoFoldCone x ν τ ↔ z ∈ twoFoldCone 0 ν τ := by
  simp

/-- Point reflection `y ↦ 2 • x - y` across the apex `x` preserves `twoFoldCone x ν τ`. -/
theorem reflect_mem_twoFoldCone {x ν y : E} {τ : ℝ} (hy : y ∈ twoFoldCone x ν τ) :
    2 • x - y ∈ twoFoldCone x ν τ := by
  rw [mem_twoFoldCone_iff] at hy ⊢
  have hsub : 2 • x - y - x = -(y - x) := by abel
  rwa [hsub, norm_neg, inner_neg_left, abs_neg]

/-- Point reflection `z ↦ -z` across the origin preserves `twoFoldCone 0 ν τ`. -/
theorem neg_mem_twoFoldCone_zero {ν z : E} {τ : ℝ} (hz : z ∈ twoFoldCone 0 ν τ) :
    -z ∈ twoFoldCone 0 ν τ := by
  rw [mem_twoFoldCone_iff, sub_zero] at hz ⊢
  rwa [norm_neg, inner_neg_left, abs_neg]

/-- Arbitrary real scalar dilation (positive, zero, or negative) along lines through the apex `x`
preserves `twoFoldCone x ν τ`. -/
theorem add_smul_sub_mem_twoFoldCone {x ν y : E} {τ r : ℝ} (hy : y ∈ twoFoldCone x ν τ) :
    x + r • (y - x) ∈ twoFoldCone x ν τ := by
  rw [mem_twoFoldCone_iff] at hy ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, real_inner_smul_left, abs_mul,
    mul_left_comm (1 - τ) |r|]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg r)

/-- Arbitrary real scalar multiplication preserves the origin-centered cone `twoFoldCone 0 ν τ`. -/
theorem smul_mem_twoFoldCone_zero {ν z : E} {τ r : ℝ} (hz : z ∈ twoFoldCone 0 ν τ) :
    r • z ∈ twoFoldCone 0 ν τ := by
  simpa using add_smul_sub_mem_twoFoldCone (r := r) hz

/-- For `τ ∈ [0, 1]`, the two-fold cone `twoFoldCone x ν τ` decomposes as the union of the two
opposing directional cones of half-angle `Real.arccos (1 - τ)` along `ν` and `-ν`. -/
theorem twoFoldCone_eq_union_directionalCone {x ν : E} {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    twoFoldCone x ν τ =
      directionalCone x ν (Real.arccos (1 - τ)) ∪
        directionalCone x (-ν) (Real.arccos (1 - τ)) := by
  have hcos : Real.cos (Real.arccos (1 - τ)) = 1 - τ :=
    Real.cos_arccos (by linarith [hτ.2]) (by linarith [hτ.1])
  ext y
  simp only [mem_twoFoldCone_iff, Set.mem_union, mem_directionalCone_iff, hcos,
    inner_neg_left, real_inner_comm ν (y - x), mul_comm ‖y - x‖ (1 - τ), le_abs]

/-- For unit `ν` (`‖ν‖ = 1`), `τ ∈ (0, 1]`, and `t > 0`, the open axial ball
`Metric.ball (x + t • ν) (τ * t)` lies inside `directionalCone x ν (Real.arccos (1 - τ))`. -/
theorem ball_add_smul_subset_directionalCone {x ν : E} {τ t : ℝ}
    (hν : ‖ν‖ = 1) (hτ : τ ∈ Set.Ioc 0 1) (ht : 0 < t) :
    Metric.ball (x + t • ν) (τ * t) ⊆ directionalCone x ν (Real.arccos (1 - τ)) := by
  intro y hy
  have hcos : Real.cos (Real.arccos (1 - τ)) = 1 - τ :=
    Real.cos_arccos (by linarith [hτ.2]) (by linarith [hτ.1])
  rw [mem_directionalCone_iff, hcos, mul_comm ‖y - x‖ (1 - τ), real_inner_comm]
  rw [Metric.mem_ball, dist_eq_norm, show y - (x + t • ν) = (y - x) - t • ν by abel] at hy
  have hsq : ‖(y - x) - t • ν‖ ^ 2 < (τ * t) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (mul_pos hτ.1 ht).le).mpr hy
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, hν, mul_one,
    real_inner_smul_right] at hsq
  have htau : 0 ≤ τ * (1 - τ) * t ^ 2 :=
    mul_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2)) (sq_nonneg t)
  have h2 : 2 * t * ((1 - τ) * ‖y - x‖) < 2 * t * ⟪y - x, ν⟫_ℝ := by
    nlinarith [sq_nonneg (‖y - x‖ - (1 - τ) * t), htau, hsq]
  exact (lt_of_mul_lt_mul_left h2 (by positivity)).le

/-- Around any unit axis vector `ν` (`‖ν‖ = 1`), the open ball of radius `min τ 1` for `0 < τ`
lies inside `twoFoldCone 0 ν τ`. -/
theorem ball_axis_subset_twoFoldCone_zero {ν : E} {τ : ℝ} (hν : ‖ν‖ = 1) (hτ : 0 < τ) :
    Metric.ball ν (min τ 1) ⊆ twoFoldCone 0 ν τ := by
  intro y hy
  rcases le_or_gt 1 τ with hτ1 | hτ1
  · rw [twoFoldCone_eq_univ_of_one_le hτ1]; trivial
  · have hdir : y ∈ directionalCone (0 : E) ν (Real.arccos (1 - τ)) := by
      apply ball_add_smul_subset_directionalCone hν ⟨hτ, hτ1.le⟩ one_pos
      simpa [min_eq_left hτ1.le] using hy
    rw [twoFoldCone_eq_union_directionalCone ⟨hτ.le, hτ1.le⟩]
    exact Or.inl hdir

/-- Along any nonzero axial displacement `x + t • ν` (`t ≠ 0`) with unit `ν` (`‖ν‖ = 1`) and
`0 < τ`, the open ball of radius `|t| * min τ 1` lies inside `twoFoldCone x ν τ`. -/
theorem ball_add_smul_subset_twoFoldCone {x ν : E} {τ t : ℝ}
    (hν : ‖ν‖ = 1) (hτ : 0 < τ) (ht : t ≠ 0) :
    Metric.ball (x + t • ν) (|t| * min τ 1) ⊆ twoFoldCone x ν τ := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : E := t⁻¹ • (y - x)
  have hz_sub : z - ν = t⁻¹ • (y - (x + t • ν)) := by
    calc
      z - ν = t⁻¹ • (y - x) - t⁻¹ • (t • ν) := by rw [inv_smul_smul₀ ht]
      _ = t⁻¹ • (y - x - t • ν) := (smul_sub _ _ _).symm
      _ = t⁻¹ • (y - (x + t • ν)) := by rw [sub_add_eq_sub_sub]
  have htabs : 0 < |t| := abs_pos.mpr ht
  have hz_ball : z ∈ Metric.ball ν (min τ 1) := by
    rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_eq_abs, abs_inv]
    exact (inv_mul_lt_iff₀ htabs).mpr hy
  have hz_cone : z ∈ twoFoldCone 0 ν τ :=
    ball_axis_subset_twoFoldCone_zero hν hτ hz_ball
  have htz_cone : t • z ∈ twoFoldCone 0 ν τ :=
    smul_mem_twoFoldCone_zero hz_cone
  have hy_eq : x + t • z = y := by
    dsimp only [z]
    rw [smul_inv_smul₀ ht, add_sub_cancel]
  exact hy_eq ▸ add_mem_twoFoldCone_iff.mpr htz_cone

/-- Given unit vectors `η, ν` and `τ ∈ (0, 1]`, there exists a unit vector `ν'` having inner
product at least `τ / 8` with `η` such that `twoFoldCone 0 ν' (τ / 2) ⊆ twoFoldCone 0 ν τ`. -/
theorem exists_unit_inner_pos_twoFoldCone_subset {η ν : E} {τ : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∃ ν' : E, ‖ν'‖ = 1 ∧ τ / 8 ≤ ⟪ν', η⟫_ℝ ∧
      twoFoldCone 0 ν' (τ / 2) ⊆ twoFoldCone 0 ν τ := by
  let ν₀ : E := if 0 ≤ ⟪ν, η⟫_ℝ then ν else -ν
  have hν₀_norm : ‖ν₀‖ = 1 := by dsimp only [ν₀]; split_ifs <;> simp [hν]
  have hν₀_inner : 0 ≤ ⟪ν₀, η⟫_ℝ := by
    dsimp only [ν₀]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith
  have hν₀_cone : twoFoldCone 0 ν₀ τ = twoFoldCone 0 ν τ := by
    dsimp only [ν₀]; split_ifs
    · rfl
    · exact twoFoldCone_neg_axis 0 ν τ
  let ε : ℝ := τ / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hτ.1]
  let v : E := ν₀ + ε • η
  have hv_sq : ‖v‖ ^ 2 = 1 + 2 * ε * ⟪ν₀, η⟫_ℝ + ε ^ 2 := by
    dsimp only [v]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hε_pos.le, real_inner_smul_right,
      hν₀_norm, hη]; ring
  have hv_ge_one : 1 ≤ ‖v‖ := by
    have hsq1 : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by rw [hv_sq, one_pow]; nlinarith [hε_pos, hν₀_inner]
    nlinarith [hsq1, norm_nonneg v]
  have hv_pos : 0 < ‖v‖ := zero_lt_one.trans_le hv_ge_one
  have hv_le : ‖v‖ ≤ 1 + ε := (norm_add_le ν₀ (ε • η)).trans (by
    rw [hν₀_norm, norm_smul, Real.norm_of_nonneg hε_pos.le, hη, mul_one])
  let ν' : E := ‖v‖⁻¹ • v
  have hν'_norm : ‖ν'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hν'_inner : τ / 8 ≤ ⟪ν', η⟫_ℝ := by
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ hv_pos]
    have hv_inner : ⟪v, η⟫_ℝ = ⟪ν₀, η⟫_ℝ + ε := by
      simp [v, inner_add_left, real_inner_smul_left, hη]
    have hmul : (τ / 8) * ‖v‖ ≤ (τ / 8) * (5 / 4) :=
      mul_le_mul_of_nonneg_left (hv_le.trans (by dsimp only [ε]; linarith [hτ.2]))
        (by linarith [hτ.1])
    rw [hv_inner]; dsimp only [ε] at *; linarith
  have hdiff : ‖ν' - ν₀‖ ≤ τ / 2 := by
    have h1 : ‖(‖v‖⁻¹ - 1) • v‖ = ‖v‖ - 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
        (inv_le_one_of_one_le₀ hv_ge_one)), neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
    have h2 : ‖ε • η‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hη, mul_one]
    have htri := norm_add_le ((‖v‖⁻¹ - 1) • v) (ε • η)
    rw [show (‖v‖⁻¹ - 1) • v + ε • η = ν' - ν₀ by dsimp only [ν', v]; module, h1, h2] at htri
    dsimp only [ε] at *; linarith
  refine ⟨ν', hν'_norm, hν'_inner, fun y hy ↦ ?_⟩
  rw [mem_twoFoldCone_iff, sub_zero] at hy
  rw [← hν₀_cone, mem_twoFoldCone_iff, sub_zero]
  have hcs : |⟪y, ν' - ν₀⟫_ℝ| ≤ ‖y‖ * (τ / 2) :=
    (abs_real_inner_le_norm y (ν' - ν₀)).trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg y))
  have htri : |⟪y, ν'⟫_ℝ| ≤ |⟪y, ν₀⟫_ℝ| + |⟪y, ν' - ν₀⟫_ℝ| := by
    simpa [← inner_add_right] using abs_add_le ⟪y, ν₀⟫_ℝ ⟪y, ν' - ν₀⟫_ℝ
  linarith

end TwoFoldCone

section TransverseSlabBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Given unit vectors `η` and `ν` that are not orthogonal (`⟪η, ν⟫_ℝ ≠ 0`), any positive aperture
`0 < τ`, any apex `x : E`, and any nonempty open interval `(a, b)`, there exists an open ball
contained simultaneously in `twoFoldCone x ν τ` and in the open slab
`{y : E | a < ⟪y, η⟫_ℝ ∧ ⟪y, η⟫_ℝ < b}`. -/
theorem exists_ball_subset_twoFoldCone_inter_slab {η ν : E} {τ a b : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hην : ⟪η, ν⟫_ℝ ≠ 0) (hτ : 0 < τ) (x : E) (hab : a < b) :
    ∃ y₀ : E, ∃ ρ > 0,
      Metric.ball y₀ ρ ⊆ twoFoldCone x ν τ ∧
        ∀ y ∈ Metric.ball y₀ ρ, a < ⟪y, η⟫_ℝ ∧ ⟪y, η⟫_ℝ < b := by
  let c : ℝ := if ⟪x, η⟫_ℝ = (a + b) / 2 then (a + 3 * b) / 4 else (a + b) / 2
  have hc_bounds : a < c ∧ c < b ∧ c - ⟪x, η⟫_ℝ ≠ 0 := by
    dsimp only [c]; split_ifs with hxeq <;> exact ⟨by linarith, by linarith, by
      intro h0; first | linarith | exact hxeq (by linarith)⟩
  obtain ⟨hc_gt, hc_lt, hc_ne⟩ := hc_bounds
  have hνη : ⟪ν, η⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
  let t : ℝ := (c - ⟪x, η⟫_ℝ) / ⟪ν, η⟫_ℝ
  have ht : t ≠ 0 := div_ne_zero hc_ne hνη
  let y₀ : E := x + t • ν
  have hy₀_inner : ⟪y₀, η⟫_ℝ = c := by
    dsimp only [y₀, t]
    rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hνη, add_sub_cancel]
  let ρ₁ : ℝ := |t| * min τ 1
  have hρ₁ : 0 < ρ₁ := mul_pos (abs_pos.mpr ht) (lt_min hτ one_pos)
  let ρ₂ : ℝ := min (c - a) (b - c)
  have hρ₂ : 0 < ρ₂ := lt_min (sub_pos.mpr hc_gt) (sub_pos.mpr hc_lt)
  refine ⟨y₀, min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    (Metric.ball_subset_ball (min_le_left _ _)).trans (ball_add_smul_subset_twoFoldCone hν hτ ht),
    fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hdiff : |⟪y, η⟫_ℝ - c| < min (c - a) (b - c) := by
    calc |⟪y, η⟫_ℝ - c| = |⟪y - y₀, η⟫_ℝ| := by rw [inner_sub_left, hy₀_inner]
      _ ≤ ‖y - y₀‖ * ‖η‖ := abs_real_inner_le_norm (y - y₀) η
      _ = ‖y - y₀‖ := by rw [hη, mul_one]
      _ < ρ₂ := hy.trans_le (min_le_right _ _)
  rw [lt_min_iff, abs_lt, abs_lt] at hdiff
  exact ⟨by linarith, by linarith⟩

/-- Given arbitrary unit vectors `η` and `ν` (even when `⟪η, ν⟫_ℝ = 0`), any positive aperture
`0 < τ`, and any positive radius `0 < r`, there exist a center `y₀ : E`, a radius `ρ > 0`, and a
threshold `δ > 0` such that `Metric.ball y₀ ρ ⊆ twoFoldCone 0 ν τ ∩ Metric.ball 0 r` and
`δ ≤ |⟪y, η⟫_ℝ|` uniformly on `Metric.ball y₀ ρ`. -/
theorem exists_ball_subset_twoFoldCone_zero_inter_ball_abs_inner_ge {η ν : E} {τ r : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : 0 < τ) (hr : 0 < r) :
    ∃ y₀ : E, ∃ ρ > 0, ∃ δ > 0,
      Metric.ball y₀ ρ ⊆ twoFoldCone 0 ν τ ∩ Metric.ball 0 r ∧
        ∀ y ∈ Metric.ball y₀ ρ, δ ≤ |⟪y, η⟫_ℝ| := by
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  let x₁ : E := (r / 2) • ν
  let ρ₁ : ℝ := (r / 2) * min (τ / 2) (1 / 2)
  have hρ₁ : 0 < ρ₁ := mul_pos hr2 (lt_min (half_pos hτ) (by norm_num))
  have hρ₁_le : ρ₁ ≤ r / 4 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (τ / 2) (1 / 2)) hr2.le
    dsimp only [ρ₁]; linarith
  have hx₁_cone : Metric.ball x₁ ρ₁ ⊆ twoFoldCone 0 ν τ := by
    refine (Metric.ball_subset_ball ?_).trans
      (by simpa [x₁] using ball_add_smul_subset_twoFoldCone (x := 0) hν hτ hr2.ne')
    rw [abs_of_pos hr2]
    exact mul_le_mul_of_nonneg_left (min_le_min (by linarith) (by norm_num)) hr2.le
  have hx₁_ball : Metric.ball x₁ ρ₁ ⊆ Metric.ball 0 r := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [sub_zero]
    have hx₁_norm : ‖x₁‖ = r / 2 := by
      dsimp only [x₁]; rw [norm_smul, Real.norm_of_nonneg hr2.le, hν, mul_one]
    have hy_norm : ‖y‖ ≤ ‖x₁‖ + ‖y - x₁‖ := by
      simpa only [add_sub_cancel] using norm_add_le x₁ (y - x₁)
    linarith
  let s : ℝ := if 0 ≤ ⟪x₁, η⟫_ℝ then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  let y₀ : E := x₁ + (s * (ρ₁ / 2)) • η
  have hy₀_dist : dist y₀ x₁ = ρ₁ / 2 := by
    dsimp only [y₀]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
      abs_of_pos (half_pos hρ₁), hη, mul_one]
  have hy₀_inner : ρ₁ / 2 ≤ |⟪y₀, η⟫_ℝ| := by
    have hy₀_eq : ⟪y₀, η⟫_ℝ = ⟪x₁, η⟫_ℝ + s * (ρ₁ / 2) := by
      simp [y₀, inner_add_left, real_inner_smul_left, hη]
    rw [hy₀_eq]; dsimp only [s]; split_ifs with hx₁η
    · rw [one_mul, abs_of_nonneg (by linarith)]; linarith
    · exact (by linarith : ρ₁ / 2 ≤ -(⟪x₁, η⟫_ℝ + -1 * (ρ₁ / 2))).trans (neg_le_abs _)
  refine ⟨y₀, ρ₁ / 4, by positivity, ρ₁ / 4, by positivity, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy₁ : y ∈ Metric.ball x₁ ρ₁ := by
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y y₀ x₁]
    exact ⟨hx₁_cone hy₁, hx₁_ball hy₁⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcs : |⟪y₀, η⟫_ℝ - ⟪y, η⟫_ℝ| ≤ ‖y - y₀‖ := by
      simpa [inner_sub_left, hη, norm_sub_rev] using abs_real_inner_le_norm (y₀ - y) η
    linarith [abs_sub_abs_le_abs_sub ⟪y₀, η⟫_ℝ ⟪y, η⟫_ℝ]

private theorem add_smul_mem_ball {x c s : E} {R t : ℝ} (hxc : ‖x - c‖ = R) (hR : 0 ≤ R)
    (hs : ‖s‖ = 1) (hlt : 2 * (t * ⟪x - c, s⟫_ℝ) + t ^ 2 < 0) :
    x + t • s ∈ Metric.ball c R := by
  rw [Metric.mem_ball, dist_eq_norm, show x + t • s - c = (x - c) + t • s by abel]
  refine (sq_lt_sq₀ (norm_nonneg _) hR).mp ?_
  rw [norm_add_sq_real, hxc, norm_smul, Real.norm_eq_abs, hs, mul_one, sq_abs,
    real_inner_smul_right]
  linarith

private theorem exists_ball_subset_twoFoldCone_inter_ball_of_mem {x ν c s : E} {τ τ' t R : ℝ}
    (hs : ‖s‖ = 1) (hτ' : 0 < τ') (ht : t ≠ 0)
    (hcone : twoFoldCone x s τ' ⊆ twoFoldCone x ν τ) (hy₀_ball : x + t • s ∈ Metric.ball c R) :
    ∃ ρ > 0, Metric.ball (x + t • s) ρ ⊆ twoFoldCone x ν τ ∩ Metric.ball c R := by
  let ρ₁ : ℝ := |t| * min τ' 1
  have hρ₁ : 0 < ρ₁ := mul_pos (abs_pos.mpr ht) (lt_min hτ' one_pos)
  let ρ₂ : ℝ := R - dist (x + t • s) c
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ (sub_pos.mpr (Metric.mem_ball.mp hy₀_ball)), fun y hy ↦ ⟨?_, ?_⟩⟩
  · exact hcone (ball_add_smul_subset_twoFoldCone hs hτ' ht
      (Metric.ball_subset_ball (min_le_left _ _) hy))
  · rw [Metric.mem_ball] at hy ⊢
    exact (dist_triangle y (x + t • s) c).trans_lt (by linarith [hy.trans_le (min_le_right ρ₁ ρ₂)])

private theorem exists_ball_subset_twoFoldCone_inter_ball_inter_halfSpace_of_mem
    {η x ν c s : E} {τ τ' t R : ℝ} (hη : ‖η‖ = 1) (hs : ‖s‖ = 1) (hτ' : 0 < τ') (ht : t ≠ 0)
    (hcone : twoFoldCone x s τ' ⊆ twoFoldCone x ν τ)
    (hy₀_ball : x + t • s ∈ Metric.ball c R) (hy₀_hs : x + t • s ∈ halfSpace η) :
    ∃ ρ > 0, Metric.ball (x + t • s) ρ ⊆ twoFoldCone x ν τ ∩ Metric.ball c R ∩ halfSpace η := by
  obtain ⟨ρ₁, hρ₁, hsub₁⟩ :=
    exists_ball_subset_twoFoldCone_inter_ball_of_mem hs hτ' ht hcone hy₀_ball
  refine ⟨min ρ₁ ⟪x + t • s, η⟫_ℝ, lt_min hρ₁ (mem_halfSpace_iff.mp hy₀_hs), fun y hy ↦ ⟨hsub₁
    (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩⟩
  have hlt := (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hy))
  rw [dist_eq_norm] at hlt
  have hcs : |⟪x + t • s - y, η⟫_ℝ| ≤ ‖y - (x + t • s)‖ := by
    simpa [hη, norm_sub_rev] using abs_real_inner_le_norm (x + t • s - y) η
  rw [inner_sub_left] at hcs
  rw [mem_halfSpace_iff]
  linarith [(abs_lt.mp (hcs.trans_lt hlt)).2]

/-- Given a unit axis `ν`, `0 < τ`, radius `0 < R`, center `c : E`, and sphere point
`x ∈ Metric.sphere c R`, there exists an open ball contained in
`twoFoldCone x ν τ ∩ Metric.ball c R`. -/
theorem exists_ball_subset_twoFoldCone_inter_ball_of_mem_sphere {ν : E} {τ R : ℝ}
    (hν : ‖ν‖ = 1) (hτ : 0 < τ) (hR : 0 < R) {c x : E} (hx : x ∈ Metric.sphere c R) :
    ∃ y₀ : E, ∃ ρ > 0, Metric.ball y₀ ρ ⊆ twoFoldCone x ν τ ∩ Metric.ball c R := by
  have hxc_norm : ‖x - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  let η : E := R⁻¹ • (x - c)
  have hη_norm : ‖η‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hxc_norm, inv_mul_cancel₀ hR.ne']
  let τ₁ : ℝ := min τ 1
  have hτ₁ : τ₁ ∈ Set.Ioc 0 1 := ⟨lt_min hτ one_pos, min_le_right _ _⟩
  obtain ⟨ν', hν'_norm, hν'_inner, hsub0⟩ := exists_unit_inner_pos_twoFoldCone_subset hη_norm hν hτ₁
  have hsub_x : twoFoldCone x ν' (τ₁ / 2) ⊆ twoFoldCone x ν τ :=
    (twoFoldCone_subset_of_zero hsub0 x).trans (twoFoldCone_mono (min_le_left _ _))
  have hinner_pos : 0 < ⟪x - c, ν'⟫_ℝ := by
    have hη_pos : 0 < ⟪ν', η⟫_ℝ := lt_of_lt_of_le (by linarith [hτ₁.1]) hν'_inner
    rw [show ⟪ν', η⟫_ℝ = R⁻¹ * ⟪x - c, ν'⟫_ℝ by
      simp [η, real_inner_smul_right, real_inner_comm]] at hη_pos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hR)).mp hη_pos
  let t : ℝ := -⟪x - c, ν'⟫_ℝ
  have hy₀_ball : x + t • ν' ∈ Metric.ball c R := add_smul_mem_ball hxc_norm hR.le hν'_norm
    (by dsimp only [t]; nlinarith [sq_pos_of_pos hinner_pos])
  obtain ⟨ρ, hρ, hsub⟩ := exists_ball_subset_twoFoldCone_inter_ball_of_mem hν'_norm
    (half_pos hτ₁.1) (neg_ne_zero.mpr hinner_pos.ne') hsub_x hy₀_ball
  exact ⟨x + t • ν', ρ, hρ, hsub⟩

/-- Given unit vectors `η, ν` and `τ ∈ (0, 1]`, there exists a shift parameter `γ ∈ (0, 1)` such
that the shifted unit ball `Metric.ball ((1 - γ) • η) 1` contains an open ball outside
`closure (halfSpace η)`, and every point `x ∈ Metric.sphere ((1 - γ) • η) 1 ∩ closure (halfSpace η)`
admits an open ball inside `twoFoldCone x ν τ ∩ Metric.ball ((1 - γ) • η) 1 ∩ halfSpace η`. -/
theorem exists_shift_ball_subset_twoFoldCone_inter_ball_inter_halfSpace {η ν : E} {τ : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      Metric.ball (-(γ / 2) • η) (γ / 2) ⊆
        Metric.ball ((1 - γ) • η) 1 \ closure (halfSpace η) ∧
      ∀ x ∈ Metric.sphere ((1 - γ) • η) 1 ∩ closure (halfSpace η),
        ∃ y₀ : E, ∃ ρ > 0,
          Metric.ball y₀ ρ ⊆ twoFoldCone x ν τ ∩ Metric.ball ((1 - γ) • η) 1 ∩ halfSpace η := by
  have hη_ne : η ≠ 0 := fun h ↦ by simp [h] at hη
  obtain ⟨ν', hν'_norm, hκ_lb, hsub0'⟩ := exists_unit_inner_pos_twoFoldCone_subset hη hν hτ
  let κ : ℝ := ⟪ν', η⟫_ℝ
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by linarith [hτ.1]) hκ_lb
  have hκ_le : κ ≤ 1 := by simpa [κ, hν'_norm, hη] using real_inner_le_norm ν' η
  let γ : ℝ := κ ^ 2 / 16
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le : γ ≤ 1 / 16 := by dsimp only [γ]; nlinarith [sq_nonneg κ]
  let c : E := (1 - γ) • η
  refine ⟨γ, ⟨hγ_pos, hγ_le.trans_lt (by norm_num)⟩, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri := norm_sub_le (z - -(γ / 2) • η) ((1 - γ / 2) • η)
    rw [show z - -(γ / 2) • η - (1 - γ / 2) • η = z - c by dsimp only [c]; module,
      norm_smul, Real.norm_of_nonneg (by linarith), hη, mul_one] at htri
    have hz_not_cl : z ∉ closure (halfSpace η) := by
      rw [closure_halfSpace_eq hη_ne, Set.mem_ofPred_eq, not_le]
      have hcs : ⟪z + (γ / 2) • η, η⟫_ℝ < γ / 2 :=
        ((real_inner_le_norm (z + (γ / 2) • η) η).trans_eq (by rw [hη, mul_one])).trans_lt
          ((by module : z + (γ / 2) • η = z - -(γ / 2) • η) ▸ hz)
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, one_pow, mul_one]
        at hcs; linarith
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hz_not_cl⟩
  · rw [Set.mem_inter_iff, Metric.mem_sphere, dist_eq_norm, closure_halfSpace_eq hη_ne,
      Set.mem_ofPred_eq] at hx
    obtain ⟨hxc_norm, hx_nonneg⟩ := hx
    let h : ℝ := ⟪x, η⟫_ℝ
    by_cases hh : h ≤ γ
    · let x_perp : E := x - h • η
      have hx_perp_inner : ⟪x_perp, η⟫_ℝ = 0 := by
        simp [x_perp, h, inner_sub_left, real_inner_smul_left, hη]
      have hxc_split : x - c = x_perp + (h - (1 - γ)) • η := by dsimp only [x_perp, c]; module
      have hx_perp_norm : ‖x_perp‖ ≤ κ / 2 := by
        have h1 : ‖x - c‖ ^ 2 = 1 := by rw [hxc_norm, one_pow]
        rw [hxc_split, norm_add_sq_real, real_inner_smul_right, hx_perp_inner, mul_zero, mul_zero,
          add_zero, norm_smul, Real.norm_eq_abs, hη, mul_one, sq_abs] at h1
        have hsq_le : (1 - 2 * γ) ^ 2 ≤ (1 - γ - h) ^ 2 :=
          (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
        have h4g : 4 * γ = κ ^ 2 / 4 := by dsimp only [γ]; ring
        nlinarith [hsq_le, h4g, norm_nonneg x_perp, hκ_pos, sq_nonneg γ]
      let β : ℝ := ⟪x - c, ν'⟫_ℝ
      have hβ_ub : β ≤ -(κ / 4) := by
        have hβ_eq : β = ⟪x_perp, ν'⟫_ℝ - (1 - γ - h) * κ := by
          have hκη : ⟪η, ν'⟫_ℝ = κ := real_inner_comm ν' η
          dsimp only [β]; rw [hxc_split, inner_add_left, real_inner_smul_left, hκη]; ring
        have hcs : ⟪x_perp, ν'⟫_ℝ ≤ κ / 2 :=
          (real_inner_le_norm x_perp ν').trans (by rw [hν'_norm, mul_one]; exact hx_perp_norm)
        nlinarith [show (3 / 4 : ℝ) ≤ 1 - γ - h by linarith]
      let t : ℝ := -β
      have ht_pos : 0 < t := by dsimp only [t]; linarith
      obtain ⟨ρ, hρ, hsub⟩ := exists_ball_subset_twoFoldCone_inter_ball_inter_halfSpace_of_mem
        hη hν'_norm (half_pos hτ.1) ht_pos.ne' (twoFoldCone_subset_of_zero hsub0' x)
        (add_smul_mem_ball hxc_norm zero_le_one hν'_norm (by
          change 2 * (t * β) + t ^ 2 < 0; dsimp only [t]; nlinarith))
        (by rw [mem_halfSpace_iff, inner_add_left, real_inner_smul_left]
            change 0 < h + t * κ; nlinarith [hx_nonneg])
      exact ⟨x + t • ν', ρ, hρ, hsub⟩
    · have hh_lt : γ < h := lt_of_not_ge hh
      obtain ⟨w, hw_norm, hw_inner, hw_sub0⟩ :=
        exists_unit_inner_pos_twoFoldCone_subset hxc_norm hν hτ
      let s_dir : E := -w
      have hs_norm : ‖s_dir‖ = 1 := by dsimp only [s_dir]; rw [norm_neg, hw_norm]
      have hs_sub : twoFoldCone x s_dir (τ / 2) ⊆ twoFoldCone x ν τ :=
        twoFoldCone_subset_of_zero (by rwa [show s_dir = -w from rfl, twoFoldCone_neg_axis]) x
      let α : ℝ := ⟪s_dir, x - c⟫_ℝ
      have hα_neg : α < 0 := by dsimp only [α, s_dir]; rw [inner_neg_left]; linarith [hτ.1]
      let t : ℝ := min (-α) (h / 2)
      have ht_pos : 0 < t := lt_min (neg_pos.mpr hα_neg) (half_pos (hγ_pos.trans hh_lt))
      obtain ⟨ρ, hρ, hsub⟩ := exists_ball_subset_twoFoldCone_inter_ball_inter_halfSpace_of_mem
        hη hs_norm (half_pos hτ.1) ht_pos.ne' hs_sub
        (add_smul_mem_ball hxc_norm zero_le_one hs_norm (by
          rw [real_inner_comm s_dir (x - c)]
          change 2 * (t * α) + t ^ 2 < 0
          have h1 : t * α < 0 := mul_neg_of_pos_of_neg ht_pos hα_neg
          have h2 : t * (α + t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le
            (by linarith [min_le_left (-α) (h / 2)])
          linarith))
        (by rw [mem_halfSpace_iff, inner_add_left, real_inner_smul_left]
            have hcs : -1 ≤ ⟪s_dir, η⟫_ℝ := (abs_le.mp ((abs_real_inner_le_norm s_dir η).trans_eq
              (by rw [hs_norm, hη, mul_one]))).1
            have hmul : -t ≤ t * ⟪s_dir, η⟫_ℝ := by nlinarith
            change 0 < h + t * ⟪s_dir, η⟫_ℝ; linarith [min_le_right (-α) (h / 2)])
      exact ⟨x + t • s_dir, ρ, hρ, hsub⟩

/-- In any second-countable real inner product space `E`, given unit vectors `η, ν`, aperture
`τ ∈ (0, 1]`, and offset `t₀ : ℝ`, there exists a sequence `q : ℕ → E` on the hyperplane
`{y : E | ⟪y, η⟫_ℝ = t₀}` whose two-fold cones `twoFoldCone (q k) ν τ` cover the entire
complement `{z : E | ⟪z, η⟫_ℝ ≠ t₀}`. -/
theorem exists_seq_hyperplane_twoFoldCone_cover [SecondCountableTopology E]
    {η ν : E} {τ : ℝ} (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : τ ∈ Set.Ioc 0 1) (t₀ : ℝ) :
    ∃ q : ℕ → E, (∀ k, ⟪q k, η⟫_ℝ = t₀) ∧
      {z : E | ⟪z, η⟫_ℝ ≠ t₀} ⊆ ⋃ k : ℕ, twoFoldCone (q k) ν τ := by
  let H : Set E := {y : E | ⟪y, η⟫_ℝ = t₀}
  have : Nonempty H := ⟨⟨t₀ • η, by simp [H, real_inner_smul_left, hη]⟩⟩
  obtain ⟨q₀, hq₀⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨ν', hν'_norm, hκ_lb, hsub0⟩ := exists_unit_inner_pos_twoFoldCone_subset hη hν hτ
  let κ : ℝ := ⟪ν', η⟫_ℝ
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by linarith [hτ.1]) hκ_lb
  refine ⟨fun k ↦ (q₀ k).1, fun k ↦ (q₀ k).2, fun z hz ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hz
  let t : ℝ := (⟪z, η⟫_ℝ - t₀) / κ
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz) hκ_pos.ne'
  let p : E := z - t • ν'
  have hp_mem : p ∈ H := by
    simp only [H, Set.mem_ofPred_eq, p, inner_sub_left, real_inner_smul_left]
    change ⟪z, η⟫_ℝ - ((⟪z, η⟫_ℝ - t₀) / κ) * κ = t₀; rw [div_mul_cancel₀ _ hκ_pos.ne']; ring
  let δ : ℝ := |t| * min (τ / 2) 1
  have hδ : 0 < δ := mul_pos (abs_pos.mpr ht) (lt_min (half_pos hτ.1) one_pos)
  obtain ⟨k, hk⟩ := hq₀.exists_dist_lt ⟨p, hp_mem⟩ hδ
  have hball : z - (q₀ k).1 ∈ Metric.ball ((0 : E) + t • ν') δ := by
    rw [Metric.mem_ball, zero_add, dist_eq_norm, show z - (q₀ k).1 - t • ν' = p - (q₀ k).1 by
      dsimp only [p]; abel, ← dist_eq_norm]
    exact hk
  exact Set.mem_iUnion.mpr ⟨k, sub_mem_twoFoldCone_zero_iff.mp
    (hsub0 (ball_add_smul_subset_twoFoldCone hν'_norm (half_pos hτ.1) ht hball))⟩

end TransverseSlabBalls

section MeasurePositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In any finite-dimensional real inner product space, the intersection of `twoFoldCone 0 ν τ`
(`‖ν‖ = 1`, `0 < τ`) with any open ball `Metric.ball 0 r` (`0 < r`) has strictly positive
Lebesgue/Haar volume. -/
theorem measure_twoFoldCone_zero_inter_ball_pos {ν : E} {τ r : ℝ}
    (hν : ‖ν‖ = 1) (hτ : 0 < τ) (hr : 0 < r) :
    0 < MeasureTheory.volume (twoFoldCone 0 ν τ ∩ Metric.ball 0 r) := by
  obtain ⟨y₀, ρ, hρ, _, _, hsub, _⟩ :=
    exists_ball_subset_twoFoldCone_zero_inter_ball_abs_inner_ge hν hν hτ hr
  exact (Metric.measure_ball_pos MeasureTheory.volume y₀ hρ).trans_le
    (MeasureTheory.measure_mono hsub)

/-- In any finite-dimensional real inner product space, given unit vectors `η, ν`, `0 < τ`, `0 < r`,
and `0 ≤ p`, the truncated cone integral of `|⟪y, η⟫_ℝ| ^ p` over
`twoFoldCone 0 ν τ ∩ Metric.ball 0 r` is strictly positive. -/
theorem setIntegral_twoFoldCone_zero_inter_ball_abs_inner_rpow_pos {η ν : E} {τ r p : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : 0 < τ) (hr : 0 < r) (hp : 0 ≤ p) :
    0 < ∫ y in twoFoldCone 0 ν τ ∩ Metric.ball 0 r, |⟪y, η⟫_ℝ| ^ p := by
  obtain ⟨y₀, ρ, hρ, δ, hδ, hsub, hge⟩ :=
    exists_ball_subset_twoFoldCone_zero_inter_ball_abs_inner_ge hη hν hτ hr
  let s : Set E := twoFoldCone 0 ν τ ∩ Metric.ball 0 r
  let f : E → ℝ := fun y ↦ |⟪y, η⟫_ℝ| ^ p
  have hf_int : MeasureTheory.IntegrableOn f s MeasureTheory.volume :=
    ((by fun_prop : Continuous f).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) r)).mono_set
      (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg _) p) hf_int]
  have hball_sub : Metric.ball y₀ ρ ⊆ Function.support f ∩ s := fun y hy ↦
    ⟨(lt_of_lt_of_le (Real.rpow_pos_of_pos hδ p) (Real.rpow_le_rpow hδ.le (hge y hy) hp)).ne',
      hsub hy⟩
  exact (Metric.measure_ball_pos MeasureTheory.volume y₀ hρ).trans_le
    (MeasureTheory.measure_mono hball_sub)

/-- In any finite-dimensional real inner product space, given unit vectors `η` and `ν` with
`⟪η, ν⟫_ℝ ≠ 0`, `0 < τ`, any apex `x : E`, and `a < b`, the intersection of `twoFoldCone x ν τ`
with the open slab `{y : E | a < ⟪y, η⟫_ℝ ∧ ⟪y, η⟫_ℝ < b}` has strictly positive Lebesgue/Haar
volume. -/
theorem measure_twoFoldCone_inter_slab_pos {η ν : E} {τ a b : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hην : ⟪η, ν⟫_ℝ ≠ 0) (hτ : 0 < τ) (x : E) (hab : a < b) :
    0 < MeasureTheory.volume (twoFoldCone x ν τ ∩ {y : E | a < ⟪y, η⟫_ℝ ∧ ⟪y, η⟫_ℝ < b}) := by
  obtain ⟨y₀, ρ, hρ, hcone, hslab⟩ :=
    exists_ball_subset_twoFoldCone_inter_slab hη hν hην hτ x hab
  exact (Metric.measure_ball_pos MeasureTheory.volume y₀ hρ).trans_le
    (MeasureTheory.measure_mono fun y hy ↦ ⟨hcone hy, hslab y hy⟩)

/-- In any finite-dimensional real inner product space, given a unit axis `ν`, `0 < τ`, `0 < R`,
center `c : E`, and sphere point `x ∈ Metric.sphere c R`, the intersection
`twoFoldCone x ν τ ∩ Metric.ball c R` has strictly positive Lebesgue/Haar volume. -/
theorem measure_twoFoldCone_inter_ball_pos_of_mem_sphere {ν : E} {τ R : ℝ}
    (hν : ‖ν‖ = 1) (hτ : 0 < τ) (hR : 0 < R) {c x : E} (hx : x ∈ Metric.sphere c R) :
    0 < MeasureTheory.volume (twoFoldCone x ν τ ∩ Metric.ball c R) := by
  obtain ⟨y₀, ρ, hρ, hsub⟩ := exists_ball_subset_twoFoldCone_inter_ball_of_mem_sphere hν hτ hR hx
  exact (Metric.measure_ball_pos MeasureTheory.volume y₀ hρ).trans_le
    (MeasureTheory.measure_mono hsub)

/-- In any finite-dimensional real inner product space, given unit vectors `η, ν` and `τ ∈ (0, 1]`,
there exists `γ ∈ (0, 1)` such that `Metric.ball ((1 - γ) • η) 1 \ closure (halfSpace η)` has
positive volume, and each `x ∈ Metric.sphere ((1 - γ) • η) 1 ∩ closure (halfSpace η)` admits an
open ball and positive volume in `twoFoldCone x ν τ ∩ Metric.ball ((1 - γ) • η) 1 ∩ halfSpace η`. -/
theorem exists_shift_measure_twoFoldCone_inter_ball_inter_halfSpace_pos
    {η ν : E} {τ : ℝ} (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      0 < MeasureTheory.volume (Metric.ball ((1 - γ) • η) 1 \ closure (halfSpace η)) ∧
      (∀ x ∈ Metric.sphere ((1 - γ) • η) 1 ∩ closure (halfSpace η),
        ∃ y₀ : E, ∃ ρ > 0,
          Metric.ball y₀ ρ ⊆ twoFoldCone x ν τ ∩ Metric.ball ((1 - γ) • η) 1 ∩ halfSpace η) ∧
      (∀ x ∈ Metric.sphere ((1 - γ) • η) 1 ∩ closure (halfSpace η),
        0 < MeasureTheory.volume
          (twoFoldCone x ν τ ∩ Metric.ball ((1 - γ) • η) 1 ∩ halfSpace η)) := by
  obtain ⟨γ, hγ, hcap, hvis⟩ :=
    exists_shift_ball_subset_twoFoldCone_inter_ball_inter_halfSpace hη hν hτ
  refine ⟨γ, hγ, (Metric.measure_ball_pos MeasureTheory.volume (-(γ / 2) • η)
    (half_pos hγ.1)).trans_le (MeasureTheory.measure_mono hcap), hvis, fun x hx ↦ ?_⟩
  obtain ⟨y₀, ρ, hρ, hsub⟩ := hvis x hx
  exact (Metric.measure_ball_pos MeasureTheory.volume y₀ hρ).trans_le
    (MeasureTheory.measure_mono hsub)

/-- In any finite-dimensional real inner product space, given unit vectors `η, ν`, aperture
`τ ∈ (0, 1]`, and offset `t₀ : ℝ`, any function `u : E → ℝ` vanishing almost everywhere on every
two-fold cone `twoFoldCone x ν τ` with apex `x` on the hyperplane `{x : E | ⟪x, η⟫_ℝ = t₀}`
vanishes almost everywhere on `E`. -/
theorem ae_eq_zero_of_ae_eq_zero_twoFoldCone_hyperplane {η ν : E} {τ : ℝ}
    (hη : ‖η‖ = 1) (hν : ‖ν‖ = 1) (hτ : τ ∈ Set.Ioc 0 1) (t₀ : ℝ) {u : E → ℝ}
    (hu : ∀ x : E, ⟪x, η⟫_ℝ = t₀ →
      ∀ᵐ y ∂MeasureTheory.volume, y ∈ twoFoldCone x ν τ → u y = 0) :
    u =ᵐ[MeasureTheory.volume] 0 := by
  obtain ⟨q, hq_plane, hq_cover⟩ := exists_seq_hyperplane_twoFoldCone_cover hη hν hτ t₀
  have h_cones : ∀ᵐ y ∂MeasureTheory.volume, ∀ k : ℕ, y ∈ twoFoldCone (q k) ν τ → u y = 0 :=
    MeasureTheory.ae_all_iff.mpr fun k ↦ hu (q k) (hq_plane k)
  let S : AffineSubspace ℝ E := AffineSubspace.mk' (t₀ • η) (ℝ ∙ η)ᗮ
  have hS_set : (S : Set E) = {z : E | ⟪z, η⟫_ℝ = t₀} := by
    ext z
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hη, one_pow, mul_one, sub_eq_zero, Set.mem_ofPred_eq]
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : (t₀ + 1) • η ∈ (S : Set E) := htop ▸ Set.mem_univ _
    rw [hS_set, Set.mem_ofPred_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, one_pow,
      mul_one] at hmem; linarith
  have h_not_plane : ∀ᵐ y ∂MeasureTheory.volume, ⟪y, η⟫_ℝ ≠ t₀ := by
    rw [MeasureTheory.ae_iff]
    simpa [not_not, ← hS_set] using
      MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume S hS_ne
  filter_upwards [h_cones, h_not_plane] with y hy_cones hy_not
  exact hy_cones _ (Set.mem_iUnion.mp (hq_cover hy_not)).choose_spec

end MeasurePositivity

section EuclideanFinTwoWitnesses

/-- Positive witness for `halfSpace` on `EuclideanSpace ℝ (Fin 2)`: there exist a nonzero normal
vector `η` and a point `x ∈ halfSpace η`. -/
theorem exists_mem_halfSpace_euclideanSpace_fin_two :
    ∃ η x : EuclideanSpace ℝ (Fin 2), η ≠ 0 ∧ x ∈ halfSpace η := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have hn : ‖e₀‖ = 0 := by simp [h]
    have hn1 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    linarith
  exact ⟨e₀, e₀, he₀_ne, self_mem_halfSpace he₀_ne⟩

/-- Negative witness for `halfSpace` on `EuclideanSpace ℝ (Fin 2)`: there exist a nonzero normal
vector `η` and a nonzero point `x ∉ halfSpace η`. -/
theorem exists_notMem_halfSpace_euclideanSpace_fin_two :
    ∃ η x : EuclideanSpace ℝ (Fin 2), η ≠ 0 ∧ x ≠ 0 ∧ x ∉ halfSpace η := by
  obtain ⟨η, _, hη, _⟩ := exists_mem_halfSpace_euclideanSpace_fin_two
  obtain ⟨x, hx_ne, hx_not⟩ := exists_ne_zero_notMem_halfSpace hη
  exact ⟨η, x, hη, hx_ne, hx_not⟩

/-- Helper constructing a unit vector orthogonal to a given unit vector `ν` in
`EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_unit_orthogonal_euclideanSpace_fin_two
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ⟪w, ν⟫_ℝ = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let w : EuclideanSpace ℝ (Fin 2) := (-ν 1) • e₀ + (ν 0) • e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have hsq : ‖ν‖ ^ 2 = ∑ i : Fin 2, ‖ν i‖ ^ 2 := EuclideanSpace.norm_sq_eq ν
    rw [hν, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    exact hsq.symm
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    calc
      ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
      _ = (-ν 1) ^ 2 * ⟪e₀, e₀⟫_ℝ + 2 * ((-ν 1) * ν 0) * ⟪e₀, e₁⟫_ℝ +
            ν 0 ^ 2 * ⟪e₁, e₁⟫_ℝ := by
        dsimp only [w]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm e₁ e₀]
        ring
      _ = ν 0 ^ 2 + ν 1 ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, he₀₁]
        ring
      _ = 1 := hν_sq
  have hw_norm : ‖w‖ = 1 := by
    nlinarith [norm_nonneg w]
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [e₀, e₁, EuclideanSpace.inner_single_left]
    ring
  exact ⟨w, hw_norm, hw_orth⟩

/-- Positive non-apex witness for `twoFoldCone` on `EuclideanSpace ℝ (Fin 2)`: for every unit
axis `ν` and every `τ ∈ (0, 1)`, there exists a nonzero point `y ∈ twoFoldCone 0 ν τ`. -/
theorem exists_ne_zero_mem_twoFoldCone_zero_euclideanSpace_fin_two
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ∃ y ≠ 0, y ∈ twoFoldCone 0 ν τ := by
  obtain ⟨w, hw_norm, _⟩ := exists_unit_orthogonal_euclideanSpace_fin_two hν
  let y : EuclideanSpace ℝ (Fin 2) := ν + (τ / 3) • w
  have hy_ball : y ∈ Metric.ball ν (min τ 1) := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [hτ.1]), hw_norm, mul_one,
      lt_min_iff]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, Metric.mem_ball, dist_zero_left, hν, lt_min_iff] at hy_ball
    linarith [hy_ball.2]
  exact ⟨y, hy_ne, ball_axis_subset_twoFoldCone_zero hν hτ.1 hy_ball⟩

/-- Negative separation witness for `twoFoldCone` on `EuclideanSpace ℝ (Fin 2)`: for every unit
axis `ν` and every `τ ∈ (0, 1)`, there exists a point `y ∉ twoFoldCone 0 ν τ`. -/
theorem exists_notMem_twoFoldCone_zero_euclideanSpace_fin_two
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ∃ y, y ∉ twoFoldCone 0 ν τ := by
  obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_orthogonal_euclideanSpace_fin_two hν
  refine ⟨τ • w, ?_⟩
  rw [mem_twoFoldCone_iff, sub_zero, norm_smul, Real.norm_of_nonneg hτ.1.le, hw_norm, mul_one,
    real_inner_smul_left, hw_orth, mul_zero, abs_zero, not_le]
  exact mul_pos (sub_pos.mpr hτ.2) hτ.1

end EuclideanFinTwoWitnesses

end PaperLib.EuclideanGeometry
