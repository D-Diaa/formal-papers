/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Foundations for the Constant Rank Theorem (under standard Lean axioms)

Under standard Lean axioms, differential-geometric and elliptic-PDE foundations for constant-rank
arguments on
`EuclideanSpace ℝ (Fin n)`: strong and locally strong convexity/concavity, level-set second
fundamental form and mean curvature, the Laplacian decomposition on level sets, transformation
formulas for `-Δ u = f ∘ u`, existence of a strictly convex level-set point, and non-vanishing
of the reaction term at an interior maximum.

## Main declarations

* `TauCeti.PDE.IsLocallyStronglyConvexOn`, `TauCeti.PDE.IsLocallyStronglyConcaveOn`,
  `TauCeti.PDE.IsStronglyConvexOn`, `TauCeti.PDE.IsStronglyConcaveOn`
* `TauCeti.PDE.IsLocallyStronglyConvexOn.strictConvexOn`,
  `TauCeti.PDE.IsLocallyStronglyConvexOn.unique_critical_point`
* `TauCeti.PDE.levelSetUnitNormal`, `TauCeti.PDE.levelSetTangentSpace`,
  `TauCeti.PDE.levelSetSecondFundForm`, `TauCeti.PDE.levelSetMeanCurvature`
* `TauCeti.PDE.levelSetMeanCurvature_eq_sum_orthonormalBasis`,
  `TauCeti.PDE.laplacian_eq_normal_hessian_add_levelSetMeanCurvature`,
  `TauCeti.PDE.levelSetMeanCurvature_pos_of_posDef_secondFundForm`
* `TauCeti.PDE.levelSetSecondFundForm_neg`, `TauCeti.PDE.levelSetSecondFundForm_comp_of_deriv_neg`,
  `TauCeti.PDE.levelSetMeanCurvature_comp_of_deriv_neg`
* `TauCeti.PDE.laplacian_comp_eq`, `TauCeti.PDE.laplacian_comp_inv_eq`
* `TauCeti.PDE.exists_posDef_levelSetSecondFundForm`
* `TauCeti.PDE.reaction_max_ne_zero`
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter Function InnerProductSpace Laplacian Metric RealInnerProductSpace Set Topology

/-! ### Shared private helpers -/

private theorem fderiv_fderiv_neg_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (-f)) x z w = -fderiv ℝ (fderiv ℝ f) x z w := by
  have h1 : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  rw [h1, fderiv_neg]; simp

private theorem fderiv_norm_sq_sub {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2) x =
      (2 : ℝ) • innerSL ℝ (x - p) := by
  have h := (hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const p)
  change fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ∘ fun y ↦ id y - p) x = _
  rw [h.fderiv]; ext w; simp [smul_apply, innerSL_apply_apply]

private theorem fderiv_fderiv_norm_sq_sub_apply {n : ℕ} (p x z w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2) x z w =
      2 * ⟪z, w⟫_ℝ := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2) =
      ((2 : ℝ) • (innerSL ℝ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∘
        (fun y ↦ id y - p) :=
    funext fun y ↦ by simpa [smul_apply] using fderiv_norm_sq_sub p y
  have h2 := ((2 : ℝ) • (innerSL ℝ :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const p)
  rw [h1, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_apply, smul_eq_mul]
  rfl

private theorem quadraticForm_one_eq_norm_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct, EuclideanSpace.norm_sq_eq]
  simp [sq, Real.norm_eq_abs]

private theorem frontier_nonempty_of_isBounded_nonempty {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    (hU_ne : U.Nonempty) : (frontier U).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h) with hU_empty | hU_univ
  · exact hU_ne.ne_empty hU_empty
  · obtain ⟨C, hC⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hle : ‖p‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC (hU_univ ▸ mem_univ p)
    have hnorm : ‖p‖ = max C 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max C 0 + 1)]
    linarith [le_max_left C 0]

/-! ### 1. Strong and locally strong convexity / concavity -/

section StrongConvexity

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- A `C²` function on `Ω` is **locally strongly convex** on `Ω` if its Hessian is strictly
positive definite at every point of `Ω`. -/
def IsLocallyStronglyConvexOn (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ v) x z z

/-- A `C²` function on `Ω` is **locally strongly concave** on `Ω` if its Hessian is strictly
negative definite at every point of `Ω`. -/
def IsLocallyStronglyConcaveOn (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → fderiv ℝ (fderiv ℝ v) x z z < 0

/-- A `C²` function on `Ω` is **strongly convex** on `Ω` if its Hessian satisfies a uniform
positive lower bound `c ‖z‖² ≤ D²v(x)(z, z)` with `c > 0` across `Ω`. -/
def IsStronglyConvexOn (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∃ c > 0, ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), c * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ v) x z z

/-- A `C²` function on `Ω` is **strongly concave** on `Ω` if its Hessian satisfies a uniform
negative upper bound `D²v(x)(z, z) ≤ -c ‖z‖²` with `c > 0` across `Ω`. -/
def IsStronglyConcaveOn (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∃ c > 0, ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ v) x z z ≤ -c * ‖z‖ ^ 2

theorem isLocallyStronglyConvexOn_def :
    IsLocallyStronglyConvexOn v Ω ↔
      ContDiffOn ℝ 2 v Ω ∧
        ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ v) x z z :=
  Iff.rfl

theorem isLocallyStronglyConcaveOn_def :
    IsLocallyStronglyConcaveOn v Ω ↔
      ContDiffOn ℝ 2 v Ω ∧
        ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → fderiv ℝ (fderiv ℝ v) x z z < 0 :=
  Iff.rfl

theorem isStronglyConvexOn_def :
    IsStronglyConvexOn v Ω ↔
      ContDiffOn ℝ 2 v Ω ∧
        ∃ c > 0, ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n),
          c * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ v) x z z :=
  Iff.rfl

theorem isStronglyConcaveOn_def :
    IsStronglyConcaveOn v Ω ↔
      ContDiffOn ℝ 2 v Ω ∧
        ∃ c > 0, ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n),
          fderiv ℝ (fderiv ℝ v) x z z ≤ -c * ‖z‖ ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem isLocallyStronglyConcaveOn_iff_neg :
    IsLocallyStronglyConcaveOn v Ω ↔ IsLocallyStronglyConvexOn (-v) Ω := by
  simp only [IsLocallyStronglyConcaveOn, IsLocallyStronglyConvexOn, fderiv_fderiv_neg_apply,
    neg_pos]
  exact and_congr ⟨ContDiffOn.neg, fun h ↦ by simpa using h.neg⟩ Iff.rfl

@[simp, grind =]
theorem isStronglyConcaveOn_iff_neg :
    IsStronglyConcaveOn v Ω ↔ IsStronglyConvexOn (-v) Ω := by
  simp only [IsStronglyConcaveOn, IsStronglyConvexOn, fderiv_fderiv_neg_apply, neg_mul, le_neg]
  exact and_congr ⟨ContDiffOn.neg, fun h ↦ by simpa using h.neg⟩ Iff.rfl

theorem IsStronglyConvexOn.isLocallyStronglyConvexOn (hv : IsStronglyConvexOn v Ω) :
    IsLocallyStronglyConvexOn v Ω :=
  ⟨hv.1, fun x hx z hz ↦ lt_of_lt_of_le
    (mul_pos hv.2.choose_spec.1 (sq_pos_of_pos (norm_pos_iff.mpr hz))) (hv.2.choose_spec.2 x hx z)⟩

theorem IsStronglyConcaveOn.isLocallyStronglyConcaveOn (hv : IsStronglyConcaveOn v Ω) :
    IsLocallyStronglyConcaveOn v Ω :=
  isLocallyStronglyConcaveOn_iff_neg.mpr
    (isStronglyConcaveOn_iff_neg.mp hv).isLocallyStronglyConvexOn

private theorem line_segment_mem_and_deriv2_pos (hv : IsLocallyStronglyConvexOn v Ω)
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hy : y ∈ Ω) (hxy : x ≠ y) :
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun s : ℝ ↦ v (x + s • (y - x))) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (deriv fun s : ℝ ↦ v (x + s • (y - x))) t := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦ by
    rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨fun t ht ↦ (hv.1.contDiffAt (hΩ.mem_nhds (hmem t ht))).comp t
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)), fun t ht ↦ ?_⟩
  rw [(hv.1.contDiffAt (hΩ.mem_nhds (hmem t ht))).deriv_deriv_comp_add_smul]
  exact hv.2 _ (hmem t ht) (y - x) (sub_ne_zero.mpr hxy.symm)

/-- A locally strongly convex function on an open convex set is strictly convex there. -/
theorem IsLocallyStronglyConvexOn.strictConvexOn (hv : IsLocallyStronglyConvexOn v Ω)
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) : StrictConvexOn ℝ Ω v := by
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨hg_cd, hg_d2⟩ := line_segment_mem_and_deriv2_pos hv hΩ hconv hx hy hxy
  have hg_sc := strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
    (fun t ht ↦ (hg_cd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_d2 t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht)))
  have hstep := hg_sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have harg : x + (a • (0 : ℝ) + b • (1 : ℝ)) • (y - x) = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, ha']; module
  simpa only [harg, zero_smul, add_zero, one_smul, add_sub_cancel] using hstep

/-- A locally strongly convex function on an open convex set has at most one critical point. -/
theorem IsLocallyStronglyConvexOn.unique_critical_point (hv : IsLocallyStronglyConvexOn v Ω)
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hy : y ∈ Ω) (hfx : fderiv ℝ v x = 0) (hfy : fderiv ℝ v y = 0) : x = y := by
  by_contra hxy
  obtain ⟨hg_cd, hg_d2⟩ := line_segment_mem_and_deriv2_pos hv hΩ hconv hx hy hxy
  let g : ℝ → ℝ := fun s ↦ v (x + s • (y - x))
  have hg'_mono := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t ht ↦ ((hg_cd t ht).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_d2 t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht)))
  have hline_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd0 : deriv g 0 = 0 := by
    have h := ((hv.1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hline_d 0) (by simp)
    rw [show deriv g 0 = fderiv ℝ v x (y - x) from h.deriv, hfx]; simp
  have hd1 : deriv g 1 = 0 := by
    have h := ((hv.1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 1 (hline_d 1) (by simp)
    rw [show deriv g 1 = fderiv ℝ v y (y - x) from h.deriv, hfy]; simp
  linarith [hg'_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one]

end StrongConvexity

/-! ### 2. Level-set differential geometry -/

section LevelSetGeometry

variable {n : ℕ}

/-- The unit normal vector `-∇v(x) / ‖∇v(x)‖` to the level set of `v` at `x`.
Returns `0` when `gradient v x = 0`. -/
def levelSetUnitNormal (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := -(‖gradient v x‖⁻¹ • gradient v x)

/-- The tangent space `{z | ⟪∇v(x), z⟫ = 0}` to the level set of `v` at `x`. -/
def levelSetTangentSpace (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {gradient v x})ᗮ

/-- The second fundamental form `D²v(x)(z, z) / ‖∇v(x)‖` of the level set of `v` at `x` in
direction `z`. -/
def levelSetSecondFundForm (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) : ℝ := fderiv ℝ (fderiv ℝ v) x z z / ‖gradient v x‖

/-- The mean curvature of the level set of `v` at `x`, defined as the trace of the second
fundamental form over `levelSetTangentSpace v x`. -/
def levelSetMeanCurvature (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ∑ i, levelSetSecondFundForm v x
    (stdOrthonormalBasis ℝ (levelSetTangentSpace v x) i : EuclideanSpace ℝ (Fin n))

theorem levelSetUnitNormal_def (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    levelSetUnitNormal v x = -(‖gradient v x‖⁻¹ • gradient v x) := by rfl

theorem levelSetTangentSpace_def (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    levelSetTangentSpace v x = (Submodule.span ℝ {gradient v x})ᗮ := by rfl

theorem levelSetSecondFundForm_def (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    levelSetSecondFundForm v x z = fderiv ℝ (fderiv ℝ v) x z z / ‖gradient v x‖ := by rfl

theorem levelSetMeanCurvature_def (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    levelSetMeanCurvature v x = ∑ i, levelSetSecondFundForm v x
      (stdOrthonormalBasis ℝ (levelSetTangentSpace v x) i : EuclideanSpace ℝ (Fin n)) := by rfl

theorem norm_levelSetUnitNormal {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : gradient v x ≠ 0) :
    ‖levelSetUnitNormal v x‖ = 1 := by
  have hpos : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hgrad
  rw [levelSetUnitNormal_def, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

theorem inner_levelSetUnitNormal_gradient (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪levelSetUnitNormal v x, gradient v x⟫_ℝ = -‖gradient v x‖ := by
  by_cases hgrad : gradient v x = 0
  · simp [levelSetUnitNormal_def, hgrad]
  · have hpos : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hgrad
    rw [levelSetUnitNormal_def, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; field_simp [hpos.ne']

@[simp, grind =]
theorem mem_levelSetTangentSpace_iff (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    z ∈ levelSetTangentSpace v x ↔ ⟪gradient v x, z⟫_ℝ = 0 := by
  rw [levelSetTangentSpace_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem mem_levelSetTangentSpace_iff_fderiv (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    z ∈ levelSetTangentSpace v x ↔ fderiv ℝ v x z = 0 := by
  rw [mem_levelSetTangentSpace_iff, inner_gradient_left]

theorem mem_levelSetTangentSpace_iff_inner_unitNormal (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    z ∈ levelSetTangentSpace v x ↔ ⟪levelSetUnitNormal v x, z⟫_ℝ = 0 := by
  rw [mem_levelSetTangentSpace_iff, levelSetUnitNormal_def, inner_neg_left, inner_smul_left]
  simp only [conj_trivial, neg_eq_zero, mul_eq_zero, inv_eq_zero, norm_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.elim (fun hg ↦ by simp [hg]) id⟩

@[simp]
theorem levelSetSecondFundForm_zero (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : levelSetSecondFundForm v x 0 = 0 := by
  simp [levelSetSecondFundForm_def]

theorem levelSetSecondFundForm_smul (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    levelSetSecondFundForm v x (c • z) = c ^ 2 * levelSetSecondFundForm v x z := by
  simp only [levelSetSecondFundForm_def, map_smul, smul_apply, smul_eq_mul]; ring

/-- Along any `C²` curve `γ` lying on the level set `{v = v x}` with `γ 0 = x` and `γ'(0) = z`,
the second fundamental form equals `⟪levelSetUnitNormal v x, γ''(0)⟫`. -/
theorem levelSetSecondFundForm_eq_inner_unitNormal_iteratedDeriv_two
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {x z : EuclideanSpace ℝ (Fin n)} (hv : ContDiffAt ℝ 2 v x) (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = x) (hγ' : deriv γ 0 = z) (hconst : ∀ᶠ s in 𝓝 (0 : ℝ), v (γ s) = v x)
    (hgrad : gradient v x ≠ 0) :
    levelSetSecondFundForm v x z = ⟪levelSetUnitNormal v x, iteratedDeriv 2 γ 0⟫_ℝ := by
  have hcomp := iteratedDeriv_two_comp (f := v) (γ := γ) (t := 0) (by rwa [hγ0]) hγ
  have hzero : iteratedDeriv 2 (v ∘ γ) 0 = 0 := by
    rw [(show (v ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ v x from hconst).iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  rw [hzero, hγ0, hγ', ← inner_gradient_left] at hcomp
  have hpos : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hgrad
  rw [levelSetSecondFundForm_def, levelSetUnitNormal_def, inner_neg_left, inner_smul_left]
  simp only [conj_trivial]
  have hneg : fderiv ℝ (fderiv ℝ v) x z z = -⟪gradient v x, iteratedDeriv 2 γ 0⟫_ℝ := by linarith
  rw [hneg]; field_simp [hpos.ne']

private def levelSetOrthonormalBasis {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : gradient v x ≠ 0)
    (b : OrthonormalBasis ι ℝ (levelSetTangentSpace v x)) :
    OrthonormalBasis (ι ⊕ Unit) ℝ (EuclideanSpace ℝ (Fin n)) := by
  classical
  refine OrthonormalBasis.mkOfOrthogonalEqBot
    (v := Sum.elim (fun i ↦ (b i : EuclideanSpace ℝ (Fin n))) (fun _ ↦ levelSetUnitNormal v x))
    ?_ ?_
  · rw [orthonormal_iff_ite]; rintro (i | _) (j | _)
    · simpa using orthonormal_iff_ite.mp b.orthonormal i j
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact (mem_levelSetTangentSpace_iff_inner_unitNormal v x (b i)).mp (b i).2
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact (mem_levelSetTangentSpace_iff_inner_unitNormal v x (b j)).mp (b j).2
    · simp [norm_levelSetUnitNormal hgrad]
  · rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_orthogonal] at hw
    have hw_tan : w ∈ levelSetTangentSpace v x :=
      (mem_levelSetTangentSpace_iff_inner_unitNormal v x w).mpr
        (hw _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
    have hw_zero : (⟨w, hw_tan⟩ : levelSetTangentSpace v x) = 0 := by
      rw [← b.sum_repr ⟨w, hw_tan⟩]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi : ⟪b i, (⟨w, hw_tan⟩ : levelSetTangentSpace v x)⟫_ℝ = 0 :=
        hw (b i : EuclideanSpace ℝ (Fin n)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      simp [OrthonormalBasis.repr_apply_apply, hbi]
    exact congrArg Subtype.val hw_zero

private theorem laplacian_eq_normal_add_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : gradient v x ≠ 0)
    (b : OrthonormalBasis ι ℝ (levelSetTangentSpace v x)) :
    Δ v x =
      fderiv ℝ (fderiv ℝ v) x (gradient v x) (gradient v x) / ‖gradient v x‖ ^ 2 +
        (∑ i, levelSetSecondFundForm v x (b i : EuclideanSpace ℝ (Fin n))) * ‖gradient v x‖ := by
  let B := levelSetOrthonormalBasis hgrad b
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v B) x, Fintype.sum_sum_type]
  have hunit : (∑ a₂ : Unit, iteratedFDeriv ℝ 2 v x ![B (Sum.inr a₂), B (Sum.inr a₂)]) =
      iteratedFDeriv ℝ 2 v x ![B (Sum.inr ()), B (Sum.inr ())] := by simp
  have hB_inl : ∀ i, B (Sum.inl i) = (b i : EuclideanSpace ℝ (Fin n)) := fun i ↦ by
    simp [B, levelSetOrthonormalBasis, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  have hB_inr : B (Sum.inr ()) = levelSetUnitNormal v x := by
    simp [B, levelSetOrthonormalBasis, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  have hpos : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hgrad
  have htan : (∑ i, iteratedFDeriv ℝ 2 v x ![B (Sum.inl i), B (Sum.inl i)]) =
      (∑ i, levelSetSecondFundForm v x (b i : EuclideanSpace ℝ (Fin n))) * ‖gradient v x‖ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, hB_inl, levelSetSecondFundForm_def, div_mul_cancel₀ _ hpos.ne']
    rfl
  have hnorm : iteratedFDeriv ℝ 2 v x ![B (Sum.inr ()), B (Sum.inr ())] =
      fderiv ℝ (fderiv ℝ v) x (gradient v x) (gradient v x) / ‖gradient v x‖ ^ 2 := by
    rw [iteratedFDeriv_two_apply, hB_inr, levelSetUnitNormal_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
  rw [hunit, htan, hnorm, add_comm]

/-- The level-set mean curvature equals the trace of the second fundamental form in any
orthonormal basis of the tangent space. -/
theorem levelSetMeanCurvature_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis ι ℝ (levelSetTangentSpace v x)) :
    levelSetMeanCurvature v x =
      ∑ i, levelSetSecondFundForm v x (b i : EuclideanSpace ℝ (Fin n)) := by
  by_cases hgrad : gradient v x = 0
  · simp [levelSetMeanCurvature_def, levelSetSecondFundForm_def, hgrad]
  · have hpos : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hgrad
    have h1 := laplacian_eq_normal_add_sum_orthonormalBasis hgrad
      (stdOrthonormalBasis ℝ (levelSetTangentSpace v x))
    have h2 := laplacian_eq_normal_add_sum_orthonormalBasis hgrad b
    rw [← levelSetMeanCurvature_def] at h1
    exact mul_right_cancel₀ hpos.ne' (by linarith)

/-- **Laplacian decomposition on level sets** (`\eqref{curvmedlap}`). At any regular point
`gradient v x ≠ 0`, `Δ v x = D²v(x)(∇v, ∇v) / ‖∇v‖² + H_x(v) ‖∇v‖`. -/
theorem laplacian_eq_normal_hessian_add_levelSetMeanCurvature
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : gradient v x ≠ 0) :
    Δ v x =
      fderiv ℝ (fderiv ℝ v) x (gradient v x) (gradient v x) / ‖gradient v x‖ ^ 2 +
        levelSetMeanCurvature v x * ‖gradient v x‖ :=
  laplacian_eq_normal_add_sum_orthonormalBasis hgrad
    (stdOrthonormalBasis ℝ (levelSetTangentSpace v x))

/-- In dimension `n ≥ 2`, if the second fundamental form is positive definite at a regular point
`x`, then the level-set mean curvature at `x` is strictly positive. -/
theorem levelSetMeanCurvature_pos_of_posDef_secondFundForm (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : gradient v x ≠ 0)
    (hpos : ∀ z ∈ levelSetTangentSpace v x, z ≠ 0 → 0 < levelSetSecondFundForm v x z) :
    0 < levelSetMeanCurvature v x := by
  rw [levelSetMeanCurvature_def]
  have hdim : Module.finrank ℝ (levelSetTangentSpace v x) + 1 = n := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {gradient v x})
    rw [finrank_span_singleton hgrad, finrank_euclideanSpace_fin] at h
    rw [levelSetTangentSpace_def]; omega
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set e := stdOrthonormalBasis ℝ (levelSetTangentSpace v x) i
  have he_ne : (e : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0
    have hnorm := (stdOrthonormalBasis ℝ (levelSetTangentSpace v x)).orthonormal.norm_eq_one i
    change ‖(e : EuclideanSpace ℝ (Fin n))‖ = 1 at hnorm
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact hpos e e.2 he_ne

/-! #### Negation and monotone scalar reparametrization (Remark `\label{rem_curvature}`) -/

private theorem levelSetMeanCurvature_scale_of_eq {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (htan : levelSetTangentSpace v₁ x = levelSetTangentSpace v₂ x)
    (hff : ∀ z ∈ levelSetTangentSpace v₂ x,
      levelSetSecondFundForm v₁ x z = s * levelSetSecondFundForm v₂ x z) :
    levelSetMeanCurvature v₁ x = s * levelSetMeanCurvature v₂ x := by
  let b := (stdOrthonormalBasis ℝ (levelSetTangentSpace v₂ x)).map
    (LinearIsometryEquiv.ofEq _ _ htan).symm
  rw [levelSetMeanCurvature_eq_sum_orthonormalBasis v₁ x b, levelSetMeanCurvature_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hff _ (stdOrthonormalBasis ℝ _ i).2

@[simp]
theorem levelSetUnitNormal_neg (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    levelSetUnitNormal (-v) x = -levelSetUnitNormal v x := by simp [levelSetUnitNormal_def]

@[simp]
theorem levelSetTangentSpace_neg (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    levelSetTangentSpace (-v) x = levelSetTangentSpace v x := by
  ext z; simp [mem_levelSetTangentSpace_iff]

@[simp]
theorem levelSetSecondFundForm_neg (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    levelSetSecondFundForm (-v) x z = -levelSetSecondFundForm v x z := by
  simp [levelSetSecondFundForm_def, fderiv_fderiv_neg_apply, neg_div]

@[simp]
theorem levelSetMeanCurvature_neg (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    levelSetMeanCurvature (-v) x = -levelSetMeanCurvature v x := by
  simpa using levelSetMeanCurvature_scale_of_eq (s := -1) (levelSetTangentSpace_neg v x)
    (fun z _ ↦ by simp)

private theorem gradient_scalar_comp {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) :
    gradient (φ ∘ u) x = deriv φ (u x) • gradient u x := by
  apply ext_inner_right ℝ; intro y
  rw [inner_gradient_left, inner_smul_left, inner_gradient_left,
    (hφ.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt).fderiv]
  simp

theorem levelSetTangentSpace_comp_of_deriv_ne_zero {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) (hφ' : deriv φ (u x) ≠ 0) :
    levelSetTangentSpace (φ ∘ u) x = levelSetTangentSpace u x := by
  ext z; simp [mem_levelSetTangentSpace_iff, gradient_scalar_comp hφ hu, inner_smul_left, hφ']

theorem levelSetUnitNormal_comp_of_deriv_neg {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) (hφ' : deriv φ (u x) < 0) :
    levelSetUnitNormal (φ ∘ u) x = -levelSetUnitNormal u x := by
  rw [levelSetUnitNormal_def, levelSetUnitNormal_def, gradient_scalar_comp hφ hu, norm_smul,
    Real.norm_eq_abs, abs_of_neg hφ', smul_smul, neg_neg]
  have hcoef : (-deriv φ (u x) * ‖gradient u x‖)⁻¹ * deriv φ (u x) = -‖gradient u x‖⁻¹ := by
    rw [mul_inv, inv_neg]; field_simp [hφ'.ne]
  rw [hcoef, neg_smul, neg_neg]

theorem levelSetUnitNormal_comp_of_deriv_pos {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) (hφ' : 0 < deriv φ (u x)) :
    levelSetUnitNormal (φ ∘ u) x = levelSetUnitNormal u x := by
  rw [levelSetUnitNormal_def, levelSetUnitNormal_def, gradient_scalar_comp hφ hu, norm_smul,
    Real.norm_eq_abs, abs_of_pos hφ', smul_smul]
  have hcoef : (deriv φ (u x) * ‖gradient u x‖)⁻¹ * deriv φ (u x) = ‖gradient u x‖⁻¹ := by
    rw [mul_inv]; field_simp [hφ'.ne']
  rw [hcoef]

/-- Composing with a `C²` function having negative derivative reverses the sign of the level-set
second fundamental form on tangent vectors. -/
theorem levelSetSecondFundForm_comp_of_deriv_neg {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x z : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hφ' : deriv φ (u x) < 0) (hz : z ∈ levelSetTangentSpace u x) :
    levelSetSecondFundForm (φ ∘ u) x z = -levelSetSecondFundForm u x z := by
  have hdz : fderiv ℝ u x z = 0 := (mem_levelSetTangentSpace_iff_fderiv u x z).mp hz
  rw [levelSetSecondFundForm_def, levelSetSecondFundForm_def,
    fderiv_fderiv_scalar_comp_apply hφ hu z z, hdz, zero_mul, zero_smul, zero_add, smul_eq_mul,
    gradient_scalar_comp (hφ.differentiableAt (by simp)) (hu.differentiableAt (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_neg hφ']
  field_simp [hφ'.ne]

/-- Composing with a `C²` function having positive derivative preserves the level-set second
fundamental form on tangent vectors. -/
theorem levelSetSecondFundForm_comp_of_deriv_pos {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x z : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hφ' : 0 < deriv φ (u x)) (hz : z ∈ levelSetTangentSpace u x) :
    levelSetSecondFundForm (φ ∘ u) x z = levelSetSecondFundForm u x z := by
  have hdz : fderiv ℝ u x z = 0 := (mem_levelSetTangentSpace_iff_fderiv u x z).mp hz
  rw [levelSetSecondFundForm_def, levelSetSecondFundForm_def,
    fderiv_fderiv_scalar_comp_apply hφ hu z z, hdz, zero_mul, zero_smul, zero_add, smul_eq_mul,
    gradient_scalar_comp (hφ.differentiableAt (by simp)) (hu.differentiableAt (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos hφ']
  field_simp [hφ'.ne']

/-- Composing with a `C²` function having negative derivative reverses the sign of the level-set
mean curvature. -/
theorem levelSetMeanCurvature_comp_of_deriv_neg {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hφ' : deriv φ (u x) < 0) :
    levelSetMeanCurvature (φ ∘ u) x = -levelSetMeanCurvature u x := by
  simpa using levelSetMeanCurvature_scale_of_eq (s := -1)
    (levelSetTangentSpace_comp_of_deriv_ne_zero (hφ.differentiableAt (by simp))
      (hu.differentiableAt (by simp)) hφ'.ne)
    (fun z hz ↦ by simp [levelSetSecondFundForm_comp_of_deriv_neg hφ hu hφ' hz])

/-- Composing with a `C²` function having positive derivative preserves the level-set mean
curvature. -/
theorem levelSetMeanCurvature_comp_of_deriv_pos {φ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hφ' : 0 < deriv φ (u x)) :
    levelSetMeanCurvature (φ ∘ u) x = levelSetMeanCurvature u x := by
  simpa using levelSetMeanCurvature_scale_of_eq (s := 1)
    (levelSetTangentSpace_comp_of_deriv_ne_zero (hφ.differentiableAt (by simp))
      (hu.differentiableAt (by simp)) hφ'.ne')
    (fun z hz ↦ by simp [levelSetSecondFundForm_comp_of_deriv_pos hφ hu hφ' hz])

end LevelSetGeometry

/-! ### 3. Laplacian transformation formulas (`\eqref{deltaw}`) -/

section TransformationFormula

variable {n : ℕ}

/-- **Semilinear Laplacian chain rule.** If `-Δ u x = f (u x)` and both `u` and `φ` are `C²`,
then `Δ (φ ∘ u) x = φ''(u x) ‖∇u(x)‖² - φ'(u x) f(u x)`. -/
theorem laplacian_comp_eq {φ f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hpde : -Δ u x = f (u x)) :
    Δ (φ ∘ u) x = deriv (deriv φ) (u x) * ‖gradient u x‖ ^ 2 - deriv φ (u x) * f (u x) := by
  rw [hφ.laplacian_comp hu, ← hpde]; ring

/-- **Inverse Laplacian transformation formula** (`\eqref{deltaw}`). If `ψ ∘ w` agrees with `u`
near `x`, `-Δ u x = f (u x)`, `ψ` and `w` are `C²` at `w x` and `x`, and `ψ'(w x) ≠ 0`, then
`Δ w x = -(ψ''(w x) ‖∇w(x)‖² + f (ψ (w x))) / ψ'(w x)`. -/
theorem laplacian_comp_inv_eq {ψ f : ℝ → ℝ} {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ (w x)) (hw : ContDiffAt ℝ 2 w x)
    (hψ' : deriv ψ (w x) ≠ 0) (hinv : ψ ∘ w =ᶠ[𝓝 x] u) (hpde : -Δ u x = f (u x)) :
    Δ w x = -(deriv (deriv ψ) (w x) * ‖gradient w x‖ ^ 2 + f (ψ (w x))) / deriv ψ (w x) := by
  have hcomp := hψ.laplacian_comp hw
  rw [(laplacian_congr_nhds hinv).eq_of_nhds] at hcomp
  rw [show u x = ψ (w x) from hinv.self_of_nhds.symm] at hpde
  field_simp [hψ']; linarith

end TransformationFormula

/-! ### 4. Strictly convex level-set point (Lemma `\label{lem_bas_fund_form}`) -/

section LevelSetPosDef

variable {n : ℕ}

private theorem exists_contDiffAt_curve_levelSet {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ z : EuclideanSpace ℝ (Fin n)} (hv : ContDiffAt ℝ 2 v x₀)
    (hgrad : gradient v x₀ ≠ 0) (hz : z ∈ levelSetTangentSpace v x₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ 2 γ 0 ∧ γ 0 = x₀ ∧ deriv γ 0 = z ∧
        ∀ᶠ s in 𝓝 (0 : ℝ), v (γ s) = v x₀ := by
  set g := gradient v x₀
  have hg2 : ‖g‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hgrad)).ne'
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ x₀ + p.1 • z + p.2 • g
  let G : ℝ × ℝ → ℝ := v ∘ Φ
  have hΦ0 : Φ (0, 0) = x₀ := by simp [Φ]
  have hΦ_cd : ContDiff ℝ 2 Φ :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  have hG_cd : ContDiffAt ℝ 2 G (0, 0) :=
    (hΦ0.symm ▸ hv).comp (0, 0) hΦ_cd.contDiffAt
  have hΦ_deriv : HasFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight z +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight g) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ x₀ + p.1 • z)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight z) (0, 0) := by
      convert (hasFDerivAt_const x₀ ((0 : ℝ), (0 : ℝ))).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const z) using 1
      simp
    exact h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const g)
  have hG_fderiv : fderiv ℝ G (0, 0) =
      (fderiv ℝ v x₀).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight z +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight g) := by
    have hvf : HasFDerivAt v (fderiv ℝ v x₀) (Φ (0, 0)) := by
      rw [hΦ0]
      exact (hv.differentiableAt (by simp)).hasFDerivAt
    exact (hvf.comp (0, 0) hΦ_deriv).fderiv
  let e_scale : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (‖g‖ ^ 2) hg2)
  have hpart2 : (e_scale : ℝ →L[ℝ] ℝ) = fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    change (Units.mk0 (‖g‖ ^ 2) hg2 : ℝˣ) • t = (fderiv ℝ G (0, 0)) (0, t)
    rw [hG_fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_smul, zero_add,
      Units.smul_def, Units.val_mk0, smul_eq_mul, map_smul, ← inner_gradient_left,
      real_inner_self_eq_norm_sq, g]
    ring
  have hinv : (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨e_scale, hpart2⟩
  let τ : ℝ → ℝ := hG_cd.implicitFunction (by norm_num) hinv
  have hτ_cd : ContDiffAt ℝ 2 τ 0 := hG_cd.contDiffAt_implicitFunction (by norm_num) hinv
  have hτ0 : τ 0 = 0 := hG_cd.implicitFunction_apply_self (by norm_num) hinv
  have hτ_eq : ∀ᶠ s in 𝓝 (0 : ℝ), G (s, τ s) = G (0, 0) :=
    hG_cd.eventually_apply_implicitFunction (by norm_num) hinv
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₀ + s • z + τ s • g
  have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add (hτ_cd.smul contDiffAt_const)
  have hγ0 : γ 0 = x₀ := by simp [γ, hτ0]
  have hγ_eq : ∀ᶠ s in 𝓝 (0 : ℝ), v (γ s) = v x₀ :=
    hτ_eq.mono fun s hs ↦ by simpa [G, Φ, γ] using hs
  have hγ_hd : HasDerivAt γ (z + deriv τ 0 • g) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x₀
    exact h1.add ((hτ_cd.differentiableAt (by simp)).hasDerivAt.smul_const g)
  have hτ'0 : deriv τ 0 = 0 := by
    have hcomp_d : HasDerivAt (v ∘ γ) (fderiv ℝ v x₀ (z + deriv τ 0 • g)) 0 :=
      (hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_hd hγ0.symm
    have hzero : deriv (v ∘ γ) 0 = 0 := by
      rw [(show (v ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ v x₀ from hγ_eq).deriv_eq, deriv_const]
    have hval : fderiv ℝ v x₀ (z + deriv τ 0 • g) = 0 := hcomp_d.deriv.symm.trans hzero
    rw [map_add, map_smul, (mem_levelSetTangentSpace_iff_fderiv v x₀ z).mp hz, zero_add,
      smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq] at hval
    exact (mul_eq_zero.mp hval).resolve_right hg2
  exact ⟨γ, hγ_cd, hγ0, by rw [hγ_hd.deriv, hτ'0, zero_smul, add_zero], hγ_eq⟩

/-- **Existence of a strictly convex level-set point** (Lemma `\label{lem_bas_fund_form}`).
Let `n ≥ 2`, `A ⊆ ℝⁿ` open, `v ∈ C²(A)`, `t = v x_init` with `x_init ∈ A`. If `∇v ≠ 0` along
`{x ∈ A | v x = t}` and the sublevel set `{x ∈ A | v x ≤ t}` is compact, then there exists
`x₀ ∈ A` with `v x₀ = t` at which the second fundamental form of `{v = t}` is positive definite. -/
theorem exists_posDef_levelSetSecondFundForm (hn : 2 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsOpen A)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 2 v A)
    {t : ℝ} {x_init : EuclideanSpace ℝ (Fin n)} (hx_init : x_init ∈ A) (hvx_init : v x_init = t)
    (hgrad_ne : ∀ x ∈ A, v x = t → gradient v x ≠ 0)
    (hK : IsCompact {x ∈ A | v x ≤ t}) :
    ∃ x₀ ∈ A, v x₀ = t ∧
      ∀ z ∈ levelSetTangentSpace v x₀, z ≠ 0 → 0 < levelSetSecondFundForm v x₀ z := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ A | v x ≤ t}
  -- Choose `p ∉ K` so that the maximum distance `R` from `p` on `K` is strictly positive.
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let p : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hp_not_K : p ∉ K := fun hpK ↦ by
    have hle : ‖p‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC hpK
    have hnorm : ‖p‖ = max C 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max C 0 + 1)]
    linarith [le_max_left C 0]
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn ⟨x_init, hx_init, hvx_init.le⟩
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  have hx₀A : x₀ ∈ A := hx₀K.1
  set R := ‖x₀ - p‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp_not_K (h ▸ hx₀K))
  -- `x₀` must lie on `{v = t}` since `A` is open.
  have hvx₀ : v x₀ = t := by
    by_contra hne
    have hlt : v x₀ < t := lt_of_le_of_ne hx₀K.2 hne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <|
      Filter.inter_mem (hA.mem_nhds hx₀A)
        ((hv.contDiffAt (hA.mem_nhds hx₀A)).continuousAt.eventually (gt_mem_nhds hlt))
    let y := x₀ + (ε / 2) • (R⁻¹ • (x₀ - p))
    have hy_ball : y ∈ ball x₀ ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (inv_pos.mpr hR_pos),
        inv_mul_cancel₀ hR_pos.ne', mul_one]
      linarith
    have hy_norm : ‖y - p‖ = (1 + ε / (2 * R)) * R := by
      have hsub : y - p = (1 + ε / (2 * R)) • (x₀ - p) := by
        have : (ε / 2) * R⁻¹ = ε / (2 * R) := by ring
        simp only [y, add_sub_right_comm, smul_smul, this]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : ‖y - p‖ ^ 2 ≤ R ^ 2 := hx₀max ⟨(hball hy_ball).1, (hball hy_ball).2.le⟩
    have hgt : R < ‖y - p‖ := by rw [hy_norm]; nlinarith [div_pos hε (by positivity : 0 < 2 * R)]
    nlinarith
  have hgrad : gradient v x₀ ≠ 0 := hgrad_ne x₀ hx₀A hvx₀
  have hvAt : ContDiffAt ℝ 2 v x₀ := hv.contDiffAt (hA.mem_nhds hx₀A)
  -- Any `C²` level-set curve through `x₀` stays in `K` near `0`, so `‖γ s - p‖²` peaks at `0`.
  have hcurve_max : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin n)}, ContDiffAt ℝ 2 γ 0 → γ 0 = x₀ →
      (∀ᶠ s in 𝓝 (0 : ℝ), v (γ s) = v x₀) → IsLocalMax (fun s ↦ ‖γ s - p‖ ^ 2) 0 := by
    intro γ hγ_cd hγ0 hγ_v
    have hγA : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ A :=
      hγ_cd.continuousAt.eventually (hA.mem_nhds (hγ0.symm ▸ hx₀A))
    filter_upwards [hγA, hγ_v] with s hsA hsv
    simpa [hγ0] using hx₀max ⟨hsA, (hsv.trans hvx₀).le⟩
  -- `x₀ - p` is orthogonal to every tangent vector, hence parallel to `gradient v x₀`.
  have hmem_span : x₀ - p ∈ Submodule.span ℝ {gradient v x₀} := by
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {gradient v x₀}),
      ← levelSetTangentSpace_def, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨γ, hγ_cd, hγ0, hγ', hγ_v⟩ := exists_contDiffAt_curve_levelSet hvAt hgrad hz
    have hsub : HasDerivAt (fun s ↦ γ s - p) z 0 := by
      simpa [hγ'] using ((hγ_cd.differentiableAt (by simp)).hasDerivAt).sub_const p
    have hd_norm : HasDerivAt (fun s ↦ ‖γ s - p‖ ^ 2) (2 * ⟪x₀ - p, z⟫_ℝ) 0 := by
      simpa [hγ0, real_inner_comm] using hsub.norm_sq
    have h0 := (hcurve_max hγ_cd hγ0 hγ_v).deriv_eq_zero
    rw [hd_norm.deriv, real_inner_comm] at h0; linarith
  obtain ⟨μ, hμ_eq⟩ := Submodule.mem_span_singleton.mp hmem_span
  -- Outward ray probe gives `μ > 0`.
  have hμ_pos : 0 < μ := by
    have hμ_ne : μ ≠ 0 := fun h0 ↦
      hR_pos.ne (by rw [h0, zero_smul] at hμ_eq; simp [R, ← hμ_eq])
    have hray_ge : IsLocalMinOn (fun s : ℝ ↦ v (x₀ + s • (x₀ - p))) (Ici 0) 0 := by
      have hA_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), x₀ + s • (x₀ - p) ∈ A :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hA.mem_nhds hx₀A)
      filter_upwards [nhdsWithin_le_nhds hA_nhds,
        (self_mem_nhdsWithin : Ici (0 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] 0)] with s hsA hs0
      simp only [zero_smul, add_zero]
      rcases (mem_Ici.mp hs0).eq_or_lt with rfl | hs_pos
      · simp
      · by_contra hlt
        push Not at hlt
        have hsub : x₀ + s • (x₀ - p) - p = (1 + s) • (x₀ - p) := by module
        have hnorm : ‖x₀ + s • (x₀ - p) - p‖ = (1 + s) * R := by
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hle : ‖x₀ + s • (x₀ - p) - p‖ ^ 2 ≤ R ^ 2 := hx₀max ⟨hsA, hlt.le.trans hvx₀.le⟩
        have hgt : R < (1 + s) * R := lt_mul_of_one_lt_left hR_pos (by linarith)
        nlinarith [hnorm]
    have hray_d : HasDerivAt (fun s : ℝ ↦ v (x₀ + s • (x₀ - p)))
        (⟪gradient v x₀, x₀ - p⟫_ℝ) 0 := by
      have hl : HasDerivAt (fun s : ℝ ↦ x₀ + s • (x₀ - p)) (x₀ - p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x₀ - p)).const_add x₀
      have h := (hvAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      rwa [← inner_gradient_left] at h
    have hge0 := hray_ge.hasDerivWithinAt_Ici_nonneg hray_d.hasDerivWithinAt
    rw [← hμ_eq, inner_smul_right, real_inner_self_eq_norm_sq] at hge0
    exact lt_of_le_of_ne
      (nonneg_of_mul_nonneg_left hge0 (sq_pos_of_pos (norm_pos_iff.mpr hgrad))) hμ_ne.symm
  -- Second derivative of `‖γ s - p‖²` at `0` yields `II_{x₀}(v)(z) ≥ ‖z‖² / R > 0`.
  refine ⟨x₀, hx₀A, hvx₀, fun z hz hz0 ↦ ?_⟩
  obtain ⟨γ, hγ_cd, hγ0, hγ', hγ_v⟩ := exists_contDiffAt_curve_levelSet hvAt hgrad hz
  have hψ_d2_le : deriv (deriv fun s ↦ ‖γ s - p‖ ^ 2) 0 ≤ 0 :=
    deriv_deriv_nonpos_of_isLocalMax ((hγ_cd.sub contDiffAt_const).norm_sq ℝ).continuousAt
      (hcurve_max hγ_cd hγ0 hγ_v)
  have hψ_d2 : deriv (deriv fun s ↦ ‖γ s - p‖ ^ 2) 0 =
      2 * ‖z‖ ^ 2 + 2 * ⟪x₀ - p, iteratedDeriv 2 γ 0⟫_ℝ := by
    have h1 := iteratedDeriv_two_comp (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖ ^ 2)
      (γ := γ) (t := 0) ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ) hγ_cd
    rw [iteratedDeriv_succ, iteratedDeriv_one, Function.comp_def, hγ0, hγ',
      fderiv_fderiv_norm_sq_sub_apply, fderiv_norm_sq_sub, real_inner_self_eq_norm_sq] at h1
    simpa [smul_apply, innerSL_apply_apply, inner_sub_left] using h1
  have hcurve_ff := levelSetSecondFundForm_eq_inner_unitNormal_iteratedDeriv_two hvAt hγ_cd
    hγ0 hγ' hγ_v hgrad
  have hgn_pos : 0 < ‖gradient v x₀‖ := norm_pos_iff.mpr hgrad
  have hinner_rel : ⟪x₀ - p, iteratedDeriv 2 γ 0⟫_ℝ =
      -μ * ‖gradient v x₀‖ * levelSetSecondFundForm v x₀ z := by
    rw [← hμ_eq, inner_smul_left, hcurve_ff, levelSetUnitNormal_def, inner_neg_left,
      inner_smul_left]
    simp only [conj_trivial]; field_simp [hgn_pos.ne']
  rw [hψ_d2, hinner_rel] at hψ_d2_le
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  exact pos_of_mul_pos_right
    (by linarith : 0 < (μ * ‖gradient v x₀‖) * levelSetSecondFundForm v x₀ z)
    (mul_pos hμ_pos hgn_pos).le

end LevelSetPosDef

/-! ### 5. Non-vanishing reaction at maximum (Lemma `\label{lem_nonzero_max}`) -/

section ReactionMax

variable {n : ℕ}

/-- **Non-vanishing reaction at an interior maximum** (Lemma `\label{lem_nonzero_max}`).
Let `n ≥ 1`, `Ω ⊆ ℝⁿ` open, bounded, and nonempty, `f` locally Lipschitz on `(0, ∞)`, and
`u ∈ C²(Ω) ∩ C⁰(closure Ω)` satisfy `-Δ u = f ∘ u` and `u > 0` in `Ω`, with `u = 0` on
`frontier Ω`. Then `u` attains a maximum in `Ω`, and `f (u x₀) ≠ 0` at every maximizer `x₀ ∈ Ω`. -/
theorem reaction_max_ne_zero (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {f : ℝ → ℝ} (hf : LocallyLipschitzOn (Set.Ioi (0 : ℝ)) f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hpde : ∀ x ∈ Ω, -Δ u x = f (u x))
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hu_bdry : ∀ x ∈ frontier Ω, u x = 0) :
    (∃ x₀ ∈ Ω, IsMaxOn u Ω x₀) ∧ ∀ x₀ ∈ Ω, IsMaxOn u Ω x₀ → f (u x₀) ≠ 0 := by
  constructor
  · obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
      hΩ_bdd.isCompact_closure.exists_isMaxOn (hΩ_ne.mono subset_closure) hu_cont
    have hx₀_Ω : x₀ ∈ Ω := by
      by_contra hnot
      have hx₀_fr : x₀ ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx₀_cl, hnot⟩
      obtain ⟨x₁, hx₁⟩ := hΩ_ne
      have h1 : 0 < u x₁ := hu_pos x₁ hx₁
      have h2 : u x₁ ≤ u x₀ := hx₀_max (subset_closure hx₁)
      have h3 : u x₀ = 0 := hu_bdry x₀ hx₀_fr
      linarith
    exact ⟨x₀, hx₀_Ω, fun x hx ↦ hx₀_max (subset_closure hx)⟩
  · intro x₀ hx₀ hx₀_max hf0
    let Ω' := connectedComponentIn Ω x₀
    have hΩ'_open : IsOpen Ω' := hΩ_open.connectedComponentIn
    have hΩ'_sub : Ω' ⊆ Ω := connectedComponentIn_subset Ω x₀
    have hΩ'_fr_sub : frontier Ω' ⊆ frontier Ω := by
      intro y hy
      rw [frontier, hΩ'_open.interior_eq] at hy
      rw [frontier, hΩ_open.interior_eq]
      refine ⟨closure_mono hΩ'_sub hy.1, fun hyΩ ↦ hy.2 ?_⟩
      have hcl : IsClosed {z : Ω | (z : EuclideanSpace ℝ (Fin n)) ∈ Ω'} := by
        have hEq : {z : Ω | (z : EuclideanSpace ℝ (Fin n)) ∈ Ω'} =
            connectedComponent (⟨x₀, hx₀⟩ : Ω) := by
          ext ⟨z, hz⟩; simp [Ω', connectedComponentIn_eq_image hx₀]
        rw [hEq]; exact isClosed_connectedComponent
      obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hcl
      have hyF : y ∈ F := hF_closed.closure_subset_iff.mpr
        (fun z hz ↦ show (⟨z, hΩ'_sub hz⟩ : Ω) ∈ Subtype.val ⁻¹' F by rwa [hF_eq]) hy.1
      have hmem : (⟨y, hyΩ⟩ : Ω) ∈ (Subtype.val ⁻¹' F : Set Ω) := hyF
      rwa [hF_eq] at hmem
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - u x₀
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if u x = u x₀ then 0 else (f (u x) - f (u x₀)) / (u x - u x₀)
    have hv_eq : EqOn v (const _ (v x₀)) Ω' := by
      refine eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
        (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := fun _ ↦ 0) (c := fun x ↦ max (-q x) 0)
        hΩ'_open (mem_connectedComponentIn hx₀) isPreconnected_connectedComponentIn
        (fun x hx ↦ (hu_cd.contDiffAt (hΩ_open.mem_nhds (hΩ'_sub hx))).sub contDiffAt_const)
        (fun _ _ ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ξ ↦ by
          rw [quadraticForm_one_eq_norm_sq, one_mul]⟩)
        (fun _ _ ↦ isBoundedUnder_const) (fun _ _ ↦ isBoundedUnder_const)
        (fun _ _ ↦ le_max_right _ _) ?_ ?_ (by simp [v])
        (fun x hx ↦ by simp only [v, sub_self, sub_nonpos]; exact hx₀_max (hΩ'_sub hx))
      · intro x hx
        have hu_cont_x : ContinuousAt u x :=
          (hu_cd.contDiffAt (hΩ_open.mem_nhds (hΩ'_sub hx))).continuousAt
        by_cases hux : u x = u x₀
        · obtain ⟨K, t, ht, hK⟩ := hf (hu_pos x₀ hx₀)
          have ht_nhds : t ∈ 𝓝 (u x₀) := by
            rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds (hu_pos x₀ hx₀))] at ht
          refine isBoundedUnder_of_eventually_le (a := (K : ℝ)) ?_
          filter_upwards [hu_cont_x.eventually (hux ▸ ht_nhds)] with z hz
          have hq_le : |q z| ≤ K := by
            by_cases huz : u z = u x₀
            · simp [q, huz]
            · simp only [q, huz, ↓reduceIte, abs_div]
              have hlip := hK.dist_le_mul (x := u z) (y := u x₀) hz (mem_of_mem_nhds ht_nhds)
              rw [Real.dist_eq, Real.dist_eq] at hlip
              exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr huz))).mpr hlip
          exact max_le (neg_le.mp ((neg_abs_le (q z)).trans' (neg_le_neg hq_le))) K.coe_nonneg
        · obtain ⟨K, t, ht, hK⟩ := hf (hu_pos x (hΩ'_sub hx))
          have ht_nhds : t ∈ 𝓝 (u x) := by
            rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds (hu_pos x (hΩ'_sub hx)))] at ht
          have hq_cont : ContinuousAt q x := by
            have hfun : q =ᶠ[𝓝 x] fun z ↦ (f (u z) - f (u x₀)) / (u z - u x₀) :=
              (hu_cont_x.eventually (isOpen_ne.mem_nhds hux)).mono fun z hz ↦ by simp [q, hz]
            exact ((((hK.continuousOn.continuousAt ht_nhds).comp hu_cont_x).sub
              continuousAt_const).div (hu_cont_x.sub continuousAt_const)
              (sub_ne_zero.mpr hux)).congr hfun.symm
          exact (hq_cont.neg.max continuousAt_const).isBoundedUnder_le
      · intro x hx
        have hΔv : Δ v x = Δ u x := by
          have h1 : fderiv ℝ v = fderiv ℝ u := funext fun _ ↦ fderiv_sub_const _
          simp only [laplacian_eq_traceL, h1]
        have hsum : ∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ v x 0 = Δ v x := by
          simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, map_zero, add_zero]
          rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v
            (EuclideanSpace.basisFun (Fin n) ℝ)) x]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [iteratedFDeriv_two_apply]; simp [EuclideanSpace.basisFun_apply]
        rw [hsum, hΔv]
        have hΔu : Δ u x = -f (u x) := by linarith [hpde x (hΩ'_sub hx)]
        have hqv : (-q x) * v x = Δ u x := by
          by_cases hux : u x = u x₀
          · simp [q, v, hux, hΔu, hf0]
          · simp only [q, v, hux, ↓reduceIte, hf0, sub_zero, neg_mul, hΔu]
            rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hux)]
        exact (mul_le_mul_of_nonpos_right (le_max_left (-q x) 0)
          (sub_nonpos.mpr (hx₀_max (hΩ'_sub hx)))).trans hqv.le
    obtain ⟨y, hy_fr⟩ := frontier_nonempty_of_isBounded_nonempty hn (hΩ_bdd.subset hΩ'_sub)
      ⟨x₀, mem_connectedComponentIn hx₀⟩
    have hcont_y : ContinuousWithinAt u Ω' y :=
      (hu_cont y (closure_mono hΩ'_sub hy_fr.1)).mono (hΩ'_sub.trans subset_closure)
    have hneBot : (𝓝[Ω'] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_fr.1
    have htend : Tendsto u (𝓝[Ω'] y) (𝓝 (u x₀)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzv := hv_eq hz
      simp only [v, const_apply, sub_self, sub_eq_zero] at hzv; exact hzv.symm
    have heq : u y = u x₀ := tendsto_nhds_unique hcont_y.tendsto htend
    have hy0 : u y = 0 := hu_bdry y (hΩ'_fr_sub hy_fr)
    linarith [hu_pos x₀ hx₀]

end ReactionMax

end PDE

end TauCeti
