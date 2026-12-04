/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PaperLib.Analysis.Sobolev.SpherePoincare
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Smooth Spherical Regularity, Radial Cutoffs, and $C^k$ / $C^{k,\alpha}$ Norms

On the unit sphere $S^d = \mathrm{sphere}(0 : \mathbb{R}^{d+1}, 1)$ and the open unit ball
$B = B(0, 1) \subset \mathbb{R}^{d+1}$, this module constructs:

1. **Smooth radial collar and compact ball bump cutoffs**:
   `PaperLib.SphereSobolev.radialCollarCutoff`, `PaperLib.SphereSobolev.outerBallCutoff`,
   `PaperLib.SphereSobolev.radialCollarLift`, and `PaperLib.SphereSobolev.ballBumpLift`.
2. **Spherical $C^k$ and $C^{k,\alpha}$ spaces and norms via radial extension**:
   `PaperLib.SphereSobolev.annulusOpen`, `PaperLib.SphereSobolev.annulusClosure`,
   `PaperLib.SphereSobolev.sphereRadExt`, `PaperLib.SphereSobolev.HasSphereCkReg`,
   `PaperLib.SphereSobolev.sphereCkNorm`, `PaperLib.SphereSobolev.HasSphereHolderReg`,
   `PaperLib.SphereSobolev.sphereHolderNorm`, together with algebra, tangential gradient,
   and Laplace--Beltrami regularity and norm bounds.

## References

* M. E. Taylor, *Partial Differential Equations III*, Springer, 2011.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser/Springer, 1983.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold

namespace PaperLib.SphereSobolev

/-! ### Section 1: Smooth Radial Collar and Compact Ball Bump Cutoffs -/

section Cutoffs

/-- Smooth radial collar cutoff on `ℝ` vanishing for `r ≤ 1 / 3` and equal to `1` for
`2 / 3 ≤ r`. -/
def radialCollarCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (3 * r - 1)

theorem radialCollarCutoff_def (r : ℝ) :
    radialCollarCutoff r = Real.smoothTransition (3 * r - 1) := by
  rw [radialCollarCutoff]

theorem contDiff_radialCollarCutoff : ContDiff ℝ ∞ radialCollarCutoff :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem radialCollarCutoff_nonneg (r : ℝ) : 0 ≤ radialCollarCutoff r :=
  Real.smoothTransition.nonneg _

theorem radialCollarCutoff_le_one (r : ℝ) : radialCollarCutoff r ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radialCollarCutoff_eq_zero {r : ℝ} (hr : r ≤ 1 / 3) : radialCollarCutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radialCollarCutoff_eq_one {r : ℝ} (hr : 2 / 3 ≤ r) : radialCollarCutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Smooth outer radial ball cutoff on `ℝ` equal to `1` for `r ≤ 3 / 2` and vanishing for
`2 ≤ r`. -/
def outerBallCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (2 * (2 - r))

theorem outerBallCutoff_def (r : ℝ) :
    outerBallCutoff r = Real.smoothTransition (2 * (2 - r)) := by
  rw [outerBallCutoff]

theorem contDiff_outerBallCutoff : ContDiff ℝ ∞ outerBallCutoff :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem outerBallCutoff_nonneg (r : ℝ) : 0 ≤ outerBallCutoff r :=
  Real.smoothTransition.nonneg _

theorem outerBallCutoff_le_one (r : ℝ) : outerBallCutoff r ≤ 1 :=
  Real.smoothTransition.le_one _

theorem outerBallCutoff_eq_one {r : ℝ} (hr : r ≤ 3 / 2) : outerBallCutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem outerBallCutoff_eq_zero {r : ℝ} (hr : 2 ≤ r) : outerBallCutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Smooth radial collar lift `x ↦ radialCollarCutoff ‖x‖` on `ℝ^{d+1}`. -/
def radialCollarLift (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  radialCollarCutoff ‖x‖

theorem radialCollarLift_def (d : ℕ) :
    radialCollarLift d = fun x ↦ radialCollarCutoff ‖x‖ := by
  ext x; rw [radialCollarLift]

@[simp]
theorem radialCollarLift_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCollarLift d x = radialCollarCutoff ‖x‖ := by
  rw [radialCollarLift]

theorem contDiff_radialCollarLift (d : ℕ) : ContDiff ℝ ∞ (radialCollarLift d) := by
  rw [radialCollarLift_def, contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ (1 / 3 : ℝ) with hx | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact radialCollarCutoff_eq_zero (mem_ball_zero_iff.mp hy).le
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    exact contDiff_radialCollarCutoff.contDiffAt.comp x (contDiffAt_norm ℝ hx0)

theorem radialCollarLift_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ radialCollarLift d x := by
  rw [radialCollarLift_apply]; exact radialCollarCutoff_nonneg _

theorem radialCollarLift_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCollarLift d x ≤ 1 := by
  rw [radialCollarLift_apply]; exact radialCollarCutoff_le_one _

private theorem contDiff_outerBallLift (d : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ outerBallCutoff ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ (3 / 2 : ℝ) with hx | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact outerBallCutoff_eq_one (mem_ball_zero_iff.mp hy).le
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    exact contDiff_outerBallCutoff.contDiffAt.comp x (contDiffAt_norm ℝ hx0)

/-- Smooth compactly supported annular ball bump `x ↦ radialCollarCutoff ‖x‖ * outerBallCutoff ‖x‖`
on `ℝ^{d+1}`. -/
def ballBumpLift (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  radialCollarCutoff ‖x‖ * outerBallCutoff ‖x‖

theorem ballBumpLift_def (d : ℕ) :
    ballBumpLift d = fun x ↦ radialCollarCutoff ‖x‖ * outerBallCutoff ‖x‖ := by
  ext x; rw [ballBumpLift]

@[simp]
theorem ballBumpLift_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ballBumpLift d x = radialCollarCutoff ‖x‖ * outerBallCutoff ‖x‖ := by
  rw [ballBumpLift]

theorem contDiff_ballBumpLift (d : ℕ) : ContDiff ℝ ∞ (ballBumpLift d) := by
  rw [ballBumpLift_def]
  exact (contDiff_radialCollarLift d).mul (contDiff_outerBallLift d)

theorem ballBumpLift_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ ballBumpLift d x := by
  rw [ballBumpLift_apply]; exact mul_nonneg (radialCollarCutoff_nonneg _) (outerBallCutoff_nonneg _)

theorem ballBumpLift_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ballBumpLift d x ≤ 1 := by
  rw [ballBumpLift_apply]
  exact (mul_le_mul (radialCollarCutoff_le_one _) (outerBallCutoff_le_one _)
    (outerBallCutoff_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem ballBumpLift_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx1 : 2 / 3 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 3 / 2) : ballBumpLift d x = 1 := by
  rw [ballBumpLift_apply, radialCollarCutoff_eq_one hx1, outerBallCutoff_eq_one hx2, one_mul]

theorem ballBumpLift_eq_zero_of_le {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ ≤ 1 / 3) : ballBumpLift d x = 0 := by
  rw [ballBumpLift_apply, radialCollarCutoff_eq_zero hx, zero_mul]

theorem ballBumpLift_eq_zero_of_ge {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : 2 ≤ ‖x‖) : ballBumpLift d x = 0 := by
  rw [ballBumpLift_apply, outerBallCutoff_eq_zero hx, mul_zero]

theorem ballBumpLift_eq_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ ≤ 1 / 3 ∨ 2 ≤ ‖x‖) : ballBumpLift d x = 0 :=
  hx.elim ballBumpLift_eq_zero_of_le ballBumpLift_eq_zero_of_ge

theorem tsupport_ballBumpLift_subset (d : ℕ) :
    tsupport (ballBumpLift d) ⊆
      {x : EuclideanSpace ℝ (Fin (d + 1)) | (1 / 3 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
  have hclosed : IsClosed
      {x : EuclideanSpace ℝ (Fin (d + 1)) | (1 / 3 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine closure_minimal (fun x hx ↦ ?_) hclosed
  by_contra hnot
  rcases not_and_or.mp hnot with hlt | hgt
  · exact hx (ballBumpLift_eq_zero_of_le (not_le.mp hlt).le)
  · exact hx (ballBumpLift_eq_zero_of_ge (not_le.mp hgt).le)

theorem hasCompactSupport_ballBumpLift (d : ℕ) : HasCompactSupport (ballBumpLift d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
  exact mem_closedBall_zero_iff.mpr (tsupport_ballBumpLift_subset d (subset_closure hx)).2

end Cutoffs

/-! ### Section 2: Spherical $C^k$ and $C^{k,\alpha}$ Spaces and Norms via Radial Extension -/

section SphereCkAndHolder

/-- Open annular collar `{x | 1 / 4 < ‖x‖ ∧ ‖x‖ < 3}` in `ℝ^{d+1}` containing `S^d`. -/
@[expose]
def annulusOpen (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3}

theorem annulusOpen_def (d : ℕ) :
    annulusOpen d = {x : EuclideanSpace ℝ (Fin (d + 1)) | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3} := rfl

@[simp]
theorem mem_annulusOpen_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ annulusOpen d ↔ (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 := Iff.rfl

theorem isOpen_annulusOpen (d : ℕ) : IsOpen (annulusOpen d) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem zero_notMem_annulusOpen (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉ annulusOpen d := by
  simp [annulusOpen]

theorem ne_zero_of_mem_annulusOpen {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ annulusOpen d) : x ≠ 0 :=
  norm_pos_iff.mp (by linarith [hx.1])

/-- Compact closed annular collar `{x | 1 / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}` in `ℝ^{d+1}` containing
`S^d` and the support of `ballBumpLift d`. -/
@[expose]
def annulusClosure (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | (1 / 3 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

theorem annulusClosure_def (d : ℕ) :
    annulusClosure d = {x : EuclideanSpace ℝ (Fin (d + 1)) | (1 / 3 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := rfl

@[simp]
theorem mem_annulusClosure_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ annulusClosure d ↔ (1 / 3 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := Iff.rfl

theorem isClosed_annulusClosure (d : ℕ) : IsClosed (annulusClosure d) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isCompact_annulusClosure (d : ℕ) : IsCompact (annulusClosure d) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 2).of_isClosed_subset
    (isClosed_annulusClosure d) fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2

theorem annulusClosure_nonempty (d : ℕ) : (annulusClosure d).Nonempty := by
  refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
  simp only [mem_annulusClosure_iff, PiLp.norm_single, norm_one]
  constructor <;> norm_num

theorem annulusClosure_subset_annulusOpen (d : ℕ) : annulusClosure d ⊆ annulusOpen d :=
  fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem sphere_subset_annulusClosure (d : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ⊆ annulusClosure d := fun x hx ↦ by
  rw [mem_sphere_zero_iff_norm] at hx
  rw [mem_annulusClosure_iff, hx]
  constructor <;> norm_num

theorem sphere_subset_annulusOpen (d : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ⊆ annulusOpen d :=
  (sphere_subset_annulusClosure d).trans (annulusClosure_subset_annulusOpen d)

theorem tsupport_ballBumpLift_subset_annulusClosure (d : ℕ) :
    tsupport (ballBumpLift d) ⊆ annulusClosure d :=
  tsupport_ballBumpLift_subset d

theorem ball_subset_annulusOpen_of_mem_annulusClosure {d : ℕ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusClosure d) :
    ball x (1 / 12 : ℝ) ⊆ annulusOpen d := fun z hz ↦ by
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by simpa using norm_add_le z (x - z)
  have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by simpa using norm_add_le x (z - x)
  rw [norm_sub_rev] at h1
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Degree-zero homogeneous radial extension of a function `f : S^d → F` to `ℝ^{d+1}`, set to
`0` at the origin. -/
def sphereRadExt (d : ℕ) {F : Type*} [Zero F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : F :=
  if hx : x = 0 then 0 else f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩

theorem sphereRadExt_def (d : ℕ) {F : Type*} [Zero F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereRadExt d f = fun x ↦ if hx : x = 0 then 0 else
      f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  ext x; rw [sphereRadExt]

@[simp]
theorem sphereRadExt_zero (d : ℕ) {F : Type*} [Zero F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereRadExt d f 0 = 0 := by
  simp [sphereRadExt]

theorem sphereRadExt_of_ne_zero {d : ℕ} {F : Type*} [Zero F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    sphereRadExt d f x =
      f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  simp [sphereRadExt, hx]

@[simp]
theorem sphereRadExt_coe_sphere {d : ℕ} {F : Type*} [Zero F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereRadExt d f (θ : EuclideanSpace ℝ (Fin (d + 1))) = f θ := by
  rw [sphereRadExt_of_ne_zero f (ne_zero_of_mem_unit_sphere θ)]
  congr 1; ext1; simp [norm_eq_of_mem_sphere θ]

theorem sphereRadExt_smul_of_pos {d : ℕ} {F : Type*} [Zero F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sphereRadExt d f (t • x) = sphereRadExt d f x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sphereRadExt_of_ne_zero f (smul_ne_zero ht.ne' hx), sphereRadExt_of_ne_zero f hx]
    congr 1; apply Subtype.ext
    change ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, mul_smul,
      smul_comm t⁻¹ ‖x‖⁻¹ (t • x), inv_smul_smul₀ ht.ne']

theorem sphereRadExt_const_of_ne_zero {d : ℕ} {F : Type*} [Zero F] (c : F)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    sphereRadExt d (fun _ ↦ c) x = c := by
  rw [sphereRadExt_of_ne_zero _ hx]

@[simp]
theorem sphereRadExt_neg {d : ℕ} {F : Type*} [AddGroup F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sphereRadExt d (-f) x = -sphereRadExt d f x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

theorem sphereRadExt_add {d : ℕ} {F : Type*} [AddMonoid F]
    (f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sphereRadExt d (f + g) x = sphereRadExt d f x + sphereRadExt d g x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

theorem sphereRadExt_sub {d : ℕ} {F : Type*} [AddGroup F]
    (f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sphereRadExt d (f - g) x = sphereRadExt d f x - sphereRadExt d g x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

theorem sphereRadExt_smul {d : ℕ} {R F : Type*} [Zero F] [SMulZeroClass R F]
    (c : R) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sphereRadExt d (c • f) x = c • sphereRadExt d f x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

theorem sphereRadExt_mul {d : ℕ} {A : Type*} [NonUnitalNonAssocSemiring A]
    (f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → A)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sphereRadExt d (f * g) x = sphereRadExt d f x * sphereRadExt d g x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

@[simp]
theorem re_sphereRadExt {d : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (sphereRadExt d f x).re = sphereRadExt d (fun θ ↦ (f θ).re) x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

@[simp]
theorem im_sphereRadExt {d : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (sphereRadExt d f x).im = sphereRadExt d (fun θ ↦ (f θ).im) x := by
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

private theorem contDiffOn_normalize_annulusOpen (d : ℕ) :
    ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖⁻¹ • x) (annulusOpen d) := fun x hx ↦ by
  have hx0 : x ≠ 0 := ne_zero_of_mem_annulusOpen hx
  exact (((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.mpr hx0)).smul
    contDiffAt_id).contDiffWithinAt

/-- Spherical $C^k$ regularity of `f : S^d → F`, defined via `ContDiffOn ℝ k` of its radial
extension `sphereRadExt d f` on `annulusOpen d`. -/
def HasSphereCkReg (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) : Prop :=
  ContDiffOn ℝ k (sphereRadExt d f) (annulusOpen d)

theorem hasSphereCkReg_def (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    HasSphereCkReg d k f ↔ ContDiffOn ℝ k (sphereRadExt d f) (annulusOpen d) := by
  rw [HasSphereCkReg]

@[simp]
theorem hasSphereCkReg_iff (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    HasSphereCkReg d k f ↔ ContDiffOn ℝ k (sphereRadExt d f) (annulusOpen d) := by
  rw [HasSphereCkReg]

theorem HasSphereCkReg.of_le {d m k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F} (hmk : m ≤ k)
    (hf : HasSphereCkReg d k f) : HasSphereCkReg d m f := by
  rw [hasSphereCkReg_iff] at hf ⊢
  exact hf.of_le (by exact_mod_cast hmk)

theorem HasSphereCkReg.const (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) : HasSphereCkReg d k (fun _ ↦ c) := by
  rw [hasSphereCkReg_iff]
  exact contDiffOn_const.congr fun _ hx ↦ sphereRadExt_const_of_ne_zero c
    (ne_zero_of_mem_annulusOpen hx)

theorem HasSphereCkReg.neg {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F} (hf : HasSphereCkReg d k f) :
    HasSphereCkReg d k (-f) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  exact (ContDiffOn.neg hf).congr fun x _ ↦ sphereRadExt_neg f x

theorem HasSphereCkReg.add {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hg : HasSphereCkReg d k g) :
    HasSphereCkReg d k (f + g) := by
  rw [hasSphereCkReg_iff] at hf hg ⊢
  exact (ContDiffOn.add hf hg).congr fun x _ ↦ sphereRadExt_add f g x

theorem HasSphereCkReg.sub {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hg : HasSphereCkReg d k g) :
    HasSphereCkReg d k (f - g) := by
  rw [hasSphereCkReg_iff] at hf hg ⊢
  exact (ContDiffOn.sub hf hg).congr fun x _ ↦ sphereRadExt_sub f g x

theorem HasSphereCkReg.smul {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) :
    HasSphereCkReg d k (c • f) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  exact (contDiffOn_const.smul hf).congr fun x _ ↦ sphereRadExt_smul c f x

theorem HasSphereCkReg.smul_fun {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (ha : HasSphereCkReg d k a) (hf : HasSphereCkReg d k f) :
    HasSphereCkReg d k (fun θ ↦ a θ • f θ) := by
  rw [hasSphereCkReg_iff] at ha hf ⊢
  refine (ContDiffOn.smul ha hf).congr fun x _ ↦ ?_
  by_cases hx : x = 0 <;> simp [sphereRadExt, hx]

theorem HasSphereCkReg.const_smul {d k : ℕ} {𝕜 F : Type*} [Semiring 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [ContinuousConstSMul 𝕜 F] (c : 𝕜)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) :
    HasSphereCkReg d k (c • f) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  let L : F →L[ℝ] F :=
    { toFun := fun y ↦ c • y
      map_add' := smul_add c
      map_smul' := fun r y ↦ (smul_comm r c y).symm
      cont := continuous_const_smul c }
  exact (L.contDiff.comp_contDiffOn hf).congr fun x _ ↦ sphereRadExt_smul c f x

theorem HasSphereCkReg.mul {d k : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → A}
    (hf : HasSphereCkReg d k f) (hg : HasSphereCkReg d k g) :
    HasSphereCkReg d k (f * g) := by
  rw [hasSphereCkReg_iff] at hf hg ⊢
  exact (ContDiffOn.mul hf hg).congr fun x _ ↦ sphereRadExt_mul f g x

theorem HasSphereCkReg.inv_of_pos {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d k f) (hpos : ∀ θ, 0 < f θ) :
    HasSphereCkReg d k (fun θ ↦ (f θ)⁻¹) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  refine (ContDiffOn.inv hf fun x hx ↦ ?_).congr fun x hx ↦ ?_
  · rw [sphereRadExt_of_ne_zero f (ne_zero_of_mem_annulusOpen hx)]
    exact (hpos _).ne'
  · have hx0 := ne_zero_of_mem_annulusOpen hx
    rw [Pi.inv_apply, sphereRadExt_of_ne_zero _ hx0, sphereRadExt_of_ne_zero f hx0]

theorem HasSphereCkReg.sqrt_of_pos {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d k f) (hpos : ∀ θ, 0 < f θ) :
    HasSphereCkReg d k (fun θ ↦ Real.sqrt (f θ)) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  refine (ContDiffOn.sqrt hf fun x hx ↦ ?_).congr fun x hx ↦ ?_
  · rw [sphereRadExt_of_ne_zero f (ne_zero_of_mem_annulusOpen hx)]
    exact (hpos _).ne'
  · have hx0 := ne_zero_of_mem_annulusOpen hx
    rw [sphereRadExt_of_ne_zero _ hx0, sphereRadExt_of_ne_zero f hx0]

theorem HasSphereCkReg.of_contDiffOn {d k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (hG : ContDiffOn ℝ k G (annulusOpen d)) :
    HasSphereCkReg d k (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ G θ) := by
  rw [hasSphereCkReg_iff]
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖⁻¹ • x)
      (annulusOpen d) (annulusOpen d) := fun x hx ↦ by
    refine sphere_subset_annulusOpen d ?_
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (ne_zero_of_mem_annulusOpen hx)
  refine (hG.comp ((contDiffOn_normalize_annulusOpen d).of_le
      (WithTop.coe_le_coe.mpr le_top)) hmaps).congr
    fun x hx ↦ sphereRadExt_of_ne_zero _ (ne_zero_of_mem_annulusOpen hx)

theorem HasSphereCkReg.of_contDiff {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin (d + 1)) → F} (hG : ContDiff ℝ k G) :
    HasSphereCkReg d k (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ G θ) :=
  HasSphereCkReg.of_contDiffOn hG.contDiffOn

theorem HasSphereCkReg.re {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f) :
    HasSphereCkReg d k (fun θ ↦ (f θ).re) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  exact (Complex.reCLM.contDiff.comp_contDiffOn hf).congr fun x _ ↦ by
    simp [Function.comp_apply, re_sphereRadExt]

theorem HasSphereCkReg.im {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f) :
    HasSphereCkReg d k (fun θ ↦ (f θ).im) := by
  rw [hasSphereCkReg_iff] at hf ⊢
  exact (Complex.imCLM.contDiff.comp_contDiffOn hf).congr fun x _ ↦ by
    simp [Function.comp_apply, im_sphereRadExt]

theorem HasSphereCkReg.of_re_im {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ}
    (hre : HasSphereCkReg d k (fun θ ↦ (f θ).re))
    (him : HasSphereCkReg d k (fun θ ↦ (f θ).im)) :
    HasSphereCkReg d k f := by
  rw [hasSphereCkReg_iff] at hre him ⊢
  have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn hre
  have h2 := ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).contDiff.comp_contDiffOn him
  refine (h1.add h2).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
    ← re_sphereRadExt, ← im_sphereRadExt, Complex.re_add_im]

section SphereOperators

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem fderiv_sphereRadExt_apply_self {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hf : DifferentiableAt ℝ (sphereRadExt d f) x) :
    fderiv ℝ (sphereRadExt d f) x x = 0 := by
  have hhom : ∀ t : ℝ, 0 < t → sphereRadExt d f (t • x) = t ^ 0 * sphereRadExt d f x :=
    fun t ht ↦ by rw [pow_zero, one_mul, sphereRadExt_smul_of_pos f ht x]
  simpa using TauCeti.fderiv_apply_self_of_homogeneous hf hhom

theorem tangentialGrad_sphereRadExt_eq_gradient {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    {θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hdiff : DifferentiableAt ℝ (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1)))) :
    TauCeti.tangentialGrad (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))) =
      gradient (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))) := by
  have hrad : ⟪gradient (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))),
      (θ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
    exact fderiv_sphereRadExt_apply_self hdiff
  rw [TauCeti.tangentialGrad_of_norm_eq_one _ (norm_eq_of_mem_sphere θ), hrad, zero_smul, sub_zero]

private theorem fderiv_sphereRadExt_normalize {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0)
    (hdiff : DifferentiableAt ℝ (sphereRadExt d f) x) :
    fderiv ℝ (sphereRadExt d f) (‖x‖⁻¹ • x) = ‖x‖ • fderiv ℝ (sphereRadExt d f) x := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let θ : EuclideanSpace ℝ (Fin (d + 1)) := r⁻¹ • x
  have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ r • y)
      (r • ContinuousLinearMap.id ℝ _) θ :=
    (hasFDerivAt_id θ).const_smul r
  have hrθ : r • θ = x := smul_inv_smul₀ hr.ne' x
  have hev : (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ sphereRadExt d f (r • y)) =
      sphereRadExt d f := funext fun y ↦ sphereRadExt_smul_of_pos f hr y
  have hdiff' : DifferentiableAt ℝ (sphereRadExt d f) (r • θ) := hrθ.symm ▸ hdiff
  have hcomp := hdiff'.hasFDerivAt.comp θ hsc
  rw [Function.comp_def, hev] at hcomp
  rw [hcomp.fderiv]
  ext v
  rw [hrθ]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, r]

theorem sphereRadExt_tangentialGrad_comp_eq_on_annulusOpen {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d 1 f) (j : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusOpen d) :
    sphereRadExt d
        (fun θ ↦ (TauCeti.tangentialGrad (sphereRadExt d f)
          (θ : EuclideanSpace ℝ (Fin (d + 1)))) j) x =
      ‖x‖ * fderiv ℝ (sphereRadExt d f) x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [hasSphereCkReg_iff] at hf
  have hx0 := ne_zero_of_mem_annulusOpen hx
  let θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
  have hdiff_x : DifferentiableAt ℝ (sphereRadExt d f) x :=
    (hf.contDiffAt ((isOpen_annulusOpen d).mem_nhds hx)).differentiableAt one_ne_zero
  have hdiff_θ : DifferentiableAt ℝ (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))) :=
    (hf.contDiffAt ((isOpen_annulusOpen d).mem_nhds
      (sphere_subset_annulusOpen d θ.2))).differentiableAt one_ne_zero
  rw [sphereRadExt_of_ne_zero _ hx0, tangentialGrad_sphereRadExt_eq_gradient hdiff_θ]
  have hcoord : (gradient (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1)))) j =
      ⟪gradient (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  rw [hcoord, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  change fderiv ℝ (sphereRadExt d f) (‖x‖⁻¹ • x) (EuclideanSpace.single j (1 : ℝ)) = _
  rw [fderiv_sphereRadExt_normalize hx0 hdiff_x, smul_apply, smul_eq_mul]

theorem HasSphereCkReg.tangentialGrad {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d (k + 1) f) (j : Fin (d + 1)) :
    HasSphereCkReg d k
      (fun θ ↦ (TauCeti.tangentialGrad (sphereRadExt d f)
        (θ : EuclideanSpace ℝ (Fin (d + 1)))) j) := by
  have hf1 : HasSphereCkReg d 1 f := hf.of_le (by omega)
  rw [hasSphereCkReg_iff] at hf ⊢
  have hfd : ContDiffOn ℝ k
      (fun x ↦ fderiv ℝ (sphereRadExt d f) x (EuclideanSpace.single j (1 : ℝ)))
      (annulusOpen d) :=
    (hf.fderiv_of_isOpen (isOpen_annulusOpen d) (by norm_cast)).clm_apply contDiffOn_const
  have hnorm : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖) (annulusOpen d) :=
    fun x hx ↦ ((contDiffAt_norm ℝ (ne_zero_of_mem_annulusOpen hx)).of_le
      le_top).contDiffWithinAt
  exact (hnorm.mul hfd).congr fun x hx ↦
    sphereRadExt_tangentialGrad_comp_eq_on_annulusOpen hf1 j hx

theorem laplaceBeltrami_sphere_eq_laplacian_sphereRadExt {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d 2 f) (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) f θ =
      Δ (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [hasSphereCkReg_iff] at hf
  have hθ_cd : ContDiffAt ℝ 2 (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1))) :=
    (hf.contDiffAt ((isOpen_annulusOpen d).mem_nhds (sphere_subset_annulusOpen d θ.2)))
  have hcomp : sphereRadExt d f ∘ ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1))) = f := funext (sphereRadExt_coe_sphere f)
  have hhom : ∀ t : ℝ, 0 < t →
      sphereRadExt d f (t • (θ : EuclideanSpace ℝ (Fin (d + 1)))) =
        t ^ 0 * sphereRadExt d f (θ : EuclideanSpace ℝ (Fin (d + 1))) := fun t ht ↦ by
    rw [pow_zero, one_mul, sphereRadExt_smul_of_pos f ht _]
  have hlb := TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous (n := d) (ℓ := 0) hθ_cd hhom
  rw [hcomp] at hlb
  simpa using hlb

theorem sphereRadExt_laplaceBeltrami_eq_on_annulusOpen {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d 2 f) {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusOpen d) :
    sphereRadExt d (fun θ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d) f θ) x =
      ‖x‖ ^ 2 * Δ (sphereRadExt d f) x := by
  have hx0 := ne_zero_of_mem_annulusOpen hx
  let θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
  rw [sphereRadExt_of_ne_zero _ hx0, laplaceBeltrami_sphere_eq_laplacian_sphereRadExt hf θ]
  have hscale := congrFun (TauCeti.laplacian_comp_smul_right ‖x‖ (sphereRadExt d f))
    (θ : EuclideanSpace ℝ (Fin (d + 1)))
  have heq : (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ sphereRadExt d f (‖x‖ • y)) =
      sphereRadExt d f :=
    funext fun y ↦ sphereRadExt_smul_of_pos f (norm_pos_iff.mpr hx0) y
  have hrx : ‖x‖ • (θ : EuclideanSpace ℝ (Fin (d + 1))) = x :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x
  rw [heq, hrx] at hscale
  exact hscale

theorem HasSphereCkReg.laplaceBeltrami {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : HasSphereCkReg d (k + 2) f) :
    HasSphereCkReg d k (fun θ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d) f θ) := by
  have hf2 : HasSphereCkReg d 2 f := hf.of_le (by omega)
  rw [hasSphereCkReg_iff] at hf ⊢
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  have hd1 : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ (sphereRadExt d f)) (annulusOpen d) :=
    hf.fderiv_of_isOpen (isOpen_annulusOpen d) (by norm_cast)
  have hsum_cd : ContDiffOn ℝ k
      (fun x ↦ ∑ m, fderiv ℝ (fun y ↦ fderiv ℝ (sphereRadExt d f) y (b m)) x (b m))
      (annulusOpen d) := by
    refine ContDiffOn.sum fun m _ ↦ ?_
    have hm1 : ContDiffOn ℝ (k + 1 : ℕ)
        (fun y ↦ fderiv ℝ (sphereRadExt d f) y (b m)) (annulusOpen d) :=
      hd1.clm_apply contDiffOn_const
    exact (hm1.fderiv_of_isOpen (isOpen_annulusOpen d) (by norm_cast)).clm_apply contDiffOn_const
  have hΔ : ContDiffOn ℝ k (Δ (sphereRadExt d f)) (annulusOpen d) := by
    refine hsum_cd.congr fun x hx ↦ ?_
    have hdx : DifferentiableAt ℝ (fderiv ℝ (sphereRadExt d f)) x :=
      (hd1.contDiffAt ((isOpen_annulusOpen d).mem_nhds hx)).differentiableAt (by simp)
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdx
  have hnorm2 : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖ ^ 2)
      (annulusOpen d) :=
    ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin (d + 1)))).of_le le_top).contDiffOn
  exact (hnorm2.mul hΔ).congr fun x hx ↦ sphereRadExt_laplaceBeltrami_eq_on_annulusOpen hf2 hx

end SphereOperators

/-- Spherical $C^k$ norm `∑ j ≤ k, sup_{x ∈ annulusClosure d} ‖D^j (sphereRadExt d f) x‖`. -/
def sphereCkNorm (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖) '' annulusClosure d)

theorem sphereCkNorm_def (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereCkNorm d k f = ∑ j ∈ Finset.range (k + 1),
      sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖) '' annulusClosure d) := by
  rw [sphereCkNorm]

private theorem sSup_image_iteratedFDeriv_nonneg {d j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin (d + 1)) → F) :
    0 ≤ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j g x‖) '' annulusClosure d) := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

theorem sphereCkNorm_nonneg (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    0 ≤ sphereCkNorm d k f := by
  rw [sphereCkNorm_def]
  exact Finset.sum_nonneg fun _ _ ↦ sSup_image_iteratedFDeriv_nonneg _

theorem sphereCkNorm_mono {d m k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hmk : m ≤ k) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereCkNorm d m f ≤ sphereCkNorm d k f := by
  rw [sphereCkNorm_def, sphereCkNorm_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmk))
    fun _ _ _ ↦ sSup_image_iteratedFDeriv_nonneg _

private theorem continuousOn_norm_iteratedFDeriv_annulusClosure {d j k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hj : j ≤ k) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖) (annulusClosure d) := by
  rw [hasSphereCkReg_iff] at hf
  have hc : ContinuousOn (iteratedFDeriv ℝ j (sphereRadExt d f)) (annulusOpen d) :=
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
      (isOpen_annulusOpen d).uniqueDiffOn).congr fun x hx ↦
      (iteratedFDerivWithin_of_isOpen j (isOpen_annulusOpen d) hx).symm
  exact (hc.mono (annulusClosure_subset_annulusOpen d)).norm

private theorem norm_iteratedFDeriv_sphereRadExt_le_sSup {d j k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hj : j ≤ k)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusClosure d) :
    ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖ ≤
      sSup ((fun y ↦ ‖iteratedFDeriv ℝ j (sphereRadExt d f) y‖) '' annulusClosure d) :=
  le_csSup ((isCompact_annulusClosure d).image_of_continuousOn
    (continuousOn_norm_iteratedFDeriv_annulusClosure hf hj)).bddAbove ⟨x, hx, rfl⟩

theorem norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm {d j k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hj : j ≤ k)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusClosure d) :
    ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖ ≤ sphereCkNorm d k f := by
  rw [sphereCkNorm_def]
  exact (norm_iteratedFDeriv_sphereRadExt_le_sSup hf hj hx).trans
    (Finset.single_le_sum
      (f := fun j ↦
        sSup ((fun y ↦ ‖iteratedFDeriv ℝ j (sphereRadExt d f) y‖) '' annulusClosure d))
      (fun _ _ ↦ sSup_image_iteratedFDeriv_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem norm_apply_le_sphereCkNorm {d k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖f θ‖ ≤ sphereCkNorm d k f := by
  have h := norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hf (Nat.zero_le k)
    (sphere_subset_annulusClosure d θ.2)
  simpa [norm_iteratedFDeriv_zero, sphereRadExt_coe_sphere] using h

@[simp]
theorem sphereCkNorm_zero (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    sphereCkNorm d k (0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) = 0 := by
  rw [sphereCkNorm_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hfun : sphereRadExt d (0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) =
      fun _ ↦ 0 := by
    ext y; by_cases hy : y = 0 <;> simp [sphereRadExt, hy]
  have hzero : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (0 : F)) x = 0 := fun x ↦ by
    cases j with
    | zero => ext m; simp
    | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) 0]; simp
  have hle : sSup ((fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖iteratedFDeriv ℝ j (sphereRadExt d (0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F))
        x‖) '' annulusClosure d) ≤ 0 := by
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨x, _, rfl⟩
    dsimp only; rw [hfun, hzero x, norm_zero]
  exact le_antisymm hle (sSup_image_iteratedFDeriv_nonneg _)

@[simp]
theorem sphereCkNorm_neg (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereCkNorm d k (-f) = sphereCkNorm d k f := by
  rw [sphereCkNorm_def, sphereCkNorm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : sphereRadExt d (-f) = -sphereRadExt d f := funext (sphereRadExt_neg f)
  simp_rw [hfun, iteratedFDeriv_neg_apply, norm_neg]

theorem sphereCkNorm_add_le {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hg : HasSphereCkReg d k g) :
    sphereCkNorm d k (f + g) ≤ sphereCkNorm d k f + sphereCkNorm d k g := by
  rw [sphereCkNorm_def, sphereCkNorm_def, sphereCkNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Real.sSup_le ?_ (add_nonneg (sSup_image_iteratedFDeriv_nonneg _)
    (sSup_image_iteratedFDeriv_nonneg _))
  rintro _ ⟨x, hx, rfl⟩
  have hx_open := annulusClosure_subset_annulusOpen d hx
  have hf_at : ContDiffAt ℝ j (sphereRadExt d f) x :=
    ((hasSphereCkReg_iff _ _ _).mp (hf.of_le hjk)).contDiffAt
      ((isOpen_annulusOpen d).mem_nhds hx_open)
  have hg_at : ContDiffAt ℝ j (sphereRadExt d g) x :=
    ((hasSphereCkReg_iff _ _ _).mp (hg.of_le hjk)).contDiffAt
      ((isOpen_annulusOpen d).mem_nhds hx_open)
  have hsum_fn : sphereRadExt d (f + g) = sphereRadExt d f + sphereRadExt d g :=
    funext (sphereRadExt_add f g)
  dsimp only
  rw [hsum_fn, iteratedFDeriv_add_apply hf_at hg_at]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedFDeriv_sphereRadExt_le_sSup hf hjk hx)
    (norm_iteratedFDeriv_sphereRadExt_le_sSup hg hjk hx))

theorem sphereCkNorm_sub_le {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d k f) (hg : HasSphereCkReg d k g) :
    sphereCkNorm d k (f - g) ≤ sphereCkNorm d k f + sphereCkNorm d k g := by
  simpa only [sub_eq_add_neg, sphereCkNorm_neg] using sphereCkNorm_add_le hf hg.neg

theorem sphereCkNorm_smul (d k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereCkNorm d k (c • f) = |c| * sphereCkNorm d k f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [sphereCkNorm_def, sphereCkNorm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let e : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
    have hfun : sphereRadExt d (c • f) = e ∘ sphereRadExt d f :=
      funext fun x ↦ sphereRadExt_smul c f x
    have hiter : ∀ x, ‖iteratedFDeriv ℝ j (sphereRadExt d (c • f)) x‖ =
        |c| * ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖ := fun x ↦ by
      rw [hfun, e.iteratedFDeriv_comp_left]
      have hsm : e.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (sphereRadExt d f) x) =
          c • iteratedFDeriv ℝ j (sphereRadExt d f) x := by
        ext m; rfl
      rw [hsm, norm_smul, Real.norm_eq_abs]
    simp_rw [hiter]
    have hmul_nn :
        0 ≤ sSup ((fun a ↦ |c| * ‖iteratedFDeriv ℝ j (sphereRadExt d f) a‖) ''
          annulusClosure d) := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨y, _, rfl⟩
      exact mul_nonneg (abs_nonneg c) (norm_nonneg _)
    by_cases hbdd : BddAbove
        ((fun x ↦ ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖) '' annulusClosure d)
    · refine le_antisymm (Real.sSup_le ?_ (mul_nonneg (abs_nonneg c)
          (sSup_image_iteratedFDeriv_nonneg _))) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) (abs_nonneg c)
      · rw [← le_div_iff₀' (abs_pos.mpr hc)]
        refine Real.sSup_le ?_ (div_nonneg hmul_nn (abs_nonneg c))
        rintro _ ⟨x, hx, rfl⟩
        rw [le_div_iff₀' (abs_pos.mpr hc)]
        obtain ⟨M, hM⟩ := hbdd
        refine le_csSup ⟨|c| * M, ?_⟩ ⟨x, hx, rfl⟩
        rintro _ ⟨y, hy, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM ⟨y, hy, rfl⟩) (abs_nonneg c)
    · have hnb : ¬BddAbove ((fun a ↦ |c| * ‖iteratedFDeriv ℝ j (sphereRadExt d f) a‖) ''
          annulusClosure d) := fun ⟨M, hM⟩ ↦ hbdd ⟨M / |c|, fun _ ⟨y, hy, h⟩ ↦
        h ▸ (le_div_iff₀' (abs_pos.mpr hc)).mpr (hM ⟨y, hy, rfl⟩)⟩
      rw [Real.sSup_of_not_bddAbove hnb, Real.sSup_of_not_bddAbove hbdd, mul_zero]

theorem sphereCkNorm_re_le (d k : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (hf : HasSphereCkReg d k f) :
    sphereCkNorm d k (fun θ ↦ (f θ).re) ≤ sphereCkNorm d k f := by
  rw [sphereCkNorm_def, sphereCkNorm_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Real.sSup_le ?_ (sSup_image_iteratedFDeriv_nonneg _)
  rintro _ ⟨x, hx, rfl⟩
  have hfun : sphereRadExt d (fun θ ↦ (f θ).re) = Complex.reCLM ∘ sphereRadExt d f :=
    funext fun y ↦ (re_sphereRadExt f y).symm
  have hf_at : ContDiffAt ℝ j (sphereRadExt d f) x :=
    ((hasSphereCkReg_iff _ _ _).mp (hf.of_le hjk)).contDiffAt
      ((isOpen_annulusOpen d).mem_nhds (annulusClosure_subset_annulusOpen d hx))
  dsimp only
  rw [hfun]
  have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [one_mul, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  exact ((Complex.reCLM.norm_iteratedFDeriv_comp_left hf_at le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hnorm_re)).trans
    (norm_iteratedFDeriv_sphereRadExt_le_sSup hf hjk hx)

theorem sphereCkNorm_im_le (d k : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (hf : HasSphereCkReg d k f) :
    sphereCkNorm d k (fun θ ↦ (f θ).im) ≤ sphereCkNorm d k f := by
  rw [sphereCkNorm_def, sphereCkNorm_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Real.sSup_le ?_ (sSup_image_iteratedFDeriv_nonneg _)
  rintro _ ⟨x, hx, rfl⟩
  have hfun : sphereRadExt d (fun θ ↦ (f θ).im) = Complex.imCLM ∘ sphereRadExt d f :=
    funext fun y ↦ (im_sphereRadExt f y).symm
  have hf_at : ContDiffAt ℝ j (sphereRadExt d f) x :=
    ((hasSphereCkReg_iff _ _ _).mp (hf.of_le hjk)).contDiffAt
      ((isOpen_annulusOpen d).mem_nhds (annulusClosure_subset_annulusOpen d hx))
  dsimp only
  rw [hfun]
  have hnorm_im : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [one_mul, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  exact ((Complex.imCLM.norm_iteratedFDeriv_comp_left hf_at le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hnorm_im)).trans
    (norm_iteratedFDeriv_sphereRadExt_le_sSup hf hjk hx)

/-- Pointwise Leibniz bound for `iteratedFDeriv ℝ i (u * v)` on `annulusOpen d`. -/
theorem norm_iteratedFDeriv_mul_annulusOpen_le {d k i : ℕ} {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] {u v : EuclideanSpace ℝ (Fin (d + 1)) → A}
    (hu : ContDiffOn ℝ k u (annulusOpen d)) (hv : ContDiffOn ℝ k v (annulusOpen d))
    {Bu Bv : ℝ} (hBu0 : 0 ≤ Bu) (hBv0 : 0 ≤ Bv)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusOpen d) (hik : i ≤ k)
    (hBu : ∀ l ≤ i, ‖iteratedFDeriv ℝ l u x‖ ≤ Bu)
    (hBv : ∀ l ≤ i, ‖iteratedFDeriv ℝ l v x‖ ≤ Bv) :
    ‖iteratedFDeriv ℝ i (fun y ↦ u y * v y) x‖ ≤ (2 : ℝ) ^ k * (Bu * Bv) := by
  rw [← iteratedFDerivWithin_of_isOpen i (isOpen_annulusOpen d) hx]
  refine (norm_iteratedFDerivWithin_mul_le hu hv (isOpen_annulusOpen d).uniqueDiffOn hx
    (by exact_mod_cast hik)).trans ?_
  have hbd : ∀ l ∈ Finset.range (i + 1),
      (i.choose l : ℝ) * ‖iteratedFDerivWithin ℝ l u (annulusOpen d) x‖ *
        ‖iteratedFDerivWithin ℝ (i - l) v (annulusOpen d) x‖ ≤
      (i.choose l : ℝ) * (Bu * Bv) := fun l hl ↦ by
    have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [iteratedFDerivWithin_of_isOpen l (isOpen_annulusOpen d) hx,
      iteratedFDerivWithin_of_isOpen (i - l) (isOpen_annulusOpen d) hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hBu l hli) (hBv (i - l) (Nat.sub_le i l)) (norm_nonneg _) hBu0)
      (Nat.cast_nonneg _)
  calc ∑ l ∈ Finset.range (i + 1),
        (i.choose l : ℝ) * ‖iteratedFDerivWithin ℝ l u (annulusOpen d) x‖ *
          ‖iteratedFDerivWithin ℝ (i - l) v (annulusOpen d) x‖
      ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (Bu * Bv) := Finset.sum_le_sum hbd
    _ = (2 : ℝ) ^ i * (Bu * Bv) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ k * (Bu * Bv) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hik) (mul_nonneg hBu0 hBv0)

private theorem sphereCkNorm_le_of_pointwise {d k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F} {B : ℝ}
    (hB0 : 0 ≤ B)
    (hb : ∀ i ≤ k, ∀ x ∈ annulusClosure d, ‖iteratedFDeriv ℝ i (sphereRadExt d f) x‖ ≤ B) :
    sphereCkNorm d k f ≤ ((k + 1 : ℕ) : ℝ) * B := by
  rw [sphereCkNorm_def]
  calc ∑ i ∈ Finset.range (k + 1),
        sSup ((fun x ↦ ‖iteratedFDeriv ℝ i (sphereRadExt d f) x‖) '' annulusClosure d)
      ≤ ∑ _i ∈ Finset.range (k + 1), B := by
        refine Finset.sum_le_sum fun i hi ↦ Real.sSup_le ?_ hB0
        rintro _ ⟨x, hx, rfl⟩
        exact hb i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) x hx
    _ = ((k + 1 : ℕ) : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform $C^k$ derivative bound on the compact annulus `annulusClosure d` for any smooth map on
`annulusOpen d`. -/
theorem exists_bound_iteratedFDeriv_annulusClosure {d k : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg : ContDiffOn ℝ ∞ g (annulusOpen d)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i ≤ k, ∀ x ∈ annulusClosure d, ‖iteratedFDeriv ℝ i g x‖ ≤ M := by
  have hbd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ annulusClosure d, ‖iteratedFDeriv ℝ i g x‖ ≤ B := by
    intro i
    have hc : ContinuousOn (iteratedFDeriv ℝ i g) (annulusClosure d) :=
      ((hg.continuousOn_iteratedFDerivWithin (m := i) (by simp)
        (isOpen_annulusOpen d).uniqueDiffOn).mono (annulusClosure_subset_annulusOpen d)).congr
        fun x hx ↦ (iteratedFDerivWithin_of_isOpen i (isOpen_annulusOpen d)
          (annulusClosure_subset_annulusOpen d hx)).symm
    obtain ⟨B, hB⟩ := (isCompact_annulusClosure d).exists_bound_of_continuousOn hc
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  choose B hB_nn hB using hbd
  refine ⟨max 1 (∑ i ∈ Finset.range (k + 1), B i), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun i hi x hx ↦ (hB i x hx).trans ((Finset.single_le_sum (fun m _ ↦ hB_nn m)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _))⟩

theorem exists_sphereCkNorm_mul_le (d k : ℕ) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → A),
      HasSphereCkReg d k f → HasSphereCkReg d k g →
      sphereCkNorm d k (f * g) ≤ C * sphereCkNorm d k f * sphereCkNorm d k g := by
  refine ⟨((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k, by positivity, fun f g hf hg ↦ ?_⟩
  rw [mul_assoc]
  have hfn := sphereCkNorm_nonneg d k f
  have hgn := sphereCkNorm_nonneg d k g
  refine (sphereCkNorm_le_of_pointwise
    (B := (2 : ℝ) ^ k * (sphereCkNorm d k f * sphereCkNorm d k g))
    (by positivity) fun j hj x hx ↦ ?_).trans_eq (by ring)
  have hfun : sphereRadExt d (f * g) = fun y ↦ sphereRadExt d f y * sphereRadExt d g y :=
    funext (sphereRadExt_mul f g)
  rw [hfun]
  exact norm_iteratedFDeriv_mul_annulusOpen_le ((hasSphereCkReg_iff _ _ _).mp hf)
    ((hasSphereCkReg_iff _ _ _).mp hg) hfn hgn
    (annulusClosure_subset_annulusOpen d hx) hj
    (fun l hl ↦ norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hf (hl.trans hj) hx)
    (fun l hl ↦ norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hg (hl.trans hj) hx)

private theorem iteratedFDeriv_fderiv_apply_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V)
    {k : ℕ} {f : E → F} (hf : ContDiffOn ℝ (k + 1 : ℕ) f V) {i : ℕ} (hi : i ≤ k) (v : E)
    {x : E} (hx : x ∈ V) :
    iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) x = fderiv ℝ (iteratedFDeriv ℝ i f) x v := by
  induction i generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ i ih =>
    have hg : ContDiffAt ℝ 2 (iteratedFDeriv ℝ i f) x :=
      (hf.contDiffAt (hV.mem_nhds hx)).iteratedFDeriv_right (m := 2) (by norm_cast; omega)
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfun : iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (iteratedFDeriv ℝ i f) y v :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ ih (Nat.le_of_succ_le hi) hy
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      hfun.fderiv_eq]
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ i f)) (x := x)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext w : 1
    rw [fderiv_clm_apply hD (differentiableAt_const v), fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact hg.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)
      w v

private theorem norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {k : ℕ} {f : E → F} (hf : ContDiffOn ℝ (k + 1 : ℕ) f V)
    {i : ℕ} (hi : i ≤ k) (v : E) {x : E} (hx : x ∈ V) :
    ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) x‖ ≤
      ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖v‖ := by
  rw [iteratedFDeriv_fderiv_apply_of_contDiffOn hV hf hi v hx, ← norm_fderiv_iteratedFDeriv]
  exact (fderiv ℝ (iteratedFDeriv ℝ i f) x).le_opNorm v

private theorem norm_iteratedFDeriv_sum_le_of_contDiffOn {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V)
    {k : ℕ} {s : Finset ι} {h : ι → E → F} (hh : ∀ m ∈ s, ContDiffOn ℝ k (h m) V)
    {i : ℕ} (hi : i ≤ k) {x : E} (hx : x ∈ V) :
    ‖iteratedFDeriv ℝ i (fun y ↦ ∑ m ∈ s, h m y) x‖ ≤
      ∑ m ∈ s, ‖iteratedFDeriv ℝ i (h m) x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases i with
    | zero => simp
    | succ i => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i) (0 : F)]; simp
  | insert a s ha ih =>
    have ha_at : ContDiffAt ℝ i (h a) x :=
      ((hh a (Finset.mem_insert_self a s)).of_le (by exact_mod_cast hi)).contDiffAt (hV.mem_nhds hx)
    have hs_at : ContDiffAt ℝ i (fun y ↦ ∑ m ∈ s, h m y) x :=
      ((ContDiffOn.sum fun m hm ↦ hh m (Finset.mem_insert_of_mem hm)).of_le
        (by exact_mod_cast hi)).contDiffAt (hV.mem_nhds hx)
    have hsplit : (fun y ↦ ∑ m ∈ insert a s, h m y) = h a + fun y ↦ ∑ m ∈ s, h m y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hsplit, iteratedFDeriv_add_apply ha_at hs_at, Finset.sum_insert ha]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (ih fun m hm ↦ hh m (Finset.mem_insert_of_mem hm)))

section SphereCkNormOperators

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

theorem exists_sphereCkNorm_tangentialGrad_le (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ,
      HasSphereCkReg d (k + 1) f → ∀ j : Fin (d + 1),
      sphereCkNorm d k
        (fun θ ↦ (TauCeti.tangentialGrad (sphereRadExt d f)
          (θ : EuclideanSpace ℝ (Fin (d + 1)))) j) ≤
        C * sphereCkNorm d (k + 1) f := by
  have hnorm_on : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖)
      (annulusOpen d) := fun x hx ↦
    (contDiffAt_norm ℝ (ne_zero_of_mem_annulusOpen hx)).contDiffWithinAt
  obtain ⟨M, hM_pos, hB_le⟩ := exists_bound_iteratedFDeriv_annulusClosure (k := k) hnorm_on
  refine ⟨((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M), by positivity, fun f hf j ↦ ?_⟩
  have hf1 : HasSphereCkReg d 1 f := hf.of_le (by omega)
  have hf_on := (hasSphereCkReg_iff _ _ _).mp hf
  have hfn := sphereCkNorm_nonneg d (k + 1) f
  rw [mul_assoc]
  refine (sphereCkNorm_le_of_pointwise (B := (2 : ℝ) ^ k * (M * sphereCkNorm d (k + 1) f))
    (by positivity) fun i hi x hx ↦ ?_).trans_eq (by ring)
  have hx_open := annulusClosure_subset_annulusOpen d hx
  let g := fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
    fderiv ℝ (sphereRadExt d f) y (EuclideanSpace.single j (1 : ℝ))
  have hg_cd : ContDiffOn ℝ (k : ℕ) g (annulusOpen d) :=
    (hf_on.fderiv_of_isOpen (isOpen_annulusOpen d) (by norm_cast)).clm_apply contDiffOn_const
  have heq_on : EqOn (sphereRadExt d (fun θ ↦
      (TauCeti.tangentialGrad (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1)))) j))
      (fun y ↦ ‖y‖ * g y) (annulusOpen d) := fun y hy ↦
    sphereRadExt_tangentialGrad_comp_eq_on_annulusOpen hf1 j hy
  have hiter_eq : iteratedFDeriv ℝ i (sphereRadExt d (fun θ ↦
      (TauCeti.tangentialGrad (sphereRadExt d f) (θ : EuclideanSpace ℝ (Fin (d + 1)))) j)) x =
      iteratedFDeriv ℝ i (fun y ↦ ‖y‖ * g y) x := by
    rw [← iteratedFDerivWithin_of_isOpen i (isOpen_annulusOpen d) hx_open,
      ← iteratedFDerivWithin_of_isOpen i (isOpen_annulusOpen d) hx_open]
    exact iteratedFDerivWithin_congr heq_on hx_open i
  rw [hiter_eq]
  refine norm_iteratedFDeriv_mul_annulusOpen_le (hnorm_on.of_le (WithTop.coe_le_coe.mpr le_top))
    hg_cd hM_pos.le hfn hx_open hi (fun l hl ↦ hB_le l (hl.trans hi) x hx)
    fun l hl ↦ ?_
  have hdg := norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn (isOpen_annulusOpen d) hf_on
    (hl.trans hi) (EuclideanSpace.single j (1 : ℝ)) hx_open
  have hej : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  rw [hej, mul_one] at hdg
  exact hdg.trans (norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hf (by omega) hx)

theorem exists_sphereCkNorm_laplaceBeltrami_le (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ,
      HasSphereCkReg d (k + 2) f →
      sphereCkNorm d k (fun θ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d) f θ) ≤
        C * sphereCkNorm d (k + 2) f := by
  have hnorm2_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  obtain ⟨M, hM_pos, hB_le⟩ := exists_bound_iteratedFDeriv_annulusClosure (k := k)
    hnorm2_cd.contDiffOn
  refine ⟨((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (M * (d + 1 : ℝ))), by positivity, fun f hf ↦ ?_⟩
  have hf2 : HasSphereCkReg d 2 f := hf.of_le (by omega)
  have hf_on := (hasSphereCkReg_iff _ _ _).mp hf
  have hfn := sphereCkNorm_nonneg d (k + 2) f
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  rw [mul_assoc]
  refine (sphereCkNorm_le_of_pointwise
    (B := (2 : ℝ) ^ k * (M * ((d + 1 : ℝ) * sphereCkNorm d (k + 2) f)))
    (by positivity) fun i hi x hx ↦ ?_).trans_eq (by ring)
  have hx_open := annulusClosure_subset_annulusOpen d hx
  have hd1 : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ (sphereRadExt d f)) (annulusOpen d) :=
    hf_on.fderiv_of_isOpen (isOpen_annulusOpen d) (by norm_cast)
  have hterm_cd : ∀ m : Fin (d + 1), ContDiffOn ℝ (k : ℕ)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (sphereRadExt d f) z (b m)) y (b m))
      (annulusOpen d) := fun m ↦
    ((hd1.clm_apply contDiffOn_const).fderiv_of_isOpen (isOpen_annulusOpen d)
      (by norm_cast)).clm_apply contDiffOn_const
  have hΔ_sum_cd : ContDiffOn ℝ (k : ℕ)
      (fun y ↦ ∑ m : Fin (d + 1), fderiv ℝ (fun z ↦ fderiv ℝ (sphereRadExt d f) z (b m)) y (b m))
      (annulusOpen d) := ContDiffOn.sum fun m _ ↦ hterm_cd m
  have hΔ_cd : ContDiffOn ℝ (k : ℕ) (Δ (sphereRadExt d f)) (annulusOpen d) :=
    hΔ_sum_cd.congr fun y hy ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hd1.contDiffAt ((isOpen_annulusOpen d).mem_nhds hy)).differentiableAt (by simp))
  have hiter_eq : iteratedFDeriv ℝ i
      (sphereRadExt d (fun θ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d) f θ)) x =
      iteratedFDeriv ℝ i (fun y ↦ ‖y‖ ^ 2 * Δ (sphereRadExt d f) y) x := by
    rw [← iteratedFDerivWithin_of_isOpen i (isOpen_annulusOpen d) hx_open,
      ← iteratedFDerivWithin_of_isOpen i (isOpen_annulusOpen d) hx_open]
    exact iteratedFDerivWithin_congr (fun y hy ↦ sphereRadExt_laplaceBeltrami_eq_on_annulusOpen
      hf2 hy) hx_open i
  rw [hiter_eq]
  refine norm_iteratedFDeriv_mul_annulusOpen_le
    (hnorm2_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hΔ_cd
    hM_pos.le (by positivity) hx_open hi
    (fun l hl ↦ hB_le l (hl.trans hi) x hx) fun l hl ↦ ?_
  have hΔ_sum : EqOn (Δ (sphereRadExt d f))
      (fun y ↦ ∑ m, fderiv ℝ (fun z ↦ fderiv ℝ (sphereRadExt d f) z (b m)) y (b m))
      (annulusOpen d) := fun y hy ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hd1.contDiffAt ((isOpen_annulusOpen d).mem_nhds hy)).differentiableAt (by simp))
  have hΔ_eq : iteratedFDeriv ℝ l (Δ (sphereRadExt d f)) x =
      iteratedFDeriv ℝ l
        (fun y ↦ ∑ m, fderiv ℝ (fun z ↦ fderiv ℝ (sphereRadExt d f) z (b m)) y (b m)) x := by
    rw [← iteratedFDerivWithin_of_isOpen l (isOpen_annulusOpen d) hx_open,
      ← iteratedFDerivWithin_of_isOpen l (isOpen_annulusOpen d) hx_open]
    exact iteratedFDerivWithin_congr hΔ_sum hx_open l
  rw [hΔ_eq]
  refine (norm_iteratedFDeriv_sum_le_of_contDiffOn (isOpen_annulusOpen d)
    (fun m _ ↦ hterm_cd m) (hl.trans hi) hx_open).trans ?_
  calc ∑ m : Fin (d + 1),
        ‖iteratedFDeriv ℝ l
          (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (sphereRadExt d f) z (b m)) y (b m)) x‖
      ≤ ∑ _m : Fin (d + 1), sphereCkNorm d (k + 2) f := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have h1 := norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn (isOpen_annulusOpen d)
          (f := fun y ↦ fderiv ℝ (sphereRadExt d f) y (b m))
          (hd1.clm_apply (contDiffOn_const (c := b m))) (hl.trans hi) (b m) hx_open
        have h2 := norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn (isOpen_annulusOpen d)
          hf_on (Nat.succ_le_succ (hl.trans hi)) (b m) hx_open
        have hbm : ‖b m‖ = 1 := b.orthonormal.1 m
        rw [hbm, mul_one] at h1
        rw [hbm, mul_one] at h2
        exact (h1.trans h2).trans
          (norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hf (by omega) hx)
    _ = (d + 1 : ℝ) * sphereCkNorm d (k + 2) f := by simp

end SphereCkNormOperators

/-- `α`-Hölder seminorm of a map `g : ℝ^{d+1} → G` on `annulusClosure d`. -/
def sphereHolderSeminorm (d : ℕ) (α : ℝ) {G : Type*} [NormedAddCommGroup G]
    (g : EuclideanSpace ℝ (Fin (d + 1)) → G) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖g p.1 - g p.2‖ / ‖p.1 - p.2‖ ^ α) ''
    {p | p.1 ∈ annulusClosure d ∧ p.2 ∈ annulusClosure d ∧ p.1 ≠ p.2})

theorem sphereHolderSeminorm_def (d : ℕ) (α : ℝ) {G : Type*} [NormedAddCommGroup G]
    (g : EuclideanSpace ℝ (Fin (d + 1)) → G) :
    sphereHolderSeminorm d α g =
      sSup ((fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
          ‖g p.1 - g p.2‖ / ‖p.1 - p.2‖ ^ α) ''
        {p | p.1 ∈ annulusClosure d ∧ p.2 ∈ annulusClosure d ∧ p.1 ≠ p.2}) := by
  rw [sphereHolderSeminorm]

theorem sphereHolderSeminorm_nonneg (d : ℕ) (α : ℝ) {G : Type*} [NormedAddCommGroup G]
    (g : EuclideanSpace ℝ (Fin (d + 1)) → G) : 0 ≤ sphereHolderSeminorm d α g := by
  rw [sphereHolderSeminorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) α)

private theorem sphereHolderSeminorm_le_of_bound {d : ℕ} {α C : ℝ} {G : Type*}
    [NormedAddCommGroup G] {g : EuclideanSpace ℝ (Fin (d + 1)) → G} (hC : 0 ≤ C)
    (hb : ∀ x ∈ annulusClosure d, ∀ y ∈ annulusClosure d, ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α) :
    sphereHolderSeminorm d α g ≤ C := by
  rw [sphereHolderSeminorm_def]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨p, hp, rfl⟩
  have hpos : 0 < ‖p.1 - p.2‖ ^ α :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2.2)) α
  exact (div_le_iff₀ hpos).mpr (hb p.1 hp.1 p.2 hp.2.1)

/-- Spherical $C^{k,\alpha}$ regularity of `f : S^d → F` (`0 < α ≤ 1`): `HasSphereCkReg d k f`
together with uniform `α`-Hölder continuity on `annulusClosure d` for all derivatives `j ≤ k`. -/
def HasSphereHolderReg (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) : Prop :=
  0 < α ∧ α ≤ 1 ∧ HasSphereCkReg d k f ∧
    ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ annulusClosure d, ∀ y ∈ annulusClosure d,
      ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖ ≤
        C * ‖x - y‖ ^ α

theorem hasSphereHolderReg_def (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    HasSphereHolderReg d k α f ↔
      0 < α ∧ α ≤ 1 ∧ HasSphereCkReg d k f ∧
        ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ annulusClosure d, ∀ y ∈ annulusClosure d,
          ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖ ≤
            C * ‖x - y‖ ^ α := by
  rw [HasSphereHolderReg]

theorem hasSphereHolderReg_iff (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    HasSphereHolderReg d k α f ↔
      0 < α ∧ α ≤ 1 ∧ HasSphereCkReg d k f ∧
        ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ annulusClosure d, ∀ y ∈ annulusClosure d,
          ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖ ≤
            C * ‖x - y‖ ^ α := by
  rw [HasSphereHolderReg]

/-- Spherical $C^{k,\alpha}$ norm combining `sphereCkNorm d k f` and the `α`-Hölder seminorms
on `annulusClosure d` of all derivatives `j ≤ k`. -/
def sphereHolderNorm (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) : ℝ :=
  sphereCkNorm d k f +
    ∑ j ∈ Finset.range (k + 1), sphereHolderSeminorm d α (iteratedFDeriv ℝ j (sphereRadExt d f))

theorem sphereHolderNorm_def (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereHolderNorm d k α f = sphereCkNorm d k f +
      ∑ j ∈ Finset.range (k + 1),
        sphereHolderSeminorm d α (iteratedFDeriv ℝ j (sphereRadExt d f)) := by
  rw [sphereHolderNorm]

theorem sphereHolderNorm_nonneg (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    0 ≤ sphereHolderNorm d k α f := by
  rw [sphereHolderNorm_def]
  exact add_nonneg (sphereCkNorm_nonneg d k f)
    (Finset.sum_nonneg fun _ _ ↦ sphereHolderSeminorm_nonneg d α _)

theorem sphereCkNorm_le_sphereHolderNorm (d k : ℕ) (α : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    sphereCkNorm d k f ≤ sphereHolderNorm d k α f := by
  rw [sphereHolderNorm_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sphereHolderSeminorm_nonneg d α _)

private theorem norm_iteratedFDeriv_sphereRadExt_on_ball_le {d k j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hf : HasSphereCkReg d (k + 1) f) (hj : j ≤ k)
    {x z : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ annulusClosure d)
    (hz : z ∈ ball x (1 / 12 : ℝ)) :
    ‖iteratedFDeriv ℝ (j + 1) (sphereRadExt d f) z‖ ≤
      (4 : ℝ) ^ (k + 1) * sphereCkNorm d (k + 1) f := by
  have hz_open : z ∈ annulusOpen d := ball_subset_annulusOpen_of_mem_annulusClosure hx hz
  have hz0 : z ≠ 0 := ne_zero_of_mem_annulusOpen hz_open
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let S : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ‖z‖⁻¹ • ContinuousLinearMap.id ℝ _
  let T : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ‖z‖ • ContinuousLinearMap.id ℝ _
  have hS_apply : ∀ w, S w = ‖z‖⁻¹ • w := fun w ↦ by simp [S]
  have hT_apply : ∀ w, T w = ‖z‖ • w := fun w ↦ by simp [T]
  have hST : Function.RightInverse T S := fun w ↦ by
    rw [hS_apply, hT_apply, smul_smul, inv_mul_cancel₀ hzn_pos.ne', one_smul]
  have hcomp : sphereRadExt d f = sphereRadExt d f ∘ S := funext fun w ↦ by
    change sphereRadExt d f w = sphereRadExt d f (S w)
    rw [hS_apply]
    exact (sphereRadExt_smul_of_pos f (inv_pos.mpr hzn_pos) w).symm
  have hSz_sphere : S z ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, hS_apply]
    exact norm_smul_inv_norm hz0
  have hS_norm : ‖S‖ ≤ 4 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ by
    rw [hS_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv_le : ‖z‖⁻¹ ≤ 4 :=
      inv_le_of_inv_le₀ (by norm_num) (by linarith [hz_open.1])
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg w)
  have hbound : ‖iteratedFDeriv ℝ (j + 1) (sphereRadExt d f ∘ S) z‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) (sphereRadExt d f) (S z)‖ * ‖S‖ ^ (j + 1) :=
    S.norm_iteratedFDeriv_comp_right_le_of_rightInverse T hST (sphereRadExt d f) z (j + 1)
  rw [← hcomp] at hbound
  have hpow : ‖S‖ ^ (j + 1) ≤ (4 : ℝ) ^ (k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg _) hS_norm _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj))
  calc ‖iteratedFDeriv ℝ (j + 1) (sphereRadExt d f) z‖
      ≤ ‖iteratedFDeriv ℝ (j + 1) (sphereRadExt d f) (S z)‖ * ‖S‖ ^ (j + 1) := hbound
    _ ≤ sphereCkNorm d (k + 1) f * (4 : ℝ) ^ (k + 1) :=
        mul_le_mul (norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hf (Nat.succ_le_succ hj)
          (sphere_subset_annulusClosure d hSz_sphere)) hpow (by positivity)
          (sphereCkNorm_nonneg d (k + 1) f)
    _ = (4 : ℝ) ^ (k + 1) * sphereCkNorm d (k + 1) f := mul_comm _ _

private theorem holder_bound_of_hasSphereCkReg_succ {d k j : ℕ} {α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : HasSphereCkReg d (k + 1) f) (hj : j ≤ k) :
    ∀ x ∈ annulusClosure d, ∀ y ∈ annulusClosure d,
      ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖ ≤
        max ((4 : ℝ) ^ (k + 1)) 24 * sphereCkNorm d (k + 1) f * ‖x - y‖ ^ α := by
  intro x hx y hy
  set C := max ((4 : ℝ) ^ (k + 1)) 24
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hf_on := (hasSphereCkReg_iff _ _ _).mp hf
  by_cases hxy : ‖x - y‖ < (1 / 12 : ℝ)
  · have hy_ball : y ∈ ball x (1 / 12 : ℝ) := by rwa [mem_ball, dist_eq_norm, norm_sub_rev]
    have hdiff : ∀ z ∈ ball x (1 / 12 : ℝ),
        DifferentiableAt ℝ (iteratedFDeriv ℝ j (sphereRadExt d f)) z := fun z hz ↦
      ((hf_on.contDiffAt ((isOpen_annulusOpen d).mem_nhds
        (ball_subset_annulusOpen_of_mem_annulusClosure hx hz))).iteratedFDeriv_right
        (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
    have hbd : ∀ z ∈ ball x (1 / 12 : ℝ),
        ‖fderiv ℝ (iteratedFDeriv ℝ j (sphereRadExt d f)) z‖ ≤
          (4 : ℝ) ^ (k + 1) * sphereCkNorm d (k + 1) f := fun z hz ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      exact norm_iteratedFDeriv_sphereRadExt_on_ball_le hf hj hx hz
    have hmv := (convex_ball x (1 / 12 : ℝ)).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (mem_ball_self (by norm_num)) hy_ball
    rw [norm_sub_rev (iteratedFDeriv ℝ j (sphereRadExt d f) y), norm_sub_rev y x] at hmv
    have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
      rcases eq_or_ne (x - y) 0 with h0 | hne
      · rw [h0, norm_zero]
        exact Real.rpow_nonneg le_rfl _
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hne) (by linarith) hα1
    exact hmv.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sphereCkNorm_nonneg d (k + 1) f)) hrpow (norm_nonneg _)
      (mul_nonneg hC_pos.le (sphereCkNorm_nonneg d (k + 1) f)))
  · push Not at hxy
    have hfk : HasSphereCkReg d k f := hf.of_le (Nat.le_succ k)
    have htri :
        ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖ ≤
          2 * sphereCkNorm d (k + 1) f := by
      calc ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖
          ≤ ‖iteratedFDeriv ℝ j (sphereRadExt d f) x‖ +
              ‖iteratedFDeriv ℝ j (sphereRadExt d f) y‖ := norm_sub_le _ _
        _ ≤ sphereCkNorm d k f + sphereCkNorm d k f := add_le_add
            (norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hfk hj hx)
            (norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hfk hj hy)
        _ = 2 * sphereCkNorm d k f := (two_mul _).symm
        _ ≤ 2 * sphereCkNorm d (k + 1) f :=
            mul_le_mul_of_nonneg_left (sphereCkNorm_mono (Nat.le_succ k) f) (by norm_num)
    have h12 : (1 : ℝ) ≤ 12 * ‖x - y‖ ^ α := by
      have h1 : (1 / 12 : ℝ) ≤ (1 / 12 : ℝ) ^ α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num) hα1
      have h2 : (1 / 12 : ℝ) ^ α ≤ ‖x - y‖ ^ α :=
        Real.rpow_le_rpow (by norm_num) hxy hα0.le
      linarith
    calc ‖iteratedFDeriv ℝ j (sphereRadExt d f) x - iteratedFDeriv ℝ j (sphereRadExt d f) y‖
        ≤ 2 * sphereCkNorm d (k + 1) f := htri
      _ ≤ 2 * sphereCkNorm d (k + 1) f * (12 * ‖x - y‖ ^ α) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) (sphereCkNorm_nonneg d (k + 1) f)) h12
      _ = 24 * sphereCkNorm d (k + 1) f * ‖x - y‖ ^ α := by ring
      _ ≤ C * sphereCkNorm d (k + 1) f * ‖x - y‖ ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (sphereCkNorm_nonneg d (k + 1) f)) (Real.rpow_nonneg (norm_nonneg _) α)

theorem HasSphereHolderReg.of_hasSphereCkReg_succ {d k : ℕ} {α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : HasSphereCkReg d (k + 1) f) :
    HasSphereHolderReg d k α f := by
  rw [hasSphereHolderReg_iff]
  refine ⟨hα0, hα1, hf.of_le (Nat.le_succ k), fun j hj ↦ ?_⟩
  exact ⟨max ((4 : ℝ) ^ (k + 1)) 24 * sphereCkNorm d (k + 1) f,
    mul_nonneg (le_trans (by norm_num) (le_max_right _ _)) (sphereCkNorm_nonneg d (k + 1) f),
    holder_bound_of_hasSphereCkReg_succ hα0 hα1 hf hj⟩

theorem exists_sphereHolderNorm_le_sphereCkNorm_succ (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F),
      HasSphereCkReg d (k + 1) f → sphereHolderNorm d k α f ≤ C * sphereCkNorm d (k + 1) f := by
  let C0 := max ((4 : ℝ) ^ (k + 1)) 24
  refine ⟨1 + ((k + 1 : ℕ) : ℝ) * C0, by positivity, fun {α} hα0 hα1 {F} _ _ f hf ↦ ?_⟩
  rw [sphereHolderNorm_def]
  have h1 : sphereCkNorm d k f ≤ sphereCkNorm d (k + 1) f := sphereCkNorm_mono (Nat.le_succ k) f
  have h2 : ∑ j ∈ Finset.range (k + 1),
      sphereHolderSeminorm d α (iteratedFDeriv ℝ j (sphereRadExt d f)) ≤
      ((k + 1 : ℕ) : ℝ) * C0 * sphereCkNorm d (k + 1) f := by
    calc ∑ j ∈ Finset.range (k + 1),
          sphereHolderSeminorm d α (iteratedFDeriv ℝ j (sphereRadExt d f))
        ≤ ∑ _j ∈ Finset.range (k + 1), C0 * sphereCkNorm d (k + 1) f := by
          refine Finset.sum_le_sum fun j hj ↦ sphereHolderSeminorm_le_of_bound
            (mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
              (sphereCkNorm_nonneg d (k + 1) f))
            (holder_bound_of_hasSphereCkReg_succ hα0 hα1 hf
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = ((k + 1 : ℕ) : ℝ) * C0 * sphereCkNorm d (k + 1) f := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

end SphereCkAndHolder

end PaperLib.SphereSobolev

end

end
