/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DomainPoisson
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereMoments
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Equatorial and Polar Coordinates and Smooth Radial Laplacian on Round Spheres

Under standard Lean axioms, coordinate geometry and radial Laplace–Beltrami calculus on the round
unit sphere
`S^n ⊆ E` (`Module.finrank ℝ E = n + 1`):

1. **Equatorial and polar coordinates on `S^n`**: distance to the equator `sphereEquatorialDist`,
   polar distance `spherePolarDist`, closed and open equatorial tubes `sphereEquatorialTube` and
   `sphereEquatorialOpenTube`, polar open balls `spherePolarOpenBall`, `interior`/`closure`/
   `frontier`, characterizations, equivalence with intrinsic `riemannianEDist` (via
   `TauCeti.Manifold.riemannianEDist_sphere_eq_arccos`), infimum distance realization to the
   equator `{y | ⟪pN, y⟫ = 0}`, and concrete non-vacuity witnesses on `S¹ ⊆ ℝ²`.
2. **Smooth radial Laplacian on `S^n`**: the radial sphere identity
   `Δ_{S^n}(f ∘ ⟪pN, ·⟫)(q) = (1 - ⟪pN, q⟫²) f''(⟪pN, q⟫) - n ⟪pN, q⟫ f'(⟪pN, q⟫)`
   (reusing `PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere` and
   `laplaceBeltrami_comp_of_contDiffAt` from `PaperLib.Geometry.Riemannian.DomainPoisson`).

## Main declarations

* `TauCeti.Manifold.sphereEquatorialDist`, `TauCeti.Manifold.spherePolarDist`,
  `TauCeti.Manifold.sphereEquatorialTube`, `TauCeti.Manifold.sphereEquatorialOpenTube`,
  `TauCeti.Manifold.spherePolarOpenBall`.
* `TauCeti.Manifold.interior_sphereEquatorialTube`,
  `TauCeti.Manifold.closure_sphereEquatorialOpenTube`,
  `TauCeti.Manifold.frontier_sphereEquatorialOpenTube`,
  `TauCeti.Manifold.frontier_sphereEquatorialTube`,
  `TauCeti.Manifold.closure_spherePolarOpenBall`,
  `TauCeti.Manifold.frontier_spherePolarOpenBall`.
* `TauCeti.Manifold.riemannianEDist_sphere_eq_ofReal_spherePolarDist`,
  `TauCeti.Manifold.mem_spherePolarOpenBall_iff_riemannianEDist_lt`,
  `TauCeti.Manifold.sphereEquatorialDist_eq_sInf_arccos`,
  `TauCeti.Manifold.ofReal_sphereEquatorialDist_eq_iInf_riemannianEDist`.
* `TauCeti.Manifold.laplaceBeltrami_comp_inner_coe_sphere`.
* `TauCeti.Manifold.sphereEquatorialOpenTube_circle_witness`,
  `TauCeti.Manifold.spherePolarOpenBall_circle_witness`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set Topology
open TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Equatorial and Polar Coordinates on Unit Spheres -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_inner_coe_sphere_le_one (pN x : sphere (0 : E) 1) :
    |⟪(pN : E), (x : E)⟫_ℝ| ≤ 1 := by
  have hcs := abs_real_inner_le_norm (pN : E) (x : E)
  rwa [mem_sphere_zero_iff_norm.mp pN.2, mem_sphere_zero_iff_norm.mp x.2, mul_one] at hcs

private lemma inner_coe_sphere_mem_Icc (pN x : sphere (0 : E) 1) :
    ⟪(pN : E), (x : E)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_inner_coe_sphere_le_one pN x)

/-- Distance on the unit sphere from `x` to the equator orthogonal to `pN`, defined as
`arcsin |⟪pN, x⟫|`. -/
def sphereEquatorialDist (pN x : sphere (0 : E) 1) : ℝ :=
  Real.arcsin |⟪(pN : E), (x : E)⟫_ℝ|

/-- Definitional unfolding of `TauCeti.Manifold.sphereEquatorialDist`. -/
theorem sphereEquatorialDist_def (pN x : sphere (0 : E) 1) :
    sphereEquatorialDist pN x = Real.arcsin |⟪(pN : E), (x : E)⟫_ℝ| := by
  rw [sphereEquatorialDist]

/-- Evaluation formula for `TauCeti.Manifold.sphereEquatorialDist`. -/
@[simp, grind =]
theorem sphereEquatorialDist_apply (pN x : sphere (0 : E) 1) :
    sphereEquatorialDist pN x = Real.arcsin |⟪(pN : E), (x : E)⟫_ℝ| := by
  rw [sphereEquatorialDist]

/-- Polar geodesic distance on the unit sphere from `pN` to `x`, defined as `arccos ⟪pN, x⟫`. -/
def spherePolarDist (pN x : sphere (0 : E) 1) : ℝ :=
  Real.arccos ⟪(pN : E), (x : E)⟫_ℝ

/-- Definitional unfolding of `TauCeti.Manifold.spherePolarDist`. -/
theorem spherePolarDist_def (pN x : sphere (0 : E) 1) :
    spherePolarDist pN x = Real.arccos ⟪(pN : E), (x : E)⟫_ℝ := by
  rw [spherePolarDist]

/-- Evaluation formula for `TauCeti.Manifold.spherePolarDist`. -/
@[simp, grind =]
theorem spherePolarDist_apply (pN x : sphere (0 : E) 1) :
    spherePolarDist pN x = Real.arccos ⟪(pN : E), (x : E)⟫_ℝ := by
  rw [spherePolarDist]

/-- Closed equatorial tube of radius `δ` around the equator orthogonal to `pN`. -/
def sphereEquatorialTube (pN : sphere (0 : E) 1) (δ : ℝ) : Set (sphere (0 : E) 1) :=
  {x | sphereEquatorialDist pN x ≤ δ}

/-- Definitional unfolding of `TauCeti.Manifold.sphereEquatorialTube`. -/
theorem sphereEquatorialTube_def (pN : sphere (0 : E) 1) (δ : ℝ) :
    sphereEquatorialTube pN δ = {x | sphereEquatorialDist pN x ≤ δ} := by
  rw [sphereEquatorialTube]

/-- Membership in `TauCeti.Manifold.sphereEquatorialTube`. -/
@[simp, grind =]
theorem mem_sphereEquatorialTube {pN x : sphere (0 : E) 1} {δ : ℝ} :
    x ∈ sphereEquatorialTube pN δ ↔ sphereEquatorialDist pN x ≤ δ := by
  rw [sphereEquatorialTube_def]; rfl

/-- Open equatorial tube of radius `δ` around the equator orthogonal to `pN`. -/
def sphereEquatorialOpenTube (pN : sphere (0 : E) 1) (δ : ℝ) : Set (sphere (0 : E) 1) :=
  {x | sphereEquatorialDist pN x < δ}

/-- Definitional unfolding of `TauCeti.Manifold.sphereEquatorialOpenTube`. -/
theorem sphereEquatorialOpenTube_def (pN : sphere (0 : E) 1) (δ : ℝ) :
    sphereEquatorialOpenTube pN δ = {x | sphereEquatorialDist pN x < δ} := by
  rw [sphereEquatorialOpenTube]

/-- Membership in `TauCeti.Manifold.sphereEquatorialOpenTube`. -/
@[simp, grind =]
theorem mem_sphereEquatorialOpenTube {pN x : sphere (0 : E) 1} {δ : ℝ} :
    x ∈ sphereEquatorialOpenTube pN δ ↔ sphereEquatorialDist pN x < δ := by
  rw [sphereEquatorialOpenTube_def]; rfl

/-- Open polar geodesic ball of radius `r` centered at `pN`. -/
def spherePolarOpenBall (pN : sphere (0 : E) 1) (r : ℝ) : Set (sphere (0 : E) 1) :=
  {x | spherePolarDist pN x < r}

/-- Definitional unfolding of `TauCeti.Manifold.spherePolarOpenBall`. -/
theorem spherePolarOpenBall_def (pN : sphere (0 : E) 1) (r : ℝ) :
    spherePolarOpenBall pN r = {x | spherePolarDist pN x < r} := by
  rw [spherePolarOpenBall]

/-- Membership in `TauCeti.Manifold.spherePolarOpenBall`. -/
@[simp, grind =]
theorem mem_spherePolarOpenBall {pN x : sphere (0 : E) 1} {r : ℝ} :
    x ∈ spherePolarOpenBall pN r ↔ spherePolarDist pN x < r := by
  rw [spherePolarOpenBall_def]; rfl

/-- Nonnegativity of `sphereEquatorialDist`. -/
theorem sphereEquatorialDist_nonneg (pN x : sphere (0 : E) 1) :
    0 ≤ sphereEquatorialDist pN x := by
  rw [sphereEquatorialDist_apply, Real.arcsin_nonneg]; exact abs_nonneg _

/-- Upper bound `π / 2` for `sphereEquatorialDist`. -/
theorem sphereEquatorialDist_le_pi_div_two (pN x : sphere (0 : E) 1) :
    sphereEquatorialDist pN x ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- `sphereEquatorialDist` takes values in `[0, π / 2]`. -/
theorem sphereEquatorialDist_mem_Icc (pN x : sphere (0 : E) 1) :
    sphereEquatorialDist pN x ∈ Icc 0 (Real.pi / 2) :=
  ⟨sphereEquatorialDist_nonneg pN x, sphereEquatorialDist_le_pi_div_two pN x⟩

/-- Sine of `sphereEquatorialDist` equals `|⟪pN, x⟫|`. -/
theorem sin_sphereEquatorialDist (pN x : sphere (0 : E) 1) :
    Real.sin (sphereEquatorialDist pN x) = |⟪(pN : E), (x : E)⟫_ℝ| :=
  Real.sin_arcsin (by linarith [abs_nonneg ⟪(pN : E), (x : E)⟫_ℝ])
    (abs_inner_coe_sphere_le_one pN x)

/-- Cosine of `sphereEquatorialDist` equals `√(1 - ⟪pN, x⟫²)`. -/
theorem cos_sphereEquatorialDist (pN x : sphere (0 : E) 1) :
    Real.cos (sphereEquatorialDist pN x) = Real.sqrt (1 - ⟪(pN : E), (x : E)⟫_ℝ ^ 2) := by
  rw [sphereEquatorialDist_apply, Real.cos_arcsin, sq_abs]

theorem sphereEquatorialDist_eq_zero_iff (pN x : sphere (0 : E) 1) :
    sphereEquatorialDist pN x = 0 ↔ ⟪(pN : E), (x : E)⟫_ℝ = 0 := by
  rw [sphereEquatorialDist_apply, Real.arcsin_eq_zero_iff, abs_eq_zero]

theorem sphereEquatorialDist_le_iff {pN x : sphere (0 : E) 1} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2) :
    sphereEquatorialDist pN x ≤ δ ↔ |⟪(pN : E), (x : E)⟫_ℝ| ≤ Real.sin δ := by
  rw [← sin_sphereEquatorialDist pN x]
  have hs := sphereEquatorialDist_mem_Icc pN x
  exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    ⟨by linarith [Real.pi_pos], hδpi⟩).symm

theorem sphereEquatorialDist_lt_iff {pN x : sphere (0 : E) 1} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2) :
    sphereEquatorialDist pN x < δ ↔ |⟪(pN : E), (x : E)⟫_ℝ| < Real.sin δ := by
  rw [← sin_sphereEquatorialDist pN x]
  have hs := sphereEquatorialDist_mem_Icc pN x
  exact (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    ⟨by linarith [Real.pi_pos], hδpi⟩).symm

theorem sphereEquatorialDist_eq_iff {pN x : sphere (0 : E) 1} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2) :
    sphereEquatorialDist pN x = δ ↔ |⟪(pN : E), (x : E)⟫_ℝ| = Real.sin δ := by
  simp only [le_antisymm_iff, sphereEquatorialDist_le_iff hδ0 hδpi,
    ← not_lt, sphereEquatorialDist_lt_iff hδ0 hδpi]

theorem mem_sphereEquatorialTube_iff_abs_inner_le {pN x : sphere (0 : E) 1} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2) :
    x ∈ sphereEquatorialTube pN δ ↔ |⟪(pN : E), (x : E)⟫_ℝ| ≤ Real.sin δ :=
  sphereEquatorialDist_le_iff hδ0 hδpi

theorem mem_sphereEquatorialOpenTube_iff_abs_inner_lt {pN x : sphere (0 : E) 1} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2) :
    x ∈ sphereEquatorialOpenTube pN δ ↔ |⟪(pN : E), (x : E)⟫_ℝ| < Real.sin δ :=
  sphereEquatorialDist_lt_iff hδ0 hδpi

/-- Nonnegativity of `spherePolarDist`. -/
theorem spherePolarDist_nonneg (pN x : sphere (0 : E) 1) : 0 ≤ spherePolarDist pN x :=
  Real.arccos_nonneg _

/-- Upper bound `π` for `spherePolarDist`. -/
theorem spherePolarDist_le_pi (pN x : sphere (0 : E) 1) : spherePolarDist pN x ≤ Real.pi :=
  Real.arccos_le_pi _

/-- `spherePolarDist` takes values in `[0, π]`. -/
theorem spherePolarDist_mem_Icc (pN x : sphere (0 : E) 1) :
    spherePolarDist pN x ∈ Icc 0 Real.pi :=
  ⟨spherePolarDist_nonneg pN x, spherePolarDist_le_pi pN x⟩

/-- Cosine of `spherePolarDist` equals `⟪pN, x⟫`. -/
theorem cos_spherePolarDist (pN x : sphere (0 : E) 1) :
    Real.cos (spherePolarDist pN x) = ⟪(pN : E), (x : E)⟫_ℝ :=
  Real.cos_arccos (inner_coe_sphere_mem_Icc pN x).1 (inner_coe_sphere_mem_Icc pN x).2

theorem spherePolarDist_lt_iff {pN x : sphere (0 : E) 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    spherePolarDist pN x < r ↔ Real.cos r < ⟪(pN : E), (x : E)⟫_ℝ := by
  rw [← cos_spherePolarDist pN x]
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hr0, hrpi⟩ (spherePolarDist_mem_Icc pN x)).symm

theorem spherePolarDist_le_iff {pN x : sphere (0 : E) 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    spherePolarDist pN x ≤ r ↔ Real.cos r ≤ ⟪(pN : E), (x : E)⟫_ℝ := by
  rw [← cos_spherePolarDist pN x]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩ (spherePolarDist_mem_Icc pN x)).symm

theorem spherePolarDist_eq_iff {pN x : sphere (0 : E) 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    spherePolarDist pN x = r ↔ ⟪(pN : E), (x : E)⟫_ℝ = Real.cos r := by
  simp only [le_antisymm_iff, spherePolarDist_le_iff hr0 hrpi,
    ← not_lt, spherePolarDist_lt_iff hr0 hrpi]
  tauto

theorem mem_spherePolarOpenBall_iff_cos_lt {pN x : sphere (0 : E) 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    x ∈ spherePolarOpenBall pN r ↔ Real.cos r < ⟪(pN : E), (x : E)⟫_ℝ :=
  spherePolarDist_lt_iff hr0 hrpi

/-- Continuity of `sphereEquatorialDist pN`. -/
theorem continuous_sphereEquatorialDist (pN : sphere (0 : E) 1) :
    Continuous (sphereEquatorialDist pN) :=
  Real.continuous_arcsin.comp (continuous_abs.comp (continuous_const.inner continuous_subtype_val))

/-- Continuity of `spherePolarDist pN`. -/
theorem continuous_spherePolarDist (pN : sphere (0 : E) 1) :
    Continuous (spherePolarDist pN) :=
  Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)

/-- Closed equatorial tubes are closed subsets of the unit sphere. -/
theorem isClosed_sphereEquatorialTube (pN : sphere (0 : E) 1) (δ : ℝ) :
    IsClosed (sphereEquatorialTube pN δ) :=
  isClosed_le (continuous_sphereEquatorialDist pN) continuous_const

/-- Open equatorial tubes are open subsets of the unit sphere. -/
theorem isOpen_sphereEquatorialOpenTube (pN : sphere (0 : E) 1) (δ : ℝ) :
    IsOpen (sphereEquatorialOpenTube pN δ) :=
  isOpen_lt (continuous_sphereEquatorialDist pN) continuous_const

/-- Open polar balls are open subsets of the unit sphere. -/
theorem isOpen_spherePolarOpenBall (pN : sphere (0 : E) 1) (r : ℝ) :
    IsOpen (spherePolarOpenBall pN r) :=
  isOpen_lt (continuous_spherePolarDist pN) continuous_const

private lemma norm_sub_proj_sq (pN x : sphere (0 : E) 1) :
    ‖(x : E) - ⟪(pN : E), (x : E)⟫_ℝ • (pN : E)‖ ^ 2 = 1 - ⟪(pN : E), (x : E)⟫_ℝ ^ 2 := by
  let c : ℝ := ⟪(pN : E), (x : E)⟫_ℝ
  have hp : ⟪(pN : E), (pN : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp pN.2, one_pow]
  have hx : ⟪(x : E), (x : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
  have hcomm : ⟪(x : E), (pN : E)⟫_ℝ = c := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hp, hx, hcomm]
  dsimp only [c]; ring

private lemma exists_ortho_unit_and_decomp {pN x : sphere (0 : E) 1}
    (habs : |⟪(pN : E), (x : E)⟫_ℝ| < 1) :
    ∃ u : sphere (0 : E) 1, ⟪(pN : E), (u : E)⟫_ℝ = 0 ∧
      (x : E) = ⟪(pN : E), (x : E)⟫_ℝ • (pN : E) +
        Real.sqrt (1 - ⟪(pN : E), (x : E)⟫_ℝ ^ 2) • (u : E) := by
  let c : ℝ := ⟪(pN : E), (x : E)⟫_ℝ
  let w : E := (x : E) - c • (pN : E)
  have hp : ⟪(pN : E), (pN : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp pN.2, one_pow]
  have hwp : ⟪(pN : E), w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hp, mul_one, c, sub_self]
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := norm_sub_proj_sq pN x
  have hc_sq : c ^ 2 < 1 := by simpa [sq_abs] using sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ by rw [h, norm_zero] at hw_sq; nlinarith
  let u : sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hw_pos.ne']⟩
  refine ⟨u, by simp [u, inner_smul_right, hwp], ?_⟩
  rw [← hw_sq, Real.sqrt_sq hw_pos.le]
  simp only [u, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]; dsimp only [w, c]; abel

private lemma exists_meridian_through {pN x : sphere (0 : E) 1}
    (habs : |⟪(pN : E), (x : E)⟫_ℝ| < 1) :
    ∃ γ : ℝ → sphere (0 : E) 1, Continuous γ ∧ γ (spherePolarDist pN x) = x ∧
      ∀ θ, ⟪(pN : E), (γ θ : E)⟫_ℝ = Real.cos θ := by
  obtain ⟨u, hu, hdecomp⟩ := exists_ortho_unit_and_decomp habs
  let γ : ℝ → sphere (0 : E) 1 := fun θ ↦
    ⟨Real.cos θ • (pN : E) + Real.sin θ • (u : E),
      mem_sphere_zero_iff_norm.mpr (TauCeti.norm_cos_smul_add_sin_smul pN u hu θ)⟩
  refine ⟨γ, Continuous.subtype_mk ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)) _, Subtype.ext ?_, fun θ ↦ ?_⟩
  · dsimp only [γ]; rw [cos_spherePolarDist, spherePolarDist_apply, Real.sin_arccos, ← hdecomp]
  · simp [γ, inner_add_right, real_inner_smul_right, hu]

private lemma cos_pi_div_two_add (α : ℝ) : Real.cos (Real.pi / 2 + α) = -Real.sin α := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma meridian_seq_tendsto {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} (hγ : Continuous γ) (θ₀ s : ℝ) :
    Tendsto (fun k : ℕ ↦ γ (θ₀ + s / ((k : ℝ) + 1))) atTop (𝓝 (γ θ₀)) := by
  have ht : Tendsto (fun k : ℕ ↦ θ₀ + s / ((k : ℝ) + 1)) atTop (𝓝 (θ₀ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [add_zero] at ht
  exact hγ.continuousAt.tendsto.comp ht

private lemma exists_equatorial_perturb_seq (pN x : sphere (0 : E) 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) (heq : sphereEquatorialDist pN x = δ)
    (a : ℝ) (ha : ∀ k : ℕ, δ + a / ((k : ℝ) + 1) ∈ Ioo 0 (Real.pi / 2)) :
    ∃ y : ℕ → sphere (0 : E) 1, Tendsto y atTop (𝓝 x) ∧
      ∀ k : ℕ, sphereEquatorialDist pN (y k) = δ + a / ((k : ℝ) + 1) := by
  have habs : |⟪(pN : E), (x : E)⟫_ℝ| = Real.sin δ :=
    (sphereEquatorialDist_eq_iff hδ0.le hδpi.le).mp heq
  have habs_lt : |⟪(pN : E), (x : E)⟫_ℝ| < 1 := by
    rw [habs]
    exact (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hδpi.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hδpi).trans_eq Real.sin_pi_div_two
  obtain ⟨γ, hγ_cont, hγ0, hγ_in⟩ := exists_meridian_through habs_lt
  let θ₀ : ℝ := spherePolarDist pN x
  have hcos_abs : |Real.cos θ₀| = Real.sin δ := by rw [← habs, ← cos_spherePolarDist pN x]
  let s : ℝ := if 0 ≤ Real.cos θ₀ then -a else a
  refine ⟨fun k ↦ γ (θ₀ + s / ((k : ℝ) + 1)), hγ0 ▸ meridian_seq_tendsto hγ_cont θ₀ s, fun k ↦ ?_⟩
  have hk := ha k
  have hk1 : 0 < δ + a / ((k : ℝ) + 1) := hk.1
  have hk2 : δ + a / ((k : ℝ) + 1) < Real.pi / 2 := hk.2
  rw [sphereEquatorialDist_eq_iff hk1.le hk2.le, hγ_in]
  rcases le_or_gt 0 (Real.cos θ₀) with hcos0 | hcos0
  · have hs : s = -a := by simp [s, hcos0]
    have hθ : θ₀ = Real.pi / 2 - δ := Real.strictAntiOn_cos.injOn (spherePolarDist_mem_Icc pN x)
      ⟨by linarith, by linarith⟩
      (by rw [Real.cos_pi_div_two_sub, ← hcos_abs, abs_of_nonneg hcos0])
    have harg : θ₀ + s / ((k : ℝ) + 1) = Real.pi / 2 - (δ + a / ((k : ℝ) + 1)) := by
      rw [hs, hθ]; ring
    rw [harg, Real.cos_pi_div_two_sub,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hk1 (by linarith))]
  · have hs : s = a := by simp [s, not_le.mpr hcos0]
    have hθ : θ₀ = Real.pi / 2 + δ := Real.strictAntiOn_cos.injOn (spherePolarDist_mem_Icc pN x)
      ⟨by linarith, by linarith⟩
      (by rw [cos_pi_div_two_add, ← hcos_abs, abs_of_neg hcos0, neg_neg])
    have harg : θ₀ + s / ((k : ℝ) + 1) = Real.pi / 2 + (δ + a / ((k : ℝ) + 1)) := by
      rw [hs, hθ]; ring
    rw [harg, cos_pi_div_two_add, abs_neg,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hk1 (by linarith))]

/-- The interior of the closed equatorial tube of radius `δ ∈ (0, π / 2)` is the open
equatorial tube. -/
theorem interior_sphereEquatorialTube (pN : sphere (0 : E) 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    interior (sphereEquatorialTube pN δ) = sphereEquatorialOpenTube pN δ := by
  refine subset_antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ h ↦ mem_sphereEquatorialTube.mpr (le_of_lt h))
      (isOpen_sphereEquatorialOpenTube pN δ))
  rcases lt_or_eq_of_le (mem_sphereEquatorialTube.mp (interior_subset hx)) with hlt | heq
  · exact hlt
  · exfalso
    let a : ℝ := (Real.pi / 2 - δ) / 2
    have ha0 : 0 < a := by positivity
    obtain ⟨y, hy_lim, hy_dist⟩ := exists_equatorial_perturb_seq pN x hδ0 hδpi heq a fun k ↦ by
      have h1 : 0 < a / ((k : ℝ) + 1) := div_pos ha0 (by positivity)
      have h2 : a / ((k : ℝ) + 1) ≤ a :=
        div_le_self ha0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp only [a] at h2; exact ⟨by linarith, by linarith⟩
    obtain ⟨k, hk⟩ := (hy_lim.eventually (mem_interior_iff_mem_nhds.mp hx)).exists
    have hmem : sphereEquatorialDist pN (y k) ≤ δ := mem_sphereEquatorialTube.mp hk
    rw [hy_dist] at hmem
    have : 0 < a / ((k : ℝ) + 1) := div_pos ha0 (by positivity)
    linarith

/-- The closure of the open equatorial tube of radius `δ ∈ (0, π / 2)` is the closed
equatorial tube. -/
theorem closure_sphereEquatorialOpenTube (pN : sphere (0 : E) 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    closure (sphereEquatorialOpenTube pN δ) = sphereEquatorialTube pN δ := by
  refine subset_antisymm
    ((isClosed_sphereEquatorialTube pN δ).closure_subset_iff.mpr fun _ h ↦
      mem_sphereEquatorialTube.mpr (le_of_lt h))
    fun x hx ↦ ?_
  rcases lt_or_eq_of_le (mem_sphereEquatorialTube.mp hx) with hlt | heq
  · exact subset_closure hlt
  · obtain ⟨y, hy_lim, hy_dist⟩ := exists_equatorial_perturb_seq pN x hδ0 hδpi heq (-(δ / 2))
      fun k ↦ by
        have h1 : 0 < (δ / 2) / ((k : ℝ) + 1) := div_pos (by positivity) (by positivity)
        have h2 : (δ / 2) / ((k : ℝ) + 1) ≤ δ / 2 :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rw [neg_div]; exact ⟨by linarith, by linarith⟩
    refine mem_closure_of_tendsto hy_lim (Eventually.of_forall fun k ↦ ?_)
    rw [mem_sphereEquatorialOpenTube, hy_dist, neg_div]
    have : 0 < (δ / 2) / ((k : ℝ) + 1) := div_pos (by positivity) (by positivity)
    linarith

/-- The frontier of the open equatorial tube of radius `δ ∈ (0, π / 2)` is the level set
`{x | sphereEquatorialDist pN x = δ}`. -/
theorem frontier_sphereEquatorialOpenTube (pN : sphere (0 : E) 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    frontier (sphereEquatorialOpenTube pN δ) = {x | sphereEquatorialDist pN x = δ} := by
  rw [frontier, closure_sphereEquatorialOpenTube pN hδ0 hδpi,
    (isOpen_sphereEquatorialOpenTube pN δ).interior_eq]
  ext x; simp [le_antisymm_iff]

/-- The frontier of the closed equatorial tube of radius `δ ∈ (0, π / 2)` is the level set
`{x | sphereEquatorialDist pN x = δ}`. -/
theorem frontier_sphereEquatorialTube (pN : sphere (0 : E) 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    frontier (sphereEquatorialTube pN δ) = {x | sphereEquatorialDist pN x = δ} := by
  rw [frontier, (isClosed_sphereEquatorialTube pN δ).closure_eq,
    interior_sphereEquatorialTube pN hδ0 hδpi]
  ext x; simp [le_antisymm_iff]

/-- The closure of the open polar ball of radius `r ∈ (0, π)` is
`{x | spherePolarDist pN x ≤ r}`. -/
theorem closure_spherePolarOpenBall (pN : sphere (0 : E) 1) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) :
    closure (spherePolarOpenBall pN r) = {x | spherePolarDist pN x ≤ r} := by
  refine subset_antisymm
    ((isClosed_le (continuous_spherePolarDist pN) continuous_const).closure_subset_iff.mpr
      fun _ h ↦ le_of_lt (mem_spherePolarOpenBall.mp h))
    fun x hx ↦ ?_
  rcases lt_or_eq_of_le (show spherePolarDist pN x ≤ r from hx) with hlt | heq
  · exact subset_closure hlt
  · have habs_lt : |⟪(pN : E), (x : E)⟫_ℝ| < 1 := by
      rw [(spherePolarDist_eq_iff hr0.le hrpi.le).mp heq]
      exact abs_lt.mpr ⟨(Real.strictAntiOn_cos ⟨hr0.le, hrpi.le⟩ ⟨by positivity, le_rfl⟩
        hrpi).trans_eq' Real.cos_pi, (Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩
        ⟨hr0.le, hrpi.le⟩ hr0).trans_eq Real.cos_zero⟩
    obtain ⟨γ, hγ_cont, hγ0, hγ_in⟩ := exists_meridian_through habs_lt
    rw [← hγ0, heq]
    refine mem_closure_of_tendsto (meridian_seq_tendsto hγ_cont r (-(r / 2)))
      (Eventually.of_forall fun k ↦ ?_)
    rw [mem_spherePolarOpenBall_iff_cos_lt hr0.le hrpi.le, hγ_in, neg_div]
    have h1 : 0 < (r / 2) / ((k : ℝ) + 1) := div_pos (by positivity) (by positivity)
    have h2 : (r / 2) / ((k : ℝ) + 1) ≤ r / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hr0.le, hrpi.le⟩ (by linarith)

/-- The frontier of the open polar ball of radius `r ∈ (0, π)` is
`{x | spherePolarDist pN x = r}`. -/
theorem frontier_spherePolarOpenBall (pN : sphere (0 : E) 1) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) :
    frontier (spherePolarOpenBall pN r) = {x | spherePolarDist pN x = r} := by
  rw [frontier, closure_spherePolarOpenBall pN hr0 hrpi,
    (isOpen_spherePolarOpenBall pN r).interior_eq]
  ext x; simp [le_antisymm_iff]

section IntrinsicDistance

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

private lemma exists_unit_ortho {y : sphere (0 : E) 1} (hn : 1 ≤ n) :
    ∃ u : sphere (0 : E) 1, ⟪(y : E), (u : E)⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_eq_succ (Fact.out (p := Module.finrank ℝ E = n + 1))
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hdim : 0 < Module.finrank ℝ (Submodule.span ℝ {(y : E)})ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {(y : E)})
    have hspan : Module.finrank ℝ (Submodule.span ℝ {(y : E)}) = 1 :=
      finrank_span_singleton (by intro h; rw [h, norm_zero] at hy; norm_num at hy)
    rw [hspan, Fact.out (p := Module.finrank ℝ E = n + 1)] at hsum; omega
  have hnt : Nontrivial (Submodule.span ℝ {(y : E)})ᗮ := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : (Submodule.span ℝ {(y : E)})ᗮ)
  have hv_norm : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hv_ne)
  refine ⟨⟨‖(v : E)‖⁻¹ • (v : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hv_norm]⟩, ?_⟩
  simp [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2]

private lemma sphere_riemannianEDist_eq_arccos_gen (hm : 1 ≤ n)
    (y₁ y₂ : sphere (0 : E) 1) :
    riemannianEDist (𝓡 n) y₁ y₂ = ENNReal.ofReal (Real.arccos ⟪(y₁ : E), (y₂ : E)⟫_ℝ) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_eq_succ (Fact.out (p := Module.finrank ℝ E = n + 1))
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out (p := Module.finrank ℝ E = n + 1)))
  let Φ := b.repr.unitSphereRiemannianIsometry (n := n) (k := n)
  rw [← Φ.riemannianEDist_eq y₁ y₂, riemannianEDist_sphere_eq_arccos hm,
    LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply,
    LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply, b.repr.inner_map_map]

/-- For `1 ≤ n`, the intrinsic Riemannian distance from `x` to `pN` on `S^n ⊆ E` equals
`ENNReal.ofReal (spherePolarDist pN x)`. -/
theorem riemannianEDist_sphere_eq_ofReal_spherePolarDist (hn : 1 ≤ n)
    (pN x : sphere (0 : E) 1) :
    riemannianEDist (𝓡 n) x pN = ENNReal.ofReal (spherePolarDist pN x) := by
  rw [sphere_riemannianEDist_eq_arccos_gen hn x pN, real_inner_comm, spherePolarDist_apply]

/-- For `1 ≤ n` and `0 ≤ r`, `x ∈ spherePolarOpenBall pN r` iff
`riemannianEDist (𝓡 n) x pN < ENNReal.ofReal r`. -/
theorem mem_spherePolarOpenBall_iff_riemannianEDist_lt (hn : 1 ≤ n)
    {pN x : sphere (0 : E) 1} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ spherePolarOpenBall pN r ↔ riemannianEDist (𝓡 n) x pN < ENNReal.ofReal r := by
  rw [mem_spherePolarOpenBall, riemannianEDist_sphere_eq_ofReal_spherePolarDist hn]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ENNReal.ofReal_zero, not_lt_zero, iff_false, not_lt]
    exact spherePolarDist_nonneg pN x
  · rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_ne hr (Ne.symm hr0))]

private lemma sphereEquatorialDist_le_arccos_of_inner_eq_zero {pN x y : sphere (0 : E) 1}
    (hy : ⟪(pN : E), (y : E)⟫_ℝ = 0) :
    sphereEquatorialDist pN x ≤ Real.arccos ⟪(x : E), (y : E)⟫_ℝ := by
  let w : E := (x : E) - ⟪(pN : E), (x : E)⟫_ℝ • (pN : E)
  have hcs : ⟪(x : E), (y : E)⟫_ℝ ≤ Real.sqrt (1 - ⟪(pN : E), (x : E)⟫_ℝ ^ 2) := by
    rw [show ⟪(x : E), (y : E)⟫_ℝ = ⟪w, (y : E)⟫_ℝ by
      simp [w, inner_sub_left, real_inner_smul_left, hy]]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm w (y : E)).trans ?_)
    rw [mem_sphere_zero_iff_norm.mp y.2, mul_one, ← Real.sqrt_sq (norm_nonneg w),
      norm_sub_proj_sq pN x]
  rw [← Real.cos_arccos (inner_coe_sphere_mem_Icc x y).1 (inner_coe_sphere_mem_Icc x y).2,
    ← cos_sphereEquatorialDist pN x] at hcs
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨sphereEquatorialDist_nonneg pN x,
      (sphereEquatorialDist_le_pi_div_two pN x).trans (by linarith [Real.pi_pos])⟩).mp hcs

private lemma exists_equator_pt_eq_sphereEquatorialDist (hn : 1 ≤ n) (pN x : sphere (0 : E) 1) :
    ∃ y : sphere (0 : E) 1, ⟪(pN : E), (y : E)⟫_ℝ = 0 ∧
      Real.arccos ⟪(x : E), (y : E)⟫_ℝ = sphereEquatorialDist pN x := by
  by_cases habs : |⟪(pN : E), (x : E)⟫_ℝ| < 1
  · obtain ⟨u, hu, hdecomp⟩ := exists_ortho_unit_and_decomp habs
    refine ⟨u, hu, ?_⟩
    have hxy : ⟪(x : E), (u : E)⟫_ℝ = Real.sqrt (1 - ⟪(pN : E), (x : E)⟫_ℝ ^ 2) := by
      conv_lhs => rw [hdecomp]
      have huu : ⟪(u : E), (u : E)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu, huu, mul_zero,
        zero_add, mul_one]
    rw [hxy, ← cos_sphereEquatorialDist pN x]
    exact Real.arccos_cos (sphereEquatorialDist_nonneg pN x)
      ((sphereEquatorialDist_le_pi_div_two pN x).trans (by linarith [Real.pi_pos]))
  · have habs1 : |⟪(pN : E), (x : E)⟫_ℝ| = 1 :=
      le_antisymm (abs_inner_coe_sphere_le_one pN x) (not_lt.mp habs)
    obtain ⟨y, hy⟩ := exists_unit_ortho (E := E) (n := n) (y := pN) hn
    have hxu_eq : (x : E) = ⟪(pN : E), (x : E)⟫_ℝ • (pN : E) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [norm_sub_proj_sq pN x, ← sq_abs, habs1, one_pow, sub_self])))
    refine ⟨y, hy, ?_⟩
    rw [show ⟪(x : E), (y : E)⟫_ℝ = 0 by rw [hxu_eq, real_inner_smul_left, hy, mul_zero],
      Real.arccos_zero, sphereEquatorialDist_apply, habs1, Real.arcsin_one]

/-- On `S^n` (`1 ≤ n`), `sphereEquatorialDist pN x` equals the infimum geodesic distance from
`x` to the equator `{y | ⟪pN, y⟫ = 0}`. -/
theorem sphereEquatorialDist_eq_sInf_arccos (hn : 1 ≤ n) (pN x : sphere (0 : E) 1) :
    sphereEquatorialDist pN x =
      sInf ((fun y : sphere (0 : E) 1 ↦ Real.arccos ⟪(x : E), (y : E)⟫_ℝ) ''
        {y : sphere (0 : E) 1 | ⟪(pN : E), (y : E)⟫_ℝ = 0}) := by
  obtain ⟨y₀, hy₀, hdy₀⟩ := exists_equator_pt_eq_sphereEquatorialDist hn pN x
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨y₀, hy₀, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sphereEquatorialDist_le_arccos_of_inner_eq_zero hy
  · have hbdd : BddBelow ((fun y : sphere (0 : E) 1 ↦ Real.arccos ⟪(x : E), (y : E)⟫_ℝ) ''
        {y : sphere (0 : E) 1 | ⟪(pN : E), (y : E)⟫_ℝ = 0}) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.arccos_nonneg _⟩
    exact (csInf_le hbdd (Set.mem_image_of_mem _ hy₀)).trans_eq hdy₀

/-- Intrinsic `ENNReal` distance formulation: `ENNReal.ofReal (sphereEquatorialDist pN x)` is the
infimum of `riemannianEDist (𝓡 n) x y` over all `y` on the equator `{y | ⟪pN, y⟫ = 0}`. -/
theorem ofReal_sphereEquatorialDist_eq_iInf_riemannianEDist (hn : 1 ≤ n)
    (pN x : sphere (0 : E) 1) :
    ENNReal.ofReal (sphereEquatorialDist pN x) =
      ⨅ y ∈ {y : sphere (0 : E) 1 | ⟪(pN : E), (y : E)⟫_ℝ = 0}, riemannianEDist (𝓡 n) x y := by
  obtain ⟨y₀, hy₀, hdy₀⟩ := exists_equator_pt_eq_sphereEquatorialDist hn pN x
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ ?_
    rw [sphere_riemannianEDist_eq_arccos_gen hn x y]
    exact ENNReal.ofReal_le_ofReal (sphereEquatorialDist_le_arccos_of_inner_eq_zero hy)
  · refine (iInf₂_le y₀ hy₀).trans_eq ?_
    rw [sphere_riemannianEDist_eq_arccos_gen hn x y₀, hdy₀]

end IntrinsicDistance

end Coordinates

/-! ### Section 2: Smooth Radial Laplacian on `S^n` -/

section RadialLaplacian

/-- **Smooth radial Laplacian on `S^n`.** For `f : ℝ → ℝ` that is `C²` near `⟪pN, q⟫`,
`Δ_{S^n}(f ∘ ⟪pN, ·⟫)(q) = (1 - ⟪pN, q⟫²) f''(⟪pN, q⟫) - n ⟪pN, q⟫ f'(⟪pN, q⟫)`. -/
theorem laplaceBeltrami_comp_inner_coe_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (pN : sphere (0 : E) 1) {f : ℝ → ℝ}
    {q : sphere (0 : E) 1} (hf : ContDiffAt ℝ 2 f ⟪(pN : E), (q : E)⟫_ℝ) :
    laplaceBeltrami (𝓡 n) (fun x : sphere (0 : E) 1 ↦ f ⟪(pN : E), (x : E)⟫_ℝ) q =
      (1 - ⟪(pN : E), (q : E)⟫_ℝ ^ 2) * deriv (deriv f) ⟪(pN : E), (q : E)⟫_ℝ -
        (n : ℝ) * ⟪(pN : E), (q : E)⟫_ℝ * deriv f ⟪(pN : E), (q : E)⟫_ℝ := by
  have hheight : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2
      (fun x : sphere (0 : E) 1 ↦ ⟪(pN : E), (x : E)⟫_ℝ) q :=
    (((innerSL ℝ (pN : E)).contDiff (n := 2)).contMDiff.comp
      (contMDiff_coe_sphere (E := E) (n := n))) q
  have hcomp := laplaceBeltrami_comp_of_contDiffAt (I := 𝓡 n)
    (h := f) (f := fun x : sphere (0 : E) 1 ↦ ⟪(pN : E), (x : E)⟫_ℝ) (x := q) hf hheight
  change laplaceBeltrami (𝓡 n) (fun x : sphere (0 : E) 1 ↦ f ⟪(pN : E), (x : E)⟫_ℝ) q = _
    at hcomp
  rw [hcomp, PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere,
    TauCeti.norm_mgradient_inner_coe_sphere_sq,
    mem_sphere_zero_iff_norm.mp pN.2, one_pow]
  ring

end RadialLaplacian

/-! ### Section 3: Non-Vacuity Witnesses on `S¹ ⊆ ℝ²` -/

section Witnesses

/-- Concrete non-vacuity witness on `S¹ ⊆ ℝ²`: the equator point `(0, 1)` lies in the open
equatorial tube of radius `π / 4` orthogonal to `(1, 0)`, whereas `(1, 0)` does not. -/
theorem sphereEquatorialOpenTube_circle_witness :
    let pN : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let xEq : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    xEq ∈ sphereEquatorialOpenTube pN (Real.pi / 4) ∧
      pN ∉ sphereEquatorialOpenTube pN (Real.pi / 4) := by
  intro pN xEq
  have hin0 : ⟪(pN : EuclideanSpace ℝ (Fin 2)), (xEq : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    simp [pN, xEq, EuclideanSpace.inner_single_left]
  have hin1 : ⟪(pN : EuclideanSpace ℝ (Fin 2)), (pN : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 := by
    simp [pN]
  refine ⟨?_, ?_⟩
  · rw [mem_sphereEquatorialOpenTube, sphereEquatorialDist_apply, hin0, abs_zero, Real.arcsin_zero]
    positivity
  · rw [mem_sphereEquatorialOpenTube, sphereEquatorialDist_apply, hin1, abs_one, Real.arcsin_one]
    linarith [Real.pi_pos]

/-- Concrete non-vacuity witness on `S¹ ⊆ ℝ²`: the pole `(1, 0)` lies in the open polar ball of
radius `π / 4` centered at `(1, 0)`, whereas the equator point `(0, 1)` does not. -/
theorem spherePolarOpenBall_circle_witness :
    let pN : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let xEq : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    pN ∈ spherePolarOpenBall pN (Real.pi / 4) ∧
      xEq ∉ spherePolarOpenBall pN (Real.pi / 4) := by
  intro pN xEq
  have hin0 : ⟪(pN : EuclideanSpace ℝ (Fin 2)), (xEq : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    simp [pN, xEq, EuclideanSpace.inner_single_left]
  have hin1 : ⟪(pN : EuclideanSpace ℝ (Fin 2)), (pN : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 := by
    simp [pN]
  refine ⟨?_, ?_⟩
  · rw [mem_spherePolarOpenBall, spherePolarDist_apply, hin1, Real.arccos_one]
    positivity
  · rw [mem_spherePolarOpenBall, spherePolarDist_apply, hin0, Real.arccos_zero]
    linarith [Real.pi_pos]

end Witnesses

end TauCeti.Manifold
end
