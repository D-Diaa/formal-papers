/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.StereographicDomain
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Dirichlet Laplace–Beltrami Spectrum on Smooth Spherical Domains and Open Cones

On an `(n + 1)`-dimensional real inner product space `E` with unit round sphere
`Sⁿ = Metric.sphere (0 : E) 1`, this module develops the geometric and PDE foundations connecting
domains `Ω ⊆ Sⁿ`, open cones `openConeOfSphere Ω ⊆ E`, zero-homogeneous radial extensions
`sphereZeroHomogeneousExt u : E → ℝ`, and the Dirichlet Laplace–Beltrami spectral resolution on
smooth spherical domains:

1. **Spherical slices, open cones, and zero-homogeneous extensions**: `sphereSlice`,
   `openConeOfSphere`, `sphereUnitProj`, `sphereZeroHomogeneousExt`, `circularCone`, cone topology
   and dilation invariance, and the identification of circular cones with cones over open spherical
   caps.
2. **Smooth spherical domains and smooth open cones**: `IsSmoothSphereDomain`, `IsSmoothOpenCone`,
   full verification (under standard Lean axioms) that open spherical caps `Metric.openSphericalCap
   (u : E) c` with
   `c ∈ (-1, 1)` (`n ≥ 1`), circular cones, and the planar positive quadrant `posQuadrant2D` are
   smooth domains/cones.
3. **Polar-Laplacian eigenfunction bridge and lateral boundary vanishing**: smoothness of
   `sphereZeroHomogeneousExt u` on `openConeOfSphere Ω`, the radial polar-Laplacian identity
   `Δ_E (sphereZeroHomogeneousExt u)(x) = -(λ / ‖x‖²) · (sphereZeroHomogeneousExt u)(x)` for
   spherical eigenfunctions `Δ_{Sⁿ} u = -λ u`, and vanishing along `frontier (openConeOfSphere Ω)`
   away from the vertex `0`.
4. **Hypothesis-sharpness counterexamples (under standard Lean axioms)**: failure of
   `IsSmoothSphereDomain` on the full
   sphere `Set.univ` (where constant `1` has eigenvalue `0`), on punctured spheres `{q₀}ᶜ` (`n ≥ 1`,
   where any local defining function has a local minimum at `q₀` and hence zero gradient), and in
   dimension `n = 0`.
5. **Dirichlet Laplace–Beltrami eigenbasis**: `IsSphereDirichletEigenbasis`, standard Lean axioms
   spectral and
   cone-extension consequences, and Chavel's Dirichlet spectral resolution
   `chavel_sphere_dirichlet_eigenbasis` with corollaries for smooth open cones and spherical caps.

## Main declarations

* `TauCeti.Manifold.sphereSlice`, `TauCeti.Manifold.openConeOfSphere`,
  `TauCeti.Manifold.sphereUnitProj`, `TauCeti.Manifold.sphereZeroHomogeneousExt`,
  `TauCeti.Manifold.circularCone`,
  `TauCeti.Manifold.circularCone_eq_openConeOfSphere_openSphericalCap`.
* `TauCeti.Manifold.IsSmoothSphereDomain`, `TauCeti.Manifold.IsSmoothOpenCone`,
  `TauCeti.Manifold.isSmoothSphereDomain_openSphericalCap`,
  `TauCeti.Manifold.isSmoothOpenCone_circularCone`, `TauCeti.Manifold.posQuadrant2D`,
  `TauCeti.Manifold.posQuadrant2D_eq_circularCone`,
  `TauCeti.Manifold.isSmoothOpenCone_posQuadrant2D`.
* `TauCeti.Manifold.contDiffOn_sphereZeroHomogeneousExt`,
  `TauCeti.Manifold.laplacian_sphereZeroHomogeneousExt_of_laplaceBeltrami`,
  `TauCeti.Manifold.eq_zero_of_mem_frontier_sphere`,
  `TauCeti.Manifold.tendsto_sphereZeroHomogeneousExt_frontier`.
* `TauCeti.Manifold.not_isSmoothSphereDomain_univ`,
  `TauCeti.Manifold.laplaceBeltrami_const_univ_zero`,
  `TauCeti.Manifold.isConnected_and_frontier_compl_singleton_sphere`,
  `TauCeti.Manifold.not_isSmoothSphereDomain_compl_singleton`,
  `TauCeti.Manifold.not_isSmoothSphereDomain_zero_dim`.
* `TauCeti.Manifold.IsSphereDirichletEigenbasis`,
  `TauCeti.Manifold.chavel_sphere_dirichlet_eigenbasis`,
  `TauCeti.Manifold.IsSmoothOpenCone.exists_sphereDirichletEigenbasis`,
  `TauCeti.Manifold.exists_sphereDirichletEigenbasis_openSphericalCap`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Laplacian Manifold Topology

namespace TauCeti.Manifold

/-! ### Section 1: Spherical Slices, Open Cones, and Zero-Homogeneous Radial Extensions -/

section ConesAndExtensions

section Slice

variable {E : Type*} [NormedAddCommGroup E]

/-- The spherical slice `{p ∈ Sⁿ | (p : E) ∈ K}` of an ambient subset `K : Set E` on the unit
sphere `Metric.sphere (0 : E) 1`. -/
def sphereSlice (K : Set E) : Set (Metric.sphere (0 : E) 1) := {p | (p : E) ∈ K}

/-- Definitional unfolding of `TauCeti.Manifold.sphereSlice`. -/
theorem sphereSlice_def (K : Set E) :
    sphereSlice K = {p : Metric.sphere (0 : E) 1 | (p : E) ∈ K} := (rfl)

/-- Membership in `TauCeti.Manifold.sphereSlice K` is membership of `(p : E)` in `K`. -/
@[simp, grind =]
theorem mem_sphereSlice_iff {K : Set E} {p : Metric.sphere (0 : E) 1} :
    p ∈ sphereSlice K ↔ (p : E) ∈ K := Iff.rfl

end Slice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open cone `{r • (p : E) | r > 0, p ∈ Ω} ⊆ E` generated by a subset `Ω` of the unit sphere
`Metric.sphere (0 : E) 1`. -/
def openConeOfSphere (Ω : Set (Metric.sphere (0 : E) 1)) : Set E :=
  {x : E | ∃ (r : ℝ) (p : Metric.sphere (0 : E) 1), 0 < r ∧ p ∈ Ω ∧ x = r • (p : E)}

/-- Definitional unfolding of `TauCeti.Manifold.openConeOfSphere`. -/
theorem openConeOfSphere_def (Ω : Set (Metric.sphere (0 : E) 1)) :
    openConeOfSphere Ω =
      {x : E | ∃ (r : ℝ) (p : Metric.sphere (0 : E) 1), 0 < r ∧ p ∈ Ω ∧ x = r • (p : E)} := (rfl)

/-- Membership characterization for `TauCeti.Manifold.openConeOfSphere`. -/
@[simp, grind =]
theorem mem_openConeOfSphere_iff {Ω : Set (Metric.sphere (0 : E) 1)} {x : E} :
    x ∈ openConeOfSphere Ω ↔
      ∃ (r : ℝ) (p : Metric.sphere (0 : E) 1), 0 < r ∧ p ∈ Ω ∧ x = r • (p : E) := Iff.rfl

/-- Radial projection `x ↦ ‖x‖⁻¹ • x` of a nonzero vector `x : E` onto the unit sphere
`Metric.sphere (0 : E) 1`. -/
def sphereUnitProj {x : E} (hx : x ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩

/-- Definitional unfolding of `TauCeti.Manifold.sphereUnitProj`. -/
theorem sphereUnitProj_def {x : E} (hx : x ≠ 0) :
    sphereUnitProj hx = ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := (rfl)

/-- Coercing `TauCeti.Manifold.sphereUnitProj hx` to `E` gives `‖x‖⁻¹ • x`. -/
@[simp, grind =]
theorem coe_sphereUnitProj {x : E} (hx : x ≠ 0) : (sphereUnitProj hx : E) = ‖x‖⁻¹ • x := (rfl)

private lemma sphereUnitProj_coe_sphere (p : Metric.sphere (0 : E) 1) :
    sphereUnitProj (ne_zero_of_mem_unit_sphere p) = p :=
  Subtype.ext <| by rw [coe_sphereUnitProj, norm_eq_of_mem_sphere p, inv_one, one_smul]

private lemma sphereUnitProj_smul_pos {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) :
    sphereUnitProj (smul_ne_zero hr.ne' hx) = sphereUnitProj hx := by
  apply Subtype.ext
  rw [coe_sphereUnitProj, coe_sphereUnitProj, norm_smul, Real.norm_of_nonneg hr.le, mul_inv,
    smul_smul]
  congr 1; field_simp [hr.ne']

/-- The vertex `0 : E` never belongs to `openConeOfSphere Ω`. -/
theorem zero_notMem_openConeOfSphere (Ω : Set (Metric.sphere (0 : E) 1)) :
    (0 : E) ∉ openConeOfSphere Ω := by
  rintro ⟨r, p, hr, -, h0⟩
  have hnorm : ‖(0 : E)‖ = ‖r • (p : E)‖ := congrArg norm h0
  rw [norm_zero, norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere p, mul_one] at hnorm
  linarith

/-- `openConeOfSphere Ω` is invariant under positive scalar multiplication. -/
theorem smul_mem_openConeOfSphere {Ω : Set (Metric.sphere (0 : E) 1)} {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ∈ openConeOfSphere Ω) : r • x ∈ openConeOfSphere Ω := by
  obtain ⟨s, p, hs, hp, rfl⟩ := hx
  exact ⟨r * s, p, mul_pos hr hs, hp, (mul_smul r s (p : E)).symm⟩

/-- Intersecting `openConeOfSphere Ω` with the unit sphere recovers `Ω`. -/
@[simp]
theorem sphereSlice_openConeOfSphere (Ω : Set (Metric.sphere (0 : E) 1)) :
    sphereSlice (openConeOfSphere Ω) = Ω := by
  ext p; simp only [mem_sphereSlice_iff, mem_openConeOfSphere_iff]
  refine ⟨?_, fun hp ↦ ⟨1, p, zero_lt_one, hp, (one_smul ℝ (p : E)).symm⟩⟩
  rintro ⟨r, q, hr, hq, hpq⟩
  have hnorm : ‖(p : E)‖ = ‖r • (q : E)‖ := congrArg norm hpq
  rw [norm_eq_of_mem_sphere p, norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere q,
    mul_one] at hnorm
  subst hnorm; rw [one_smul] at hpq; rwa [Subtype.ext hpq]

/-- A vector `x : E` lies in `openConeOfSphere Ω` iff `x ≠ 0` and `sphereUnitProj hx ∈ Ω`. -/
theorem mem_openConeOfSphere_iff_sphereUnitProj {Ω : Set (Metric.sphere (0 : E) 1)} {x : E} :
    x ∈ openConeOfSphere Ω ↔ ∃ hx : x ≠ 0, sphereUnitProj hx ∈ Ω := by
  refine ⟨fun hx_cone ↦ ?_, fun ⟨hx, hproj⟩ ↦ ?_⟩
  · have hx : x ≠ 0 := fun h0 ↦ zero_notMem_openConeOfSphere Ω (h0 ▸ hx_cone)
    obtain ⟨r, p, hr, hp, rfl⟩ := hx_cone
    exact ⟨hx, by rwa [sphereUnitProj_smul_pos hr (ne_zero_of_mem_unit_sphere p),
      sphereUnitProj_coe_sphere]⟩
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact ⟨‖x‖, sphereUnitProj hx, hnorm, hproj,
      by rw [coe_sphereUnitProj, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]⟩

/-- If `Ω` is open in `Metric.sphere (0 : E) 1`, then `openConeOfSphere Ω` is open in `E`. -/
theorem isOpen_openConeOfSphere {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : IsOpen Ω) :
    IsOpen (openConeOfSphere Ω) := by
  let proj : ({0}ᶜ : Set E) → Metric.sphere (0 : E) 1 := fun z ↦ sphereUnitProj z.2
  have hcont : Continuous proj := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_norm.comp continuous_subtype_val).inv₀
      fun z ↦ norm_ne_zero_iff.mpr z.2).smul continuous_subtype_val
  have heq : openConeOfSphere Ω = Subtype.val '' (proj ⁻¹' Ω) := by
    ext x
    rw [mem_openConeOfSphere_iff_sphereUnitProj]
    exact ⟨fun ⟨hx, hp⟩ ↦ ⟨⟨x, hx⟩, hp, rfl⟩, fun ⟨⟨y, hy⟩, hp, hxy⟩ ↦ hxy ▸ ⟨hy, hp⟩⟩
  rw [heq]
  exact isOpen_compl_singleton.isOpenMap_subtype_val _ (hΩ.preimage hcont)

/-- `openConeOfSphere Ω` is nonempty iff `Ω` is nonempty. -/
theorem nonempty_openConeOfSphere_iff {Ω : Set (Metric.sphere (0 : E) 1)} :
    (openConeOfSphere Ω).Nonempty ↔ Ω.Nonempty :=
  ⟨fun ⟨_, _, p, _, hp, _⟩ ↦ ⟨p, hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨(p : E), 1, p, zero_lt_one, hp, (one_smul ℝ (p : E)).symm⟩⟩

/-- The zero-homogeneous radial extension of `u : Metric.sphere (0 : E) 1 → ℝ` to all of `E`,
equal to `0` at `0` and to `u (sphereUnitProj hx)` at `x ≠ 0`. -/
def sphereZeroHomogeneousExt (u : Metric.sphere (0 : E) 1 → ℝ) (x : E) : ℝ :=
  @dite ℝ (x = 0) (Classical.propDecidable (x = 0)) (fun _ ↦ 0)
    (fun hx ↦ u (sphereUnitProj hx))

/-- Definitional unfolding of `TauCeti.Manifold.sphereZeroHomogeneousExt`. -/
theorem sphereZeroHomogeneousExt_def (u : Metric.sphere (0 : E) 1 → ℝ) (x : E)
    [Decidable (x = 0)] :
    sphereZeroHomogeneousExt u x = if hx : x = 0 then 0 else u (sphereUnitProj hx) := by
  unfold sphereZeroHomogeneousExt; congr

/-- At `0 : E`, `sphereZeroHomogeneousExt u` evaluates to `0`. -/
@[simp]
theorem sphereZeroHomogeneousExt_zero (u : Metric.sphere (0 : E) 1 → ℝ) :
    sphereZeroHomogeneousExt u (0 : E) = 0 := by classical simp [sphereZeroHomogeneousExt_def]

/-- At `x ≠ 0`, `sphereZeroHomogeneousExt u x` evaluates `u` at `sphereUnitProj hx`. -/
theorem sphereZeroHomogeneousExt_of_ne_zero {u : Metric.sphere (0 : E) 1 → ℝ} {x : E}
    (hx : x ≠ 0) : sphereZeroHomogeneousExt u x = u (sphereUnitProj hx) := by
  classical simp [sphereZeroHomogeneousExt_def, hx]

/-- Restricting `sphereZeroHomogeneousExt u` to `Metric.sphere (0 : E) 1` recovers `u`. -/
@[simp]
theorem sphereZeroHomogeneousExt_coe_sphere (u : Metric.sphere (0 : E) 1 → ℝ)
    (p : Metric.sphere (0 : E) 1) : sphereZeroHomogeneousExt u (p : E) = u p := by
  rw [sphereZeroHomogeneousExt_of_ne_zero (ne_zero_of_mem_unit_sphere p),
    sphereUnitProj_coe_sphere]

/-- `sphereZeroHomogeneousExt u` is positively homogeneous of degree `0` on `E`. -/
theorem sphereZeroHomogeneousExt_smul_pos {u : Metric.sphere (0 : E) 1 → ℝ} {r : ℝ} (hr : 0 < r)
    (x : E) : sphereZeroHomogeneousExt u (r • x) = sphereZeroHomogeneousExt u x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sphereZeroHomogeneousExt_of_ne_zero (smul_ne_zero hr.ne' hx),
      sphereZeroHomogeneousExt_of_ne_zero hx, sphereUnitProj_smul_pos hr hx]

/-- Normalizing `x` by `‖x‖⁻¹` leaves `sphereZeroHomogeneousExt u` unchanged for every `x : E`. -/
@[simp]
theorem sphereZeroHomogeneousExt_norm_inv_smul (u : Metric.sphere (0 : E) 1 → ℝ) (x : E) :
    sphereZeroHomogeneousExt u (‖x‖⁻¹ • x) = sphereZeroHomogeneousExt u x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact sphereZeroHomogeneousExt_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx)) x

/-- The open circular cone `{x : E | ‖x‖ * c < ⟪x, u⟫_ℝ}` around direction `u : E` at cosine
threshold `c : ℝ`. -/
def circularCone (u : E) (c : ℝ) : Set E := {x : E | ‖x‖ * c < ⟪x, u⟫_ℝ}

/-- Definitional unfolding of `TauCeti.Manifold.circularCone`. -/
theorem circularCone_def (u : E) (c : ℝ) : circularCone u c = {x : E | ‖x‖ * c < ⟪x, u⟫_ℝ} := (rfl)

/-- Membership in `TauCeti.Manifold.circularCone u c` is `‖x‖ * c < ⟪x, u⟫_ℝ`. -/
@[simp, grind =]
theorem mem_circularCone_iff {u : E} {c : ℝ} {x : E} : x ∈ circularCone u c ↔ ‖x‖ * c < ⟪x, u⟫_ℝ :=
  Iff.rfl

/-- For a unit vector `u ∈ Sⁿ` and any threshold `c : ℝ`, the circular cone `circularCone (u : E) c`
coincides with the open cone over `Metric.openSphericalCap (u : E) c`. -/
theorem circularCone_eq_openConeOfSphere_openSphericalCap (u : Metric.sphere (0 : E) 1) (c : ℝ) :
    circularCone (u : E) c = openConeOfSphere (Metric.openSphericalCap (u : E) c) := by
  ext x
  rw [mem_circularCone_iff, mem_openConeOfSphere_iff_sphereUnitProj]
  refine ⟨fun hxc ↦ ?_, ?_⟩
  · have hx : x ≠ 0 := by
      rintro rfl
      simp at hxc
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨hx, Metric.mem_openSphericalCap.mpr ?_⟩
    rw [coe_sphereUnitProj, real_inner_smul_left]
    exact (lt_inv_mul_iff₀ hnorm).mpr (by linarith)
  · rintro ⟨hx, hcap⟩
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlt := Metric.mem_openSphericalCap.mp hcap
    rw [coe_sphereUnitProj, real_inner_smul_left] at hlt
    have hmul := (lt_inv_mul_iff₀ hnorm).mp hlt
    linarith

end ConesAndExtensions

/-! ### Section 2: Smooth Spherical Domains, Smooth Open Cones, Caps, and Planar Quadrant -/

section SmoothDomainsAndCones

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `Ω ⊆ Sⁿ` is a **smooth spherical domain** if `n ≥ 1`, `Ω` is open and connected,
`frontier Ω` is nonempty in `Sⁿ`, and every boundary point `q ∈ frontier Ω` admits an open
neighborhood `U ⊆ Sⁿ` and a smooth function `ψ : Sⁿ → ℝ` with `∇_{Sⁿ} ψ(q) ≠ 0` cutting out
`Ω ∩ U = {p ∈ U | 0 < ψ p}`. -/
structure IsSmoothSphereDomain (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (Ω : Set (Metric.sphere (0 : E) 1)) : Prop where
  /-- Positive dimension `1 ≤ n` of the ambient unit sphere `Sⁿ`. -/
  one_le_dim : 1 ≤ n
  /-- Openness of `Ω` in the subspace topology of `Sⁿ`. -/
  isOpen : IsOpen Ω
  /-- Connectedness (nonemptiness and preconnectedness) of `Ω`. -/
  isConnected : IsConnected Ω
  /-- Nonemptiness of the boundary `frontier Ω` in `Sⁿ`. -/
  frontier_nonempty : (frontier Ω).Nonempty
  /-- Local smooth defining function with nonvanishing round gradient at every `q ∈ frontier Ω`. -/
  exists_defining : ∀ q ∈ frontier Ω, ∃ U : Set (Metric.sphere (0 : E) 1), IsOpen U ∧ q ∈ U ∧
    ∃ ψ : Metric.sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ ∧
      mgradient (𝓡 n) ψ q ≠ 0 ∧ ∀ p ∈ U, p ∈ Ω ↔ 0 < ψ p

/-- A subset `K ⊆ E` is a **smooth open cone** if `K = openConeOfSphere Ω` for a smooth spherical
domain `Ω ⊆ Sⁿ`. -/
def IsSmoothOpenCone (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (K : Set E) : Prop :=
  ∃ Ω : Set (Metric.sphere (0 : E) 1), IsSmoothSphereDomain n Ω ∧ K = openConeOfSphere Ω

/-- Definitional characterization of `TauCeti.Manifold.IsSmoothOpenCone`. -/
theorem isSmoothOpenCone_def (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (K : Set E) :
    IsSmoothOpenCone n K ↔
      ∃ Ω : Set (Metric.sphere (0 : E) 1), IsSmoothSphereDomain n Ω ∧ K = openConeOfSphere Ω :=
  Iff.rfl

/-- Every smooth open cone `K ⊆ E` is open in `E`. -/
theorem IsSmoothOpenCone.isOpen {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {K : Set E}
    (hK : IsSmoothOpenCone n K) : IsOpen K :=
  let ⟨_, hΩ, hEq⟩ := hK; hEq ▸ isOpen_openConeOfSphere hΩ.isOpen

/-- The vertex `0 : E` never belongs to a smooth open cone. -/
theorem IsSmoothOpenCone.zero_notMem {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {K : Set E}
    (hK : IsSmoothOpenCone n K) : (0 : E) ∉ K :=
  let ⟨Ω, _, hEq⟩ := hK; hEq ▸ zero_notMem_openConeOfSphere Ω

/-- Every smooth open cone is nonempty. -/
theorem IsSmoothOpenCone.nonempty {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {K : Set E}
    (hK : IsSmoothOpenCone n K) : K.Nonempty :=
  let ⟨_, hΩ, hEq⟩ := hK; hEq ▸ nonempty_openConeOfSphere_iff.mpr hΩ.isConnected.nonempty

/-- The spherical slice `sphereSlice K` of a smooth open cone `K` is a smooth spherical domain. -/
theorem IsSmoothOpenCone.isSmoothSphereDomain_sphereSlice {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {K : Set E} (hK : IsSmoothOpenCone n K) :
    IsSmoothSphereDomain n (sphereSlice K) :=
  let ⟨Ω, hΩ, hEq⟩ := hK; hEq ▸ (sphereSlice_openConeOfSphere Ω).symm ▸ hΩ

/-- Every smooth open cone `K` equals `openConeOfSphere (sphereSlice K)`. -/
theorem IsSmoothOpenCone.eq_openConeOfSphere_sphereSlice {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {K : Set E} (hK : IsSmoothOpenCone n K) :
    K = openConeOfSphere (sphereSlice K) := by
  obtain ⟨Ω, -, rfl⟩ := hK; rw [sphereSlice_openConeOfSphere]

end Definitions

section SphericalCapAndCircularCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isConnected_openSphericalCap (u : Metric.sphere (0 : E) 1) {c : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    IsConnected (Metric.openSphericalCap (u : E) c) := by
  have hu_mem : u ∈ Metric.openSphericalCap (u : E) c := by
    rw [Metric.mem_openSphericalCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
    exact hc.2
  refine ⟨⟨u, hu_mem⟩, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
  have hjoin (p : Metric.sphere (0 : E) 1) (hp : p ∈ Metric.openSphericalCap (u : E) c) :
      ∃ S : Set (Metric.sphere (0 : E) 1),
        S ⊆ Metric.openSphericalCap (u : E) c ∧ u ∈ S ∧ p ∈ S ∧ IsPreconnected S := by
    rcases eq_or_ne p u with rfl | hpu
    · exact ⟨{p}, singleton_subset_iff.mpr hu_mem, rfl, rfl, isPreconnected_singleton⟩
    · set a : ℝ := ⟪(p : E), (u : E)⟫_ℝ
      have ha_gt : c < a := Metric.mem_openSphericalCap.mp hp
      have ha_abs : |a| ≤ 1 := by
        simpa [norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere u] using
          abs_real_inner_le_norm (p : E) (u : E)
      set w : E := (p : E) - a • (u : E)
      have hw_sq : ‖w‖ ^ 2 = 1 - a ^ 2 := by
        dsimp only [w, a]
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere p, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere u, mul_one, real_inner_smul_right, sq_abs]
        ring
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        rw [hw0, norm_zero, zero_pow two_ne_zero] at hw_sq
        rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with ha1 | ha1
        · apply hpu; apply Subtype.ext
          have hsub : (p : E) - a • (u : E) = 0 := hw0
          rwa [ha1, one_smul, sub_eq_zero] at hsub
        · linarith [hc.1]
      let q : Metric.sphere (0 : E) 1 := sphereUnitProj hw_ne
      have huq : ⟪(u : E), (q : E)⟫_ℝ = 0 := by
        rw [coe_sphereUnitProj, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, real_inner_comm (p : E) (u : E)]
        dsimp only [a]; ring
      set θ₀ : ℝ := Real.arccos a
      let γ : ℝ → Metric.sphere (0 : E) 1 := fun t ↦ TauCeti.greatCircle u q huq (t * θ₀)
      have hγ_cont : Continuous γ := by
        refine Continuous.subtype_mk ?_ _; simp only [TauCeti.coe_greatCircle_apply]; fun_prop
      have hγ1 : γ 1 = p := by
        apply Subtype.ext
        have hsin : Real.sin θ₀ = ‖w‖ := by
          rw [Real.sin_arccos, ← hw_sq, Real.sqrt_sq (norm_nonneg w)]
        dsimp only [γ]
        rw [one_mul, TauCeti.coe_greatCircle_apply,
          Real.cos_arccos (abs_le.mp ha_abs).1 (abs_le.mp ha_abs).2, hsin, coe_sphereUnitProj,
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]
        dsimp only [w]; abel
      refine ⟨γ '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩,
        ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, isPreconnected_Icc.image γ hγ_cont.continuousOn⟩
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [Metric.mem_openSphericalCap]; dsimp only [γ]; rw [TauCeti.inner_greatCircle_left]
      have hθ0 : 0 ≤ θ₀ := Real.arccos_nonneg a
      have hθpi : θ₀ ≤ Real.pi := Real.arccos_le_pi a
      have hcos_le := Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg ht0 hθ0, (mul_le_of_le_one_left hθ0 ht1).trans hθpi⟩ ⟨hθ0, hθpi⟩
        (mul_le_of_le_one_left hθ0 ht1)
      rw [Real.cos_arccos (abs_le.mp ha_abs).1 (abs_le.mp ha_abs).2] at hcos_le
      exact ha_gt.trans_le hcos_le
  obtain ⟨Sx, hSx, hux, hxx, hpcx⟩ := hjoin x hx
  obtain ⟨Sy, hSy, huy, hyy, hpcy⟩ := hjoin y hy
  exact ⟨Sx ∪ Sy, union_subset hSx hSy, Or.inl hxx, Or.inr hyy, hpcx.union u hux huy hpcy⟩

/-- For `n ≥ 1`, any unit vector `u ∈ Sⁿ`, and any threshold `c ∈ (-1, 1)`, the open spherical cap
`Metric.openSphericalCap (u : E) c` is a smooth spherical domain on `Sⁿ`. -/
theorem isSmoothSphereDomain_openSphericalCap {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n) (u : Metric.sphere (0 : E) 1) {c : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    IsSmoothSphereDomain n (Metric.openSphericalCap (u : E) c) := by
  refine ⟨hn, Metric.isOpen_openSphericalCap (u : E) c, isConnected_openSphericalCap u hc, ?_, ?_⟩
  · have hfin : Module.finrank ℝ (ℝ ∙ (u : E))ᗮ = n :=
      Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere u)
    have hnt : Nontrivial (ℝ ∙ (u : E))ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (M := (ℝ ∙ (u : E))ᗮ) (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_norm_eq (ℝ ∙ (u : E))ᗮ zero_le_one
    let q : Metric.sphere (0 : E) 1 :=
      ⟨(v₀ : E), mem_sphere_zero_iff_norm.mpr (by simpa using hv₀)⟩
    have huq : ⟪(u : E), (q : E)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v₀.2
    let γ : ℝ → Metric.sphere (0 : E) 1 := TauCeti.greatCircle u q huq
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _; simp only [TauCeti.coe_greatCircle_apply]; fun_prop
    set θc : ℝ := Real.arccos c
    have hθ_pos : 0 < θc := Real.arccos_pos.mpr hc.2
    have hθ_pi : θc ≤ Real.pi := Real.arccos_le_pi c
    refine ⟨γ θc, ?_, ?_⟩
    · have hmem_Icc : θc ∈ closure (Ioo 0 θc) := by
        rw [closure_Ioo hθ_pos.ne]; exact ⟨hθ_pos.le, le_rfl⟩
      have himg : γ '' Ioo 0 θc ⊆ Metric.openSphericalCap (u : E) c := by
        rintro _ ⟨θ, ⟨h0, hlt⟩, rfl⟩
        rw [Metric.mem_openSphericalCap]; dsimp only [γ]
        rw [TauCeti.inner_greatCircle_left, ← Real.cos_arccos hc.1.le hc.2.le]
        exact Real.strictAntiOn_cos ⟨h0.le, hlt.le.trans hθ_pi⟩ ⟨hθ_pos.le, hθ_pi⟩ hlt
      exact closure_mono himg (image_closure_subset_closure_image hγ_cont ⟨θc, hmem_Icc, rfl⟩)
    · rw [(Metric.isOpen_openSphericalCap (u : E) c).interior_eq, Metric.mem_openSphericalCap]
      dsimp only [γ]; rw [TauCeti.inner_greatCircle_left, Real.cos_arccos hc.1.le hc.2.le]
      exact lt_irrefl c
  · intro q hq
    have hq_ge : c ≤ ⟪(q : E), (u : E)⟫_ℝ :=
      Metric.mem_closedSphericalCap.mp <|
        (Metric.isClosed_closedSphericalCap (u : E) c).closure_subset_iff.mpr
          (Metric.openSphericalCap_subset_closedSphericalCap (u : E) c) hq.1
    have hq_le : ⟪(q : E), (u : E)⟫_ℝ ≤ c := by
      have hq_int : q ∉ interior (Metric.openSphericalCap (u : E) c) := hq.2
      rw [(Metric.isOpen_openSphericalCap (u : E) c).interior_eq] at hq_int
      exact not_lt.mp (Metric.mem_openSphericalCap.not.mp hq_int)
    have hqu : ⟪(u : E), (q : E)⟫_ℝ = c := by rw [real_inner_comm]; exact le_antisymm hq_le hq_ge
    let h : Metric.sphere (0 : E) 1 → ℝ := fun p ↦ ⟪(u : E), (p : E)⟫_ℝ
    let ψ : Metric.sphere (0 : E) 1 → ℝ := fun p ↦ h p - c
    have hh_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h :=
      ((innerSL ℝ (u : E)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
    refine ⟨Set.univ, isOpen_univ, mem_univ q, ψ, hh_smooth.sub contMDiff_const, ?_, fun p _ ↦ ?_⟩
    · have hψ_eq : ψ = h + fun _ ↦ -c := funext fun p ↦ sub_eq_add_neg (h p) c
      have hgrad_eq : mgradient (𝓡 n) ψ q = mgradient (𝓡 n) h q := by
        rw [hψ_eq, mgradient_add (hh_smooth.mdifferentiable (by simp))
          ((contMDiff_const (n := ∞)).mdifferentiable (by simp))]; simp
      intro h0; rw [hgrad_eq] at h0
      have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := n) (u : E) q
      change ‖mgradient (𝓡 n) h q‖ ^ 2 = ‖(u : E)‖ ^ 2 - ⟪(u : E), (q : E)⟫_ℝ ^ 2 at hsq
      rw [h0, norm_zero, zero_pow two_ne_zero, norm_eq_of_mem_sphere u, hqu] at hsq
      nlinarith [hc.1, hc.2]
    · simp only [Metric.mem_openSphericalCap, ψ, h, sub_pos, real_inner_comm (p : E) (u : E)]

/-- For `n ≥ 1`, any unit vector `u ∈ Sⁿ`, and `c ∈ (-1, 1)`, the circular cone
`circularCone (u : E) c` is a smooth open cone in `E`. -/
theorem isSmoothOpenCone_circularCone {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n) (u : Metric.sphere (0 : E) 1) {c : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    IsSmoothOpenCone n (circularCone (u : E) c) :=
  ⟨Metric.openSphericalCap (u : E) c, isSmoothSphereDomain_openSphericalCap hn u hc,
    circularCone_eq_openConeOfSphere_openSphericalCap u c⟩

end SphericalCapAndCircularCone

section PlanarQuadrant

/-- The open positive quadrant `{(x₀, x₁) ∈ ℝ² | 0 < x₀ ∧ 0 < x₁}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def posQuadrant2D : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}

/-- Definitional unfolding of `TauCeti.Manifold.posQuadrant2D`. -/
theorem posQuadrant2D_def : posQuadrant2D = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} :=
  (rfl)

/-- Membership in `TauCeti.Manifold.posQuadrant2D` is positivity of both coordinates. -/
@[simp, grind =]
theorem mem_posQuadrant2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ posQuadrant2D ↔ 0 < x 0 ∧ 0 < x 1 := Iff.rfl

private lemma bisector2D_mem_sphere :
    WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt zero_le_two]
  norm_num

/-- `posQuadrant2D` equals the circular cone around `(1 / √2, 1 / √2)` at cosine threshold
`1 / √2`. -/
theorem posQuadrant2D_eq_circularCone :
    posQuadrant2D =
      circularCone (WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2))
        (1 / Real.sqrt 2) := by
  ext x
  rw [mem_posQuadrant2D_iff, mem_circularCone_iff]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hs2
  have hinner : ⟪x, (WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] :
      EuclideanSpace ℝ (Fin 2))⟫_ℝ = (x 0 + x 1) * (1 / Real.sqrt 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hinner, mul_lt_mul_iff_left₀ hinv_pos]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hsq : ‖x‖ ^ 2 < (x 0 + x 1) ^ 2 := by nlinarith [hnorm_sq]
    nlinarith [norm_nonneg x]
  · have hsum_pos : 0 < x 0 + x 1 := lt_of_le_of_lt (norm_nonneg x) hlt
    have hprod_pos : 0 < x 0 * x 1 := by
      have hsq : ‖x‖ ^ 2 < (x 0 + x 1) ^ 2 := by nlinarith [norm_nonneg x]
      nlinarith [hnorm_sq]
    exact ⟨by by_contra h0; nlinarith, by by_contra h1; nlinarith⟩

/-- The positive planar quadrant `posQuadrant2D ⊆ ℝ²` is a smooth open cone (`n = 1`). -/
theorem isSmoothOpenCone_posQuadrant2D :
    @IsSmoothOpenCone (EuclideanSpace ℝ (Fin 2)) _ _ 1 ⟨finrank_euclideanSpace_fin⟩
      posQuadrant2D := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [posQuadrant2D_eq_circularCone]
  have hs2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc : (1 / Real.sqrt 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨by linarith [div_pos zero_lt_one (zero_lt_one.trans hs2_gt)], ?_⟩
    exact (div_lt_one (zero_lt_one.trans hs2_gt)).mpr hs2_gt
  exact isSmoothOpenCone_circularCone le_rfl
    ⟨WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2], bisector2D_mem_sphere⟩ hc

end PlanarQuadrant

end SmoothDomainsAndCones

/-! ### Section 3: Polar-Laplacian Eigenfunction Bridge and Boundary Vanishing -/

section PolarBridgeAndBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- If `Ω ⊆ Sⁿ` is open and `u : Sⁿ → ℝ` is `C^k` on `Ω`, then its zero-homogeneous radial
extension `sphereZeroHomogeneousExt u` is `C^k` on `openConeOfSphere Ω`. -/
theorem contDiffOn_sphereZeroHomogeneousExt {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : IsOpen Ω)
    {u : Metric.sphere (0 : E) 1 → ℝ} {k : ℕ∞ω} (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ) k u Ω) :
    ContDiffOn ℝ k (sphereZeroHomogeneousExt u) (openConeOfSphere Ω) := by
  let U₀ : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let π₀ : U₀ → Metric.sphere (0 : E) 1 := fun z ↦
    ⟨NormedSpace.normalize (z : E),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr z.2)⟩
  have hπ₀ : ContMDiff 𝓘(ℝ, E) (𝓡 n) k π₀ := TauCeti.contMDiff_normalize_sphere
  intro x hx
  obtain ⟨hx0, hp⟩ := mem_openConeOfSphere_iff_sphereUnitProj.mp hx
  let x₀ : U₀ := ⟨x, hx0⟩
  have hπx₀ : π₀ x₀ = sphereUnitProj hx0 := rfl
  have hu_at : ContMDiffAt (𝓡 n) 𝓘(ℝ) k u (π₀ x₀) :=
    hu.contMDiffAt (hΩ.mem_nhds (hπx₀ ▸ hp))
  have hcomp_eq : (sphereZeroHomogeneousExt u ∘ (Subtype.val : U₀ → E)) = u ∘ π₀ := by
    funext z
    dsimp only [Function.comp_apply]
    exact sphereZeroHomogeneousExt_of_ne_zero z.2
  have hmd_sub : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) k
      (sphereZeroHomogeneousExt u ∘ (Subtype.val : U₀ → E)) x₀ := by
    rw [hcomp_eq]
    exact hu_at.comp x₀ hπ₀.contMDiffAt
  have hcd_at : ContDiffAt ℝ k (sphereZeroHomogeneousExt u) x :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_subtype_iff (x := x₀)).mp hmd_sub)
  exact hcd_at.contDiffWithinAt

/-- **Polar-Laplacian eigenfunction bridge on cones.** If `Ω ⊆ Sⁿ` is open and `u : Sⁿ → ℝ` is
`C²` on `Ω` solving `Δ_{Sⁿ} u = -lam · u` on `Ω`, then on `openConeOfSphere Ω` its
zero-homogeneous radial extension satisfies
`Δ_E (sphereZeroHomogeneousExt u)(x) = -(lam / ‖x‖² * sphereZeroHomogeneousExt u x)`. -/
theorem laplacian_sphereZeroHomogeneousExt_of_laplaceBeltrami [FiniteDimensional ℝ E]
    {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : IsOpen Ω) {u : Metric.sphere (0 : E) 1 → ℝ}
    {lam : ℝ} (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 u Ω)
    (heig : ∀ p ∈ Ω, laplaceBeltrami (𝓡 n) u p = -lam * u p)
    {x : E} (hx : x ∈ openConeOfSphere Ω) :
    Δ (sphereZeroHomogeneousExt u) x =
      -(lam / ‖x‖ ^ 2 * sphereZeroHomogeneousExt u x) := by
  obtain ⟨hx0, hp⟩ := mem_openConeOfSphere_iff_sphereUnitProj.mp hx
  set p : Metric.sphere (0 : E) 1 := sphereUnitProj hx0
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx0
  have hrp : r • (p : E) = x := by
    dsimp only [r, p]
    rw [coe_sphereUnitProj, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let F : E → ℝ := sphereZeroHomogeneousExt u
  have hF : ContDiffAt ℝ 2 F (r • (p : E)) :=
    (contDiffOn_sphereZeroHomogeneousExt (n := n) hΩ hu).contDiffAt
      ((isOpen_openConeOfSphere hΩ).mem_nhds (hrp.symm ▸ hx))
  have hpol := TauCeti.laplacian_polar_decomp (n := n) hr hF
  have hev : (fun t : ℝ ↦ F (t • (p : E))) =ᶠ[𝓝 r] fun _ ↦ u p := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact (sphereZeroHomogeneousExt_smul_pos ht (p : E)).trans
      (sphereZeroHomogeneousExt_coe_sphere u p)
  have hd1_ev : deriv (fun t : ℝ ↦ F (t • (p : E))) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const]
  have hd1 : deriv (fun t : ℝ ↦ F (t • (p : E))) r = 0 := hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun t : ℝ ↦ F (t • (p : E)))) r = 0 := by
    rw [hd1_ev.deriv_eq, deriv_const]
  have hslice : (fun q : Metric.sphere (0 : E) 1 ↦ F (r • (q : E))) = u :=
    funext fun q ↦
      (sphereZeroHomogeneousExt_smul_pos hr (q : E)).trans (sphereZeroHomogeneousExt_coe_sphere u q)
  have hFp : u p = F x := by
    rw [← sphereZeroHomogeneousExt_coe_sphere u p, ← sphereZeroHomogeneousExt_smul_pos hr (p : E),
      hrp]
  rw [← hrp, hpol, hd1, hd2, hslice, heig p hp, hFp, hrp]
  dsimp only [F, r]
  ring

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] in
/-- If `Ω ⊆ Sⁿ` is open and `u` vanishes outside `Ω`, then `u` vanishes on `frontier Ω`. -/
theorem eq_zero_of_mem_frontier_sphere {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : IsOpen Ω)
    {u : Metric.sphere (0 : E) 1 → ℝ} (hu0 : ∀ p ∉ Ω, u p = 0)
    {q : Metric.sphere (0 : E) 1} (hq : q ∈ frontier Ω) :
    u q = 0 := by
  have hq_int : q ∉ interior Ω := hq.2
  exact hu0 q (by rwa [hΩ.interior_eq] at hq_int)

omit [Fact (Module.finrank ℝ E = n + 1)] in
/-- **Lateral boundary vanishing on open cones.** If `Ω ⊆ Sⁿ` is open, `u` is continuous on
`closure Ω`, and `u` vanishes outside `Ω`, then `sphereZeroHomogeneousExt u` tends to `0` within
`openConeOfSphere Ω` at every nonzero boundary point `z ∈ frontier (openConeOfSphere Ω)`. -/
theorem tendsto_sphereZeroHomogeneousExt_frontier {Ω : Set (Metric.sphere (0 : E) 1)}
    (hΩ : IsOpen Ω) {u : Metric.sphere (0 : E) 1 → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu0 : ∀ p ∉ Ω, u p = 0) {z : E} (hz : z ∈ frontier (openConeOfSphere Ω)) (hz0 : z ≠ 0) :
    Filter.Tendsto (sphereZeroHomogeneousExt u) (𝓝[openConeOfSphere Ω] z) (𝓝 0) := by
  classical
  let q : Metric.sphere (0 : E) 1 := sphereUnitProj hz0
  let proj : E → Metric.sphere (0 : E) 1 := fun y ↦ if hy : y = 0 then q else sphereUnitProj hy
  have hproj_z : proj z = q := by simp [proj, hz0, q]
  have hproj_cont : ContinuousAt proj z := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hev : ((↑) ∘ proj : E → E) =ᶠ[𝓝 z] fun y : E ↦ ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with y hy
      have hy0 : y ≠ 0 := hy
      simp [proj, hy0]
    have hnorm_cont : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) z :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz0)).smul continuousAt_id
    exact hnorm_cont.congr hev.symm
  have hproj_maps : MapsTo proj (openConeOfSphere Ω) Ω := fun y hy ↦ by
    obtain ⟨hy0, hmem⟩ := mem_openConeOfSphere_iff_sphereUnitProj.mp hy
    simpa [proj, hy0] using hmem
  have hproj_tendsto_Ω : Tendsto proj (𝓝[openConeOfSphere Ω] z) (𝓝[Ω] q) := by
    rw [← hproj_z]
    exact tendsto_nhdsWithin_iff.mpr ⟨hproj_cont.continuousWithinAt,
      eventually_nhdsWithin_of_forall hproj_maps⟩
  have hneBot : (𝓝[openConeOfSphere Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  have hq_cl : q ∈ closure Ω :=
    mem_closure_of_tendsto (hproj_tendsto_Ω.mono_right nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hproj_maps)
  have hq_notMem : q ∉ Ω := by
    intro hqΩ
    have hz_in : z ∈ openConeOfSphere Ω :=
      mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hz0, hqΩ⟩
    rw [← (isOpen_openConeOfSphere hΩ).interior_eq] at hz_in
    exact hz.2 hz_in
  have huq : u q = 0 := hu0 q hq_notMem
  have hu_tendsto : Tendsto u (𝓝[closure Ω] q) (𝓝 0) := by
    rw [← huq]
    exact hu_cont q hq_cl
  have hcomp : Tendsto (u ∘ proj) (𝓝[openConeOfSphere Ω] z) (𝓝 0) :=
    hu_tendsto.comp (hproj_tendsto_Ω.mono_right (nhdsWithin_mono q subset_closure))
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact zero_notMem_openConeOfSphere Ω hy
  simp [proj, hy0, sphereZeroHomogeneousExt_of_ne_zero hy0]

end PolarBridgeAndBoundary

/-! ### Section 4: Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sharpness of `frontier_nonempty`:** the full unit sphere `Set.univ` is never a smooth
spherical domain. -/
theorem not_isSmoothSphereDomain_univ {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ¬ IsSmoothSphereDomain n (Set.univ : Set (Metric.sphere (0 : E) 1)) := fun h ↦ by
  have hf := h.frontier_nonempty; rw [frontier_univ] at hf; exact hf.ne_empty rfl

/-- Companion witness to `not_isSmoothSphereDomain_univ`: on `Ω = Set.univ`, the constant function
`1` is smooth, strictly positive, vanishes outside `Set.univ`, and satisfies
`Δ_{Sⁿ} 1 = -0 · 1` (violating `0 < λ₀` when `frontier Ω = ∅`). -/
theorem laplaceBeltrami_const_univ_zero {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun _ : Metric.sphere (0 : E) 1 ↦ (1 : ℝ)) Set.univ ∧
      (∀ p ∉ (Set.univ : Set (Metric.sphere (0 : E) 1)),
        (fun _ : Metric.sphere (0 : E) 1 ↦ (1 : ℝ)) p = 0) ∧
      (∀ p ∈ (Set.univ : Set (Metric.sphere (0 : E) 1)),
        0 < (fun _ : Metric.sphere (0 : E) 1 ↦ (1 : ℝ)) p) ∧
      (∀ p ∈ (Set.univ : Set (Metric.sphere (0 : E) 1)),
        laplaceBeltrami (𝓡 n) (fun _ : Metric.sphere (0 : E) 1 ↦ (1 : ℝ)) p =
          -(0 : ℝ) * (fun _ : Metric.sphere (0 : E) 1 ↦ (1 : ℝ)) p) :=
  ⟨contMDiffOn_const, fun p hp ↦ (hp (mem_univ p)).elim, fun _ _ ↦ zero_lt_one,
    fun p _ ↦ by rw [laplaceBeltrami_const]; ring⟩

/-- For `1 ≤ n` and `q₀ ∈ Sⁿ`, the punctured sphere `{q₀}ᶜ` is open and connected with nonempty
boundary `frontier ({q₀}ᶜ) = {q₀}` (showing that only `exists_defining` excludes punctured
spheres and slit circles). -/
theorem isConnected_and_frontier_compl_singleton_sphere {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n) (q₀ : Metric.sphere (0 : E) 1) :
    IsConnected ({q₀}ᶜ : Set (Metric.sphere (0 : E) 1)) ∧
      frontier ({q₀}ᶜ : Set (Metric.sphere (0 : E) 1)) = {q₀} := by
  have hconn : IsConnected ({q₀}ᶜ : Set (Metric.sphere (0 : E) 1)) := by
    have himg : Set.range (stereographic' n q₀).symm = ({q₀}ᶜ : Set (Metric.sphere (0 : E) 1)) := by
      ext x; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨stereographic' n q₀ x,
        (stereographic' n q₀).left_inv (by simpa [stereographic'_source] using hx)⟩⟩
      rintro ⟨y, rfl⟩
      simpa [stereographic'_source] using
        (stereographic' n q₀).map_target (by simp : y ∈ (stereographic' n q₀).target)
    rw [← himg, ← image_univ]
    exact isConnected_univ.image _
      (TauCeti.isSmoothEmbedding_stereographic'_symm (k := ∞) q₀).contMDiff.continuous.continuousOn
  refine ⟨hconn, ?_⟩
  ext x
  simp only [frontier, isOpen_compl_singleton.interior_eq, Set.mem_sdiff, mem_compl_iff,
    mem_singleton_iff, not_not]
  refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ?_⟩
  subst q₀; refine ⟨?_, rfl⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 : e₀ ⟨0, hn⟩ = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  let Φ : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : E) 1 := (stereographic' n (-x)).symm
  have hΦ_cont : Continuous Φ :=
    (TauCeti.isSmoothEmbedding_stereographic'_symm (k := ∞) (-x)).contMDiff.continuous
  have hΦ0 : Φ 0 = x := by
    have hneg := TauCeti.stereographic'_apply_neg (n := n) (-x); rw [neg_neg] at hneg
    have hsrc : x ∈ (stereographic' n (-x)).source := by
      simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
      exact ne_neg_of_mem_unit_sphere ℝ x
    simpa [Φ, hneg] using (stereographic' n (-x)).left_inv hsrc
  have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure ((fun t : ℝ ↦ t • e₀) '' Ioi 0) :=
    image_closure_subset_closure_image
      (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • e₀)
      ⟨0, by simp [closure_Ioi], zero_smul ℝ e₀⟩
  have himg_sub :
      Φ '' ((fun t : ℝ ↦ t • e₀) '' Ioi 0) ⊆ ({x}ᶜ : Set (Metric.sphere (0 : E) 1)) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [mem_compl_singleton_iff]; intro heq
    have hinj : t • e₀ = 0 := by
      have h1 := congrArg (stereographic' n (-x)) (heq.trans hΦ0.symm)
      have hr1 := (stereographic' n (-x)).right_inv
        (by simp : t • e₀ ∈ (stereographic' n (-x)).target)
      have hr0 := (stereographic' n (-x)).right_inv
        (by simp : (0 : EuclideanSpace ℝ (Fin n)) ∈ (stereographic' n (-x)).target)
      exact hr1.symm.trans (h1.trans hr0)
    exact smul_ne_zero ht.ne' he₀ hinj
  exact closure_mono himg_sub (hΦ0 ▸ image_closure_subset_closure_image hΦ_cont ⟨0, h0_cl, rfl⟩)

/-- **Sharpness of `exists_defining` (codimension-`2` / slit boundary obstruction):** for any
`q₀ ∈ Sⁿ`, the punctured sphere `{q₀}ᶜ` is never a smooth spherical domain. -/
theorem not_isSmoothSphereDomain_compl_singleton {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (q₀ : Metric.sphere (0 : E) 1) :
    ¬ IsSmoothSphereDomain n ({q₀}ᶜ : Set (Metric.sphere (0 : E) 1)) := by
  intro h
  have hfront : q₀ ∈ frontier ({q₀}ᶜ : Set (Metric.sphere (0 : E) 1)) := by
    rw [(isConnected_and_frontier_compl_singleton_sphere h.one_le_dim q₀).2]; rfl
  obtain ⟨U, hU_open, hq₀U, ψ, hψ_smooth, hgrad_ne, hdef⟩ := h.exists_defining q₀ hfront
  have hψ_le : ψ q₀ ≤ 0 := not_lt.mp ((hdef q₀ hq₀U).not.mp (by simp))
  have hq₀_cl : q₀ ∈ closure (U ∩ {q₀}ᶜ) := by
    rw [_root_.mem_closure_iff]; intro V hV hq₀V
    obtain ⟨p, hpUV, hp_ne⟩ :=
      _root_.mem_closure_iff.mp hfront.1 (V ∩ U) (hV.inter hU_open) ⟨hq₀V, hq₀U⟩
    exact ⟨p, hpUV.1, hpUV.2, hp_ne⟩
  have hψ_nonneg : 0 ≤ ψ q₀ := by
    have hsub : U ∩ {q₀}ᶜ ⊆ {p | 0 ≤ ψ p} := fun p ⟨hpU, hpne⟩ ↦ le_of_lt ((hdef p hpU).mp hpne)
    exact (isClosed_le continuous_const hψ_smooth.continuous).closure_subset_iff.mpr hsub hq₀_cl
  have hψ0 : ψ q₀ = 0 := le_antisymm hψ_le hψ_nonneg
  have hmin : IsLocalMin ψ q₀ := by
    filter_upwards [hU_open.mem_nhds hq₀U] with p hpU
    rcases eq_or_ne p q₀ with rfl | hpq
    · rfl
    · rw [hψ0]; exact le_of_lt ((hdef p hpU).mp hpq)
  exact hgrad_ne (mgradient_eq_zero_iff.mpr
    (mem_criticalPoints.mp (hmin.mem_criticalPoints (I := 𝓡 n))))

/-- **Sharpness of `1 ≤ n`:** in dimension `n = 0`, no subset of `S⁰` is a smooth spherical
domain. -/
theorem not_isSmoothSphereDomain_zero_dim [Fact (Module.finrank ℝ E = 0 + 1)]
    (Ω : Set (Metric.sphere (0 : E) 1)) : ¬ IsSmoothSphereDomain 0 Ω :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le_dim

end SharpnessCounterexamples

/-! ### Section 5: Dirichlet Laplace–Beltrami Eigenbasis on Smooth Spherical Domains -/

section DirichletEigenbasis

/-- `IsSphereDirichletEigenbasis n Ω lam m` asserts that `(lam, m)` is a complete orthonormal
Dirichlet Laplace–Beltrami eigenbasis of a spherical domain `Ω ⊆ Sⁿ` (with each eigenfunction
`m j` extended by zero outside `Ω`). -/
structure IsSphereDirichletEigenbasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (Ω : Set (Metric.sphere (0 : E) 1))
    (lam : ℕ → ℝ) (m : ℕ → Metric.sphere (0 : E) 1 → ℝ) : Prop where
  /-- Strict positivity of the principal Dirichlet eigenvalue `λ₀ > 0`. -/
  lam_zero_pos : 0 < lam 0
  /-- Simplicity gap `λ₀ < λ₁` above the principal Dirichlet eigenvalue. -/
  lam_zero_lt_one : lam 0 < lam 1
  /-- Monotone nondecreasing ordering `λ₀ ≤ λ₁ ≤ λ₂ ≤ ⋯`. -/
  monotone_lam : Monotone lam
  /-- Unboundedness `λ_j → +∞` as `j → ∞`. -/
  tendsto_lam : Filter.Tendsto lam Filter.atTop Filter.atTop
  /-- Interior smoothness `m_j ∈ C^∞(Ω)` on `Ω`. -/
  contMDiffOn : ∀ j : ℕ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (m j) Ω
  /-- Continuity up to the boundary `closure Ω`. -/
  continuousOn_closure : ∀ j : ℕ, ContinuousOn (m j) (closure Ω)
  /-- Zero extension outside `Ω` (in particular on `frontier Ω` when `Ω` is open). -/
  eq_zero_of_notMem : ∀ j : ℕ, ∀ p ∉ Ω, m j p = 0
  /-- Strict interior positivity `0 < m₀(p)` of the principal eigenfunction on `Ω`. -/
  ground_pos : ∀ p ∈ Ω, 0 < m 0 p
  /-- Pointwise eigenvalue equation `Δ_{Sⁿ} m_j = -λ_j m_j` on `Ω`. -/
  laplaceBeltrami_eq : ∀ j : ℕ, ∀ p ∈ Ω, laplaceBeltrami (𝓡 n) (m j) p = -lam j * m j p
  /-- `L²(Ω, vol_{Sⁿ})`-orthonormality of `(m_j)_{j ∈ ℕ}`. -/
  orthonormal : ∀ i j : ℕ,
    ∫ p in Ω, m i p * m j p ∂(riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)) =
      if i = j then 1 else 0
  /-- Parseval's identity in `L²(Ω, vol_{Sⁿ})` for every `f` with `MemLp f 2 (vol_{Sⁿ}|_Ω)`. -/
  parseval : ∀ f : Metric.sphere (0 : E) 1 → ℝ,
    MemLp f 2 ((riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)).restrict Ω) →
      HasSum (fun j : ℕ ↦
        (∫ p in Ω, f p * m j p ∂(riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1))) ^ 2)
        (∫ p in Ω, f p ^ 2 ∂(riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)))

section EigenbasisConsequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {Ω : Set (Metric.sphere (0 : E) 1)} {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : E) 1 → ℝ}

/-- Every Dirichlet eigenvalue `lam j` in `IsSphereDirichletEigenbasis` is strictly positive. -/
theorem IsSphereDirichletEigenbasis.lam_pos
    (heig : IsSphereDirichletEigenbasis n Ω lam m) (j : ℕ) : 0 < lam j :=
  heig.lam_zero_pos.trans_le (heig.monotone_lam (Nat.zero_le j))

/-- On an open domain `Ω`, every Dirichlet eigenfunction `m j` vanishes on `frontier Ω`. -/
theorem IsSphereDirichletEigenbasis.eq_zero_of_mem_frontier
    (heig : IsSphereDirichletEigenbasis n Ω lam m) (hΩ : IsOpen Ω) (j : ℕ)
    {q : Metric.sphere (0 : E) 1} (hq : q ∈ frontier Ω) : m j q = 0 :=
  eq_zero_of_mem_frontier_sphere hΩ (heig.eq_zero_of_notMem j) hq

/-- For every real threshold `C`, all sufficiently large Dirichlet eigenvalues satisfy `C ≤ lam j`.
-/
theorem IsSphereDirichletEigenbasis.exists_index_le_lam
    (heig : IsSphereDirichletEigenbasis n Ω lam m) (C : ℝ) : ∃ J : ℕ, ∀ j ≥ J, C ≤ lam j :=
  Filter.tendsto_atTop_atTop.mp heig.tendsto_lam C

/-- On an open domain `Ω`, the zero-homogeneous extension of each Dirichlet eigenfunction `m j` is
`C^∞` on `openConeOfSphere Ω`. -/
theorem IsSphereDirichletEigenbasis.contDiffOn_sphereZeroHomogeneousExt
    (heig : IsSphereDirichletEigenbasis n Ω lam m) (hΩ : IsOpen Ω) (j : ℕ) :
    ContDiffOn ℝ ∞ (sphereZeroHomogeneousExt (m j)) (openConeOfSphere Ω) :=
  TauCeti.Manifold.contDiffOn_sphereZeroHomogeneousExt hΩ (heig.contMDiffOn j)

/-- On an open domain `Ω`, the zero-homogeneous extension of `m j` satisfies
`Δ_E (sphereZeroHomogeneousExt (m j))(x) = -(lam j / ‖x‖² * sphereZeroHomogeneousExt (m j) x)`
throughout `openConeOfSphere Ω`. -/
theorem IsSphereDirichletEigenbasis.laplacian_sphereZeroHomogeneousExt
    (heig : IsSphereDirichletEigenbasis n Ω lam m) (hΩ : IsOpen Ω) (j : ℕ)
    {x : E} (hx : x ∈ openConeOfSphere Ω) :
    Δ (sphereZeroHomogeneousExt (m j)) x =
      -(lam j / ‖x‖ ^ 2 * sphereZeroHomogeneousExt (m j) x) :=
  laplacian_sphereZeroHomogeneousExt_of_laplaceBeltrami hΩ
    ((heig.contMDiffOn j).of_le (by simp)) (heig.laplaceBeltrami_eq j) hx

/-- On an open domain `Ω`, `sphereZeroHomogeneousExt (m j)` vanishes continuously along the lateral
cone boundary `frontier (openConeOfSphere Ω) \ {0}`. -/
theorem IsSphereDirichletEigenbasis.tendsto_sphereZeroHomogeneousExt_frontier
    (heig : IsSphereDirichletEigenbasis n Ω lam m) (hΩ : IsOpen Ω) (j : ℕ)
    {z : E} (hz : z ∈ frontier (openConeOfSphere Ω)) (hz0 : z ≠ 0) :
    Filter.Tendsto (sphereZeroHomogeneousExt (m j)) (𝓝[openConeOfSphere Ω] z) (𝓝 0) :=
  TauCeti.Manifold.tendsto_sphereZeroHomogeneousExt_frontier hΩ (heig.continuousOn_closure j)
    (heig.eq_zero_of_notMem j) hz hz0

/-- The zero-homogeneous extension of the principal Dirichlet eigenfunction `m 0` is strictly
positive throughout `openConeOfSphere Ω`. -/
theorem IsSphereDirichletEigenbasis.sphereZeroHomogeneousExt_ground_pos
    (heig : IsSphereDirichletEigenbasis n Ω lam m) {x : E} (hx : x ∈ openConeOfSphere Ω) :
    0 < sphereZeroHomogeneousExt (m 0) x := by
  obtain ⟨hx0, hp⟩ := mem_openConeOfSphere_iff_sphereUnitProj.mp hx
  rw [sphereZeroHomogeneousExt_of_ne_zero hx0]
  exact heig.ground_pos (sphereUnitProj hx0) hp

end EigenbasisConsequences

/-- **Dirichlet Laplace–Beltrami spectral resolution on smooth spherical domains**
(Chavel 1984, *Eigenvalues in Riemannian Geometry*, Chapter I §3 and Chapter VII; Gilbarg–Trudinger
2001, §8.6): every smooth spherical domain `Ω ⊆ Sⁿ` admits a complete `L²(Ω, vol_{Sⁿ})`-orthonormal
Dirichlet Laplace–Beltrami eigenbasis `(lam, m)` with `0 < λ₀ < λ₁ ≤ λ₂ ≤ ⋯ → +∞` and strictly
positive ground state `m₀ > 0` on `Ω`. -/
theorem chavel_sphere_dirichlet_eigenbasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : IsSmoothSphereDomain n Ω) :
    ∃ (lam : ℕ → ℝ) (m : ℕ → Metric.sphere (0 : E) 1 → ℝ),
      IsSphereDirichletEigenbasis n Ω lam m := by
  obtain ⟨lam, m, h0, h01, hmono, htend, hsm, hcont, hnot, hground, hlap, horth, hpars⟩ :=
    SphericalDirichlet.exists_stereographic_dirichlet_eigenbasis hΩ.one_le_dim hΩ.isOpen
      hΩ.isConnected hΩ.frontier_nonempty hΩ.exists_defining
  exact ⟨lam, m, ⟨h0, h01, hmono, htend, hsm, hcont, hnot, hground, hlap, horth, hpars⟩⟩

/-- Every smooth open cone `K ⊆ E` admits a complete orthonormal Dirichlet Laplace–Beltrami
eigenbasis on its spherical slice `sphereSlice K ⊆ Sⁿ`. -/
theorem IsSmoothOpenCone.exists_sphereDirichletEigenbasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {K : Set E} (hK : IsSmoothOpenCone n K) :
    ∃ (lam : ℕ → ℝ) (m : ℕ → Metric.sphere (0 : E) 1 → ℝ),
      IsSphereDirichletEigenbasis n (sphereSlice K) lam m :=
  chavel_sphere_dirichlet_eigenbasis hK.isSmoothSphereDomain_sphereSlice

/-- Every proper open spherical cap `Metric.openSphericalCap (u : E) c` with `n ≥ 1` and
`c ∈ (-1, 1)` admits a complete orthonormal Dirichlet Laplace–Beltrami eigenbasis. -/
theorem exists_sphereDirichletEigenbasis_openSphericalCap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (hn : 1 ≤ n) (u : Metric.sphere (0 : E) 1) {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ (lam : ℕ → ℝ) (m : ℕ → Metric.sphere (0 : E) 1 → ℝ),
      IsSphereDirichletEigenbasis n (Metric.openSphericalCap (u : E) c) lam m :=
  chavel_sphere_dirichlet_eigenbasis (isSmoothSphereDomain_openSphericalCap hn u hc)

end DirichletEigenbasis

end TauCeti.Manifold

end
