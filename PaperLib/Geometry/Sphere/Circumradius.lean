module

public import PaperLib.Geometry.Sphere.SphericalConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Spherical Circumradius, Circumcenters, and Weak Geodesic Convexity

In a real inner product space `E`, we define the ray angle `InnerProductGeometry.sphericalRayAngle`
between vectors (vanishing when either argument is zero), the spherical cap radius
`InnerProductGeometry.sphericalCapRadius C u` of a set `C : Set E` around a unit vector `u`, the
spherical circumradius `InnerProductGeometry.sphericalCircumradius C`, and the circumcenter
predicate `InnerProductGeometry.IsSphericalCircumcenter C u`.

We prove existence of spherical circumcenters in finite-dimensional nontrivial spaces via
compactness of the unit sphere, uniqueness whenever `(C \ {0}).Nonempty` and
`sphericalCircumradius C < π / 2`, and the inner-product threshold criterion for
`sphericalCircumradius C < π / 2`.

We also introduce `InnerProductGeometry.IsWeaklyGeodesicallyConvex` on `Metric.sphere (0 : E) 1`,
weakening `Metric.IsSphericallyConvex` at antipodal pairs from universal to existential choice of
a connecting great semicircle, prove that spherically convex sets (when
`2 ≤ Module.finrank ℝ E` or proper), pointed convex cones, pointed intersections, and closed
hemispheres (when `2 ≤ Module.finrank ℝ E`) are weakly geodesically convex, characterize closed
weakly geodesically convex arcs of circumradius `< π / 2` on `S¹` as symmetric arcs `[-α, α]`,
and deduce the planar arc-halving theorem under a halfspace cut `0 ≤ ⟪δ, c⟫_ℝ` with
`⟪δ, u⟫_ℝ ≤ 0` and `δ ≠ 0`, certified concretely on the nonnegative quadrant of `S¹`.

## Main declarations

* `InnerProductGeometry.sphericalRayAngle`, `InnerProductGeometry.sphericalCapRadius`,
  `InnerProductGeometry.sphericalCircumradius`, `InnerProductGeometry.IsSphericalCircumcenter`.
* `InnerProductGeometry.exists_isSphericalCircumcenter`,
  `InnerProductGeometry.IsSphericalCircumcenter.unique`,
  `InnerProductGeometry.sphericalCircumradius_lt_pi_div_two_iff_exists_pos_inner`.
* `InnerProductGeometry.IsWeaklyGeodesicallyConvex`,
  `Metric.IsSphericallyConvex.isWeaklyGeodesicallyConvex`,
  `InnerProductGeometry.isWeaklyGeodesicallyConvex_of_sub_sphere_inter_cone`,
  `InnerProductGeometry.isWeaklyGeodesicallyConvex_iInter`,
  `InnerProductGeometry.isWeaklyGeodesicallyConvex_closedHalfspace`.
* `InnerProductGeometry.eq_image_greatCircle_Icc_of_isSphericalCircumcenter_euclideanFinTwo`,
  `InnerProductGeometry.sphericalCircumradius_inter_halfspace_le_half_euclideanFinTwo`,
  `InnerProductGeometry.nonnegOrthant_planar_arc_halving_witness`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace InnerProductGeometry

section Helpers

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

private lemma coe_sphere_ne_zero {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := by
  intro h0
  have hn := norm_eq_of_mem_sphere u
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

private lemma inner_inv_smul_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} (hc : c ≠ 0) (u : Metric.sphere (0 : E) 1) :
    ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa [norm_inv_smul_eq_one hc, norm_eq_of_mem_sphere u] using
    abs_real_inner_le_norm (‖c‖⁻¹ • c) (u : E)

private lemma unitSphere_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (Metric.sphere (0 : E) 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hx)⟩⟩

private lemma exists_unit_orth_of_two_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) (u : Metric.sphere (0 : E) 1) :
    ∃ v : Metric.sphere (0 : E) 1, ⟪(u : E), (v : E)⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
  have hspan : Module.finrank ℝ (ℝ ∙ (u : E)) = 1 := finrank_span_singleton (coe_sphere_ne_zero u)
  have horth_pos : 0 < Module.finrank ℝ (ℝ ∙ (u : E))ᗮ := by omega
  have horth_ne : (ℝ ∙ (u : E))ᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at horth_pos; exact Nat.lt_irrefl 0 horth_pos
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  refine ⟨⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hv₀_ne)⟩, ?_⟩
  change ⟪(u : E), ‖v₀‖⁻¹ • v₀⟫_ℝ = 0
  rw [real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv₀_mem, mul_zero]

end Helpers

/-! ### 1. Ray Angle -/

section SphericalRayAngle

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Angle between two vectors `x, y : E`, defaulting to `0` when either vector is `0`. -/
noncomputable def sphericalRayAngle (x y : E) : ℝ :=
  @ite _ (x = 0 ∨ y = 0) (Classical.propDecidable _) 0 (InnerProductGeometry.angle x y)

/-- Definitional unfolding of `InnerProductGeometry.sphericalRayAngle`. -/
theorem sphericalRayAngle_def (x y : E) :
    sphericalRayAngle x y =
      @ite _ (x = 0 ∨ y = 0) (Classical.propDecidable _) 0 (InnerProductGeometry.angle x y) :=
  (rfl)

/-- `sphericalRayAngle` vanishes when the left vector is `0`. -/
@[simp]
theorem sphericalRayAngle_zero_left (y : E) : sphericalRayAngle (0 : E) y = 0 := by
  rw [sphericalRayAngle_def]
  split_ifs with h
  · rfl
  · exact absurd (Or.inl rfl) h

/-- `sphericalRayAngle` vanishes when the right vector is `0`. -/
@[simp]
theorem sphericalRayAngle_zero_right (x : E) : sphericalRayAngle x (0 : E) = 0 := by
  rw [sphericalRayAngle_def]
  split_ifs with h
  · rfl
  · exact absurd (Or.inr rfl) h

/-- `sphericalRayAngle x y` is nonnegative. -/
theorem sphericalRayAngle_nonneg (x y : E) : 0 ≤ sphericalRayAngle x y := by
  rw [sphericalRayAngle_def]
  split_ifs
  · exact le_rfl
  · exact angle_nonneg x y

/-- `sphericalRayAngle x y` is at most `π`. -/
theorem sphericalRayAngle_le_pi (x y : E) : sphericalRayAngle x y ≤ Real.pi := by
  rw [sphericalRayAngle_def]
  split_ifs
  · exact Real.pi_pos.le
  · exact angle_le_pi x y

/-- Symmetry of `sphericalRayAngle`. -/
theorem sphericalRayAngle_comm (x y : E) : sphericalRayAngle x y = sphericalRayAngle y x := by
  rw [sphericalRayAngle_def, sphericalRayAngle_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · exact angle_comm x y

/-- `sphericalRayAngle` of a vector with itself vanishes. -/
@[simp]
theorem sphericalRayAngle_self (x : E) : sphericalRayAngle x x = 0 := by
  rw [sphericalRayAngle_def]
  split_ifs with h
  · rfl
  · exact angle_self (fun hx ↦ h (Or.inl hx))

/-- For nonzero vectors `x, y`, `sphericalRayAngle x y` equals `InnerProductGeometry.angle x y`. -/
theorem sphericalRayAngle_eq_angle {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    sphericalRayAngle x y = InnerProductGeometry.angle x y := by
  rw [sphericalRayAngle_def]
  split_ifs with h
  · exact absurd h (not_or.2 ⟨hx, hy⟩)
  · rfl

/-- For nonzero `x` and unit vector `y`, `sphericalRayAngle x y = Real.arccos ⟪‖x‖⁻¹ • x, y⟫_ℝ`. -/
theorem sphericalRayAngle_eq_arccos_inner {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    sphericalRayAngle x y = Real.arccos ⟪‖x‖⁻¹ • x, y⟫_ℝ := by
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  rw [sphericalRayAngle_eq_angle hx hy0, InnerProductGeometry.angle, hy, mul_one,
    real_inner_smul_left, div_eq_inv_mul]

/-- Positive scaling of the left argument preserves `sphericalRayAngle`. -/
theorem sphericalRayAngle_smul_left {a : ℝ} (ha : 0 < a) (x y : E) :
    sphericalRayAngle (a • x) y = sphericalRayAngle x y := by
  rw [sphericalRayAngle_def, sphericalRayAngle_def]
  have ha0 : a ≠ 0 := ha.ne'
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (h₁.imp (fun h ↦ (smul_eq_zero.1 h).resolve_left ha0) id) h₂
  · exact absurd (h₂.imp (fun h ↦ by simp [h]) id) h₁
  · rw [InnerProductGeometry.angle, InnerProductGeometry.angle, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg ha.le, mul_assoc]
    congr 1; exact mul_div_mul_left ⟪x, y⟫_ℝ (‖x‖ * ‖y‖) ha0

/-- Positive scaling of the right argument preserves `sphericalRayAngle`. -/
theorem sphericalRayAngle_smul_right {a : ℝ} (ha : 0 < a) (x y : E) :
    sphericalRayAngle x (a • y) = sphericalRayAngle x y := by
  rw [sphericalRayAngle_comm, sphericalRayAngle_smul_left ha, sphericalRayAngle_comm]

/-- Linear isometries preserve `sphericalRayAngle`. -/
theorem sphericalRayAngle_linearIsometry (f : E →ₗᵢ[ℝ] F) (x y : E) :
    sphericalRayAngle (f x) (f y) = sphericalRayAngle x y := by
  rw [sphericalRayAngle_def, sphericalRayAngle_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · refine absurd ?_ h₂
    rcases h₁ with hx | hy
    · exact Or.inl (f.injective (hx.trans f.map_zero.symm))
    · exact Or.inr (f.injective (hy.trans f.map_zero.symm))
  · refine absurd ?_ h₁
    rcases h₂ with hx | hy
    · exact Or.inl (by rw [hx, f.map_zero])
    · exact Or.inr (by rw [hy, f.map_zero])
  · exact f.angle_map x y

end SphericalRayAngle

/-! ### 2. Spherical Cap Radius -/

section SphericalCapRadius

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The spherical cap radius of `C : Set E` around a unit vector `u : Metric.sphere (0 : E) 1`,
defined as the supremum of `sphericalRayAngle c u` over `c ∈ C`. -/
noncomputable def sphericalCapRadius (C : Set E) (u : Metric.sphere (0 : E) 1) : ℝ :=
  sSup ((fun c : E ↦ sphericalRayAngle c (u : E)) '' C)

/-- Definitional unfolding of `InnerProductGeometry.sphericalCapRadius`. -/
theorem sphericalCapRadius_def (C : Set E) (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius C u = sSup ((fun c : E ↦ sphericalRayAngle c (u : E)) '' C) :=
  (rfl)

private lemma bddAbove_image_sphericalRayAngle (C : Set E) (u : Metric.sphere (0 : E) 1) :
    BddAbove ((fun c : E ↦ sphericalRayAngle c (u : E)) '' C) :=
  ⟨Real.pi, fun _ ⟨c, _, hx⟩ ↦ hx ▸ sphericalRayAngle_le_pi c (u : E)⟩

/-- `sphericalCapRadius ∅ u` equals `0`. -/
@[simp]
theorem sphericalCapRadius_empty (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius (∅ : Set E) u = 0 := by simp [sphericalCapRadius_def]

/-- `sphericalCapRadius {0} u` equals `0`. -/
@[simp]
theorem sphericalCapRadius_singleton_zero (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius ({0} : Set E) u = 0 := by simp [sphericalCapRadius_def]

/-- `sphericalCapRadius C u` is nonnegative. -/
theorem sphericalCapRadius_nonneg (C : Set E) (u : Metric.sphere (0 : E) 1) :
    0 ≤ sphericalCapRadius C u :=
  Real.sSup_nonneg fun _ ⟨c, _, hx⟩ ↦ hx ▸ sphericalRayAngle_nonneg c (u : E)

/-- `sphericalCapRadius C u` is at most `π`. -/
theorem sphericalCapRadius_le_pi (C : Set E) (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius C u ≤ Real.pi :=
  Real.sSup_le (fun _ ⟨c, _, hx⟩ ↦ hx ▸ sphericalRayAngle_le_pi c (u : E)) Real.pi_pos.le

/-- Every `c ∈ C` satisfies `sphericalRayAngle c u ≤ sphericalCapRadius C u`. -/
theorem le_sphericalCapRadius_of_mem {C : Set E} {c : E} (hc : c ∈ C)
    (u : Metric.sphere (0 : E) 1) :
    sphericalRayAngle c (u : E) ≤ sphericalCapRadius C u :=
  le_csSup (bddAbove_image_sphericalRayAngle C u) (Set.mem_image_of_mem _ hc)

/-- For a nonempty set `C`, `sphericalCapRadius C u ≤ r` iff every `c ∈ C` satisfies
`sphericalRayAngle c u ≤ r`. -/
theorem sphericalCapRadius_le_iff {C : Set E} (hC : C.Nonempty)
    (u : Metric.sphere (0 : E) 1) {r : ℝ} :
    sphericalCapRadius C u ≤ r ↔ ∀ c ∈ C, sphericalRayAngle c (u : E) ≤ r := by
  rw [sphericalCapRadius_def, csSup_le_iff (bddAbove_image_sphericalRayAngle C u) (hC.image _)]
  exact ⟨fun h c hc ↦ h _ ⟨c, hc, rfl⟩, fun h _ ⟨c, hc, hx⟩ ↦ hx ▸ h c hc⟩

/-- `sphericalCapRadius` is monotone in `C`. -/
theorem sphericalCapRadius_mono {C₁ C₂ : Set E} (hsub : C₁ ⊆ C₂)
    (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius C₁ u ≤ sphericalCapRadius C₂ u := by
  by_cases hC₁ : C₁.Nonempty
  · exact csSup_le_csSup (bddAbove_image_sphericalRayAngle C₂ u) (hC₁.image _)
      (Set.image_mono hsub)
  · rw [Set.not_nonempty_iff_eq_empty.1 hC₁, sphericalCapRadius_empty]
    exact sphericalCapRadius_nonneg C₂ u

/-- When `(C \ {0}).Nonempty`, removing `0` does not change `sphericalCapRadius`. -/
theorem sphericalCapRadius_diff_zero {C : Set E} (hC0 : (C \ {0}).Nonempty)
    (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius (C \ {0}) u = sphericalCapRadius C u := by
  refine le_antisymm (sphericalCapRadius_mono Set.sdiff_subset u) ?_
  rw [sphericalCapRadius_le_iff (hC0.mono Set.sdiff_subset) u]
  intro c hc
  by_cases hc0 : c = 0
  · subst hc0; rw [sphericalRayAngle_zero_left]; exact sphericalCapRadius_nonneg (C \ {0}) u
  · exact le_sphericalCapRadius_of_mem (C := C \ {0}) ⟨hc, hc0⟩ u

private lemma bddBelow_image_inner_diff_zero (C : Set E) (u : Metric.sphere (0 : E) 1) :
    BddBelow ((fun c : E ↦ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) '' (C \ {0})) :=
  ⟨-1, fun _ ⟨_, hc, hx⟩ ↦ hx ▸ (inner_inv_smul_mem_Icc hc.2 u).1⟩

/-- When `(C \ {0}).Nonempty`, `sphericalCapRadius C u` equals
`Real.arccos (sInf ((fun c ↦ ⟪‖c‖⁻¹ • c, u⟫_ℝ) '' (C \ {0})))`. -/
theorem sphericalCapRadius_eq_arccos_sInf {C : Set E} (hC0 : (C \ {0}).Nonempty)
    (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius C u =
      Real.arccos (sInf ((fun c : E ↦ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) '' (C \ {0}))) := by
  set S := (fun c : E ↦ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) '' (C \ {0})
  have hSne : S.Nonempty := hC0.image _
  have hsInf_mem : sInf S ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨c₀, hc₀⟩ := hC0
    refine ⟨le_csInf hSne fun _ ⟨c, hc, hx⟩ ↦ hx ▸ (inner_inv_smul_mem_Icc hc.2 u).1, ?_⟩
    exact (csInf_le (bddBelow_image_inner_diff_zero C u)
      (Set.mem_image_of_mem _ hc₀)).trans (inner_inv_smul_mem_Icc hc₀.2 u).2
  refine le_antisymm ?_ ?_
  · rw [sphericalCapRadius_le_iff (hC0.mono Set.sdiff_subset) u]
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0; rw [sphericalRayAngle_zero_left]; exact Real.arccos_nonneg _
    · rw [sphericalRayAngle_eq_arccos_inner hc0 (norm_eq_of_mem_sphere u)]
      exact Real.arccos_le_arccos
        (csInf_le (bddBelow_image_inner_diff_zero C u) (Set.mem_image_of_mem _ ⟨hc, hc0⟩))
  · have hrIcc : sphericalCapRadius C u ∈ Set.Icc 0 Real.pi :=
      ⟨sphericalCapRadius_nonneg C u, sphericalCapRadius_le_pi C u⟩
    have haIcc : Real.arccos (sInf S) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    rw [← Real.strictAntiOn_cos.le_iff_ge hrIcc haIcc, Real.cos_arccos hsInf_mem.1 hsInf_mem.2]
    refine le_csInf hSne fun _ ⟨c, hc, hx⟩ ↦ ?_
    rw [← hx]
    have hle : Real.arccos ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ ≤ sphericalCapRadius C u := by
      rw [← sphericalRayAngle_eq_arccos_inner hc.2 (norm_eq_of_mem_sphere u)]
      exact le_sphericalCapRadius_of_mem hc.1 u
    have hcIcc := inner_inv_smul_mem_Icc hc.2 u
    calc Real.cos (sphericalCapRadius C u)
        ≤ Real.cos (Real.arccos ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
            (sphericalCapRadius_le_pi C u) hle
      _ = ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ := Real.cos_arccos hcIcc.1 hcIcc.2

/-- Linear isometric equivalences preserve `sphericalCapRadius`. -/
@[simp]
theorem sphericalCapRadius_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (C : Set E)
    (u : Metric.sphere (0 : E) 1) :
    sphericalCapRadius (e '' C) (e.unitSphereEquiv u) = sphericalCapRadius C u := by
  simp only [sphericalCapRadius_def, Set.image_image, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  congr 2; funext c; exact sphericalRayAngle_linearIsometry e.toLinearIsometry c (u : E)

end SphericalCapRadius

/-! ### 3. Spherical Circumradius -/

section SphericalCircumradius

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The spherical circumradius of `C : Set E`, defined as the infimum of `sphericalCapRadius C u`
over all unit vectors `u : Metric.sphere (0 : E) 1`. -/
noncomputable def sphericalCircumradius (C : Set E) : ℝ :=
  sInf (Set.range (sphericalCapRadius C))

/-- Definitional unfolding of `InnerProductGeometry.sphericalCircumradius`. -/
theorem sphericalCircumradius_def (C : Set E) :
    sphericalCircumradius C = sInf (Set.range (sphericalCapRadius C)) :=
  (rfl)

private lemma bddBelow_range_sphericalCapRadius (C : Set E) :
    BddBelow (Set.range (sphericalCapRadius C)) :=
  ⟨0, Set.forall_mem_range.2 (sphericalCapRadius_nonneg C)⟩

/-- `sphericalCircumradius ∅` equals `0`. -/
@[simp]
theorem sphericalCircumradius_empty : sphericalCircumradius (∅ : Set E) = 0 := by
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · rw [sphericalCircumradius_def,
      show sphericalCapRadius (∅ : Set E) = fun _ ↦ 0 from funext sphericalCapRadius_empty,
      @Set.range_const _ _ hne, csInf_singleton]
  · have : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    rw [sphericalCircumradius_def, Set.range_eq_empty, Real.sInf_empty]

/-- `sphericalCircumradius {0}` equals `0`. -/
@[simp]
theorem sphericalCircumradius_singleton_zero : sphericalCircumradius ({0} : Set E) = 0 := by
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · rw [sphericalCircumradius_def,
      show sphericalCapRadius ({0} : Set E) = fun _ ↦ 0 from
        funext sphericalCapRadius_singleton_zero,
      @Set.range_const _ _ hne, csInf_singleton]
  · have : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    rw [sphericalCircumradius_def, Set.range_eq_empty, Real.sInf_empty]

/-- `sphericalCircumradius C` is nonnegative. -/
theorem sphericalCircumradius_nonneg (C : Set E) : 0 ≤ sphericalCircumradius C :=
  Real.sInf_nonneg fun _ ⟨u, hu⟩ ↦ hu ▸ sphericalCapRadius_nonneg C u

/-- `sphericalCircumradius C` is at most `π`. -/
theorem sphericalCircumradius_le_pi (C : Set E) : sphericalCircumradius C ≤ Real.pi := by
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · obtain ⟨u⟩ := hne
    exact (csInf_le (bddBelow_range_sphericalCapRadius C) ⟨u, rfl⟩).trans
      (sphericalCapRadius_le_pi C u)
  · have : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    rw [sphericalCircumradius_def, Set.range_eq_empty, Real.sInf_empty]
    exact Real.pi_pos.le

/-- `sphericalCircumradius C` is bounded above by `sphericalCapRadius C u` for every `u`. -/
theorem sphericalCircumradius_le_sphericalCapRadius {C : Set E}
    (u : Metric.sphere (0 : E) 1) :
    sphericalCircumradius C ≤ sphericalCapRadius C u :=
  csInf_le (bddBelow_range_sphericalCapRadius C) ⟨u, rfl⟩

/-- If `C` is nonempty and every `c ∈ C` has `sphericalRayAngle c u ≤ r`, then
`sphericalCircumradius C ≤ r`. -/
theorem sphericalCircumradius_le_of_mem_sphere {C : Set E} (hC : C.Nonempty)
    (u : Metric.sphere (0 : E) 1) {r : ℝ} (h : ∀ c ∈ C, sphericalRayAngle c (u : E) ≤ r) :
    sphericalCircumradius C ≤ r :=
  (sphericalCircumradius_le_sphericalCapRadius u).trans ((sphericalCapRadius_le_iff hC u).2 h)

/-- `sphericalCircumradius` is monotone in `C`. -/
theorem sphericalCircumradius_mono {C₁ C₂ : Set E} (hsub : C₁ ⊆ C₂) :
    sphericalCircumradius C₁ ≤ sphericalCircumradius C₂ := by
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · exact ciInf_mono (bddBelow_range_sphericalCapRadius C₁) fun u ↦
      sphericalCapRadius_mono hsub u
  · have : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    simp [sphericalCircumradius_def, Set.range_eq_empty]

/-- When `(C \ {0}).Nonempty`, removing `0` does not change `sphericalCircumradius`. -/
theorem sphericalCircumradius_diff_zero {C : Set E} (hC0 : (C \ {0}).Nonempty) :
    sphericalCircumradius (C \ {0}) = sphericalCircumradius C := by
  simp only [sphericalCircumradius_def]
  congr 1; ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rwa [← sphericalCapRadius_diff_zero hC0 u]⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rwa [sphericalCapRadius_diff_zero hC0 u]⟩⟩

/-- Linear isometric equivalences preserve `sphericalCircumradius`. -/
@[simp]
theorem sphericalCircumradius_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (C : Set E) :
    sphericalCircumradius (e '' C) = sphericalCircumradius C := by
  simp only [sphericalCircumradius_def]
  congr 1; rw [← e.unitSphereEquiv.surjective.range_comp _]
  ext r; simp [Function.comp_def, sphericalCapRadius_linearIsometryEquiv]

end SphericalCircumradius

/-! ### 4. Spherical Circumcenters: Existence, Uniqueness, and Acute Criterion -/

section SphericalCircumcenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `u : Metric.sphere (0 : E) 1` is a spherical circumcenter of `C` when `sphericalCapRadius C u`
attains `sphericalCircumradius C`. -/
def IsSphericalCircumcenter (C : Set E) (u : Metric.sphere (0 : E) 1) : Prop :=
  sphericalCapRadius C u = sphericalCircumradius C

/-- Definitional unfolding of `InnerProductGeometry.IsSphericalCircumcenter`. -/
theorem isSphericalCircumcenter_def (C : Set E) (u : Metric.sphere (0 : E) 1) :
    IsSphericalCircumcenter C u = (sphericalCapRadius C u = sphericalCircumradius C) :=
  (rfl)

/-- Characterization of `InnerProductGeometry.IsSphericalCircumcenter`. -/
@[simp, grind =]
theorem isSphericalCircumcenter_iff {C : Set E} {u : Metric.sphere (0 : E) 1} :
    IsSphericalCircumcenter C u ↔ sphericalCapRadius C u = sphericalCircumradius C :=
  Iff.rfl

/-- `u` is a spherical circumcenter of `C` iff `sphericalCapRadius C u ≤ sphericalCircumradius C`.
-/
theorem isSphericalCircumcenter_iff_le {C : Set E} {u : Metric.sphere (0 : E) 1} :
    IsSphericalCircumcenter C u ↔ sphericalCapRadius C u ≤ sphericalCircumradius C :=
  ⟨le_of_eq, fun h ↦ le_antisymm h (sphericalCircumradius_le_sphericalCapRadius u)⟩

private lemma lipschitzWith_sInf_inner_diff_zero {C : Set E} (hC0 : (C \ {0}).Nonempty) :
    LipschitzWith 1
      (fun u : Metric.sphere (0 : E) 1 ↦
        sInf ((fun c : E ↦ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) '' (C \ {0}))) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  set g : Metric.sphere (0 : E) 1 → ℝ :=
    fun w ↦ sInf ((fun c : E ↦ ⟪‖c‖⁻¹ • c, (w : E)⟫_ℝ) '' (C \ {0}))
  have hle : ∀ w₁ w₂ : Metric.sphere (0 : E) 1, g w₁ ≤ g w₂ + dist w₁ w₂ := fun w₁ w₂ ↦ by
    suffices h : g w₁ - dist w₁ w₂ ≤ g w₂ by linarith
    refine le_csInf (hC0.image _) fun x ⟨c, hc, hx⟩ ↦ ?_
    rw [← hx]
    have hdiff : ⟪‖c‖⁻¹ • c, (w₁ : E)⟫_ℝ - ⟪‖c‖⁻¹ • c, (w₂ : E)⟫_ℝ ≤ dist w₁ w₂ := by
      rw [← inner_sub_right]
      calc ⟪‖c‖⁻¹ • c, (w₁ : E) - (w₂ : E)⟫_ℝ
          ≤ ‖‖c‖⁻¹ • c‖ * ‖(w₁ : E) - (w₂ : E)‖ := real_inner_le_norm _ _
        _ = dist w₁ w₂ := by
            rw [norm_inv_smul_eq_one hc.2, one_mul, ← dist_eq_norm, ← Subtype.dist_eq]
    have hmem : g w₁ ≤ ⟪‖c‖⁻¹ • c, (w₁ : E)⟫_ℝ :=
      csInf_le (bddBelow_image_inner_diff_zero C w₁) (Set.mem_image_of_mem _ hc)
    linarith
  have h1 := hle v u
  have h2 := hle u v
  rw [dist_comm v u] at h1
  exact ⟨by linarith, by linarith⟩

/-- In a finite-dimensional nontrivial real inner product space, every nonempty set `C : Set E`
admits a spherical circumcenter. -/
theorem exists_isSphericalCircumcenter [FiniteDimensional ℝ E] [Nontrivial E] {C : Set E}
    (hC : C.Nonempty) : ∃ u : Metric.sphere (0 : E) 1, IsSphericalCircumcenter C u := by
  by_cases hC0 : (C \ {0}).Nonempty
  · have hcompact : IsCompact (Set.univ : Set (Metric.sphere (0 : E) 1)) :=
      isCompact_univ_iff.2 (isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1))
    have hcont_g : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
        sInf ((fun c : E ↦ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) '' (C \ {0}))) :=
      (lipschitzWith_sInf_inner_diff_zero hC0).continuous
    have hcont : Continuous (sphericalCapRadius C) := by
      have heq : sphericalCapRadius C = fun u : Metric.sphere (0 : E) 1 ↦
          Real.arccos (sInf ((fun c : E ↦ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) '' (C \ {0}))) :=
        funext (sphericalCapRadius_eq_arccos_sInf hC0)
      rw [heq]; exact Real.continuous_arccos.comp hcont_g
    obtain ⟨u⟩ := unitSphere_nonempty (E := E)
    obtain ⟨u₀, _, hu₀⟩ := hcompact.exists_isMinOn ⟨u, Set.mem_univ u⟩ hcont.continuousOn
    refine ⟨u₀, isSphericalCircumcenter_iff_le.2 ?_⟩
    exact le_csInf (@Set.range_nonempty _ _ ⟨u⟩ _) fun _ ⟨w, hw⟩ ↦ hw ▸ hu₀ (Set.mem_univ w)
  · have hsub0 : C = {0} := by
      ext c
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · by_contra hc0; exact hC0 ⟨c, hc, hc0⟩
      · rw [Set.mem_singleton_iff.1 hc]
        obtain ⟨c₀, hc₀⟩ := hC
        have hc₀0 : c₀ = 0 := by by_contra hne; exact hC0 ⟨c₀, hc₀, hne⟩
        exact hc₀0 ▸ hc₀
    obtain ⟨u₀⟩ := unitSphere_nonempty (E := E)
    refine ⟨u₀, ?_⟩
    rw [isSphericalCircumcenter_iff, hsub0, sphericalCapRadius_singleton_zero,
      sphericalCircumradius_singleton_zero]

/-- Whenever `(C \ {0}).Nonempty` and `sphericalCircumradius C < π / 2`, the spherical
circumcenter of `C` is unique. -/
theorem IsSphericalCircumcenter.unique {C : Set E} (hC0 : (C \ {0}).Nonempty)
    (hα : sphericalCircumradius C < Real.pi / 2) {u₁ u₂ : Metric.sphere (0 : E) 1}
    (h₁ : IsSphericalCircumcenter C u₁) (h₂ : IsSphericalCircumcenter C u₂) : u₁ = u₂ := by
  by_contra hne
  set α := sphericalCircumradius C
  have hα_nonneg : 0 ≤ α := sphericalCircumradius_nonneg C
  have hα_lt_pi : α < Real.pi := hα.trans (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hinner_ge : ∀ c ∈ C \ {0},
      Real.cos α ≤ ⟪‖c‖⁻¹ • c, (u₁ : E)⟫_ℝ ∧ Real.cos α ≤ ⟪‖c‖⁻¹ • c, (u₂ : E)⟫_ℝ := by
    intro c hc
    have hle₁ : Real.arccos ⟪‖c‖⁻¹ • c, (u₁ : E)⟫_ℝ ≤ α := by
      rw [← sphericalRayAngle_eq_arccos_inner hc.2 (norm_eq_of_mem_sphere u₁)]
      exact (le_sphericalCapRadius_of_mem hc.1 u₁).trans_eq (isSphericalCircumcenter_iff.1 h₁)
    have hle₂ : Real.arccos ⟪‖c‖⁻¹ • c, (u₂ : E)⟫_ℝ ≤ α := by
      rw [← sphericalRayAngle_eq_arccos_inner hc.2 (norm_eq_of_mem_sphere u₂)]
      exact (le_sphericalCapRadius_of_mem hc.1 u₂).trans_eq (isSphericalCircumcenter_iff.1 h₂)
    have hIcc₁ := inner_inv_smul_mem_Icc hc.2 u₁
    have hIcc₂ := inner_inv_smul_mem_Icc hc.2 u₂
    refine ⟨?_, ?_⟩
    · calc Real.cos α
          ≤ Real.cos (Real.arccos ⟪‖c‖⁻¹ • c, (u₁ : E)⟫_ℝ) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hα_lt_pi.le hle₁
        _ = ⟪‖c‖⁻¹ • c, (u₁ : E)⟫_ℝ := Real.cos_arccos hIcc₁.1 hIcc₁.2
    · calc Real.cos α
          ≤ Real.cos (Real.arccos ⟪‖c‖⁻¹ • c, (u₂ : E)⟫_ℝ) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hα_lt_pi.le hle₂
        _ = ⟪‖c‖⁻¹ • c, (u₂ : E)⟫_ℝ := Real.cos_arccos hIcc₂.1 hIcc₂.2
  have hsub_pos : 0 < ‖(u₁ : E) - (u₂ : E)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 hne))
  have hpar : ‖(u₁ : E) + (u₂ : E)‖ ^ 2 + ‖(u₁ : E) - (u₂ : E)‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℝ (u₁ : E) (u₂ : E)
    rw [norm_eq_of_mem_sphere u₁, norm_eq_of_mem_sphere u₂] at hp; linarith
  have hsum_sq_lt : ‖(u₁ : E) + (u₂ : E)‖ ^ 2 < 4 := by nlinarith [sq_pos_of_pos hsub_pos]
  have hsum_lt : ‖(u₁ : E) + (u₂ : E)‖ < 2 := by nlinarith [norm_nonneg ((u₁ : E) + (u₂ : E))]
  have ⟨c₀, hc₀⟩ := hC0
  have hsum_ge : 2 * Real.cos α ≤ ‖(u₁ : E) + (u₂ : E)‖ := by
    have hb := hinner_ge c₀ hc₀
    have hc_le : ⟪‖c₀‖⁻¹ • c₀, (u₁ : E) + (u₂ : E)⟫_ℝ ≤
        ‖‖c₀‖⁻¹ • c₀‖ * ‖(u₁ : E) + (u₂ : E)‖ := real_inner_le_norm _ _
    rw [norm_inv_smul_eq_one hc₀.2, one_mul, inner_add_right] at hc_le; linarith
  have hsum_pos : 0 < ‖(u₁ : E) + (u₂ : E)‖ := by linarith
  have hsum_ne : (u₁ : E) + (u₂ : E) ≠ 0 := norm_pos_iff.1 hsum_pos
  have hcos_lt_one : Real.cos α < 1 := by linarith
  set r : ℝ := ‖(u₁ : E) + (u₂ : E)‖
  let w : Metric.sphere (0 : E) 1 :=
    ⟨r⁻¹ • ((u₁ : E) + (u₂ : E)), mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hsum_ne)⟩
  set m : ℝ := min 1 ((2 / r) * Real.cos α)
  have hm_gt : Real.cos α < m := by
    refine lt_min hcos_lt_one ?_
    have h1lt : 1 < 2 / r := (one_lt_div hsum_pos).2 hsum_lt
    nlinarith
  have hm_Icc : m ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [min_le_right 1 ((2 / r) * Real.cos α)], min_le_left _ _⟩
  have harccos_lt : Real.arccos m < α := by
    have hcos_Icc : Real.cos α ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩
    calc Real.arccos m
        < Real.arccos (Real.cos α) := Real.strictAntiOn_arccos hcos_Icc hm_Icc hm_gt
      _ = α := Real.arccos_cos hα_nonneg hα_lt_pi.le
  have hcap_le : sphericalCapRadius C w ≤ Real.arccos m := by
    rw [sphericalCapRadius_le_iff (hC0.mono Set.sdiff_subset) w]
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0; rw [sphericalRayAngle_zero_left]; exact Real.arccos_nonneg m
    · have hb := hinner_ge c ⟨hc, hc0⟩
      have hw_inner : m ≤ ⟪‖c‖⁻¹ • c, (w : E)⟫_ℝ := by
        have hw0 : (2 / r) * Real.cos α ≤ ⟪‖c‖⁻¹ • c, (w : E)⟫_ℝ := by
          change (2 / r) * Real.cos α ≤ ⟪‖c‖⁻¹ • c, r⁻¹ • ((u₁ : E) + (u₂ : E))⟫_ℝ
          rw [real_inner_smul_right, inner_add_right, div_mul_eq_mul_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hsum_pos.le)
        exact (min_le_right _ _).trans hw0
      rw [sphericalRayAngle_eq_arccos_inner hc0 (norm_eq_of_mem_sphere w)]
      exact Real.arccos_le_arccos hw_inner
  exact lt_irrefl α ((sphericalCircumradius_le_sphericalCapRadius w).trans_lt
    (hcap_le.trans_lt harccos_lt))

/-- Criterion for `sphericalCircumradius C < π / 2` in terms of a uniform positive inner product
threshold (without finite-dimensionality for the reverse implication). -/
theorem sphericalCircumradius_lt_pi_div_two_of_exists_pos_inner {C : Set E} (hC : C.Nonempty)
    {u : Metric.sphere (0 : E) 1} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ c ∈ C \ {0}, δ ≤ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) :
    sphericalCircumradius C < Real.pi / 2 := by
  by_cases hC0 : (C \ {0}).Nonempty
  · have hcap : sphericalCapRadius C u ≤ Real.arccos δ := by
      rw [sphericalCapRadius_le_iff hC u]
      intro c hc
      by_cases hc0 : c = 0
      · subst hc0; rw [sphericalRayAngle_zero_left]; exact Real.arccos_nonneg _
      · rw [sphericalRayAngle_eq_arccos_inner hc0 (norm_eq_of_mem_sphere u)]
        exact Real.arccos_le_arccos (h c ⟨hc, hc0⟩)
    exact (sphericalCircumradius_le_sphericalCapRadius u).trans_lt
      (hcap.trans_lt (Real.arccos_lt_pi_div_two.2 hδ))
  · have hsub0 : C = {0} := by
      ext c
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · by_contra hc0; exact hC0 ⟨c, hc, hc0⟩
      · rw [Set.mem_singleton_iff.1 hc]
        obtain ⟨c₀, hc₀⟩ := hC
        have hc₀0 : c₀ = 0 := by by_contra hne; exact hC0 ⟨c₀, hc₀, hne⟩
        exact hc₀0 ▸ hc₀
    rw [hsub0, sphericalCircumradius_singleton_zero]; positivity

/-- In a finite-dimensional nontrivial space, when `(C \ {0}).Nonempty`,
`sphericalCircumradius C < π / 2` iff some unit vector `u` has uniform positive inner product
`δ ≤ ⟪‖c‖⁻¹ • c, u⟫_ℝ` on `C \ {0}`. -/
theorem sphericalCircumradius_lt_pi_div_two_iff_exists_pos_inner [FiniteDimensional ℝ E]
    [Nontrivial E] {C : Set E} (hC0 : (C \ {0}).Nonempty) :
    sphericalCircumradius C < Real.pi / 2 ↔
      ∃ u : Metric.sphere (0 : E) 1, ∃ δ > 0, ∀ c ∈ C \ {0}, δ ≤ ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ := by
  refine ⟨fun hα ↦ ?_, fun ⟨u, δ, hδ, h⟩ ↦
    sphericalCircumradius_lt_pi_div_two_of_exists_pos_inner (hC0.mono Set.sdiff_subset) hδ h⟩
  obtain ⟨u, hu⟩ := exists_isSphericalCircumcenter (hC0.mono Set.sdiff_subset)
  set α := sphericalCircumradius C
  have hα_nn : 0 ≤ α := sphericalCircumradius_nonneg C
  have hα_lt_pi : α < Real.pi := hα.trans (by linarith [Real.pi_pos])
  refine ⟨u, Real.cos α, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα_nn], hα⟩,
    fun c hc ↦ ?_⟩
  have hle : Real.arccos ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ ≤ α := by
    rw [← sphericalRayAngle_eq_arccos_inner hc.2 (norm_eq_of_mem_sphere u)]
    exact (le_sphericalCapRadius_of_mem hc.1 u).trans_eq (isSphericalCircumcenter_iff.1 hu)
  have hcIcc := inner_inv_smul_mem_Icc hc.2 u
  calc Real.cos α
      ≤ Real.cos (Real.arccos ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hα_lt_pi.le hle
    _ = ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ := Real.cos_arccos hcIcc.1 hcIcc.2

end SphericalCircumcenter

/-! ### 5. Weak Geodesic Convexity on Spheres -/

section WeakGeodesicConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `C` of `Metric.sphere (0 : E) 1` is weakly geodesically convex if it contains every
minimizing geodesic joining distinct non-antipodal points of `C`, and whenever `u, -u ∈ C`, at
least one great semicircle from `u` to `-u` lies in `C`. -/
def IsWeaklyGeodesicallyConvex (C : Set (Metric.sphere (0 : E) 1)) : Prop :=
  (∀ u ∈ C, ∀ w ∈ C, ∀ (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)),
    ∀ t ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle (u : E) (w : E)),
      Metric.sphericalGeodesic u w hne hant t ∈ C) ∧
  (∀ u ∈ C, -u ∈ C → ∃ v : Metric.sphere (0 : E) 1, ∃ huv : ⟪(u : E), (v : E)⟫_ℝ = 0,
    ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, TauCeti.greatCircle u v huv t ∈ C)

/-- Definitional unfolding of `InnerProductGeometry.IsWeaklyGeodesicallyConvex`. -/
theorem isWeaklyGeodesicallyConvex_def (C : Set (Metric.sphere (0 : E) 1)) :
    IsWeaklyGeodesicallyConvex C =
      ((∀ u ∈ C, ∀ w ∈ C, ∀ (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)),
        ∀ t ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle (u : E) (w : E)),
          Metric.sphericalGeodesic u w hne hant t ∈ C) ∧
      (∀ u ∈ C, -u ∈ C → ∃ v : Metric.sphere (0 : E) 1, ∃ huv : ⟪(u : E), (v : E)⟫_ℝ = 0,
        ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, TauCeti.greatCircle u v huv t ∈ C)) :=
  (rfl)

/-- Characterization of `InnerProductGeometry.IsWeaklyGeodesicallyConvex`. -/
@[simp, grind =]
theorem isWeaklyGeodesicallyConvex_iff {C : Set (Metric.sphere (0 : E) 1)} :
    IsWeaklyGeodesicallyConvex C ↔
      (∀ u ∈ C, ∀ w ∈ C, ∀ (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)),
        ∀ t ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle (u : E) (w : E)),
          Metric.sphericalGeodesic u w hne hant t ∈ C) ∧
      (∀ u ∈ C, -u ∈ C → ∃ v : Metric.sphere (0 : E) 1, ∃ huv : ⟪(u : E), (v : E)⟫_ℝ = 0,
        ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, TauCeti.greatCircle u v huv t ∈ C) :=
  Iff.rfl

private lemma angle_unit_mem_Ioo {u w : Metric.sphere (0 : E) 1} (hne : u ≠ w)
    (hant : (u : E) ≠ -(w : E)) :
    InnerProductGeometry.angle (u : E) (w : E) ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hw : ‖(w : E)‖ = 1 := norm_eq_of_mem_sphere w
  have hmem : ⟪(u : E), (w : E)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]
    simpa [hu, hw] using abs_real_inner_le_norm (u : E) (w : E)
  have hlt1 : ⟪(u : E), (w : E)⟫_ℝ < 1 := lt_of_le_of_ne hmem.2 fun heq ↦
    Subtype.coe_ne_coe.2 hne ((inner_eq_one_iff_of_norm_eq_one hu hw).1 heq)
  have hgt1 : -1 < ⟪(u : E), (w : E)⟫_ℝ := lt_of_le_of_ne hmem.1 fun heq ↦ hant <| by
    have hneg1 : ⟪(u : E), -(w : E)⟫_ℝ = 1 := by rw [inner_neg_right, ← heq, neg_neg]
    exact (inner_eq_one_iff_of_norm_eq_one hu (by simp [hw])).1 hneg1
  rw [InnerProductGeometry.angle, hu, hw, mul_one, div_one]
  exact ⟨Real.arccos_pos.2 hlt1, Real.arccos_lt_pi.2 hgt1⟩

/-- The unit sphere section of a pointed `ConvexCone ℝ E` is weakly geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_of_sub_sphere_inter_cone (K : ConvexCone ℝ E)
    (hpointed : ∀ x ∈ K, -x ∈ K → x = 0) :
    IsWeaklyGeodesicallyConvex {c : Metric.sphere (0 : E) 1 | (c : E) ∈ K} := by
  rw [isWeaklyGeodesicallyConvex_iff]
  refine ⟨fun u hu w hw hne hant t ht ↦ ?_, fun u hu hnu ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hu]
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [hw]
    set θ := InnerProductGeometry.angle (u : E) (w : E)
    have hIoo := angle_unit_mem_Ioo hne hant
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
    have hsin1 : 0 < Real.sin (θ - t) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht_lt) (by linarith [hIoo.2])
    have hsin2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (ht_lt.trans hIoo.2)
    change (Metric.sphericalGeodesic u w hne hant t : E) ∈ K
    rw [Metric.coe_sphericalGeodesic_apply, Metric.sphericalGeodesicVec_def, smul_add, smul_smul,
      smul_smul]
    exact K.add_mem (K.smul_mem (mul_pos (inv_pos.2 hsin_pos) hsin1) hu)
      (K.smul_mem (mul_pos (inv_pos.2 hsin_pos) hsin2) hw)
  · have hzero : (u : E) = 0 := hpointed (u : E) hu (by simpa [coe_neg_sphere] using hnu)
    exact absurd hzero (coe_sphere_ne_zero u)

/-- Pointed intersections of weakly geodesically convex sets are weakly geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_iInter {ι : Sort*}
    {C : ι → Set (Metric.sphere (0 : E) 1)} (hC : ∀ i, IsWeaklyGeodesicallyConvex (C i))
    (hpointed : ∀ u ∈ ⋂ i, C i, -u ∉ ⋂ i, C i) :
    IsWeaklyGeodesicallyConvex (⋂ i, C i) := by
  rw [isWeaklyGeodesicallyConvex_iff]
  refine ⟨fun u hu w hw hne hant t ht ↦ ?_, fun u hu hnu ↦ absurd hnu (hpointed u hu)⟩
  rw [Set.mem_iInter] at hu hw ⊢
  exact fun i ↦ (hC i).1 u (hu i) w (hw i) hne hant t ht

/-- Pointed binary intersections of weakly geodesically convex sets are weakly geodesically
convex. -/
theorem IsWeaklyGeodesicallyConvex.inter {C₁ C₂ : Set (Metric.sphere (0 : E) 1)}
    (h₁ : IsWeaklyGeodesicallyConvex C₁) (h₂ : IsWeaklyGeodesicallyConvex C₂)
    (hpointed : ∀ u ∈ C₁ ∩ C₂, -u ∉ C₁ ∩ C₂) :
    IsWeaklyGeodesicallyConvex (C₁ ∩ C₂) :=
  ⟨fun u hu w hw hne hant t ht ↦
    ⟨h₁.1 u hu.1 w hw.1 hne hant t ht, h₂.1 u hu.2 w hw.2 hne hant t ht⟩,
    fun u hu hnu ↦ absurd hnu (hpointed u hu)⟩

/-- In dimension at least `2`, every closed halfspace section
`{c : Metric.sphere (0 : E) 1 | 0 ≤ ⟪a, (c : E)⟫_ℝ}` is weakly geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_closedHalfspace (hdim : 2 ≤ Module.finrank ℝ E) (a : E) :
    IsWeaklyGeodesicallyConvex {c : Metric.sphere (0 : E) 1 | 0 ≤ ⟪a, (c : E)⟫_ℝ} := by
  rw [isWeaklyGeodesicallyConvex_iff]
  refine ⟨fun u hu w hw hne hant t ht ↦ ?_, fun u hu hnu ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hu
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa using hw
    set θ := InnerProductGeometry.angle (u : E) (w : E)
    have hIoo := angle_unit_mem_Ioo hne hant
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
    have hsin1 : 0 < Real.sin (θ - t) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht_lt) (by linarith [hIoo.2])
    have hsin2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (ht_lt.trans hIoo.2)
    change 0 ≤ ⟪a, (Metric.sphericalGeodesic u w hne hant t : E)⟫_ℝ
    rw [Metric.coe_sphericalGeodesic_apply, Metric.sphericalGeodesicVec_def, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.2 hsin_pos.le)
      (add_nonneg (mul_nonneg hsin1.le hu) (mul_nonneg hsin2.le hw))
  · have hau0 : ⟪a, (u : E)⟫_ℝ = 0 := by
      have h1 : 0 ≤ ⟪a, (u : E)⟫_ℝ := hu
      have h2 : 0 ≤ ⟪a, -(u : E)⟫_ℝ := by simpa [coe_neg_sphere] using hnu
      rw [inner_neg_right] at h2; linarith
    by_cases ha0 : a = 0
    · obtain ⟨v, huv⟩ := exists_unit_orth_of_two_le_finrank hdim u
      refine ⟨v, huv, fun t _ ↦ ?_⟩
      change 0 ≤ ⟪a, (TauCeti.greatCircle u v huv t : E)⟫_ℝ
      rw [ha0, inner_zero_left]
    · let v : Metric.sphere (0 : E) 1 :=
        ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one ha0)⟩
      have huv : ⟪(u : E), (v : E)⟫_ℝ = 0 := by
        change ⟪(u : E), ‖a‖⁻¹ • a⟫_ℝ = 0
        rw [real_inner_smul_right, real_inner_comm, hau0, mul_zero]
      refine ⟨v, huv, fun t ht ↦ ?_⟩
      change 0 ≤ ⟪a, (TauCeti.greatCircle u v huv t : E)⟫_ℝ
      rw [TauCeti.coe_greatCircle_apply, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hau0, mul_zero, zero_add]
      change 0 ≤ Real.sin t * ⟪a, ‖a‖⁻¹ • a⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
        (mul_nonneg (inv_nonneg.2 (norm_nonneg a)) (sq_nonneg ‖a‖))

/-- In dimension at least `2`, `Metric.closedHemisphere a` is weakly geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_closedHemisphere (hdim : 2 ≤ Module.finrank ℝ E) (a : E) :
    IsWeaklyGeodesicallyConvex (Metric.closedHemisphere a) := by
  have heq : Metric.closedHemisphere a = {c : Metric.sphere (0 : E) 1 | 0 ≤ ⟪a, (c : E)⟫_ℝ} := by
    ext c; rw [Metric.mem_closedHemisphere, Set.mem_ofPred_eq, real_inner_comm]
  rw [heq]; exact isWeaklyGeodesicallyConvex_closedHalfspace hdim a

/-- Pointed intersections of closed halfspace sections `{c | ∀ a ∈ S, 0 ≤ ⟪a, c⟫_ℝ}` are weakly
geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_iInter_closedHalfspace (S : Set E)
    (hpointed : ∀ u : Metric.sphere (0 : E) 1,
      (∀ a ∈ S, 0 ≤ ⟪a, (u : E)⟫_ℝ) → ¬ ∀ a ∈ S, 0 ≤ ⟪a, -(u : E)⟫_ℝ) :
    IsWeaklyGeodesicallyConvex {c : Metric.sphere (0 : E) 1 | ∀ a ∈ S, 0 ≤ ⟪a, (c : E)⟫_ℝ} := by
  let K : ConvexCone ℝ E :=
    { carrier := {x : E | ∀ a ∈ S, 0 ≤ ⟪a, x⟫_ℝ}
      smul_mem' := fun r hr x hx a ha ↦ by
        rw [real_inner_smul_right]; exact mul_nonneg hr.le (hx a ha)
      add_mem' := fun x hx y hy a ha ↦ by
        rw [inner_add_right]; exact add_nonneg (hx a ha) (hy a ha) }
  refine isWeaklyGeodesicallyConvex_of_sub_sphere_inter_cone K fun x hx hnx ↦ ?_
  by_contra hx0
  let u : Metric.sphere (0 : E) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hx0)⟩
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine hpointed u (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · change 0 ≤ ⟪a, ‖x‖⁻¹ • x⟫_ℝ
    rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.2 hnx_pos.le) (hx a ha)
  · change 0 ≤ ⟪a, -(‖x‖⁻¹ • x)⟫_ℝ
    rw [inner_neg_right, real_inner_smul_right, ← mul_neg, ← inner_neg_right]
    exact mul_nonneg (inv_nonneg.2 hnx_pos.le) (hnx a ha)

end WeakGeodesicConvexity

end InnerProductGeometry

namespace Metric

open InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any spherically convex set admitting an orthogonal unit vector at antipodal pairs is weakly
geodesically convex. -/
theorem IsSphericallyConvex.isWeaklyGeodesicallyConvex_of_exists_orth
    {C : Set (sphere (0 : E) 1)} (hC : IsSphericallyConvex C)
    (horth : ∀ u ∈ C, -u ∈ C → ∃ v : sphere (0 : E) 1, ⟪(u : E), (v : E)⟫_ℝ = 0) :
    IsWeaklyGeodesicallyConvex C := by
  rw [isSphericallyConvex_iff] at hC
  refine ⟨hC.1, fun u hu hnu ↦ ?_⟩
  obtain ⟨v, huv⟩ := horth u hu hnu
  exact ⟨v, huv, hC.2 u hu hnu v huv⟩

/-- In dimension at least `2`, every spherically convex set is weakly geodesically convex. -/
theorem IsSphericallyConvex.isWeaklyGeodesicallyConvex {C : Set (sphere (0 : E) 1)}
    (hC : IsSphericallyConvex C) (hdim : 2 ≤ Module.finrank ℝ E) :
    IsWeaklyGeodesicallyConvex C :=
  hC.isWeaklyGeodesicallyConvex_of_exists_orth fun u _ _ ↦
    exists_unit_orth_of_two_le_finrank hdim u

open scoped Pointwise in
/-- Any proper spherically convex set (`C ≠ Set.univ`) is weakly geodesically convex in any
dimension. -/
theorem IsSphericallyConvex.isWeaklyGeodesicallyConvex_of_ne_univ {C : Set (sphere (0 : E) 1)}
    (hC : IsSphericallyConvex C) (hCuniv : C ≠ Set.univ) : IsWeaklyGeodesicallyConvex C := by
  have hC' := isSphericallyConvex_iff.1 hC
  refine ⟨hC'.1, fun u hu hnu ↦ ?_⟩
  have hpointed := ((isSphericallyConvex_iff_convex_and_pointed ⟨u, hu⟩ hCuniv).1 hC).2
  have hinter : (u : E) ∈ radialCone C ∩ -(radialCone C) :=
    ⟨coe_mem_radialCone hu, Set.mem_neg.2 (by simpa [coe_neg_sphere] using coe_mem_radialCone hnu)⟩
  rw [hpointed, Set.mem_singleton_iff] at hinter
  exact absurd hinter (coe_sphere_ne_zero u)

end Metric

namespace InnerProductGeometry

/-! ### 6. Planar Arc Characterization and Arc-Halving on `S¹` -/

section PlanarArcHalving

private lemma angle_greatCircle_eq_abs_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Metric.sphere (0 : E) 1)
    (huv : ⟪(u : E), (v : E)⟫_ℝ = 0) {φ ψ : ℝ} (h : |φ - ψ| ≤ Real.pi) :
    InnerProductGeometry.angle (TauCeti.greatCircle u v huv φ : E)
      (TauCeti.greatCircle u v huv ψ : E) = |φ - ψ| := by
  rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere _, mul_one,
    div_one, TauCeti.inner_greatCircle, ← Real.cos_abs (φ - ψ),
    Real.arccos_cos (abs_nonneg _) h]

private lemma sphericalGeodesic_greatCircle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Metric.sphere (0 : E) 1)
    (huv : ⟪(u : E), (v : E)⟫_ℝ = 0) {φ ψ : ℝ} (hφψ : φ < ψ) (hgap : ψ - φ < Real.pi)
    (hne : TauCeti.greatCircle u v huv φ ≠ TauCeti.greatCircle u v huv ψ)
    (hant : (TauCeti.greatCircle u v huv φ : E) ≠ -(TauCeti.greatCircle u v huv ψ : E))
    (t : ℝ) :
    Metric.sphericalGeodesic (TauCeti.greatCircle u v huv φ)
      (TauCeti.greatCircle u v huv ψ) hne hant t = TauCeti.greatCircle u v huv (φ + t) := by
  set d : ℝ := ψ - φ
  have hd_pos : 0 < d := sub_pos.2 hφψ
  have hd_le_pi : |φ - ψ| ≤ Real.pi := by
    rw [abs_sub_comm, abs_of_pos hd_pos]; exact hgap.le
  have hang : InnerProductGeometry.angle (TauCeti.greatCircle u v huv φ : E)
      (TauCeti.greatCircle u v huv ψ : E) = d := by
    rw [angle_greatCircle_eq_abs_sub u v huv hd_le_pi, abs_sub_comm, abs_of_pos hd_pos]
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd_pos hgap
  have hpsi : ψ = φ + d := by simp [d]
  apply Subtype.ext
  rw [Metric.coe_sphericalGeodesic_apply, Metric.sphericalGeodesicVec_def, hang,
    TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_apply,
    hpsi, smul_add, smul_add, smul_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hc_u : (Real.sin d)⁻¹ * (Real.sin (d - t) * Real.cos φ) +
      (Real.sin d)⁻¹ * (Real.sin t * Real.cos (φ + d)) = Real.cos (φ + t) := by
    field_simp [hsin_pos.ne']; rw [Real.sin_sub, Real.cos_add, Real.cos_add]; ring
  have hc_v : (Real.sin d)⁻¹ * (Real.sin (d - t) * Real.sin φ) +
      (Real.sin d)⁻¹ * (Real.sin t * Real.sin (φ + d)) = Real.sin (φ + t) := by
    field_simp [hsin_pos.ne']; rw [Real.sin_sub, Real.sin_add, Real.sin_add]; ring
  rw [← hc_u, ← hc_v]; module

private noncomputable def orthUnitFinTwo
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[-((u : EuclideanSpace ℝ (Fin 2)) 1), (u : EuclideanSpace ℝ (Fin 2)) 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hu_sq : ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
      have hn : ‖(u : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere u, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    rw [show (-((u : EuclideanSpace ℝ (Fin 2)) 1)) ^ 2 +
        ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 = 1 by linarith, Real.sqrt_one]⟩

private lemma inner_orthUnitFinTwo (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪(u : EuclideanSpace ℝ (Fin 2)), (orthUnitFinTwo u : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
  change ⟪(u : EuclideanSpace ℝ (Fin 2)),
    !₂[-((u : EuclideanSpace ℝ (Fin 2)) 1), (u : EuclideanSpace ℝ (Fin 2)) 0]⟫_ℝ = 0
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma eq_inner_smul_add_orthUnitFinTwo
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (u : EuclideanSpace ℝ (Fin 2)) +
      ⟪x, (orthUnitFinTwo u : EuclideanSpace ℝ (Fin 2))⟫_ℝ •
        (orthUnitFinTwo u : EuclideanSpace ℝ (Fin 2)) := by
  have hu_sq : ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
    have hn : ‖(u : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere u, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, orthUnitFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -((x 0) * hu_sq)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, orthUnitFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -((x 1) * hu_sq)

private lemma eq_inner_smul_add_orth_euclideanFinTwo
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (u : EuclideanSpace ℝ (Fin 2)) +
      ⟪x, (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (v : EuclideanSpace ℝ (Fin 2)) := by
  let w := orthUnitFinTwo u
  have hv_exp := eq_inner_smul_add_orthUnitFinTwo u (v : EuclideanSpace ℝ (Fin 2))
  have hvu : ⟪(v : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    rwa [real_inner_comm]
  rw [hvu, zero_smul, zero_add] at hv_exp
  set c := ⟪(v : EuclideanSpace ℝ (Fin 2)), (w : EuclideanSpace ℝ (Fin 2))⟫_ℝ
  have hc_sq : c ^ 2 = 1 := by
    have hnorm := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) hv_exp
    rw [norm_eq_of_mem_sphere v, one_pow, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere w, mul_one, sq_abs] at hnorm
    exact hnorm.symm
  have hvw : ⟪x, (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (v : EuclideanSpace ℝ (Fin 2)) =
      ⟪x, (w : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (w : EuclideanSpace ℝ (Fin 2)) := by
    conv_lhs => rw [hv_exp, real_inner_smul_right, smul_smul]
    rw [show c * ⟪x, (w : EuclideanSpace ℝ (Fin 2))⟫_ℝ * c =
        ⟪x, (w : EuclideanSpace ℝ (Fin 2))⟫_ℝ * c ^ 2 by ring, hc_sq, mul_one]
  rw [hvw]
  exact eq_inner_smul_add_orthUnitFinTwo u x

private lemma exists_angle_Icc_greatCircle_eq_of_angle_le
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_pi : α ≤ Real.pi)
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hc : InnerProductGeometry.angle (c : EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2)) ≤ α) :
    ∃ φ ∈ Set.Icc (-α) α, TauCeti.greatCircle u v huv φ = c := by
  set a := ⟪(c : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ
  set b := ⟪(c : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ
  have hcexp := eq_inner_smul_add_orth_euclideanFinTwo u v huv (c : EuclideanSpace ℝ (Fin 2))
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hn : ‖(c : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere c, one_pow]
    conv_lhs at hn => rw [hcexp, norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere v, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero, mul_zero,
      add_zero]
    linarith
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ha_ge : Real.cos α ≤ a := by
    have hcos_ang : Real.cos (InnerProductGeometry.angle (c : EuclideanSpace ℝ (Fin 2))
        (u : EuclideanSpace ℝ (Fin 2))) = a := by
      dsimp only [a]
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere c)
        (norm_eq_of_mem_sphere u)]
    rw [← hcos_ang]; exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hα_pi hc
  set θ := Real.arccos a
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg a
  have hθ_le : θ ≤ α := by
    rw [show θ = Real.arccos a from rfl, ← Real.arccos_cos hα_nn hα_pi]
    exact Real.arccos_le_arccos ha_ge
  have hsin_θ : Real.sin θ = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨θ, ⟨by linarith, hθ_le⟩, Subtype.ext ?_⟩
    rw [TauCeti.coe_greatCircle_apply, Real.cos_arccos ha1 ha2, hsin_θ, abs_of_nonneg hb]
    exact hcexp.symm
  · refine ⟨-θ, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
    rw [TauCeti.coe_greatCircle_apply, Real.cos_neg, Real.cos_arccos ha1 ha2, Real.sin_neg,
      hsin_θ, abs_of_neg hb, neg_neg]
    exact hcexp.symm

private lemma angle_le_of_isSphericalCircumcenter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set (Metric.sphere (0 : E) 1)}
    {u : Metric.sphere (0 : E) 1}
    (hu : IsSphericalCircumcenter ((Subtype.val : _ → E) '' C) u) {c : Metric.sphere (0 : E) 1}
    (hc : c ∈ C) :
    InnerProductGeometry.angle (c : E) (u : E) ≤
      sphericalCircumradius ((Subtype.val : _ → E) '' C) := by
  rw [← sphericalRayAngle_eq_angle (coe_sphere_ne_zero c) (coe_sphere_ne_zero u)]
  exact (le_sphericalCapRadius_of_mem (Set.mem_image_of_mem _ hc) u).trans_eq
    (isSphericalCircumcenter_iff.1 hu)

/-- Every nonempty closed weakly geodesically convex subset `C` of the unit circle `S¹` with
circumradius `α < π / 2` around circumcenter `u` equals the symmetric geodesic arc
`TauCeti.greatCircle u v huv '' Set.Icc (-α) α` for any unit vector `v ⊥ u`. -/
theorem eq_image_greatCircle_Icc_of_isSphericalCircumcenter_euclideanFinTwo
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hCclosed : IsClosed C) (hCconv : IsWeaklyGeodesicallyConvex C) (hCne : C.Nonempty)
    (hα : sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) <
      Real.pi / 2)
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hu : IsSphericalCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) u)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0) :
    C = TauCeti.greatCircle u v huv '' Set.Icc
      (-(sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C)))
      (sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C)) := by
  set α := sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C)
  have hα_nn : 0 ≤ α := sphericalCircumradius_nonneg _
  have hα_lt_pi : α < Real.pi := hα.trans (by linarith [Real.pi_pos])
  let g := TauCeti.greatCircle u v huv
  let A : Set ℝ := Set.Icc (-α) α ∩ g ⁻¹' C
  have hcont_g : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    simp only [TauCeti.coe_greatCircle_apply]
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hA_closed : IsClosed A := isClosed_Icc.inter (hCclosed.preimage hcont_g)
  have hA_ne : A.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hCne
    obtain ⟨φ₀, hφ₀_Icc, hφ₀_eq⟩ := exists_angle_Icc_greatCircle_eq_of_angle_le u v huv hα_nn
      hα_lt_pi.le (angle_le_of_isSphericalCircumcenter hu hc₀)
    exact ⟨φ₀, hφ₀_Icc, by simpa [A, g, hφ₀_eq] using hc₀⟩
  have hA_bddB : BddBelow A := ⟨-α, fun _ hx ↦ hx.1.1⟩
  have hA_bddA : BddAbove A := ⟨α, fun _ hx ↦ hx.1.2⟩
  set φ₁ := sInf A
  set φ₂ := sSup A
  have hφ₁_mem : φ₁ ∈ A := hA_closed.csInf_mem hA_ne hA_bddB
  have hφ₂_mem : φ₂ ∈ A := hA_closed.csSup_mem hA_ne hA_bddA
  have hφ₁_le : -α ≤ φ₁ := hφ₁_mem.1.1
  have hφ₂_le : φ₂ ≤ α := hφ₂_mem.1.2
  have hφ₁₂ : φ₁ ≤ φ₂ := le_csSup hA_bddA hφ₁_mem
  have hIcc_sub : Set.Icc φ₁ φ₂ ⊆ A := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt; · exact hφ₁_mem
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt; · exact hφ₂_mem
    have hφ_lt : φ₁ < φ₂ := hs_gt.trans hs_lt
    have hgap : φ₂ - φ₁ < Real.pi := by linarith
    have hgap_abs : |φ₁ - φ₂| ≤ Real.pi := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hφ_lt)]; exact hgap.le
    have hne : g φ₁ ≠ g φ₂ := by
      intro heq
      have h0 : InnerProductGeometry.angle (g φ₁ : EuclideanSpace ℝ (Fin 2))
          (g φ₂ : EuclideanSpace ℝ (Fin 2)) = 0 := by
        rw [heq]; exact angle_self (coe_sphere_ne_zero (g φ₂))
      rw [angle_greatCircle_eq_abs_sub u v huv hgap_abs, abs_sub_comm,
        abs_of_pos (sub_pos.2 hφ_lt)] at h0
      linarith
    have hant : (g φ₁ : EuclideanSpace ℝ (Fin 2)) ≠ -(g φ₂ : EuclideanSpace ℝ (Fin 2)) := by
      intro heq
      have hinner : ⟪(g φ₁ : EuclideanSpace ℝ (Fin 2)),
          (g φ₂ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = -1 := by
        rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (g φ₂),
          one_pow]
      rw [TauCeti.inner_greatCircle, ← Real.cos_abs (φ₁ - φ₂), abs_sub_comm,
        abs_of_pos (sub_pos.2 hφ_lt)] at hinner
      have hcos_gt : -1 < Real.cos (φ₂ - φ₁) := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨(sub_pos.2 hφ_lt).le, hgap.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ hgap
      linarith
    have hang_eq : InnerProductGeometry.angle (g φ₁ : EuclideanSpace ℝ (Fin 2))
        (g φ₂ : EuclideanSpace ℝ (Fin 2)) = φ₂ - φ₁ := by
      rw [angle_greatCircle_eq_abs_sub u v huv hgap_abs, abs_sub_comm,
        abs_of_pos (sub_pos.2 hφ_lt)]
    have ht_mem : s - φ₁ ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle
        (g φ₁ : EuclideanSpace ℝ (Fin 2)) (g φ₂ : EuclideanSpace ℝ (Fin 2))) := by
      rw [hang_eq]; exact ⟨by linarith, by linarith⟩
    have hgs : g s ∈ C := by
      have hgeo := hCconv.1 (g φ₁) hφ₁_mem.2 (g φ₂) hφ₂_mem.2 hne hant (s - φ₁) ht_mem
      rwa [sphericalGeodesic_greatCircle u v huv hφ_lt hgap hne hant (s - φ₁),
        add_sub_cancel] at hgeo
    exact ⟨⟨by linarith, by linarith⟩, hgs⟩
  have hmid_le : α ≤ (φ₂ - φ₁) / 2 := by
    set m := (φ₁ + φ₂) / 2
    set r := (φ₂ - φ₁) / 2
    have hr_lt_pi : r ≤ Real.pi := by dsimp only [r]; linarith
    refine sphericalCircumradius_le_of_mem_sphere (hCne.image _) (g m) ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨φ, hφ_Icc, hφ_eq⟩ := exists_angle_Icc_greatCircle_eq_of_angle_le u v huv hα_nn
      hα_lt_pi.le (angle_le_of_isSphericalCircumcenter hu hc)
    have hφ_A : φ ∈ A := ⟨hφ_Icc, by simpa [A, g, hφ_eq] using hc⟩
    have hφ_bounds : φ₁ ≤ φ ∧ φ ≤ φ₂ := ⟨csInf_le hA_bddB hφ_A, le_csSup hA_bddA hφ_A⟩
    have habs_le : |φ - m| ≤ r := by dsimp only [m, r]; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [sphericalRayAngle_eq_angle (coe_sphere_ne_zero c) (coe_sphere_ne_zero (g m)), ← hφ_eq,
      angle_greatCircle_eq_abs_sub u v huv (habs_le.trans hr_lt_pi)]
    exact habs_le
  have hφ₁_eq : φ₁ = -α := by linarith
  have hφ₂_eq : φ₂ = α := by linarith
  rw [hφ₁_eq, hφ₂_eq] at hIcc_sub
  ext c
  refine ⟨fun hc ↦ ?_, fun ⟨φ, hφ, hφ_eq⟩ ↦ hφ_eq ▸ (hIcc_sub hφ).2⟩
  exact exists_angle_Icc_greatCircle_eq_of_angle_le u v huv hα_nn hα_lt_pi.le
    (angle_le_of_isSphericalCircumcenter hu hc)

/-- **Planar arc-halving theorem**: for a nonempty closed weakly geodesically convex subset `C` of
the unit circle `S¹` with circumradius `α < π / 2` and circumcenter `u`, cutting `C` by any
nonzero closed halfspace `{c | 0 ≤ ⟪δ, c⟫_ℝ}` with `⟪δ, u⟫_ℝ ≤ 0` leaves a nonempty subset of
circumradius at most `α / 2`. -/
theorem sphericalCircumradius_inter_halfspace_le_half_euclideanFinTwo
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hCclosed : IsClosed C) (hCconv : IsWeaklyGeodesicallyConvex C) (hCne : C.Nonempty)
    (hα : sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) <
      Real.pi / 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hu : IsSphericalCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) u)
    {δ : EuclideanSpace ℝ (Fin 2)} (hδ : δ ≠ 0)
    (hδu : ⟪δ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0)
    (hC'ne : {c ∈ C | 0 ≤ ⟪δ, (c : EuclideanSpace ℝ (Fin 2))⟫_ℝ}.Nonempty) :
    sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
        {c ∈ C | 0 ≤ ⟪δ, (c : EuclideanSpace ℝ (Fin 2))⟫_ℝ}) ≤
      sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) / 2 := by
  set α := sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C)
  have hα_nn : 0 ≤ α := sphericalCircumradius_nonneg _
  let v := orthUnitFinTwo u
  have huv : ⟪(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 :=
    inner_orthUnitFinTwo u
  let g := TauCeti.greatCircle u v huv
  have hC_eq : C = g '' Set.Icc (-α) α :=
    eq_image_greatCircle_Icc_of_isSphericalCircumcenter_euclideanFinTwo
      hCclosed hCconv hCne hα hu huv
  set a := ⟪δ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ
  set b := ⟪δ, (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ
  have hδ_exp : δ = a • (u : EuclideanSpace ℝ (Fin 2)) + b • (v : EuclideanSpace ℝ (Fin 2)) :=
    eq_inner_smul_add_orth_euclideanFinTwo u v huv δ
  have hinner_g : ∀ φ : ℝ, ⟪δ, (g φ : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      a * Real.cos φ + b * Real.sin φ := fun φ ↦ by
    conv_lhs => rw [hδ_exp]
    rw [TauCeti.coe_greatCircle_apply, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere v, huv, show ⟪(v : EuclideanSpace ℝ (Fin 2)),
        (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 by rw [real_inner_comm, huv]]
    ring
  rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
  · refine sphericalCircumradius_le_of_mem_sphere (hC'ne.image _) (g (-(α / 2))) ?_
    rintro _ ⟨c, ⟨hcC, hcδ⟩, rfl⟩
    rw [hC_eq] at hcC
    obtain ⟨φ, hφ_Icc, rfl⟩ := hcC
    have hφ_nonpos : φ ≤ 0 := by
      by_contra hφ_pos
      push Not at hφ_pos
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hφ_Icc.2, hα]⟩
      have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [hφ_Icc.2, hα, Real.pi_pos])
      have hneg : ⟪δ, (g φ : EuclideanSpace ℝ (Fin 2))⟫_ℝ < 0 := by rw [hinner_g]; nlinarith
      linarith
    have habs_le : |φ - -(α / 2)| ≤ α / 2 := abs_le.2 ⟨by linarith [hφ_Icc.1], by linarith⟩
    have hle_pi : |φ - -(α / 2)| ≤ Real.pi := by linarith [habs_le, hα]
    rw [sphericalRayAngle_eq_angle (coe_sphere_ne_zero (g φ))
      (coe_sphere_ne_zero (g (-(α / 2)))), angle_greatCircle_eq_abs_sub u v huv hle_pi]
    exact habs_le
  · exfalso
    obtain ⟨c₀, hc₀C, hc₀δ⟩ := hC'ne
    rw [hC_eq] at hc₀C
    obtain ⟨φ₀, hφ₀_Icc, rfl⟩ := hc₀C
    have ha_ne : a ≠ 0 := fun ha0 ↦
      hδ (by rw [hδ_exp, ha0, hb_zero, zero_smul, zero_smul, add_zero])
    have ha_neg : a < 0 := lt_of_le_of_ne hδu ha_ne
    have hcos_pos : 0 < Real.cos φ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ₀_Icc.1, hα], by linarith [hφ₀_Icc.2, hα]⟩
    have hneg : ⟪δ, (g φ₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ < 0 := by
      rw [hinner_g, hb_zero, zero_mul, add_zero]
      exact mul_neg_of_neg_of_pos ha_neg hcos_pos
    linarith
  · refine sphericalCircumradius_le_of_mem_sphere (hC'ne.image _) (g (α / 2)) ?_
    rintro _ ⟨c, ⟨hcC, hcδ⟩, rfl⟩
    rw [hC_eq] at hcC
    obtain ⟨φ, hφ_Icc, rfl⟩ := hcC
    have hφ_nonneg : 0 ≤ φ := by
      by_contra hφ_neg
      push Not at hφ_neg
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_Icc.1, hα], by linarith [Real.pi_pos]⟩
      have hsin_neg : Real.sin φ < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hφ_neg)
          (by linarith [hφ_Icc.1, hα, Real.pi_pos])
        rw [Real.sin_neg] at this; linarith
      have hneg : ⟪δ, (g φ : EuclideanSpace ℝ (Fin 2))⟫_ℝ < 0 := by rw [hinner_g]; nlinarith
      linarith
    have habs_le : |φ - α / 2| ≤ α / 2 := abs_le.2 ⟨by linarith, by linarith [hφ_Icc.2]⟩
    have hle_pi : |φ - α / 2| ≤ Real.pi := by linarith [habs_le, hα]
    rw [sphericalRayAngle_eq_angle (coe_sphere_ne_zero (g φ))
      (coe_sphere_ne_zero (g (α / 2))), angle_greatCircle_eq_abs_sub u v huv hle_pi]
    exact habs_le

/-- Variant of the planar arc-halving theorem where `⟪δ, u⟫_ℝ < 0`, automatically ensuring
`δ ≠ 0` and `⟪δ, u⟫_ℝ ≤ 0`. -/
theorem sphericalCircumradius_inter_halfspace_le_half_euclideanFinTwo_of_neg
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hCclosed : IsClosed C) (hCconv : IsWeaklyGeodesicallyConvex C) (hCne : C.Nonempty)
    (hα : sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) <
      Real.pi / 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hu : IsSphericalCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) u)
    {δ : EuclideanSpace ℝ (Fin 2)}
    (hδu : ⟪δ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ < 0)
    (hC'ne : {c ∈ C | 0 ≤ ⟪δ, (c : EuclideanSpace ℝ (Fin 2))⟫_ℝ}.Nonempty) :
    sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
        {c ∈ C | 0 ≤ ⟪δ, (c : EuclideanSpace ℝ (Fin 2))⟫_ℝ}) ≤
      sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) / 2 :=
  sphericalCircumradius_inter_halfspace_le_half_euclideanFinTwo hCclosed hCconv hCne hα hu
    (fun h0 ↦ by rw [h0, inner_zero_left] at hδu; exact lt_irrefl 0 hδu) hδu.le hC'ne

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` certifying joint satisfiability of the planar
arc-halving hypotheses: the unit-circle nonnegative quadrant has circumcenter
`(√2 / 2, √2 / 2)` and circumradius `π / 4 < π / 2`, and cutting by `δ = (-1, 1)` reduces its
circumradius to at most `π / 8`. -/
theorem nonnegOrthant_planar_arc_halving_witness :
    let C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {x | (x : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)}
    let δ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      IsSphericalCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) u ∧
      sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) = Real.pi / 4 ∧
      sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
        {c ∈ C | 0 ≤ ⟪δ, (c : EuclideanSpace ℝ (Fin 2))⟫_ℝ}) ≤ Real.pi / 8 := by
  dsimp only
  let C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {x | (x : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)}
  let δ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
  have hu_mem : (!₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    rw [show (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], Real.sqrt_one]
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨!₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2], hu_mem⟩
  have he₀_mem : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have he₁_mem : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨_, he₀_mem⟩
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨_, he₁_mem⟩
  have he₀_C : e₀ ∈ C := by
    change EuclideanSpace.single 0 1 ∈ ProperCone.nonnegOrthant (Fin 2)
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp
  have he₁_C : e₁ ∈ C := by
    change EuclideanSpace.single 1 1 ∈ ProperCone.nonnegOrthant (Fin 2)
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp
  have hcap_le : sphericalCapRadius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) u ≤
      Real.pi / 4 := by
    rw [sphericalCapRadius_le_iff (Set.Nonempty.image _ ⟨e₀, he₀_C⟩) u]
    rintro _ ⟨c, hc, rfl⟩
    have hc_mem : (c : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2) := hc
    rw [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two] at hc_mem
    have hc_sq : ((c : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((c : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
      have hn : ‖(c : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere c, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hsum_ge : 1 ≤ (c : EuclideanSpace ℝ (Fin 2)) 0 +
        (c : EuclideanSpace ℝ (Fin 2)) 1 := by
      nlinarith [mul_nonneg hc_mem.1 hc_mem.2]
    have hinner : Real.cos (Real.pi / 4) ≤
        ⟪(c : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
      rw [Real.cos_pi_div_four]
      change Real.sqrt 2 / 2 ≤ ⟪(c : EuclideanSpace ℝ (Fin 2)),
        !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]⟫_ℝ
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    rw [sphericalRayAngle_eq_angle (coe_sphere_ne_zero c) (coe_sphere_ne_zero u),
      InnerProductGeometry.angle, norm_eq_of_mem_sphere c, norm_eq_of_mem_sphere u, mul_one,
      div_one, ← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 4) (by linarith [Real.pi_pos])]
    exact Real.arccos_le_arccos hinner
  have hpi4_le : Real.pi / 4 ≤
      sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) := by
    refine le_csInf (@Set.range_nonempty _ _ ⟨u⟩ _) ?_
    rintro _ ⟨w, rfl⟩
    have h01 : InnerProductGeometry.angle (e₀ : EuclideanSpace ℝ (Fin 2))
        (e₁ : EuclideanSpace ℝ (Fin 2)) = Real.pi / 2 := by
      rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere e₀, norm_eq_of_mem_sphere e₁,
        mul_one, div_one]
      have h0 : ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (e₁ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
        simp [e₀, e₁, EuclideanSpace.inner_single_right]
      rw [h0, Real.arccos_zero]
    have htri : Real.pi / 2 ≤
        InnerProductGeometry.angle (e₀ : EuclideanSpace ℝ (Fin 2))
          (w : EuclideanSpace ℝ (Fin 2)) +
        InnerProductGeometry.angle (w : EuclideanSpace ℝ (Fin 2))
          (e₁ : EuclideanSpace ℝ (Fin 2)) := by
      rw [← h01]; exact angle_le_angle_add_angle _ _ _
    have h0w : InnerProductGeometry.angle (e₀ : EuclideanSpace ℝ (Fin 2))
        (w : EuclideanSpace ℝ (Fin 2)) ≤
        sphericalCapRadius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) w := by
      rw [← sphericalRayAngle_eq_angle (coe_sphere_ne_zero e₀) (coe_sphere_ne_zero w)]
      exact le_sphericalCapRadius_of_mem (Set.mem_image_of_mem _ he₀_C) w
    have h1w : InnerProductGeometry.angle (w : EuclideanSpace ℝ (Fin 2))
        (e₁ : EuclideanSpace ℝ (Fin 2)) ≤
        sphericalCapRadius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) w := by
      rw [angle_comm, ← sphericalRayAngle_eq_angle (coe_sphere_ne_zero e₁)
        (coe_sphere_ne_zero w)]
      exact le_sphericalCapRadius_of_mem (Set.mem_image_of_mem _ he₁_C) w
    linarith
  have hrad : sphericalCircumradius ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) =
      Real.pi / 4 :=
    le_antisymm ((sphericalCircumradius_le_sphericalCapRadius u).trans hcap_le) hpi4_le
  have hu_circ : IsSphericalCircumcenter
      ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C) u :=
    isSphericalCircumcenter_iff_le.2 (hcap_le.trans_eq hrad.symm)
  have hC_closed : IsClosed C :=
    (ProperCone.nonnegOrthant (Fin 2)).isClosed.preimage continuous_subtype_val
  have hC_conv : IsWeaklyGeodesicallyConvex C :=
    Metric.isSphericallyConvex_nonnegOrthant_euclideanFinTwo.isWeaklyGeodesicallyConvex
      (by simp)
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by
    have h1 : (δ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by rw [h0]; rfl
    simp [δ] at h1
  have hδu : ⟪δ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0 := by
    change ⟪(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)),
      !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]⟫_ℝ ≤ 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have he₁_C' : e₁ ∈ {c ∈ C | 0 ≤ ⟪δ, (c : EuclideanSpace ℝ (Fin 2))⟫_ℝ} := by
    refine ⟨he₁_C, ?_⟩
    change 0 ≤ ⟪(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ
    simp [EuclideanSpace.inner_single_right]
  have hhalf := sphericalCircumradius_inter_halfspace_le_half_euclideanFinTwo hC_closed hC_conv
    ⟨e₀, he₀_C⟩ (by rw [hrad]; linarith [Real.pi_pos]) hu_circ hδ_ne hδu ⟨e₁, he₁_C'⟩
  refine ⟨u, hu_circ, hrad, ?_⟩
  linarith

end PlanarArcHalving

end InnerProductGeometry
