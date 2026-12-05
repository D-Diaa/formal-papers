module

public import PaperLib.Geometry.Sphere.GnomonicStokes
public import PaperLib.Geometry.Sphere.Slerp
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Geometry.Sphere.Girard
import PaperLib.Geometry.Sphere.SphericalBrunnMinkowski
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.Topology.Frontier
import TauCeti.Topology.JordanCurve.Interval
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.JordanCurve.Subcontinuum

/-!
# Gnomonic Projection, Radial Cone Convexity, and Pocket-Filling on the Two-Sphere

Constructs the gnomonic homeomorphism `PaperLib.InnerProductGeometry.gnomonicHomeomorph` from an
open hemisphere of `S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` onto `ℂ`, and establishes:
- the radial-cone convexity bridge (`convex_gnomonic_iff_convex_radialCone`,
  `slerp_mem_of_convex_radialCone`),
- hemisphere measure and topology helpers (`toSphere_volume_pos_of_isOpen_nonempty`,
  `closure_subset_openHemisphere_of_frontier_subset`, `eq_equator_of_toSphere_eq_two_pi`),
- planar Jordan curve projection and pocket-filling convexity for isoperimetric extremizers
  (`isJordanCurve_gnomonic_image_of_simpleClosed`, `convex_radialCone_closure_of_isoperimetric_eq`),
- circular boundary identification (`eq_openSphericalCap_of_inner_const_on_frontier`,
  standard Lean axioms).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := Metric.sphere (0 : E3) 1

/-! ### 1. Gnomonic Homeomorphism and Radial Cone Convexity Bridge -/

/-- Homeomorphism from the open hemisphere centered at `v ∈ S²` onto `ℂ`, obtained by composing
the inverse gnomonic chart with the planar orthonormal frame isomorphism. -/
def gnomonicHomeomorph (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)) ≃ₜ ℂ where
  toFun x := (Geometry.Sphere.gnomonicPlaneIso v).symm (Geometry.Sphere.gnomonicChartInv v x.1)
  invFun z :=
    ⟨Geometry.Sphere.gnomonicChart v (Geometry.Sphere.gnomonicPlaneIso v z),
      Geometry.Sphere.gnomonicChart_mem_openHemisphere v _⟩
  left_inv x := Subtype.ext (by
    simp only [LinearIsometryEquiv.apply_symm_apply,
      Geometry.Sphere.gnomonicChart_gnomonicChartInv x.2])
  right_inv z := by
    simp only [Geometry.Sphere.gnomonicChartInv_gnomonicChart,
      LinearIsometryEquiv.symm_apply_apply]
  continuous_toFun := (Geometry.Sphere.gnomonicPlaneIso v).symm.continuous.comp
    ((Geometry.Sphere.continuousOn_gnomonicChartInv v).comp_continuous
      continuous_subtype_val fun x ↦ x.2)
  continuous_invFun := Continuous.subtype_mk
    ((Geometry.Sphere.continuous_gnomonicChart v).comp
      (Geometry.Sphere.gnomonicPlaneIso v).continuous) _

private abbrev gnomImg (v : S2) (A : Set S2) : Set ℂ :=
  gnomonicHomeomorph v '' ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' A)

/-- Forward evaluation of `gnomonicHomeomorph`. -/
@[simp]
theorem gnomonicHomeomorph_apply (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3))) :
    gnomonicHomeomorph v x =
      (Geometry.Sphere.gnomonicPlaneIso v).symm (Geometry.Sphere.gnomonicChartInv v x.1) := by
  unfold gnomonicHomeomorph; rfl

/-- Inverse evaluation of `gnomonicHomeomorph`. -/
theorem gnomonicHomeomorph_symm_apply (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (z : ℂ) :
    (gnomonicHomeomorph v).symm z =
      ⟨Geometry.Sphere.gnomonicChart v (Geometry.Sphere.gnomonicPlaneIso v z),
        Geometry.Sphere.gnomonicChart_mem_openHemisphere v _⟩ := by
  unfold gnomonicHomeomorph; rfl

/-- Sphere-valued coercion of the inverse of `gnomonicHomeomorph`. -/
@[simp]
theorem coe_gnomonicHomeomorph_symm_apply (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (z : ℂ) :
    ((gnomonicHomeomorph v).symm z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Geometry.Sphere.gnomonicChart v (Geometry.Sphere.gnomonicPlaneIso v z) := by
  rw [gnomonicHomeomorph_symm_apply]

/-- Compatibility of `gnomonicHomeomorph` with the ambient planar map
`Geometry.Sphere.gnomonicPlaneMap`. -/
theorem gnomonicHomeomorph_apply_eq_gnomonicPlaneMap
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3))) :
    gnomonicHomeomorph v x =
      Geometry.Sphere.gnomonicPlaneMap v (x.1 : EuclideanSpace ℝ (Fin 3)) := by
  apply (Geometry.Sphere.gnomonicPlaneIso v).injective
  apply Geometry.Sphere.gnomonicChart_injective v
  rw [gnomonicHomeomorph_apply, LinearIsometryEquiv.apply_symm_apply,
    Geometry.Sphere.gnomonicChart_gnomonicChartInv x.2]
  exact Subtype.ext (Geometry.Sphere.gnomonicChart_gnomonicPlaneIso_gnomonicPlaneMap
    (norm_eq_of_mem_sphere x.1) (Metric.mem_openHemisphere.mp x.2)).symm

private lemma affineLift_gnomonicHomeomorph (v : S2) (x : Metric.openHemisphere (v : E3)) :
    (v : E3) + ((Geometry.Sphere.gnomonicPlaneIso v (gnomonicHomeomorph v x) :
      (ℝ ∙ (v : E3))ᗮ) : E3) = (⟪(x.1 : E3), (v : E3)⟫_ℝ)⁻¹ • (x.1 : E3) := by
  rw [gnomonicHomeomorph_apply, LinearIsometryEquiv.apply_symm_apply,
    Geometry.Sphere.coe_gnomonicChartInv_of_mem x.2, add_sub_cancel]

private lemma affineLift_comb (v : S2) {a b : ℝ} (hab : a + b = 1) (z₁ z₂ : ℂ) :
    a • ((v : E3) + ((Geometry.Sphere.gnomonicPlaneIso v z₁ : (ℝ ∙ (v : E3))ᗮ) : E3)) +
      b • ((v : E3) + ((Geometry.Sphere.gnomonicPlaneIso v z₂ : (ℝ ∙ (v : E3))ᗮ) : E3)) =
      (v : E3) + ((Geometry.Sphere.gnomonicPlaneIso v (a • z₁ + b • z₂) :
        (ℝ ∙ (v : E3))ᗮ) : E3) := by
  rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    smul_add, smul_add]
  rw [add_add_add_comm, ← add_smul, hab, one_smul]

private lemma mem_gnomImg_iff_affineLift_mem_cone {v : S2} {K : Set S2}
    (hK : K ⊆ Metric.openHemisphere (v : E3)) (z : ℂ) :
    z ∈ gnomImg v K ↔
      (v : E3) + ((Geometry.Sphere.gnomonicPlaneIso v z : (ℝ ∙ (v : E3))ᗮ) : E3) ∈
        {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, w = r • (x : E3)} := by
  constructor
  · rintro ⟨x, hxK, rfl⟩
    exact ⟨(⟪(x.1 : E3), (v : E3)⟫_ℝ)⁻¹, inv_nonneg.mpr (Metric.mem_openHemisphere.mp x.2).le,
      x.1, hxK, affineLift_gnomonicHomeomorph v x⟩
  · rintro ⟨r, _, x, hxK, hEq⟩
    have hx_hemi := hK hxK; have hpos := Metric.mem_openHemisphere.mp hx_hemi
    have hinner : ⟪(v : E3) + ((Geometry.Sphere.gnomonicPlaneIso v z :
        (ℝ ∙ (v : E3))ᗮ) : E3), (v : E3)⟫_ℝ = 1 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp
          (Geometry.Sphere.gnomonicPlaneIso v z).2, add_zero]
    rw [hEq, real_inner_smul_left] at hinner
    have hr : r = (⟪(x : E3), (v : E3)⟫_ℝ)⁻¹ := by field_simp [hpos.ne'] at hinner ⊢; linarith
    refine ⟨⟨x, hx_hemi⟩, hxK, (Geometry.Sphere.gnomonicPlaneIso v).injective (Subtype.ext ?_)⟩
    rw [gnomonicHomeomorph_apply, LinearIsometryEquiv.apply_symm_apply,
      Geometry.Sphere.coe_gnomonicChartInv_of_mem hx_hemi, ← hr, ← hEq, add_sub_cancel_left]

/-- Convexity of the gnomonic projection of a hemispherical subset `K ⊆ S²` is equivalent to
convexity of its radial cone in `ℝ³`. -/
theorem convex_gnomonic_iff_convex_radialCone
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hK : K ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3))) :
    Convex ℝ (gnomonicHomeomorph v ''
        ((Subtype.val : Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)) →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⁻¹' K)) ↔
      Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
        ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, w = r • (x : EuclideanSpace ℝ (Fin 3))} := by
  change Convex ℝ (gnomImg v K) ↔ Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, w = r • (x : E3)}
  constructor
  · intro hS w₁ ⟨r₁, hr₁, x₁, hx₁K, hw₁⟩ w₂ ⟨r₂, hr₂, x₂, hx₂K, hw₂⟩ a b ha hb hab
    subst hw₁; subst hw₂
    have hp₁ := Metric.mem_openHemisphere.mp (hK hx₁K)
    have hp₂ := Metric.mem_openHemisphere.mp (hK hx₂K)
    set c₁ : ℝ := a * r₁ * ⟪(x₁ : E3), (v : E3)⟫_ℝ
    set c₂ : ℝ := b * r₂ * ⟪(x₂ : E3), (v : E3)⟫_ℝ
    have hc₁ : 0 ≤ c₁ := mul_nonneg (mul_nonneg ha hr₁) hp₁.le
    have hc₂ : 0 ≤ c₂ := mul_nonneg (mul_nonneg hb hr₂) hp₂.le
    rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with hzero | hpos
    · have har₁ : a * r₁ = 0 := (mul_eq_zero.mp (by linarith : c₁ = 0)).resolve_right hp₁.ne'
      have hbr₂ : b * r₂ = 0 := (mul_eq_zero.mp (by linarith : c₂ = 0)).resolve_right hp₂.ne'
      exact ⟨0, le_refl 0, x₁, hx₁K, by
        rw [smul_smul, smul_smul, har₁, hbr₂, zero_smul, zero_smul, add_zero]⟩
    · have hsum : c₁ / (c₁ + c₂) + c₂ / (c₁ + c₂) = 1 := by rw [← add_div, div_self hpos.ne']
      rcases (mem_gnomImg_iff_affineLift_mem_cone hK _).mp
          (hS ⟨⟨x₁, hK hx₁K⟩, hx₁K, rfl⟩ ⟨⟨x₂, hK hx₂K⟩, hx₂K, rfl⟩
            (div_nonneg hc₁ hpos.le) (div_nonneg hc₂ hpos.le) hsum) with ⟨r, hr, x, hxK, hlift⟩
      refine ⟨(c₁ + c₂) * r, mul_nonneg hpos.le hr, x, hxK, ?_⟩
      rw [← smul_smul, ← hlift, ← affineLift_comb v hsum,
        affineLift_gnomonicHomeomorph v ⟨x₁, hK hx₁K⟩,
        affineLift_gnomonicHomeomorph v ⟨x₂, hK hx₂K⟩,
        smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ c₁ hpos.ne', mul_div_cancel₀ c₂ hpos.ne']
      simp only [c₁, c₂, mul_assoc, mul_inv_cancel₀ hp₁.ne', mul_inv_cancel₀ hp₂.ne', mul_one]
  · intro hC z₁ hz₁ z₂ hz₂ a b ha hb hab
    rw [mem_gnomImg_iff_affineLift_mem_cone hK] at hz₁ hz₂ ⊢
    rw [← affineLift_comb v hab z₁ z₂]; exact hC hz₁ hz₂ ha hb hab

/-- If a hemispherical subset `K ⊆ S²` has convex radial cone in `ℝ³`, then `K` is closed under
spherical linear interpolation (`Metric.slerp`). -/
theorem slerp_mem_of_convex_radialCone
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hK : K ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ K) (hy : y ∈ K) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    Metric.slerp x y lam ∈ K := by
  have hxy : x ≠ -y := Metric.ne_neg_of_inner_pos
    (Metric.mem_openHemisphere.mp (hK hx)) (Metric.mem_openHemisphere.mp (hK hy))
  have hθ := Metric.arccos_inner_mem_Ico_of_ne_neg hxy
  set c₀ := Metric.slerpCoeff₀ (Real.arccos ⟪(x : E3), (y : E3)⟫_ℝ) lam
  set c₁ := Metric.slerpCoeff₁ (Real.arccos ⟪(x : E3), (y : E3)⟫_ℝ) lam
  have hc₀ := Metric.slerpCoeff₀_nonneg hθ hlam; have hc₁ := Metric.slerpCoeff₁_nonneg hθ hlam
  have hcoe := Metric.coe_slerp_of_ne_neg hxy lam
  have hsum_pos : 0 < c₀ + c₁ := lt_of_le_of_ne (add_nonneg hc₀ hc₁) fun h0 ↦ by
    have hn := norm_eq_of_mem_sphere (Metric.slerp x y lam)
    rw [hcoe] at hn; change ‖c₀ • (x : E3) + c₁ • (y : E3)‖ = 1 at hn
    rw [show c₀ = 0 by linarith, show c₁ = 0 by linarith, zero_smul, zero_smul, add_zero,
      norm_zero] at hn; norm_num at hn
  rcases hconv ⟨1, zero_le_one, x, hx, (one_smul ℝ (x : E3)).symm⟩
      ⟨1, zero_le_one, y, hy, (one_smul ℝ (y : E3)).symm⟩
      (div_nonneg hc₀ hsum_pos.le) (div_nonneg hc₁ hsum_pos.le)
      (by rw [← add_div, div_self hsum_pos.ne']) with ⟨r, hr, s, hsK, hEq⟩
  have hscaled : (Metric.slerp x y lam : E3) = ((c₀ + c₁) * r) • (s : E3) := by
    rw [← smul_smul, ← hEq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
      mul_div_cancel₀ _ hsum_pos.ne', hcoe]
  have hcr : (c₀ + c₁) * r = 1 := by
    have hn := congrArg norm hscaled
    rw [norm_eq_of_mem_sphere, norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hsum_pos.le hr)] at hn; exact hn.symm
  exact (Subtype.ext (by rw [hscaled, hcr, one_smul]) : Metric.slerp x y lam = s) ▸ hsK

/-! ### 2. Hemisphere Area and Topology Helpers -/

private lemma eq_of_isJordanCurve_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {C₁ C₂ : Set X} (h₁ : TauCeti.IsJordanCurve C₁) (h₂ : TauCeti.IsJordanCurve C₂)
    (hsub : C₁ ⊆ C₂) : C₁ = C₂ := by
  by_contra hne
  rcases h₂.subsingleton_or_exists_injective_path hsub h₁.isCompact
      h₁.isConnected.isPreconnected hne with hss | ⟨_, _, γ, hγ_inj, hγ_range⟩
  · exact h₁.not_subsingleton hss
  · let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let F₁ : Set X := γ '' {t : unitInterval | (t : ℝ) ≤ 1 / 2}
    let F₂ : Set X := γ '' {t : unitInterval | 1 / 2 ≤ (t : ℝ)}
    have hcl : ∀ {S : Set unitInterval}, IsClosed S → IsClosed (γ '' S) := fun hS ↦
      ((isCompact_univ.of_isClosed_subset hS (subset_univ _)).image γ.continuous).isClosed
    have hF₁ : IsClosed F₁ := hcl (isClosed_le continuous_subtype_val continuous_const)
    have hF₂ : IsClosed F₂ := hcl (isClosed_le continuous_const continuous_subtype_val)
    have hcov : C₁ \ {γ m} ⊆ F₁ᶜ ∪ F₂ᶜ := by
      rintro x ⟨_, hxm⟩; by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      rcases hnot.1 with ⟨t₁, ht₁, rfl⟩; rcases hnot.2 with ⟨t₂, ht₂, hEq⟩
      exact hxm (by simp [show t₁ = m from Subtype.ext (le_antisymm ht₁ (hγ_inj hEq ▸ ht₂))])
    have hmeet₁ : ((C₁ \ {γ m}) ∩ F₁ᶜ).Nonempty := ⟨γ 1, ⟨hγ_range ▸ mem_range_self 1, fun h ↦ by
        have := congrArg Subtype.val (hγ_inj h); norm_num [m] at this⟩,
      fun ⟨t, ht, hEq⟩ ↦ by have ht1 := hγ_inj hEq; subst ht1; norm_num at ht⟩
    have hmeet₂ : ((C₁ \ {γ m}) ∩ F₂ᶜ).Nonempty := ⟨γ 0, ⟨hγ_range ▸ mem_range_self 0, fun h ↦ by
        have := congrArg Subtype.val (hγ_inj h); norm_num [m] at this⟩,
      fun ⟨t, ht, hEq⟩ ↦ by have ht0 := hγ_inj hEq; subst ht0; norm_num at ht⟩
    rcases (h₁.isPathConnected_sdiff_singleton (γ m)).isConnected.isPreconnected F₁ᶜ F₂ᶜ
        hF₁.isOpen_compl hF₂.isOpen_compl hcov hmeet₁ hmeet₂ with ⟨_, hxC, hx₁, hx₂⟩
    rcases hγ_range ▸ hxC.1 with ⟨t, rfl⟩
    rcases le_total (t : ℝ) (1 / 2) with hle | hge
    · exact hx₁ ⟨t, hle, rfl⟩
    · exact hx₂ ⟨t, hge, rfl⟩

/-- Every nonempty open subset of `S²` has strictly positive surface measure. -/
theorem toSphere_volume_pos_of_isOpen_nonempty
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen U) (hne : U.Nonempty) :
    0 < (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere U := by
  rcases hne with ⟨x, hxU⟩
  have hx0 : Geometry.Sphere.gnomonicChart x 0 = x :=
    Subtype.ext (by rw [Geometry.Sphere.coe_gnomonicChart]; simp)
  rcases Metric.isOpen_iff.mp (hopen.preimage (Geometry.Sphere.continuous_gnomonicChart x)) 0
      (by simpa [hx0] using hxU) with ⟨r, hr_pos, hball⟩
  have hjac := Geometry.Sphere.gnomonic_lintegral_jacobian x
    (Metric.isOpen_ball (x := (0 : (ℝ ∙ (x : E3))ᗮ)) (ε := r)).measurableSet
    (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [setLIntegral_one] at hjac
  set c : ℝ≥0∞ := ENNReal.ofReal ((1 + r ^ 2) ^ (-(3 : ℝ) / 2))
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hlower : c * volume (Metric.ball (0 : (ℝ ∙ (x : E3))ᗮ) r) ≤
      ∫⁻ w in Metric.ball (0 : (ℝ ∙ (x : E3))ᗮ) r,
        ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2)) * 1 := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
    rw [mul_one]
    have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg w]) (by norm_num))
  have hball_pos : 0 < volume (Metric.ball (0 : (ℝ ∙ (x : E3))ᗮ) r) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr_pos⟩
  exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hball_pos.ne')
    (hlower.trans (hjac.symm.le.trans (measure_mono (fun _ ⟨_, hw, hEq⟩ ↦ hEq ▸ hball hw))))

private lemma openHemisphere_subset_closedHemisphere_local (v : E3) :
    Metric.openHemisphere v ⊆ Metric.closedHemisphere v :=
  fun _ hx ↦ Metric.mem_closedHemisphere.mpr (Metric.mem_openHemisphere.mp hx).le

private lemma closure_openHemisphere_eq (v : S2) :
    closure (Metric.openHemisphere (v : E3)) = Metric.closedHemisphere (v : E3) := by
  refine subset_antisymm
    (closure_minimal (openHemisphere_subset_closedHemisphere_local (v : E3))
      (Metric.isClosed_closedHemisphere (v : E3))) fun x hx ↦ ?_
  rcases eq_or_lt_of_le (Metric.mem_closedHemisphere.mp hx) with h0 | hpos
  · have hxv : x ≠ -v := fun h ↦ by
      have : ⟪(x : E3), (v : E3)⟫_ℝ = -1 := by
        rw [h, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere v, one_pow]
      linarith
    rw [mem_closure_iff]; intro U hU hxU
    have hcont : Continuous fun t : ℝ ↦ Metric.slerp x v t :=
      continuous_iff_continuousAt.mpr fun t ↦
        (Metric.continuousAt_slerp hxv t).comp (f := fun s : ℝ ↦ (x, v, s))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
    rcases Metric.isOpen_iff.mp (hU.preimage hcont) 0
        (show Metric.slerp x v 0 ∈ U by rwa [Metric.slerp_zero]) with ⟨δ, hδ, hball⟩
    set t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨Metric.slerp x v t, hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (by linarith)), ?_⟩
    rw [Metric.mem_openHemisphere, Metric.inner_slerp_right hxv, ← h0, Real.arccos_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  · exact subset_closure (Metric.mem_openHemisphere.mpr hpos)

private lemma isConnected_closedHemisphere (v : S2) :
    IsConnected (Metric.closedHemisphere (v : E3)) := by
  have himg : (Subtype.val : Metric.openHemisphere (v : E3) → S2) ''
      ((gnomonicHomeomorph v).symm '' Set.univ) = Metric.openHemisphere (v : E3) := by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨y, _, hyx⟩ ↦ hyx ▸ y.2,
      fun hx ↦ ⟨⟨x, hx⟩, ⟨gnomonicHomeomorph v ⟨x, hx⟩, (gnomonicHomeomorph v).symm_apply_apply _⟩,
        rfl⟩⟩
  rw [← closure_openHemisphere_eq v, ← himg]
  exact ((isConnected_univ.image _ (gnomonicHomeomorph v).symm.continuous.continuousOn).image
    _ continuous_subtype_val.continuousOn).closure

private lemma toSphere_ne_top (s : Set S2) :
    (MeasureTheory.volume : MeasureTheory.Measure E3).toSphere s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [toSphere_volume_univ_fin3]; exact ENNReal.ofReal_ne_top)
    (measure_mono (subset_univ s))

private lemma coe_sphere_ne_zero (v : S2) : (v : E3) ≠ 0 := fun h ↦ by
  have hn := norm_eq_of_mem_sphere v; rw [h, norm_zero] at hn; norm_num at hn

/-- If an open subset `D ⊆ S²` has area `< 2π` and its frontier lies in an open hemisphere
centered at `v`, then `closure D` lies inside that open hemisphere. -/
theorem closure_subset_openHemisphere_of_frontier_subset
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    (hA : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      D).toReal < 2 * Real.pi)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hfr : frontier D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3))) :
    closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)) := by
  let H : Set S2 := Metric.closedHemisphere ((-v : S2) : E3)
  have hH_eq : H = (Metric.openHemisphere (v : E3))ᶜ := by
    ext x; simp only [H, Set.mem_compl_iff, Metric.mem_openHemisphere, Metric.mem_closedHemisphere,
      coe_neg_sphere, inner_neg_right, not_lt, neg_nonneg]
  rcases (isConnected_closedHemisphere (-v)).isPreconnected.subset_interior_or_subset_compl_closure
      (show Disjoint H (frontier D) by rw [hH_eq, disjoint_compl_left_iff_subset]; exact hfr) with
    hsubD | hsubC
  · exfalso; rw [hopen.interior_eq] at hsubD
    have hle := ENNReal.toReal_mono (toSphere_ne_top D)
      (measure_mono ((openHemisphere_subset_closedHemisphere_local _).trans hsubD))
    rw [toSphere_volume_openHemisphere_fin3 (coe_sphere_ne_zero (-v)),
      ENNReal.toReal_ofReal (by positivity)] at hle; linarith
  · intro x hx; by_contra hnot; exact hsubC (by change x ∈ H; rwa [hH_eq]) hx

private lemma isJordanCurve_equator (u : S2) :
    TauCeti.IsJordanCurve {x : S2 | ⟪(x : E3), (u : E3)⟫_ℝ = 0} := by
  let f : ℂ → S2 := fun z ↦
    if h : ‖z‖ = 1 then ⟨(Geometry.Sphere.gnomonicPlaneIso u z : E3), by
      rw [mem_sphere_zero_iff_norm, Submodule.norm_coe, LinearIsometryEquiv.norm_map, h]⟩ else u
  have hf_on : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      (f z : E3) = (Geometry.Sphere.gnomonicPlaneIso u z : E3) := fun z hz ↦ by
    simp [f, show ‖z‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hz]
  have hf_cont : ContinuousOn f (Metric.sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk
      (((continuous_subtype_val.comp (Geometry.Sphere.gnomonicPlaneIso u).continuous).comp
        continuous_subtype_val).congr fun z ↦ (hf_on z.1 z.2).symm) _
  have hf_inj : Set.InjOn f (Metric.sphere (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ hEq ↦
    (Geometry.Sphere.gnomonicPlaneIso u).injective (Subtype.ext (by
      simpa [hf_on z₁ hz₁, hf_on z₂ hz₂] using congrArg Subtype.val hEq))
  have hf_img : f '' Metric.sphere (0 : ℂ) 1 = {x : S2 | ⟪(x : E3), (u : E3)⟫_ℝ = 0} := by
    ext x; refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · subst hzx; change ⟪(f z : E3), (u : E3)⟫_ℝ = 0; rw [hf_on z hz]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (Geometry.Sphere.gnomonicPlaneIso u z).2
    · let w : (ℝ ∙ (u : E3))ᗮ := ⟨(x : E3),
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx⟩
      let z := (Geometry.Sphere.gnomonicPlaneIso u).symm w
      have hz : z ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
        exact norm_eq_of_mem_sphere x
      exact ⟨z, hz, Subtype.ext (by rw [hf_on z hz]; simp [z, w])⟩
  rw [← hf_img]; exact (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image hf_cont hf_inj

/-- If an open domain `D ⊆ closedHemisphere u` of area `2π` has frontier equal to a simple closed
curve, then that curve is the equator orthogonal to `u`. -/
theorem eq_equator_of_toSphere_eq_two_pi {a b : ℝ} (hab : a < b)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcont : ContinuousOn γ (Set.Icc a b)) (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b))
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hhemi : D ⊆ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin 3)))
    (hfr : frontier D = γ '' Set.Icc a b)
    (hA : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      D).toReal = 2 * Real.pi) :
    γ '' Set.Icc a b =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0} := by
  let σ : Measure S2 := (MeasureTheory.volume : MeasureTheory.Measure E3).toSphere
  have hD_open_hemi : D ⊆ Metric.openHemisphere (u : E3) := fun x hxD ↦ by
    rcases eq_or_lt_of_le (Metric.mem_closedHemisphere.mp (hhemi hxD)) with h0 | hpos
    · exfalso
      have hx_neg : x ∈ closure (Metric.openHemisphere ((-u : S2) : E3)) := by
        rw [closure_openHemisphere_eq, Metric.mem_closedHemisphere, coe_neg_sphere,
          inner_neg_right, ← h0, neg_zero]
      rcases mem_closure_iff.mp hx_neg D hopen hxD with ⟨y, hyD, hy_neg⟩
      have h2 := Metric.mem_openHemisphere.mp hy_neg; rw [coe_neg_sphere, inner_neg_right] at h2
      linarith [Metric.mem_closedHemisphere.mp (hhemi hyD)]
    · exact Metric.mem_openHemisphere.mpr hpos
  have hσD : σ D = σ (Metric.openHemisphere (u : E3)) := by
    dsimp only [σ]
    rw [toSphere_volume_openHemisphere_fin3 (coe_sphere_ne_zero u), ← hA,
      ENNReal.ofReal_toReal (toSphere_ne_top D)]
  have hsdiff_zero : σ (Metric.openHemisphere (u : E3) \ closure D) = 0 := by
    have hsplit : σ D + σ (Metric.openHemisphere (u : E3) \ D) =
        σ (Metric.openHemisphere (u : E3)) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((Metric.isOpen_openHemisphere (u : E3)).measurableSet.diff hopen.measurableSet),
        union_sdiff_cancel hD_open_hemi]
    rw [← hσD] at hsplit
    exact measure_mono_null (sdiff_subset_sdiff_right subset_closure)
      ((ENNReal.add_right_inj (toSphere_ne_top D)).mp (hsplit.trans (add_zero _).symm))
  have hcl_sub : Metric.closedHemisphere (u : E3) ⊆ closure D := by
    rw [← closure_openHemisphere_eq u]
    refine closure_minimal (fun x hx ↦ by_contra fun hnot ↦ ?_) isClosed_closure
    have hpos := toSphere_volume_pos_of_isOpen_nonempty
      ((Metric.isOpen_openHemisphere (u : E3)).sdiff isClosed_closure) ⟨x, hx, hnot⟩
    exact lt_irrefl 0 (hsdiff_zero ▸ hpos)
  have heq_sub : {x : S2 | ⟪(x : E3), (u : E3)⟫_ℝ = 0} ⊆ γ '' Set.Icc a b := by
    rw [← hfr]; intro x hx
    refine ⟨hcl_sub (Metric.mem_closedHemisphere.mpr (le_of_eq hx.symm)), ?_⟩
    rw [hopen.interior_eq]; intro hxD
    have hx0 : ⟪(x : E3), (u : E3)⟫_ℝ = 0 := hx
    linarith [Metric.mem_openHemisphere.mp (hD_open_hemi hxD)]
  exact (eq_of_isJordanCurve_subset (isJordanCurve_equator u)
    (TauCeti.isJordanCurve_image_Icc hab hcont hclosed hinj) heq_sub).symm

/-! ### 3. Jordan Curve and Pocket-Filling Convexity Theorem -/

/-- The gnomonic projection of a simple closed curve contained in an open hemisphere is a planar
Jordan curve in `ℂ`. -/
theorem isJordanCurve_gnomonic_image_of_simpleClosed {a b : ℝ} (hab : a < b)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcont : ContinuousOn γ (Set.Icc a b)) (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b))
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hsub : γ '' Set.Icc a b ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3))) :
    TauCeti.IsJordanCurve (gnomonicHomeomorph v ''
      ((Subtype.val : Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⁻¹' (γ '' Set.Icc a b))) := by
  let α : ℝ → ℂ := fun t ↦ Geometry.Sphere.gnomonicPlaneMap v (γ t : E3)
  have hα_eq : ∀ t (ht : t ∈ Set.Icc a b),
      α t = gnomonicHomeomorph v ⟨γ t, hsub ⟨t, ht, rfl⟩⟩ := fun t ht ↦
    (gnomonicHomeomorph_apply_eq_gnomonicPlaneMap v ⟨γ t, hsub ⟨t, ht, rfl⟩⟩).symm
  have hα_cont : ContinuousOn α (Set.Icc a b) :=
    ((Geometry.Sphere.gnomonicPlaneIso v).symm.continuous.comp_continuousOn
      ((Geometry.Sphere.continuousOn_gnomonicChartInv v).comp hcont fun t ht ↦
        hsub ⟨t, ht, rfl⟩)).congr fun t ht ↦
      (hα_eq t ht).trans (gnomonicHomeomorph_apply v ⟨γ t, hsub ⟨t, ht, rfl⟩⟩)
  have hα_inj : Set.InjOn α (Set.Ico a b) := fun s hs t ht hEq ↦ by
    rw [hα_eq s (Ico_subset_Icc_self hs), hα_eq t (Ico_subset_Icc_self ht)] at hEq
    exact hinj hs ht (congrArg Subtype.val ((gnomonicHomeomorph v).injective hEq))
  have hα_img : α '' Set.Icc a b = gnomImg v (γ '' Set.Icc a b) := by
    ext z
    exact ⟨fun ⟨t, ht, hEq⟩ ↦ ⟨⟨γ t, hsub ⟨t, ht, rfl⟩⟩, ⟨t, ht, rfl⟩,
        (hα_eq t ht).symm.trans hEq⟩,
      fun ⟨x, ⟨t, ht, hxt⟩, hEq⟩ ↦ ⟨t, ht, by
        rw [hα_eq t ht, ← hEq]; congr 1; exact Subtype.ext hxt⟩⟩
  change TauCeti.IsJordanCurve (gnomImg v (γ '' Set.Icc a b)); rw [← hα_img]
  exact TauCeti.isJordanCurve_image_Icc hab hα_cont (by simp only [α, hclosed]) hα_inj

private lemma norm_sub_le_sphericalDist (x y : S2) :
    ‖(x : E3) - (y : E3)‖ ≤ Metric.sphericalDist x y := by
  have hsq : ‖(x : E3) - (y : E3)‖ ^ 2 = 4 * Real.sin (Metric.sphericalDist x y / 2) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, one_pow,
      ← Metric.cos_sphericalDist x y]
    have h := Real.cos_two_mul' (Metric.sphericalDist x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (Metric.sphericalDist x y / 2)]
  have hsin : |Real.sin (Metric.sphericalDist x y / 2)| ≤ Metric.sphericalDist x y / 2 :=
    Real.abs_sin_le_abs.trans_eq
      (abs_of_nonneg (div_nonneg (Metric.sphericalDist_nonneg x y) zero_le_two))
  exact le_of_sq_le_sq (by
    rw [hsq, ← sq_abs (Real.sin _)]
    nlinarith [abs_nonneg (Real.sin (Metric.sphericalDist x y / 2)),
      Metric.sphericalDist_nonneg x y]) (Metric.sphericalDist_nonneg x y)

private lemma gnomonic_isCompact_preimage_closure {v : S2} {D : Set S2}
    (hcl : closure D ⊆ Metric.openHemisphere (v : E3)) : IsCompact (gnomImg v (closure D)) := by
  have hcl_compact : IsCompact (closure D) :=
    isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  exact ((Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
    convert hcl_compact using 1
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨⟨x, hcl hx⟩, hx, rfl⟩⟩)).image
    (gnomonicHomeomorph v).continuous

private lemma gnomonic_closure_eq {v : S2} {D : Set S2}
    (hcl : closure D ⊆ Metric.openHemisphere (v : E3)) :
    closure (gnomImg v D) = gnomImg v (closure D) := by
  let φ := gnomonicHomeomorph v
  refine subset_antisymm (closure_minimal (image_mono (preimage_mono subset_closure))
      (gnomonic_isCompact_preimage_closure hcl).isClosed) fun z ⟨x, hxcl, hzx⟩ ↦ ?_
  subst hzx; rw [mem_closure_iff]; intro W hW hzW
  have hpreW : IsOpen ((Subtype.val : Metric.openHemisphere (v : E3) → S2) '' (φ ⁻¹' W)) :=
    (Metric.isOpen_openHemisphere (v : E3)).isOpenMap_subtype_val _ (hW.preimage φ.continuous)
  rcases mem_closure_iff.mp hxcl _ hpreW ⟨x, hzW, rfl⟩ with ⟨_, ⟨y', hy'W, rfl⟩, hyD⟩
  exact ⟨φ y', hy'W, ⟨y', hyD, rfl⟩⟩

private lemma gnomonic_frontier_eq {v : S2} {D : Set S2} (hopen : IsOpen D)
    (hcl : closure D ⊆ Metric.openHemisphere (v : E3)) :
    frontier (gnomImg v D) = gnomImg v (frontier D) := by
  let φ := gnomonicHomeomorph v
  have hU_open : IsOpen (gnomImg v D) := φ.isOpenMap _ (hopen.preimage continuous_subtype_val)
  rw [frontier, hU_open.interior_eq, gnomonic_closure_eq hcl, ← Set.image_sdiff φ.injective,
    ← Set.preimage_sdiff, show closure D \ D = frontier D by rw [frontier, hopen.interior_eq]]

private lemma exists_pocket_chord_of_not_convex {U : Set ℂ} (hopen : IsOpen U)
    (hint : interior (closure U) = U) (hnc : ¬ Convex ℝ (closure U)) :
    ∃ p q : ℂ, p ∈ frontier U ∧ q ∈ frontier U ∧ p ≠ q ∧ openSegment ℝ p q ⊆ (closure U)ᶜ := by
  have hnot_forall : ∃ x ∈ closure U, ∃ y ∈ closure U, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x + b • y ∉ closure U := by
    by_contra hall; push Not at hall
    exact hnc fun x hx y hy a b ha hb hab ↦ hall x hx y hy a b ha hb hab
  rcases hnot_forall with ⟨x, hx, y, hy, a, b, ha, hb, hab, hmid⟩
  have hxy : x ≠ y := fun hEq ↦ hmid (by subst hEq; rwa [← add_smul, hab, one_smul])
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 ↦
    hmid (by rw [← h0, show a = 1 by linarith, one_smul, zero_smul, add_zero]; exact hx)
  have hb_lt1 : b < 1 := lt_of_le_of_ne (by linarith) fun h1 ↦
    hmid (by rw [h1, show a = 0 by linarith, zero_smul, one_smul, zero_add]; exact hy)
  let ℓ : ℝ → ℂ := AffineMap.lineMap x y
  have hℓ_cont : Continuous ℓ := AffineMap.lineMap_continuous
  have hℓ_b : ℓ b ∉ closure U := by
    simpa [ℓ, AffineMap.lineMap_apply_module, show a = 1 - b by linarith] using hmid
  let T₁ : Set ℝ := Set.Icc 0 b ∩ ℓ ⁻¹' closure U
  let T₂ : Set ℝ := Set.Icc b 1 ∩ ℓ ⁻¹' closure U
  have hT₁_bdd : BddAbove T₁ := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hT₂_bdd : BddBelow T₂ := ⟨b, fun _ ht ↦ ht.1.1⟩
  set t₁ : ℝ := sSup T₁; set t₂ : ℝ := sInf T₂
  have ht₁_mem : t₁ ∈ T₁ := (isClosed_Icc.inter (isClosed_closure.preimage hℓ_cont)).csSup_mem
    ⟨0, ⟨⟨le_refl 0, hb_pos.le⟩, by simpa [ℓ] using hx⟩⟩ hT₁_bdd
  have ht₂_mem : t₂ ∈ T₂ := (isClosed_Icc.inter (isClosed_closure.preimage hℓ_cont)).csInf_mem
    ⟨1, ⟨⟨hb_lt1.le, le_refl 1⟩, by simpa [ℓ] using hy⟩⟩ hT₂_bdd
  have ht₁_lt_b : t₁ < b := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦ hℓ_b (hEq ▸ ht₁_mem.2)
  have hb_lt_t₂ : b < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun hEq ↦ hℓ_b (hEq.symm ▸ ht₂_mem.2)
  have hout : ∀ t ∈ Set.Ioo t₁ t₂, ℓ t ∉ closure U := fun t ht ht_cl ↦ by
    rcases lt_trichotomy t b with hlt | rfl | hgt
    · exact not_lt.mpr (le_csSup hT₁_bdd ⟨⟨ht₁_mem.1.1.trans ht.1.le, hlt.le⟩, ht_cl⟩) ht.1
    · exact hℓ_b ht_cl
    · exact not_lt.mpr (csInf_le hT₂_bdd ⟨⟨hgt.le, ht.2.le.trans ht₂_mem.1.2⟩, ht_cl⟩) ht.2
  have hp_fr : ℓ t₁ ∈ frontier U := ⟨ht₁_mem.2, fun hp_int ↦ by
    rw [hopen.interior_eq, ← hint] at hp_int
    rcases Metric.isOpen_iff.mp (isOpen_interior.preimage hℓ_cont) t₁ hp_int with ⟨δ, hδ, hball⟩
    set s : ℝ := min (t₁ + δ / 2) ((t₁ + t₂) / 2)
    have hs_gt : t₁ < s := lt_min (by linarith) (by linarith)
    exact hout s ⟨hs_gt, (min_le_right _ _).trans_lt (by linarith)⟩ (interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      exact (sub_le_sub_right (min_le_left _ _) t₁).trans_lt (by linarith))))⟩
  have hq_fr : ℓ t₂ ∈ frontier U := ⟨ht₂_mem.2, fun hq_int ↦ by
    rw [hopen.interior_eq, ← hint] at hq_int
    rcases Metric.isOpen_iff.mp (isOpen_interior.preimage hℓ_cont) t₂ hq_int with ⟨δ, hδ, hball⟩
    set s : ℝ := max (t₂ - δ / 2) ((t₁ + t₂) / 2)
    have hs_lt : s < t₂ := max_lt (by linarith) (by linarith)
    exact hout s ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hs_lt⟩
      (interior_subset (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith [le_max_left (t₂ - δ / 2) ((t₁ + t₂) / 2)])))⟩
  refine ⟨ℓ t₁, ℓ t₂, hp_fr, hq_fr,
    fun hEq ↦ (ht₁_lt_b.trans hb_lt_t₂).ne (AffineMap.lineMap_injective ℝ hxy hEq), ?_⟩
  rintro _ ⟨u, v', hu, hv', huv, rfl⟩
  have hval : u • ℓ t₁ + v' • ℓ t₂ = ℓ (u * t₁ + v' * t₂) := by
    simp only [ℓ, AffineMap.lineMap_apply_module, smul_add, smul_smul]
    rw [show 1 - (u * t₁ + v' * t₂) = u * (1 - t₁) + v' * (1 - t₂) by nlinarith, add_smul, add_smul]
    abel
  rw [hval]; exact hout _ ⟨by nlinarith, by nlinarith⟩

private lemma cyclicShift_properties {L r₀ : ℝ} (hL : 0 < L) (hr₀ : r₀ ∈ Set.Ico 0 L)
    {η : ℝ → S2} (hclosed : η 0 = η L) (hinj : Set.InjOn η (Set.Ico 0 L))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|) :
    let η' : ℝ → S2 := fun s ↦ if s + r₀ < L then η (s + r₀) else η (s + r₀ - L)
    η' 0 = η r₀ ∧ η' L = η r₀ ∧ Set.InjOn η' (Set.Ico 0 L) ∧
      (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η' s) (η' t) ≤ |s - t|) ∧
      η' '' Set.Icc 0 L = η '' Set.Icc 0 L := by
  intro η'
  have hleft : ∀ s ∈ Set.Icc 0 (L - r₀), η' s = η (s + r₀) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with hEq | hlt
    · subst hEq; simp [η', hclosed]
    · simp [η', show s + r₀ < L by linarith]
  have hright : ∀ s ∈ Set.Icc (L - r₀) L, η' s = η (s + r₀ - L) := fun s hs ↦ by
    simp [η', show ¬ (s + r₀ < L) by linarith [hs.1]]
  have hinj' : Set.InjOn η' (Set.Ico 0 L) := fun s hs t ht hEq ↦ by
    by_cases h1 : s + r₀ < L <;> by_cases h2 : t + r₀ < L <;>
      simp only [η', h1, h2, ↓reduceIte] at hEq
    · linarith [hinj ⟨by linarith [hs.1, hr₀.1], h1⟩ ⟨by linarith [ht.1, hr₀.1], h2⟩ hEq]
    · linarith [hinj ⟨by linarith [hs.1, hr₀.1], h1⟩
        ⟨by linarith, by linarith [ht.2, hr₀.2]⟩ hEq, hr₀.1, hs.1, ht.2]
    · linarith [hinj ⟨by linarith, by linarith [hs.2, hr₀.2]⟩
        ⟨by linarith [ht.1, hr₀.1], h2⟩ hEq, hr₀.1, ht.1, hs.2]
    · linarith [hinj ⟨by linarith, by linarith [hs.2, hr₀.2]⟩
        ⟨by linarith, by linarith [ht.2, hr₀.2]⟩ hEq]
  have hlip_le : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, s ≤ t →
      Metric.sphericalDist (η' s) (η' t) ≤ t - s := fun s hs t ht hst ↦ by
    rcases le_or_gt t (L - r₀) with htL | htL
    · rw [hleft s ⟨hs.1, hst.trans htL⟩, hleft t ⟨ht.1, htL⟩]
      have h := hlip (s + r₀) ⟨by linarith [hs.1, hr₀.1], by linarith⟩
        (t + r₀) ⟨by linarith [ht.1, hr₀.1], by linarith⟩
      rw [abs_of_nonpos (by linarith)] at h; linarith
    · rcases le_or_gt (L - r₀) s with hsL | hsL
      · rw [hright s ⟨hsL, hs.2⟩, hright t ⟨htL.le, ht.2⟩]
        have h := hlip (s + r₀ - L) ⟨by linarith, by linarith [hs.2, hr₀.2]⟩
          (t + r₀ - L) ⟨by linarith, by linarith [ht.2, hr₀.2]⟩
        rw [abs_of_nonpos (by linarith)] at h; linarith
      · rw [hleft s ⟨hs.1, hsL.le⟩, hright t ⟨htL.le, ht.2⟩]
        have h1 := hlip (s + r₀) ⟨by linarith [hs.1, hr₀.1], by linarith⟩ L ⟨hL.le, le_refl L⟩
        rw [abs_of_nonpos (by linarith)] at h1
        have h2 := hlip 0 ⟨le_refl 0, hL.le⟩ (t + r₀ - L)
          ⟨by linarith, by linarith [ht.2, hr₀.2]⟩
        rw [abs_of_nonpos (by linarith), hclosed] at h2
        linarith [Metric.sphericalDist_triangle (η (s + r₀)) (η L) (η (t + r₀ - L))]
  have himg : η' '' Set.Icc 0 L = η '' Set.Icc 0 L := by
    ext x; refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨t, ht, h⟩ ↦ ?_⟩
    · subst h; by_cases h1 : s + r₀ < L
      · simp only [η', h1, ↓reduceIte]; exact ⟨s + r₀, ⟨by linarith [hs.1, hr₀.1], h1.le⟩, rfl⟩
      · simp only [η', h1, ↓reduceIte]
        exact ⟨s + r₀ - L, ⟨by linarith, by linarith [hs.2, hr₀.2]⟩, rfl⟩
    · subst h; rcases eq_or_lt_of_le ht.2 with htL | htlt
      · exact ⟨L - r₀, ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩,
          by rw [hleft (L - r₀) ⟨by linarith [hr₀.2], le_refl _⟩, sub_add_cancel, htL]⟩
      · rcases le_or_gt r₀ t with hle | hgt
        · exact ⟨t - r₀, ⟨by linarith, by linarith [hr₀.1]⟩, by simp [η', htlt]⟩
        · exact ⟨t + L - r₀, ⟨by linarith [ht.1, hr₀.2], by linarith⟩,
            by simp [η', show ¬ (t + L < L) by linarith [ht.1]]⟩
  refine ⟨by simp [η', hr₀.2], by simp [η', show ¬ (L + r₀ < L) by linarith [hr₀.1]], hinj',
    fun s hs t ht ↦ ?_, himg⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)]; linarith [hlip_le s hs t ht hst]
  · rw [Metric.sphericalDist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    linarith [hlip_le t ht s hs hts]

private lemma contDiffAt_gnomonicPlaneMap (v : S2) {w : E3} (hw : ⟪w, (v : E3)⟫_ℝ ≠ 0) :
    ContDiffAt ℝ 1 (Geometry.Sphere.gnomonicPlaneMap v) w := by
  have hfn : Geometry.Sphere.gnomonicPlaneMap v = fun u : E3 ↦
      Complex.ofRealCLM (⟪(Geometry.Sphere.orthBasisFrame v 0 : E3), u⟫_ℝ / ⟪(v : E3), u⟫_ℝ) +
        Complex.ofRealCLM (⟪(Geometry.Sphere.orthBasisFrame v 1 : E3), u⟫_ℝ / ⟪(v : E3), u⟫_ℝ) *
          Complex.I := by
    funext u; apply Complex.ext <;> simp [Geometry.Sphere.gnomonicPlaneMap_def, real_inner_comm]
  rw [hfn]
  have hden := (innerSL ℝ (v : E3)).contDiff.contDiffAt (x := w) (n := 1)
  have hw' : ⟪(v : E3), w⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
  have hc : ∀ i : Fin 2, ContDiffAt ℝ 1
      (fun u : E3 ↦ Complex.ofRealCLM
        (⟪(Geometry.Sphere.orthBasisFrame v i : E3), u⟫_ℝ / ⟪(v : E3), u⟫_ℝ)) w := fun i ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp w
      (((innerSL ℝ (Geometry.Sphere.orthBasisFrame v i : E3)).contDiff.contDiffAt).div hden hw')
  exact (hc 0).add ((hc 1).mul contDiffAt_const)

private lemma absolutelyContinuousOnInterval_gnomonicPlaneMap_comp {v : S2} {L : ℝ} (hL : 0 ≤ L)
    {η : ℝ → S2} (hhemi : ∀ t ∈ Set.Icc 0 L, η t ∈ Metric.openHemisphere (v : E3))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|) :
    AbsolutelyContinuousOnInterval (fun t ↦ Geometry.Sphere.gnomonicPlaneMap v (η t : E3)) 0 L := by
  have hlip_coe : LipschitzOnWith 1 (fun t : ℝ ↦ (η t : E3)) (Set.uIcc 0 L) := by
    rw [Set.uIcc_of_le hL, lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht; rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    exact (norm_sub_le_sphericalDist (η s) (η t)).trans (hlip s hs t ht)
  refine hlip_coe.absolutelyContinuousOnInterval.comp_of_contDiffAt fun _ hw ↦ ?_
  rw [Set.uIcc_of_le hL] at hw; rcases hw with ⟨t, ht, rfl⟩
  exact contDiffAt_gnomonicPlaneMap v (Metric.mem_openHemisphere.mp (hhemi t ht)).ne'

private lemma integral_inv_sub_mul_deriv_congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (z₀ : ℂ)
    (heq : Set.EqOn f g (Set.Ioo a b)) :
    ∫ t in a..b, (f t - z₀)⁻¹ * deriv f t = ∫ t in a..b, (g t - z₀)⁻¹ * deriv g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (measure_mono_null (show {t : ℝ | ¬ (t ∈ Set.uIoc a b →
      (f t - z₀)⁻¹ * deriv f t = (g t - z₀)⁻¹ * deriv g t)} ⊆ {b} from fun t ht ↦ by
    simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    by_contra hne
    have hnhds : f =ᶠ[𝓝 t] g :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1.1 (lt_of_le_of_ne ht.1.2 hne)) heq
    exact ht.2 (by rw [hnhds.eq_of_nhds, hnhds.deriv_eq])) (measure_singleton b))] with t ht
  exact ht

private lemma lineMap_mem_segment_local {p q : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap p q t ∈ segment ℝ p q :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t,
    (AffineMap.lineMap_apply_module p q t).symm⟩

private lemma lineMap_mem_openSegment_local {p q : ℂ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap p q t ∈ openSegment ℝ p q :=
  lineMap_mem_openSegment ℝ p q ht

private lemma pocketCurve_ac_and_winding {a_len : ℝ} (ha : 0 < a_len)
    {γ : ℝ → ℂ} (hγ_ac : AbsolutelyContinuousOnInterval γ 0 a_len) {z₀ : ℂ}
    (hz₀_γ : z₀ ∉ γ '' Set.Icc 0 a_len) (hz₀_seg : z₀ ∉ segment ℝ (γ 0) (γ a_len)) :
    let β : ℝ → ℂ := fun t ↦
      if t ≤ a_len then γ t else AffineMap.lineMap (γ a_len) (γ 0) (t - a_len)
    AbsolutelyContinuousOnInterval β 0 (a_len + 1) ∧
      TauCeti.Contour.windingNumber β 0 (a_len + 1) z₀ =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (0 : ℝ)..a_len, (γ t - z₀)⁻¹ * deriv γ t) +
            ∫ u in (0 : ℝ)..1, (AffineMap.lineMap (γ a_len) (γ 0) u - z₀)⁻¹ *
              (γ 0 - γ a_len)) := by
  intro β; set p := γ 0; set q := γ a_len
  have hline_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ AffineMap.lineMap q p (t - a_len)) a_len (a_len + 1) := by
    rw [show (fun t : ℝ ↦ AffineMap.lineMap q p (t - a_len)) =
        fun t : ℝ ↦ (q - a_len • (p - q)) + t • (p - q) by
      ext t; simp only [AffineMap.lineMap_apply_module', sub_smul]; abel]
    exact TauCeti.absolutelyContinuousOnInterval_add_smul _ _ a_len (a_len + 1)
  have hβ1 : AbsolutelyContinuousOnInterval β 0 a_len :=
    hγ_ac.congr fun t ht ↦ by rw [Set.uIcc_of_le ha.le] at ht; simp [β, ht.2]
  have hβ2 : AbsolutelyContinuousOnInterval β a_len (a_len + 1) :=
    hline_ac.congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [β, q]
      · simp [β, not_le.mpr hgt, p, q]
  have hβ_ac : AbsolutelyContinuousOnInterval β 0 (a_len + 1) := hβ1.trans hβ2
  have hz₀_seg' : z₀ ∉ segment ℝ q p := by rwa [segment_symm]
  have hz₀_β : z₀ ∉ β '' Set.uIcc 0 (a_len + 1) := by
    rw [Set.uIcc_of_le (by linarith)]; rintro ⟨t, ht, hEq⟩
    by_cases hle : t ≤ a_len
    · simp only [β, hle, ↓reduceIte] at hEq; exact hz₀_γ ⟨t, ⟨ht.1, hle⟩, hEq⟩
    · simp only [β, hle, ↓reduceIte] at hEq
      exact hz₀_seg' (hEq ▸ lineMap_mem_segment_local ⟨by linarith, by linarith [ht.2]⟩)
  have hI1 : ∫ t in (0 : ℝ)..a_len, (β t - z₀)⁻¹ * deriv β t =
      ∫ t in (0 : ℝ)..a_len, (γ t - z₀)⁻¹ * deriv γ t :=
    integral_inv_sub_mul_deriv_congr_Ioo ha.le z₀ fun t ht ↦ by simp [β, ht.2.le]
  have hI2 : ∫ t in a_len..(a_len + 1), (β t - z₀)⁻¹ * deriv β t =
      ∫ u in (0 : ℝ)..1, (AffineMap.lineMap q p u - z₀)⁻¹ * (p - q) := by
    have hcongr := integral_inv_sub_mul_deriv_congr_Ioo (by linarith : a_len ≤ a_len + 1) z₀
      (f := β) (g := fun u ↦ AffineMap.lineMap q p (u - a_len)) fun t ht ↦ by
        simp [β, not_le.mpr ht.1, p, q]
    have hderiv : ∀ t : ℝ, deriv (fun u : ℝ ↦ AffineMap.lineMap q p (u - a_len)) t = p - q :=
      fun t ↦ (show HasDerivAt (fun u : ℝ ↦ AffineMap.lineMap q p (u - a_len)) (p - q) t by
        simpa [AffineMap.lineMap_apply_module', one_smul] using
          (((hasDerivAt_id t).sub_const a_len).smul_const (p - q)).const_add q).deriv
    simp_rw [hderiv] at hcongr
    rw [hcongr, intervalIntegral.integral_comp_sub_right
      (fun u ↦ (AffineMap.lineMap q p u - z₀)⁻¹ * (p - q)) a_len]; simp
  refine ⟨hβ_ac, ?_⟩
  rw [hβ_ac.windingNumber_eq_integral hz₀_β, ← intervalIntegral.integral_add_adjacent_intervals
      (hβ1.intervalIntegrable_inv_sub_mul_deriv fun ⟨t, ht, h⟩ ↦ hz₀_β ⟨t, Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨ha.le, by linarith⟩) ht, h⟩)
      (hβ2.intervalIntegrable_inv_sub_mul_deriv fun ⟨t, ht, h⟩ ↦ hz₀_β ⟨t, uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨ha.le, by linarith⟩) ht, h⟩), hI1, hI2]

private lemma sphericalDist_slerp_le {x y : S2} (hxy : x ≠ -y)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.sphericalDist (Metric.slerp x y s) (Metric.slerp x y t) ≤
      |s - t| * Metric.sphericalDist x y := by
  by_cases hEq : x = y
  · subst hEq; simp [Metric.slerp_self, Metric.sphericalDist_self]
  · set θ : ℝ := Metric.sphericalDist x y
    have hθ_def : θ = Real.arccos ⟪(x : E3), (y : E3)⟫_ℝ := Metric.sphericalDist_def x y
    have hθ_pos : 0 < θ := lt_of_le_of_ne (Metric.sphericalDist_nonneg x y)
      fun h ↦ hEq ((Metric.sphericalDist_eq_zero_iff x y).mp h.symm)
    have hθ_lt_pi : θ < Real.pi := hθ_def ▸ (Metric.arccos_inner_mem_Ico_of_ne_neg hxy).2
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hinner : ⟪(Metric.slerp x y s : E3), (Metric.slerp x y t : E3)⟫_ℝ =
        Real.cos ((s - t) * θ) := by
      have hs_coe := Metric.coe_slerp_of_ne_of_ne_neg hEq hxy s
      rw [← hθ_def] at hs_coe
      rw [hs_coe, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (Metric.slerp x y t : E3) (x : E3),
        real_inner_comm (Metric.slerp x y t : E3) (y : E3),
        Metric.inner_slerp_left hxy t, Metric.inner_slerp_right hxy t, ← hθ_def]
      have htrig : Real.sin ((1 - s) * θ) * Real.cos (t * θ) +
          Real.sin (s * θ) * Real.cos ((1 - t) * θ) = Real.sin θ * Real.cos ((s - t) * θ) := by
        have h1 := Real.sin_add ((1 - s) * θ) (t * θ); have h2 := Real.sin_sub ((1 - s) * θ) (t * θ)
        have h3 := Real.sin_add (s * θ) ((1 - t) * θ); have h4 := Real.sin_sub (s * θ) ((1 - t) * θ)
        have h5 := Real.sin_add θ ((s - t) * θ); have h6 := Real.sin_sub θ ((s - t) * θ)
        rw [show (1 - s) * θ + t * θ = θ - (s - t) * θ by ring] at h1
        rw [show s * θ + (1 - t) * θ = θ + (s - t) * θ by ring] at h3
        rw [show s * θ - (1 - t) * θ = -((1 - s) * θ - t * θ) by ring, Real.sin_neg] at h4
        linarith
      field_simp [hsin_pos.ne']; simpa [mul_comm θ] using htrig
    rw [Metric.sphericalDist_def, hinner]
    have hcos_abs : Real.cos ((s - t) * θ) = Real.cos (|s - t| * θ) := by
      rcases le_total t s with hts | hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_mul, Real.cos_neg]
    have habs : |s - t| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    rw [hcos_abs, Real.arccos_cos (mul_nonneg (abs_nonneg _) hθ_pos.le) (by nlinarith)]

private lemma slerp_covers_gnomonic_segment {v : S2} {x y : S2}
    (hx : x ∈ Metric.openHemisphere (v : E3)) (hy : y ∈ Metric.openHemisphere (v : E3)) :
    (Subtype.val : Metric.openHemisphere (v : E3) → S2) ''
        (gnomonicHomeomorph v ⁻¹' segment ℝ (gnomonicHomeomorph v ⟨x, hx⟩)
          (gnomonicHomeomorph v ⟨y, hy⟩)) ⊆
      (fun u : ℝ ↦ Metric.slerp x y u) '' Set.Icc (0 : ℝ) 1 := by
  have hxy : x ≠ -y := Metric.ne_neg_of_inner_pos
    (Metric.mem_openHemisphere.mp hx) (Metric.mem_openHemisphere.mp hy)
  have hpx : 0 < ⟪(x : E3), (v : E3)⟫_ℝ := Metric.mem_openHemisphere.mp hx
  have hpy : 0 < ⟪(y : E3), (v : E3)⟫_ℝ := Metric.mem_openHemisphere.mp hy
  set θ : ℝ := Real.arccos ⟪(x : E3), (y : E3)⟫_ℝ
  have hθ_sinc : Real.sinc θ ≠ 0 := (Metric.sinc_arccos_inner_pos_of_ne_neg hxy).ne'
  let μ : ℝ → ℝ := fun lam ↦
    (Metric.slerpCoeff₁ θ lam * ⟪(y : E3), (v : E3)⟫_ℝ) /
      (Metric.slerpCoeff₀ θ lam * ⟪(x : E3), (v : E3)⟫_ℝ +
        Metric.slerpCoeff₁ θ lam * ⟪(y : E3), (v : E3)⟫_ℝ)
  have hden_pos : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      0 < Metric.slerpCoeff₀ θ lam * ⟪(x : E3), (v : E3)⟫_ℝ +
        Metric.slerpCoeff₁ θ lam * ⟪(y : E3), (v : E3)⟫_ℝ := fun lam hlam ↦ by
    have hinner := Metric.inner_slerp_pos_of_mem_openHemisphere hpx hpy hlam
    rwa [Metric.coe_slerp_of_ne_neg hxy lam, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at hinner
  have hμ_cont : ContinuousOn μ (Set.Icc 0 1) := by
    have hc₀ : Continuous fun lam : ℝ ↦ Metric.slerpCoeff₀ θ lam := by
      rw [show (fun lam : ℝ ↦ Metric.slerpCoeff₀ θ lam) =
        fun lam ↦ (1 - lam) * Real.sinc ((1 - lam) * θ) / Real.sinc θ from
        funext fun lam ↦ Metric.slerpCoeff₀_def θ lam]
      exact ((continuous_const.sub continuous_id).mul (Real.continuous_sinc.comp
        ((continuous_const.sub continuous_id).mul continuous_const))).div_const _
    have hc₁ : Continuous fun lam : ℝ ↦ Metric.slerpCoeff₁ θ lam := by
      rw [show (fun lam : ℝ ↦ Metric.slerpCoeff₁ θ lam) =
        fun lam ↦ lam * Real.sinc (lam * θ) / Real.sinc θ from
        funext fun lam ↦ Metric.slerpCoeff₁_def θ lam]
      exact (continuous_id.mul
        (Real.continuous_sinc.comp (continuous_id.mul continuous_const))).div_const _
    exact ((hc₁.mul continuous_const).continuousOn).div
      (((hc₀.mul continuous_const).add (hc₁.mul continuous_const)).continuousOn)
      fun lam hlam ↦ (hden_pos lam hlam).ne'
  have hμ0 : μ 0 = 0 := by simp [μ, Metric.slerpCoeff₁_eval_zero]
  have hμ1 : μ 1 = 1 := by
    simp [μ, Metric.slerpCoeff₀_eval_one, Metric.slerpCoeff₁_eval_one hθ_sinc, div_self hpy.ne']
  rintro _ ⟨w', ⟨a, b, ha, hb, hab, hseg⟩, rfl⟩
  rcases intermediate_value_Icc zero_le_one hμ_cont (by rw [hμ0, hμ1]; exact ⟨hb, by linarith⟩) with
    ⟨lam, hlam, hμ_eq⟩
  refine ⟨lam, hlam, ?_⟩
  have hslerp_hemi := Metric.slerp_mem_openHemisphere hx hy hlam
  suffices hφ : gnomonicHomeomorph v ⟨Metric.slerp x y lam, hslerp_hemi⟩ =
      gnomonicHomeomorph v w' by
    exact congrArg Subtype.val ((gnomonicHomeomorph v).injective hφ)
  apply (Geometry.Sphere.gnomonicPlaneIso v).injective; apply Subtype.ext
  apply add_left_cancel (a := (v : E3))
  rw [affineLift_gnomonicHomeomorph v ⟨Metric.slerp x y lam, hslerp_hemi⟩, ← hseg,
    ← affineLift_comb v hab, affineLift_gnomonicHomeomorph v ⟨x, hx⟩,
    affineLift_gnomonicHomeomorph v ⟨y, hy⟩, smul_smul, smul_smul,
    Metric.coe_slerp_of_ne_neg hxy lam, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, smul_add, smul_smul, smul_smul]
  set c₀ := Metric.slerpCoeff₀ θ lam; set c₁ := Metric.slerpCoeff₁ θ lam
  set den := c₀ * ⟪(x : E3), (v : E3)⟫_ℝ + c₁ * ⟪(y : E3), (v : E3)⟫_ℝ
  have hden_ne : den ≠ 0 := (hden_pos lam hlam).ne'
  have hb_eq : b = c₁ * ⟪(y : E3), (v : E3)⟫_ℝ / den := hμ_eq.symm
  have ha_eq : a = c₀ * ⟪(x : E3), (v : E3)⟫_ℝ / den := by
    rw [show a = 1 - b by linarith, hb_eq]; field_simp [hden_ne]; dsimp only [den]; ring
  congr 1
  · congr 1; rw [ha_eq]; field_simp [hden_ne, hpx.ne']
  · congr 1; rw [hb_eq]; field_simp [hden_ne, hpy.ne']

private lemma pocket_isoperimetric_contradiction
    {D : Set S2} (hopen : IsOpen D) (hconn : IsConnected D)
    {v : S2} (hcl : closure D ⊆ Metric.openHemisphere (v : E3))
    (hA : ((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere D).toReal < 2 * Real.pi)
    {L a_len : ℝ} (ha_pos : 0 < a_len) (heq : L ^ 2 = 4 * Real.pi *
      ((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere D).toReal -
      ((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere D).toReal ^ 2)
    {ζ : ℝ → S2}
    (hζ_fr : ζ '' Set.Icc 0 a_len ⊆ frontier D)
    (hζ_inj : Set.InjOn ζ (Set.Icc 0 a_len))
    (hζ_lip : ∀ s ∈ Set.Icc 0 a_len, ∀ t ∈ Set.Icc 0 a_len,
      Metric.sphericalDist (ζ s) (ζ t) ≤ |s - t|)
    (hchord_le : Metric.sphericalDist (ζ a_len) (ζ 0) ≤ L - a_len)
    {z₀ : ℂ}
    (hz₀_U : z₀ ∈ gnomonicHomeomorph v ''
      ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' D))
    (hopen_seg : openSegment ℝ
      (gnomonicHomeomorph v ⟨ζ 0, (frontier_subset_closure.trans hcl)
        (hζ_fr ⟨0, ⟨le_refl 0, ha_pos.le⟩, rfl⟩)⟩)
      (gnomonicHomeomorph v ⟨ζ a_len, (frontier_subset_closure.trans hcl)
        (hζ_fr ⟨a_len, ⟨ha_pos.le, le_refl a_len⟩, rfl⟩)⟩) ⊆
      (closure (gnomonicHomeomorph v ''
        ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' D)))ᶜ)
    (hw_ne : TauCeti.Contour.windingNumber
      (fun t ↦ if t ≤ a_len then Geometry.Sphere.gnomonicPlaneMap v (ζ t : E3)
        else AffineMap.lineMap
          (Geometry.Sphere.gnomonicPlaneMap v (ζ a_len : E3))
          (Geometry.Sphere.gnomonicPlaneMap v (ζ 0 : E3)) (t - a_len))
      0 (a_len + 1) z₀ ≠ 0) :
    False := by
  let φ := gnomonicHomeomorph v
  let σ : Measure S2 := (MeasureTheory.volume : MeasureTheory.Measure E3).toSphere
  let U : Set ℂ := φ '' ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' D)
  have hζ_hemi : ∀ s ∈ Set.Icc 0 a_len, ζ s ∈ Metric.openHemisphere (v : E3) := fun s hs ↦
    (frontier_subset_closure.trans hcl) (hζ_fr ⟨s, hs, rfl⟩)
  set p' : ℂ := φ ⟨ζ 0, hζ_hemi 0 ⟨le_refl 0, ha_pos.le⟩⟩
  set q' : ℂ := φ ⟨ζ a_len, hζ_hemi a_len ⟨ha_pos.le, le_refl a_len⟩⟩
  have hp'q' : p' ≠ q' := fun hEq ↦ ha_pos.ne
    (hζ_inj ⟨le_refl 0, ha_pos.le⟩ ⟨ha_pos.le, le_refl a_len⟩
      (congrArg Subtype.val (φ.injective hEq)))
  let γ : ℝ → ℂ := fun t ↦ Geometry.Sphere.gnomonicPlaneMap v (ζ t : E3)
  have hγ_eq : ∀ t (ht : t ∈ Set.Icc 0 a_len), γ t = φ ⟨ζ t, hζ_hemi t ht⟩ := fun t ht ↦
    (gnomonicHomeomorph_apply_eq_gnomonicPlaneMap v ⟨ζ t, hζ_hemi t ht⟩).symm
  have hγ0 : γ 0 = p' := hγ_eq 0 ⟨le_refl 0, ha_pos.le⟩
  have hγa : γ a_len = q' := hγ_eq a_len ⟨ha_pos.le, le_refl a_len⟩
  let β : ℝ → ℂ := fun t ↦ if t ≤ a_len then γ t else AffineMap.lineMap q' p' (t - a_len)
  have hw_ne' : TauCeti.Contour.windingNumber β 0 (a_len + 1) z₀ ≠ 0 := by
    simpa only [β, γ, hγ0, hγa] using hw_ne
  have hU_conn : IsConnected U := by
    have himg : (Subtype.val : Metric.openHemisphere (v : E3) → S2) ''
        ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' D) = D :=
      Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact subset_closure.trans hcl)
    have hpre : IsConnected ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' D) :=
      ⟨let ⟨x, hxD⟩ := hconn.nonempty; ⟨⟨x, hcl (subset_closure hxD)⟩, hxD⟩,
        by rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image, himg]
           exact hconn.isPreconnected⟩
    exact hpre.image φ φ.continuous.continuousOn
  have hU_disj_γ : ∀ t ∈ Set.Icc 0 a_len, γ t ∉ U := fun t ht ⟨x, hxD, hEq⟩ ↦ by
    rw [hγ_eq t ht] at hEq
    have hfrt : ζ t ∈ frontier D := hζ_fr ⟨t, ht, rfl⟩; rw [frontier, hopen.interior_eq] at hfrt
    have hxt : x.1 = ζ t := congrArg Subtype.val (φ.injective hEq); rw [← hxt] at hfrt
    exact hfrt.2 hxD
  have hU_disj_seg : Disjoint U (segment ℝ p' q') :=
    Set.disjoint_left.mpr fun _ hzU ⟨a, b, ha, hb, hab, hEq⟩ ↦ by
      subst hEq; by_cases ha0 : a = 0
      · rw [ha0, show b = 1 by linarith, zero_smul, one_smul, zero_add] at hzU
        exact hU_disj_γ a_len ⟨ha_pos.le, le_refl a_len⟩ (hγa.symm ▸ hzU)
      · by_cases hb0 : b = 0
        · rw [show a = 1 by linarith, hb0, one_smul, zero_smul, add_zero] at hzU
          exact hU_disj_γ 0 ⟨le_refl 0, ha_pos.le⟩ (hγ0.symm ▸ hzU)
        · exact hopen_seg ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0),
            lt_of_le_of_ne hb (Ne.symm hb0), hab, rfl⟩ (subset_closure hzU)
  have hβ_ac : AbsolutelyContinuousOnInterval β 0 (a_len + 1) := by
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 a_len :=
      absolutelyContinuousOnInterval_gnomonicPlaneMap_comp ha_pos.le hζ_hemi hζ_lip
    simpa only [β, hγ0, hγa] using (pocketCurve_ac_and_winding (z₀ := z₀) ha_pos hγ_ac
      (fun ⟨t, ht, h⟩ ↦ hU_disj_γ t ht (by rw [show γ t = z₀ from h]; exact hz₀_U))
      (by rw [hγ0, hγa]; exact Set.disjoint_left.mp hU_disj_seg hz₀_U)).1
  have hβ_closed : β 0 = β (a_len + 1) := by
    simp [β, ha_pos.le, show ¬ (a_len + 1 ≤ a_len) by linarith, hγ0]
  have hβ_inj : Set.InjOn β (Set.Ico 0 (a_len + 1)) := fun s hs t ht hEq ↦ by
    have hcl_of : ∀ u, u ∈ Set.Icc 0 a_len → γ u ∈ closure U := fun u hu ↦ by
      rw [gnomonic_closure_eq hcl, hγ_eq u hu]
      exact ⟨⟨ζ u, hζ_hemi u hu⟩, frontier_subset_closure (hζ_fr ⟨u, hu, rfl⟩), rfl⟩
    by_cases h1 : s ≤ a_len <;> by_cases h2 : t ≤ a_len <;> simp only [β, h1, h2, ↓reduceIte] at hEq
    · rw [hγ_eq s ⟨hs.1, h1⟩, hγ_eq t ⟨ht.1, h2⟩] at hEq
      exact hζ_inj ⟨hs.1, h1⟩ ⟨ht.1, h2⟩ (congrArg Subtype.val (φ.injective hEq))
    · exact False.elim (hopen_seg (openSegment_symm ℝ q' p' ▸
        lineMap_mem_openSegment_local ⟨by linarith, by linarith [ht.2]⟩)
        (hEq ▸ hcl_of s ⟨hs.1, h1⟩))
    · exact False.elim (hopen_seg (openSegment_symm ℝ q' p' ▸
        lineMap_mem_openSegment_local ⟨by linarith, by linarith [hs.2]⟩)
        (hEq.symm ▸ hcl_of t ⟨ht.1, h2⟩))
    · linarith [AffineMap.lineMap_injective ℝ hp'q'.symm hEq]
  let C' : Set ℂ := β '' Set.uIcc 0 (a_len + 1)
  have hC'_eq : C' = φ '' ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹'
      (ζ '' Set.Icc 0 a_len)) ∪ segment ℝ p' q' := by
    dsimp only [C']; rw [Set.uIcc_of_le (by linarith)]; ext z; constructor
    · rintro ⟨t, ht, rfl⟩; by_cases hle : t ≤ a_len
      · left; simp only [β, hle, ↓reduceIte, hγ_eq t ⟨ht.1, hle⟩]
        exact ⟨⟨ζ t, hζ_hemi t ⟨ht.1, hle⟩⟩, ⟨t, ⟨ht.1, hle⟩, rfl⟩, rfl⟩
      · right; simp only [β, hle, ↓reduceIte]; rw [segment_symm]
        exact lineMap_mem_segment_local ⟨by linarith, by linarith [ht.2]⟩
    · rintro (⟨x, ⟨t, ht, htx⟩, rfl⟩ | hseg)
      · exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by
          simp only [β, ht.2, ↓reduceIte, hγ_eq t ht]; congr 1; exact Subtype.ext htx⟩
      · rw [segment_symm] at hseg; rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a_len + b, ⟨by linarith, by linarith⟩, ?_⟩; by_cases hb0 : b = 0
        · simp [β, hb0, show a = 1 by linarith, hγa]
        · simp only [β, show ¬ (a_len + b ≤ a_len) by linarith [lt_of_le_of_ne hb (Ne.symm hb0)],
            ↓reduceIte, add_sub_cancel_left, AffineMap.lineMap_apply_module,
            show 1 - b = a by linarith]
  have hC' : TauCeti.IsJordanCurve C' := by
    dsimp only [C']; rw [Set.uIcc_of_le (by linarith)]
    exact TauCeti.isJordanCurve_image_Icc (by linarith)
      (by simpa [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ a_len + 1)] using hβ_ac.continuousOn')
      hβ_closed hβ_inj
  have hU_disj_C' : Disjoint U C' := by
    rw [hC'_eq, disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hzU ⟨y, ⟨t, ht, hty⟩, hyEq⟩ ↦ hU_disj_γ t ht (by
      rw [← hyEq] at hzU; rw [hγ_eq t ht]
      have hy_eq : (⟨ζ t, hζ_hemi t ht⟩ : Metric.openHemisphere (v : E3)) = y := Subtype.ext hty
      rwa [hy_eq]), hU_disj_seg⟩
  let U₁ : Set ℂ := TauCeti.filledHull C' \ C'
  have hz₀_in : z₀ ∈ U₁ := ⟨by_contra fun hnot ↦
    hw_ne' (hβ_ac.windingNumber_eq_zero_of_notMem_filledHull hβ_closed hnot),
    Set.disjoint_left.mp hU_disj_C' hz₀_U⟩
  have hU₁_open : IsOpen U₁ := by
    simpa only [U₁, ← hC'.interior_filledHull] using isOpen_interior
  have hU_sub_U₁ : U ⊆ U₁ := hU_conn.isPreconnected.subset_of_disjoint_frontier
    (by rwa [hC'.frontier_filledHull_sdiff]) ⟨z₀, hz₀_U, hz₀_in⟩
  have hU₁_sdiff_ne : (U₁ \ closure U).Nonempty := by
    have hm_open := midpoint_mem_openSegment (𝕜 := ℝ) p' q'
    have hm_fr : midpoint ℝ p' q' ∈ frontier U₁ := by
      rw [hC'.frontier_filledHull_sdiff, hC'_eq]
      exact Or.inr (openSegment_subset_segment ℝ p' q' hm_open)
    rcases mem_closure_iff.mp hm_fr.1 (closure U)ᶜ isClosed_closure.isOpen_compl
        (hopen_seg hm_open) with ⟨w, hw_out, hw_U₁⟩
    exact ⟨w, hw_U₁, hw_out⟩
  let D₁ : Set S2 := (Subtype.val : Metric.openHemisphere (v : E3) → S2) '' (φ ⁻¹' U₁)
  have hD₁_open : IsOpen D₁ :=
    (Metric.isOpen_openHemisphere (v : E3)).isOpenMap_subtype_val _ (hU₁_open.preimage φ.continuous)
  have hD_sub_D₁ : D ⊆ D₁ := fun x hxD ↦
    ⟨⟨x, hcl (subset_closure hxD)⟩, hU_sub_U₁ ⟨⟨x, hcl (subset_closure hxD)⟩, hxD, rfl⟩, rfl⟩
  have hD₁_sdiff_ne : (D₁ \ closure D).Nonempty := by
    rcases hU₁_sdiff_ne with ⟨w, hwU₁, hwcl⟩
    exact ⟨(φ.symm w).1, ⟨φ.symm w, by simpa using hwU₁, rfl⟩, fun hclD ↦
      hwcl (gnomonic_closure_eq hcl ▸ ⟨φ.symm w, hclD, φ.apply_symm_apply w⟩)⟩
  have hA_lt_A₁ : (σ D).toReal < (σ D₁).toReal := by
    have hmeas_add : σ D + σ (D₁ \ closure D) ≤ σ D₁ := by
      have hdisj : Disjoint D (D₁ \ closure D) :=
        Set.disjoint_left.mpr fun _ hxD hx ↦ hx.2 (subset_closure hxD)
      rw [← measure_union hdisj (hD₁_open.sdiff isClosed_closure).measurableSet]
      exact measure_mono (union_subset hD_sub_D₁ Set.sdiff_subset)
    have hpos_real : 0 < (σ (D₁ \ closure D)).toReal := ENNReal.toReal_pos
      (toSphere_volume_pos_of_isOpen_nonempty (hD₁_open.sdiff isClosed_closure) hD₁_sdiff_ne).ne'
      (toSphere_ne_top _)
    have hle_real := ENNReal.toReal_mono (toSphere_ne_top D₁) hmeas_add
    rw [ENNReal.toReal_add (toSphere_ne_top D) (toSphere_ne_top _)] at hle_real; linarith
  have hA₁_le_2pi : (σ D₁).toReal ≤ 2 * Real.pi := by
    have hv_ne : (v : E3) ≠ 0 := fun h ↦ by
      have hn := norm_eq_of_mem_sphere v; rw [h, norm_zero] at hn; norm_num at hn
    have hle := ENNReal.toReal_mono (toSphere_ne_top _)
      (measure_mono (show D₁ ⊆ Metric.openHemisphere (v : E3) by rintro _ ⟨x, _, rfl⟩; exact x.2))
    rwa [toSphere_volume_openHemisphere_fin3 hv_ne, ENNReal.toReal_ofReal (by positivity)] at hle
  have hfr_D₁_sub : frontier D₁ ⊆
      (Subtype.val : Metric.openHemisphere (v : E3) → S2) '' (φ ⁻¹' C') := by
    let K₁ : Set S2 :=
      (Subtype.val : Metric.openHemisphere (v : E3) → S2) '' (φ ⁻¹' TauCeti.filledHull C')
    have hK₁_compact : IsCompact K₁ := by
      have hfh_compact : IsCompact (TauCeti.filledHull C') := by
        have hb := (TauCeti.isBounded_filledHull.mpr hC'.isCompact.isBounded).isCompact_closure
        rwa [← hC'.closure_filledHull_sdiff, closure_closure, hC'.closure_filledHull_sdiff] at hb
      have himg : K₁ = (Subtype.val ∘ φ.symm) '' TauCeti.filledHull C' := by
        ext x; simp only [K₁, Set.mem_image, Set.mem_preimage, Function.comp_apply]
        exact ⟨fun ⟨y, hy, hEq⟩ ↦ ⟨φ y, hy, by simpa using hEq⟩,
          fun ⟨z, hz, hEq⟩ ↦ ⟨φ.symm z, by simpa using hz, hEq⟩⟩
      rw [himg]; exact hfh_compact.image (continuous_subtype_val.comp φ.symm.continuous)
    have hcl_sub : closure D₁ ⊆ K₁ :=
      closure_minimal (image_mono (preimage_mono Set.sdiff_subset)) hK₁_compact.isClosed
    rintro x ⟨hxcl, hxint⟩; rw [hD₁_open.interior_eq] at hxint
    rcases hcl_sub hxcl with ⟨y, hy_fh, rfl⟩
    exact ⟨y, by_contra fun hnotC' ↦ hxint ⟨y, ⟨hy_fh, hnotC'⟩, rfl⟩, rfl⟩
  set d : ℝ := Metric.sphericalDist (ζ a_len) (ζ 0)
  have hd_pos : 0 < d := lt_of_le_of_ne (Metric.sphericalDist_nonneg _ _) fun h0 ↦ hp'q' (by
    have hEq := (Metric.sphericalDist_eq_zero_iff (ζ a_len) (ζ 0)).mp h0.symm
    dsimp only [p', q']; congr 1; exact Subtype.ext hEq.symm)
  have hne_neg : ζ a_len ≠ -(ζ 0) := Metric.ne_neg_of_inner_pos
    (Metric.mem_openHemisphere.mp (hζ_hemi a_len ⟨ha_pos.le, le_refl a_len⟩))
    (Metric.mem_openHemisphere.mp (hζ_hemi 0 ⟨le_refl 0, ha_pos.le⟩))
  set L₁ : ℝ := a_len + d
  let η₁ : ℝ → S2 := fun t ↦
    if t ≤ a_len then ζ t else Metric.slerp (ζ a_len) (ζ 0) ((t - a_len) / d)
  have hη₁_closed : η₁ 0 = η₁ L₁ := by
    simp only [η₁, ha_pos.le, ↓reduceIte, show ¬ (L₁ ≤ a_len) by linarith]
    rw [show (L₁ - a_len) / d = 1 by dsimp only [L₁]; rw [add_sub_cancel_left, div_self hd_pos.ne'],
      Metric.slerp_one hne_neg]
  have hη₁_right : ∀ t ∈ Set.Icc a_len L₁,
      η₁ t = Metric.slerp (ζ a_len) (ζ 0) ((t - a_len) / d) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · simp [η₁, Metric.slerp_zero]
    · simp [η₁, not_le.mpr hgt]
  have hη₁_lip_le : ∀ s ∈ Set.Icc 0 L₁, ∀ t ∈ Set.Icc 0 L₁, s ≤ t →
      Metric.sphericalDist (η₁ s) (η₁ t) ≤ t - s := fun s hs t ht hst ↦ by
    rcases le_or_gt t a_len with hta | hta
    · simp only [η₁, hst.trans hta, hta, ↓reduceIte]
      have h := hζ_lip s ⟨hs.1, hst.trans hta⟩ t ⟨ht.1, hta⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hst)] at h; linarith
    · rcases le_or_gt a_len s with hsa | hsa
      · rw [hη₁_right s ⟨hsa, hs.2⟩, hη₁_right t ⟨hta.le, ht.2⟩]
        refine (sphericalDist_slerp_le hne_neg
          ⟨div_nonneg (by linarith) hd_pos.le, (div_le_one hd_pos).mpr (by linarith [hs.2])⟩
          ⟨div_nonneg (by linarith) hd_pos.le, (div_le_one hd_pos).mpr (by linarith [ht.2])⟩).trans
          (le_of_eq ?_)
        rw [← sub_div, show s - a_len - (t - a_len) = s - t by ring, abs_div, abs_of_pos hd_pos,
          div_mul_cancel₀ _ hd_pos.ne', abs_of_nonpos (sub_nonpos.mpr hst)]; ring
      · have h1 : Metric.sphericalDist (η₁ s) (ζ a_len) ≤ a_len - s := by
          simp only [η₁, hsa.le, ↓reduceIte]
          have h := hζ_lip s ⟨hs.1, hsa.le⟩ a_len ⟨ha_pos.le, le_refl a_len⟩
          rw [abs_of_nonpos (by linarith)] at h; linarith
        have h2 : Metric.sphericalDist (ζ a_len) (η₁ t) ≤ t - a_len := by
          rw [hη₁_right t ⟨hta.le, ht.2⟩]
          have ht' : (t - a_len) / d ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) hd_pos.le, (div_le_one hd_pos).mpr (by linarith [ht.2])⟩
          have h := sphericalDist_slerp_le hne_neg ⟨le_refl 0, zero_le_one⟩ ht'
          rwa [Metric.slerp_zero, zero_sub, abs_neg, abs_of_nonneg ht'.1,
            div_mul_cancel₀ _ hd_pos.ne'] at h
        linarith [Metric.sphericalDist_triangle (η₁ s) (ζ a_len) (η₁ t)]
  have hη₁_lip : ∀ s ∈ Set.Icc 0 L₁, ∀ t ∈ Set.Icc 0 L₁,
      Metric.sphericalDist (η₁ s) (η₁ t) ≤ |s - t| := fun s hs t ht ↦ by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst)]; linarith [hη₁_lip_le s hs t ht hst]
    · rw [Metric.sphericalDist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith [hη₁_lip_le t ht s hs hts]
  have hfr_D₁_cov : frontier D₁ ⊆ η₁ '' Set.Icc 0 L₁ := fun x hxfr ↦ by
    rcases hfr_D₁_sub hxfr with ⟨y, hyC', rfl⟩; rw [hC'_eq] at hyC'
    rcases hyC' with ⟨w, ⟨s, hs, hws⟩, hEq⟩ | hseg
    · refine ⟨s, ⟨hs.1, hs.2.trans (by linarith)⟩, ?_⟩
      simp only [η₁, hs.2, ↓reduceIte]; rw [hws, ← φ.injective hEq.symm]
    · rcases slerp_covers_gnomonic_segment (hζ_hemi a_len ⟨ha_pos.le, le_refl a_len⟩)
          (hζ_hemi 0 ⟨le_refl 0, ha_pos.le⟩) ⟨y, by rwa [segment_symm], rfl⟩ with ⟨u, hu, hu_eq⟩
      refine ⟨a_len + u * d, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
      rw [hη₁_right (a_len + u * d) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩,
        add_sub_cancel_left, mul_div_cancel_right₀ u hd_pos.ne']; exact hu_eq
  have hisop := spherical_isoperimetric_ineq_of_frontier_subset_lipschitz hD₁_open
    (show 0 ≤ L₁ by linarith) hη₁_closed hη₁_lip hfr_D₁_cov
  dsimp only at hisop
  have hL₁_sq : L₁ ^ 2 ≤ L ^ 2 := by nlinarith [show 0 ≤ L₁ by linarith, show L₁ ≤ L by linarith]
  have hpos : 0 < ((σ D₁).toReal - (σ D).toReal) * (4 * Real.pi - (σ D₁).toReal - (σ D).toReal) :=
    mul_pos (sub_pos.mpr hA_lt_A₁) (by linarith)
  nlinarith

/-- If an open connected domain `D ⊆ S²` with `closure D ⊆ openHemisphere v` and area `< 2π` has
frontier parameterized by a simple closed 1-Lipschitz curve of length `L` attaining equality
`L² = 4π A - A²` in the spherical isoperimetric inequality, then the radial cone of `closure D`
is convex in `ℝ³` and `D = interior (closure D)`. -/
theorem convex_radialCone_closure_of_isoperimetric_eq
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hconn : IsConnected D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hA : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      D).toReal < 2 * Real.pi)
    {L : ℝ} (hL : 0 < L)
    {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L) (hinj : Set.InjOn η (Set.Ico 0 L))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Set.Icc 0 L)
    (heq : L ^ 2 = 4 * Real.pi *
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal -
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ^ 2) :
    Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))} ∧
    D = interior (closure D) := by
  let φ := gnomonicHomeomorph v
  let U : Set ℂ := φ '' ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' D)
  let C : Set ℂ := φ '' ((Subtype.val : Metric.openHemisphere (v : E3) → S2) ⁻¹' frontier D)
  have hη_cont : ContinuousOn η (Set.Icc 0 L) :=
    (lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ by
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, Real.dist_eq]
      exact (norm_sub_le_sphericalDist (η s) (η t)).trans (hlip s hs t ht) :
      LipschitzOnWith 1 η (Set.Icc 0 L)).continuousOn
  have hC_jordan : TauCeti.IsJordanCurve C := by
    dsimp only [C]; rw [hfr]
    exact isJordanCurve_gnomonic_image_of_simpleClosed hL hη_cont hclosed hinj
      (hfr ▸ frontier_subset_closure.trans hcl)
  have hU_open : IsOpen U := φ.isOpenMap _ (hopen.preimage continuous_subtype_val)
  have hU_fr : frontier U = C := gnomonic_frontier_eq hopen hcl
  have hU_eq : U = TauCeti.filledHull C \ C := by
    simpa [hU_fr] using TauCeti.IsJordanCurve.eq_filledHull_sdiff_of_isOpen_of_isBounded
      (hU_fr ▸ hC_jordan) hU_open
      (((gnomonic_closure_eq hcl).symm ▸ gnomonic_isCompact_preimage_closure hcl).isBounded.subset
        subset_closure)
  have hU_int : interior (closure U) = U := by
    have hclU : closure U = TauCeti.filledHull C := hU_eq ▸ hC_jordan.closure_filledHull_sdiff
    rw [hclU, hC_jordan.interior_filledHull, ← hU_eq]
  have hD_int : D = interior (closure D) := by
    refine subset_antisymm (interior_maximal subset_closure hopen) fun x hxint ↦ ?_
    have hx_hemi : x ∈ Metric.openHemisphere (v : E3) := hcl (interior_subset hxint)
    have hφx_int : φ ⟨x, hx_hemi⟩ ∈ interior (closure U) :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        ((φ.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)).mem_nhds
          ⟨⟨x, hx_hemi⟩, hxint, rfl⟩)
        (gnomonic_closure_eq hcl ▸ image_mono (preimage_mono interior_subset)))
    rcases (hU_int ▸ hφx_int) with ⟨y, hyD, hEq⟩
    have hyx : y.1 = x := congrArg Subtype.val (φ.injective hEq); rw [← hyx]; exact hyD
  refine ⟨?_, hD_int⟩
  rw [← convex_gnomonic_iff_convex_radialCone hcl]
  change Convex ℝ (gnomImg v (closure D)); rw [← gnomonic_closure_eq hcl]
  by_contra hnc
  rcases exists_pocket_chord_of_not_convex hU_open hU_int hnc with
    ⟨_, _, hp_fr, hq_fr, hpq, hopen_seg⟩
  rw [hU_fr] at hp_fr hq_fr
  rcases hp_fr with ⟨xp, hxp_fr, rfl⟩; rcases hq_fr with ⟨xq, hxq_fr, rfl⟩
  have hη_Ico_img : η '' Set.Ico 0 L = frontier D := by
    rw [hfr]; refine subset_antisymm (image_mono Ico_subset_Icc_self) fun _ ⟨s, hs, hEq⟩ ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact ⟨0, ⟨le_refl 0, hL⟩, hclosed.trans hEq⟩
    · exact ⟨s, ⟨hs.1, hlt⟩, hEq⟩
  rcases hη_Ico_img ▸ hxp_fr with ⟨r₀, hr₀, hr₀_eq⟩
  rcases hη_Ico_img ▸ hxq_fr with ⟨r₁, hr₁, hr₁_eq⟩
  have hr₀_ne_r₁ : r₀ ≠ r₁ := fun hEq ↦
    hpq (congrArg φ (Subtype.ext (by rw [← hr₀_eq, ← hr₁_eq, hEq])))
  let η' : ℝ → S2 := fun s ↦ if s + r₀ < L then η (s + r₀) else η (s + r₀ - L)
  rcases cyclicShift_properties hL hr₀ hclosed hinj hlip with
    ⟨hη'0, hη'L, hη'_inj, hη'_lip, hη'_img⟩
  have hη'_closed : η' 0 = η' L := hη'0.trans hη'L.symm
  have hη'_fr_eq : η' '' Set.Icc 0 L = frontier D := hη'_img.trans hfr.symm
  set s₁ : ℝ := if r₀ < r₁ then r₁ - r₀ else L + r₁ - r₀
  have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; split_ifs <;> linarith [hr₁.1, hr₀.2]
  have hs₁_lt_L : s₁ < L := by
    dsimp only [s₁]; split_ifs with hlt
    · linarith [hr₁.2, hr₀.1]
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hr₀_ne_r₁.symm]
  have hη'_s₁ : η' s₁ = xq.1 := by
    by_cases hlt : r₀ < r₁
    · rw [show s₁ = r₁ - r₀ from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; dsimp only [η']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hr₁.2]) h, sub_add_cancel, hr₁_eq]
    · rw [show s₁ = L + r₁ - r₀ from ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; dsimp only [η']
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hr₁.1]]; simpa using hr₁_eq
  have hη'_0_eq : η' 0 = xp.1 := hη'0.trans hr₀_eq
  have hη'_hemi : ∀ t ∈ Set.Icc 0 L, η' t ∈ Metric.openHemisphere (v : E3) := fun t ht ↦
    (frontier_subset_closure.trans hcl) (hη'_fr_eq ▸ ⟨t, ht, rfl⟩)
  let α : ℝ → ℂ := fun t ↦ Geometry.Sphere.gnomonicPlaneMap v (η' t : E3)
  have hα_eq : ∀ t (ht : t ∈ Set.Icc 0 L), α t = φ ⟨η' t, hη'_hemi t ht⟩ := fun t ht ↦
    (gnomonicHomeomorph_apply_eq_gnomonicPlaneMap v ⟨η' t, hη'_hemi t ht⟩).symm
  have hα_ac : AbsolutelyContinuousOnInterval α 0 L :=
    absolutelyContinuousOnInterval_gnomonicPlaneMap_comp hL.le hη'_hemi hη'_lip
  have hα_closed : α 0 = α L := by simp only [α, hη'_closed]
  have hα_inj : Set.InjOn α (Set.Ico 0 L) := fun s hs t ht hEq ↦ by
    rw [hα_eq s (Ico_subset_Icc_self hs), hα_eq t (Ico_subset_Icc_self ht)] at hEq
    exact hη'_inj hs ht (congrArg Subtype.val (φ.injective hEq))
  have hα_img : α '' Set.Icc 0 L = C := by
    ext z
    exact ⟨fun ⟨t, ht, hEq⟩ ↦ ⟨⟨η' t, hη'_hemi t ht⟩, hη'_fr_eq ▸ ⟨t, ht, rfl⟩,
        (hα_eq t ht).symm.trans hEq⟩,
      fun ⟨x, hxfr, hEq⟩ ↦ let ⟨t, ht, htx⟩ := hη'_fr_eq.symm ▸ hxfr
        ⟨t, ht, by rw [hα_eq t ht, ← hEq]; congr 1; exact Subtype.ext htx⟩⟩
  have hα0 : α 0 = φ xp := by rw [hα_eq 0 ⟨le_refl 0, hL.le⟩]; congr 1; exact Subtype.ext hη'_0_eq
  have hαs₁ : α s₁ = φ xq := by
    rw [hα_eq s₁ ⟨hs₁_pos.le, hs₁_lt_L.le⟩]; congr 1; exact Subtype.ext hη'_s₁
  rcases hconn.nonempty with ⟨x₀, hx₀D⟩
  set z₀ : ℂ := φ ⟨x₀, hcl (subset_closure hx₀D)⟩
  have hz₀_U : z₀ ∈ U := ⟨⟨x₀, hcl (subset_closure hx₀D)⟩, hx₀D, rfl⟩
  have hz₀_α : z₀ ∉ α '' Set.Icc 0 L := by rw [hα_img]; exact (hU_eq ▸ hz₀_U).2
  have hz₀_seg : z₀ ∉ segment ℝ (α 0) (α s₁) := fun ⟨a, b, ha, hb, hab, hEq⟩ ↦ by
    rw [hα0, hαs₁] at hEq
    by_cases ha0 : a = 0
    · rw [ha0, show b = 1 by linarith, zero_smul, one_smul, zero_add] at hEq
      exact (hU_eq ▸ hz₀_U).2 (hEq ▸ ⟨xq, hxq_fr, rfl⟩)
    · by_cases hb0 : b = 0
      · rw [show a = 1 by linarith, hb0, one_smul, zero_smul, add_zero] at hEq
        exact (hU_eq ▸ hz₀_U).2 (hEq ▸ ⟨xp, hxp_fr, rfl⟩)
      · exact hopen_seg ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0),
          lt_of_le_of_ne hb (Ne.symm hb0), hab, hEq⟩ (subset_closure hz₀_U)
  let ζ₂ : ℝ → S2 := fun s ↦ η' (s + s₁)
  let α₂ : ℝ → ℂ := fun s ↦ Geometry.Sphere.gnomonicPlaneMap v (ζ₂ s : E3)
  have hsplit_ac := (TauCeti.absolutelyContinuousOnInterval_iff_and
    (by rw [Set.uIcc_of_le hL.le]; exact ⟨hs₁_pos.le, hs₁_lt_L.le⟩)).mp hα_ac
  have hζ₂_lip : ∀ s ∈ Set.Icc 0 (L - s₁), ∀ t ∈ Set.Icc 0 (L - s₁),
      Metric.sphericalDist (ζ₂ s) (ζ₂ t) ≤ |s - t| := fun s hs t ht ↦ by
    have h := hη'_lip (s + s₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (t + s₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [ζ₂, add_sub_add_right_eq_sub] using h
  have hα₂_ac : AbsolutelyContinuousOnInterval α₂ 0 (L - s₁) :=
    absolutelyContinuousOnInterval_gnomonicPlaneMap_comp (sub_pos.mpr hs₁_lt_L).le
      (fun t ht ↦ hη'_hemi (t + s₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hζ₂_lip
  have hα₂0 : α₂ 0 = α s₁ := by simp [α₂, α, ζ₂]
  have hα₂L : α₂ (L - s₁) = α 0 := by simp [α₂, α, ζ₂, hα_closed]
  have hw₁ := (pocketCurve_ac_and_winding hs₁_pos hsplit_ac.1
    (fun ⟨t, ht, h⟩ ↦ hz₀_α ⟨t, ⟨ht.1, ht.2.trans hs₁_lt_L.le⟩, h⟩) hz₀_seg).2
  have hw₂ := (pocketCurve_ac_and_winding (sub_pos.mpr hs₁_lt_L) hα₂_ac
    (fun ⟨t, ht, h⟩ ↦ hz₀_α ⟨t + s₁, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩)
    (by rw [hα₂0, hα₂L, segment_symm]; exact hz₀_seg)).2
  have hshift_int : ∫ t in (0 : ℝ)..(L - s₁), (α₂ t - z₀)⁻¹ * deriv α₂ t =
      ∫ t in s₁..L, (α t - z₀)⁻¹ * deriv α t := by
    simp_rw [show ∀ t : ℝ, deriv α₂ t = deriv α (t + s₁) from fun t ↦ deriv_comp_add_const α s₁ t]
    simpa [α₂, α, ζ₂] using intervalIntegral.integral_comp_add_right
      (fun u ↦ (α u - z₀)⁻¹ * deriv α u) s₁ (a := (0 : ℝ)) (b := L - s₁)
  have hcancel : (∫ u in (0 : ℝ)..1, (AffineMap.lineMap (α s₁) (α 0) u - z₀)⁻¹ * (α 0 - α s₁)) +
      (∫ u in (0 : ℝ)..1, (AffineMap.lineMap (α 0) (α s₁) u - z₀)⁻¹ * (α s₁ - α 0)) = 0 := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (AffineMap.lineMap (α s₁) (α 0) u - z₀)⁻¹ * (α 0 - α s₁)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    rw [sub_self, sub_zero] at h1
    rw [← h1, show (∫ u in (0 : ℝ)..1,
        (AffineMap.lineMap (α s₁) (α 0) (1 - u) - z₀)⁻¹ * (α 0 - α s₁)) =
        ∫ u in (0 : ℝ)..1, -((AffineMap.lineMap (α 0) (α s₁) u - z₀)⁻¹ * (α s₁ - α 0)) from
      intervalIntegral.integral_congr fun u _ ↦ by rw [AffineMap.lineMap_apply_one_sub]; ring,
      intervalIntegral.integral_neg, neg_add_cancel]
  have hwind_sum : TauCeti.Contour.windingNumber
      (fun t ↦ if t ≤ s₁ then α t else AffineMap.lineMap (α s₁) (α 0) (t - s₁)) 0 (s₁ + 1) z₀ +
      TauCeti.Contour.windingNumber
      (fun t ↦ if t ≤ L - s₁ then α₂ t else AffineMap.lineMap (α₂ (L - s₁)) (α₂ 0) (t - (L - s₁)))
      0 (L - s₁ + 1) z₀ = TauCeti.Contour.windingNumber α 0 L z₀ := by
    rw [hw₁, hw₂, hshift_int, hα₂0, hα₂L, ← mul_add,
      hα_ac.windingNumber_eq_integral (by rwa [Set.uIcc_of_le hL.le]),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hsplit_ac.1.intervalIntegrable_inv_sub_mul_deriv (by
          rw [Set.uIcc_of_le hs₁_pos.le]
          exact fun ⟨t, ht, h⟩ ↦ hz₀_α ⟨t, ⟨ht.1, ht.2.trans hs₁_lt_L.le⟩, h⟩))
        (hsplit_ac.2.intervalIntegrable_inv_sub_mul_deriv (by
          rw [Set.uIcc_of_le hs₁_lt_L.le]
          exact fun ⟨t, ht, h⟩ ↦ hz₀_α ⟨t, ⟨hs₁_pos.le.trans ht.1, ht.2⟩, h⟩))]
    congr 1; linear_combination hcancel
  have hwind_ne : TauCeti.Contour.windingNumber α 0 L z₀ ≠ 0 := by
    rw [hα_ac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hL hα_closed hα_inj
      (by rw [Set.uIcc_of_le hL.le, hα_img, ← hU_eq]; exact hz₀_U)]
    exact_mod_cast hα_ac.jordanSign_ne_zero hL hα_closed hα_inj
  by_cases hw₁_ne : TauCeti.Contour.windingNumber
      (fun t ↦ if t ≤ s₁ then α t else AffineMap.lineMap (α s₁) (α 0) (t - s₁)) 0 (s₁ + 1) z₀ ≠ 0
  · refine pocket_isoperimetric_contradiction hopen hconn hcl hA hs₁_pos heq
      (fun _ ⟨t, ht, htx⟩ ↦ hη'_fr_eq ▸ ⟨t, ⟨ht.1, ht.2.trans hs₁_lt_L.le⟩, htx⟩)
      (fun s hs t ht h ↦ hη'_inj ⟨hs.1, hs.2.trans_lt hs₁_lt_L⟩ ⟨ht.1, ht.2.trans_lt hs₁_lt_L⟩ h)
      (fun s hs t ht ↦ hη'_lip s ⟨hs.1, hs.2.trans hs₁_lt_L.le⟩ t ⟨ht.1, ht.2.trans hs₁_lt_L.le⟩)
      (by rw [hη'_closed]; have h := hη'_lip s₁ ⟨hs₁_pos.le, hs₁_lt_L.le⟩ L ⟨hL.le, le_refl L⟩
          rw [abs_of_nonpos (by linarith)] at h; linarith)
      hz₀_U (by convert hopen_seg using 2 <;>
        exact congrArg φ (Subtype.ext (by assumption))) hw₁_ne
  · push Not at hw₁_ne
    have hw₂_ne : TauCeti.Contour.windingNumber
        (fun t ↦ if t ≤ L - s₁ then α₂ t
          else AffineMap.lineMap (α₂ (L - s₁)) (α₂ 0) (t - (L - s₁))) 0 (L - s₁ + 1) z₀ ≠ 0 := by
      rw [hw₁_ne, zero_add] at hwind_sum; exact hwind_sum.symm ▸ hwind_ne
    refine pocket_isoperimetric_contradiction hopen hconn hcl hA (sub_pos.mpr hs₁_lt_L) heq
      (fun _ ⟨t, ht, htx⟩ ↦ hη'_fr_eq ▸ ⟨t + s₁, ⟨by linarith [ht.1], by linarith [ht.2]⟩, htx⟩)
      (fun s hs t ht hEq ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hslt <;> rcases eq_or_lt_of_le ht.2 with rfl | htlt
        · rfl
        · have h0 : η' 0 = η' (t + s₁) := by simpa [ζ₂, sub_add_cancel, hη'_closed] using hEq
          linarith [hη'_inj ⟨le_refl 0, hL⟩ ⟨by linarith [ht.1], by linarith⟩ h0, ht.1, hs₁_pos]
        · have h0 : η' (s + s₁) = η' 0 := by simpa [ζ₂, sub_add_cancel, hη'_closed] using hEq
          linarith [hη'_inj ⟨by linarith [hs.1], by linarith⟩ ⟨le_refl 0, hL⟩ h0, hs.1, hs₁_pos]
        · linarith [hη'_inj ⟨by linarith [hs.1], by linarith⟩
            ⟨by linarith [ht.1], by linarith⟩ hEq]) hζ₂_lip
      (by simp only [sub_add_cancel, zero_add, ← hη'_closed]
          have h := hη'_lip 0 ⟨le_refl 0, hL.le⟩ s₁ ⟨hs₁_pos.le, hs₁_lt_L.le⟩
          rw [abs_of_nonpos (by linarith)] at h; linarith)
      hz₀_U (by rw [openSegment_symm]; convert hopen_seg using 2
                · congr 1; exact Subtype.ext (by simp [← hη'_closed, hη'_0_eq])
                · congr 1; exact Subtype.ext (by simp [hη'_s₁])) hw₂_ne

/-! ### 4. Circular Boundary Identification -/

private lemma eq_of_gnomonic_image_eq {v : S2} {A B : Set S2}
    (hA : A ⊆ Metric.openHemisphere (v : E3)) (hB : B ⊆ Metric.openHemisphere (v : E3))
    (hEq : gnomImg v A = gnomImg v B) : A = B := by
  have hsub : ∀ {P Q : Set S2}, P ⊆ Metric.openHemisphere (v : E3) →
      gnomImg v P = gnomImg v Q → P ⊆ Q := fun {P Q} hP hPQ x hxP ↦ by
    rcases (hPQ ▸ ⟨⟨x, hP hxP⟩, hxP, rfl⟩ : gnomonicHomeomorph v ⟨x, hP hxP⟩ ∈ gnomImg v Q) with
      ⟨y, hyQ, hyEq⟩
    have hyx : y.1 = x := congrArg Subtype.val ((gnomonicHomeomorph v).injective hyEq)
    exact hyx ▸ hyQ
  exact subset_antisymm (hsub hA hEq) (hsub hB hEq.symm)

private lemma norm_gnomonicHomeomorph_sq (c : S2) (x : Metric.openHemisphere (c : E3)) :
    ‖gnomonicHomeomorph c x‖ ^ 2 = (⟪(x.1 : E3), (c : E3)⟫_ℝ)⁻¹ ^ 2 - 1 := by
  have hpos : 0 < ⟪(x.1 : E3), (c : E3)⟫_ℝ := Metric.mem_openHemisphere.mp x.2
  rw [gnomonicHomeomorph_apply, LinearIsometryEquiv.norm_map, ← Submodule.norm_coe,
    Geometry.Sphere.coe_gnomonicChartInv_of_mem x.2, norm_sub_sq_real, norm_smul,
    norm_eq_of_mem_sphere x.1, norm_eq_of_mem_sphere c, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), real_inner_smul_left, inv_mul_cancel₀ hpos.ne']; ring

private lemma gnomonic_image_inner_eq (c : S2) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    gnomonicHomeomorph c '' ((Subtype.val : Metric.openHemisphere (c : E3) → S2) ⁻¹'
        {x : S2 | ⟪(x : E3), (c : E3)⟫_ℝ = t}) =
      Metric.sphere (0 : ℂ) (Real.sqrt (1 - t ^ 2) / t) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  set r : ℝ := Real.sqrt (1 - t ^ 2) / t
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr h1t) ht.1
  have hr_sq : r ^ 2 = t⁻¹ ^ 2 - 1 := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt h1t.le]; field_simp [ht.1.ne']
  ext z; simp only [Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp (by
      rw [← hEq, norm_gnomonicHomeomorph_sq, show ⟪(x.1 : E3), (c : E3)⟫_ℝ = t from hx, hr_sq]),
    fun hz ↦ ?_⟩
  let x := (gnomonicHomeomorph c).symm z
  have hφx : gnomonicHomeomorph c x = z := (gnomonicHomeomorph c).apply_symm_apply z
  refine ⟨x, ?_, hφx⟩; change ⟪(x.1 : E3), (c : E3)⟫_ℝ = t
  have hsq := norm_gnomonicHomeomorph_sq c x; rw [hφx, hz, hr_sq] at hsq
  exact inv_injective ((sq_eq_sq₀ (inv_nonneg.mpr (Metric.mem_openHemisphere.mp x.2).le)
    (inv_nonneg.mpr ht.1.le)).mp (by linarith))

private lemma gnomonic_image_openSphericalCap (c : S2) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    gnomonicHomeomorph c '' ((Subtype.val : Metric.openHemisphere (c : E3) → S2) ⁻¹'
        Metric.openSphericalCap (c : E3) t) =
      Metric.ball (0 : ℂ) (Real.sqrt (1 - t ^ 2) / t) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  set r : ℝ := Real.sqrt (1 - t ^ 2) / t
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr h1t) ht.1
  have hr_sq : r ^ 2 = t⁻¹ ^ 2 - 1 := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt h1t.le]; field_simp [ht.1.ne']
  ext z; simp only [Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hx_gt : t < ⟪(x.1 : E3), (c : E3)⟫_ℝ := Metric.mem_openSphericalCap.mp hx
    have hinv_lt := (inv_lt_inv₀ (ht.1.trans hx_gt) ht.1).mpr hx_gt
    exact (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).mp (by
      rw [← hEq, norm_gnomonicHomeomorph_sq, hr_sq]; nlinarith [inv_pos.mpr (ht.1.trans hx_gt)])
  · let x := (gnomonicHomeomorph c).symm z
    have hφx : gnomonicHomeomorph c x = z := (gnomonicHomeomorph c).apply_symm_apply z
    refine ⟨x, ?_, hφx⟩; change x.1 ∈ Metric.openSphericalCap (c : E3) t
    rw [Metric.mem_openSphericalCap]
    have hpos : 0 < ⟪(x.1 : E3), (c : E3)⟫_ℝ := Metric.mem_openHemisphere.mp x.2
    have hsq_lt : ‖gnomonicHomeomorph c x‖ ^ 2 < r ^ 2 :=
      hφx.symm ▸ (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).mpr hz
    rw [norm_gnomonicHomeomorph_sq, hr_sq] at hsq_lt
    exact (inv_lt_inv₀ hpos ht.1).mp
      ((sq_lt_sq₀ (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr ht.1.le)).mp (by linarith))

/-- If an open hemispherical domain `D ⊆ S²` containing `c` has a simple closed frontier
along which `⟪x, c⟫ = t` is constant, then `t ∈ (0, 1)`, the frontier is the full circle
`{x ∈ S² | ⟪x, c⟫ = t}`, and `D` is the open spherical cap `Metric.openSphericalCap c t`. -/
theorem eq_openSphericalCap_of_inner_const_on_frontier {a b : ℝ} (hab : a < b)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcont : ContinuousOn γ (Set.Icc a b)) (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b))
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hopen : IsOpen D)
    (hcl : closure D ⊆ Metric.openHemisphere (c : EuclideanSpace ℝ (Fin 3)))
    (hcD : c ∈ D) (hfr : frontier D = γ '' Set.Icc a b)
    {t : ℝ} (hconst : ∀ x ∈ frontier D,
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫_ℝ = t) :
    t ∈ Set.Ioo (0 : ℝ) 1 ∧
      frontier D = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫_ℝ = t} ∧
      D = Metric.openSphericalCap (c : EuclideanSpace ℝ (Fin 3)) t := by
  have hγa_fr : γ a ∈ frontier D := hfr ▸ ⟨a, ⟨le_refl a, hab.le⟩, rfl⟩
  have ht_pos : 0 < t := hconst (γ a) hγa_fr ▸
    Metric.mem_openHemisphere.mp (hcl (frontier_subset_closure hγa_fr))
  have ht_lt1 : t < 1 := lt_of_le_of_ne
    (hconst (γ a) hγa_fr ▸ (Metric.inner_unitSphere_mem_Icc (γ a) c).2) fun h1 ↦ by
      have hγa_c := (Metric.inner_unitSphere_eq_one_iff (γ a) c).mp ((hconst (γ a) hγa_fr).trans h1)
      have hfr' := hγa_fr; rw [frontier, hopen.interior_eq] at hfr'
      exact hfr'.2 (hγa_c.symm ▸ hcD)
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt1⟩
  let φ := gnomonicHomeomorph c
  let U : Set ℂ := φ '' ((Subtype.val : Metric.openHemisphere (c : E3) → S2) ⁻¹' D)
  let C : Set ℂ := φ '' ((Subtype.val : Metric.openHemisphere (c : E3) → S2) ⁻¹' frontier D)
  set r : ℝ := Real.sqrt (1 - t ^ 2) / t
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by nlinarith [ht_pos, ht_lt1])) ht_pos
  have hC_jordan : TauCeti.IsJordanCurve C := by
    dsimp only [C]; rw [hfr]
    exact isJordanCurve_gnomonic_image_of_simpleClosed hab hcont hclosed hinj
      (hfr ▸ frontier_subset_closure.trans hcl)
  have hC_eq_sphere : C = Metric.sphere (0 : ℂ) r :=
    eq_of_isJordanCurve_subset hC_jordan (TauCeti.isJordanCurve_sphere (0 : ℂ) hr_pos)
      ((gnomonic_image_inner_eq c ht_mem).symm ▸ image_mono (preimage_mono fun x hx ↦ hconst x hx))
  have hU_fr : frontier U = Metric.sphere (0 : ℂ) r :=
    (gnomonic_frontier_eq hopen hcl).trans hC_eq_sphere
  have hU_eq_ball : U = Metric.ball (0 : ℂ) r := by
    have hfh : U = TauCeti.filledHull (frontier U) \ frontier U :=
      TauCeti.IsJordanCurve.eq_filledHull_sdiff_of_isOpen_of_isBounded
        (hU_fr ▸ TauCeti.isJordanCurve_sphere (0 : ℂ) hr_pos)
        (φ.isOpenMap _ (hopen.preimage continuous_subtype_val))
        (((gnomonic_closure_eq hcl).symm ▸ gnomonic_isCompact_preimage_closure hcl).isBounded.subset
          subset_closure)
    rw [hfh, hU_fr, TauCeti.filledHull_sphere (0 : ℂ) hr_pos.le, Metric.closedBall_sdiff_sphere]
  exact ⟨ht_mem,
    eq_of_gnomonic_image_eq (frontier_subset_closure.trans hcl)
      (fun _ hx ↦ Metric.mem_openHemisphere.mpr ((show _ = t from hx).symm ▸ ht_pos))
      (hC_eq_sphere.trans (gnomonic_image_inner_eq c ht_mem).symm),
    eq_of_gnomonic_image_eq (subset_closure.trans hcl)
      (fun _ hx ↦ Metric.mem_openHemisphere.mpr (ht_pos.trans (Metric.mem_openSphericalCap.mp hx)))
      (hU_eq_ball.trans (gnomonic_image_openSphericalCap c ht_mem).symm)⟩

/-! ### 5. Non-Vacuity Witness -/

/-- Concrete non-vacuity witness on `S²`: for the north pole `e₂` and cap height `1 / 2`, the
gnomonic image of `openSphericalCap e₂ (1 / 2)` is the open disk of radius `√3`, its radial cone
is convex in `ℝ³`, and its spherical surface measure is strictly positive. -/
private theorem gnomonicHomeomorph_cap_witness :
    ∃ (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      gnomonicHomeomorph e₀ ''
        ((Subtype.val : Metric.openHemisphere (e₀ : EuclideanSpace ℝ (Fin 3)) →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⁻¹'
          Metric.openSphericalCap (e₀ : EuclideanSpace ℝ (Fin 3)) (1 / 2)) =
        Metric.ball (0 : ℂ) (Real.sqrt 3) ∧
      Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
        ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ Metric.openSphericalCap (e₀ : EuclideanSpace ℝ (Fin 3)) (1 / 2),
          w = r • (x : EuclideanSpace ℝ (Fin 3))} ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Metric.openSphericalCap (e₀ : EuclideanSpace ℝ (Fin 3)) (1 / 2)) := by
  let e₀ : S2 := ⟨EuclideanSpace.single 2 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_one]⟩
  have hr : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) / (1 / 2) = Real.sqrt 3 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have himg := hr ▸ gnomonic_image_openSphericalCap e₀ ⟨by norm_num, by norm_num⟩
  have hsub : Metric.openSphericalCap (e₀ : E3) (1 / 2) ⊆ Metric.openHemisphere (e₀ : E3) :=
    fun _ hx ↦ Metric.mem_openHemisphere.mpr
      (lt_trans (by norm_num) (Metric.mem_openSphericalCap.mp hx))
  refine ⟨e₀, himg, (convex_gnomonic_iff_convex_radialCone hsub).mp
      (himg.symm ▸ convex_ball (0 : ℂ) (Real.sqrt 3)),
    toSphere_volume_pos_of_isOpen_nonempty (Metric.isOpen_openSphericalCap (e₀ : E3) (1 / 2))
      ⟨e₀, by rw [Metric.mem_openSphericalCap, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere e₀]; norm_num⟩⟩

end PaperLib.InnerProductGeometry
