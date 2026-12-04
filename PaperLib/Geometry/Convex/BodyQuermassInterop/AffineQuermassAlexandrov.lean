module

public import TauCeti.Analysis.Convex.Alexandrov
public import TauCeti.Analysis.Convex.Body
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Quermassintegral
public import PaperLib.Geometry.Convex.MixedVolume.Properties

import PaperLib.Geometry.Convex.AffineQuermassInvariance
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant

/-!
# Affine Quermassintegrals, Polar Duality, Blaschke Compactness, and Alexandrov Hessians

This module builds a unified interoperability bridge connecting `TauCeti`'s convex-body and
Alexandrov second-order differentiability libraries with the Blaschke selection theorem,
polar-body duality, mixed-volume quermassintegrals, and affine quermassintegral invariance.
Every theorem is proved under standard Lean axioms.

## Main Results

1. **Linear images & Blaschke transfer**: `mapCLM_eq_map`, `dist_map_le`, `lipschitzWith_map`,
   `continuous_map`, `isCompact_image_map_setOf_subset`, and `blaschke_selection_map`.
2. **Polar duality, `GL(E)` covariance & polar Blaschke stability**:
   `polarBody_map_continuousLinearEquiv`, `polarBody_smul_of_pos`,
   `gauge_map_continuousLinearEquiv`, `polarBody_support_gauge_duality`,
   `dist_polarBody_le_div_sq`, and `blaschke_selection_polarBody`.
3. **Affine quermassintegrals & mixed-quermass scaling**: `affineQuermass`,
   `affineQuermass_sl_invariance_homogeneity`, `affineQuermass_le_quermassintegral`,
   `affineQuermass_closedBall`, `affineQuermass_top`, `affineQuermass_mono`,
   `milmanYehudayoffBound_iff_affineQuermass`,
   `quermassintegralMixed_scaling_isometry_bridge`, and
   `mixedQuermassintegral_scaling_isometry_bridge`.
4. **Alexandrov second-order differentiability**: `convexOn_gauge`,
   `inner_gradient_innerSupportFun_self`, `gradient_innerSupportFun_mem_supportFace`,
   `supportFace_eq_singleton_gradient_of_differentiableAt`,
   `alexandrov_hessian_apply_self_eq_zero`, `ae_alexandrov_hessian_innerSupportFun`,
   `ae_alexandrov_hessian_gauge`, and `alexandrov_hessian_convexBody_bridge`.
5. **Non-vacuity witnesses**: `exists_polarBody_duality_unitBall_witness` and
   `exists_nondegenerate_affineQuermassAlexandrov_witness`.
-/

public section

namespace ConvexGeometry.BodyQuermassInterop

open scoped InnerProductSpace Topology Pointwise
open Filter MeasureTheory Set

/-! ### Section 1: `ConvexBody.map` / `mapCLM` Bridge & Blaschke Compactness Transfer -/

section MapBlaschke

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unification of `PaperLib.ConvexBody.mapCLM` (from quermassintegral theory) with
`ConvexBody.map` (from `TauCeti.Analysis.Convex.Body`). -/
theorem mapCLM_eq_map (L : E →L[ℝ] F) (A : ConvexBody E) :
    PaperLib.ConvexBody.mapCLM L A = A.map L := by
  ext y
  rw [PaperLib.ConvexBody.coe_mapCLM, ConvexBody.coe_map]

private theorem abs_supportFun_sub_le_norm_mul_dist (K₁ K₂ : ConvexBody E)
    (f : StrongDual ℝ E) :
    |K₁.supportFun f - K₂.supportFun f| ≤ ‖f‖ * dist K₁ K₂ := by
  by_cases hf : f = 0
  · subst hf; simp [ConvexBody.supportFun_zero_right]
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set g : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
    have hbdd : BddAbove ((fun h : StrongDual ℝ E ↦ |K₁.supportFun h - K₂.supportFun h|) ''
        Metric.closedBall (0 : StrongDual ℝ E) 1) := by
      refine ⟨sSup ((‖·‖) '' (K₁ : Set E)) + sSup ((‖·‖) '' (K₂ : Set E)), ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      have h1 : |K₁.supportFun h| ≤ sSup ((‖·‖) '' (K₁ : Set E)) := by
        simpa [Real.norm_eq_abs] using K₁.norm_supportFun_closedBall_le ⟨h, hh⟩
      have h2 : |K₂.supportFun h| ≤ sSup ((‖·‖) '' (K₂ : Set E)) := by
        simpa [Real.norm_eq_abs] using K₂.norm_supportFun_closedBall_le ⟨h, hh⟩
      linarith [abs_sub (K₁.supportFun h) (K₂.supportFun h)]
    have hg_le : |K₁.supportFun g - K₂.supportFun g| ≤ dist K₁ K₂ := by
      rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
      exact le_csSup hbdd ⟨g, hg_mem, rfl⟩
    have hscale : K₁.supportFun f - K₂.supportFun f =
        ‖f‖ * (K₁.supportFun g - K₂.supportFun g) := by
      have hf_eq : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']
      conv_lhs => rw [hf_eq]
      rw [ConvexBody.supportFun_smul_of_nonneg K₁ g hf_pos.le,
        ConvexBody.supportFun_smul_of_nonneg K₂ g hf_pos.le, mul_sub]
    rw [hscale, abs_mul, abs_of_nonneg hf_pos.le]
    exact mul_le_mul_of_nonneg_left hg_le hf_pos.le

/-- Quantitative Hausdorff Lipschitz bound for the image of convex bodies under a continuous
linear map: `dist (K₁.map L) (K₂.map L) ≤ ‖L‖ * dist K₁ K₂`. -/
theorem dist_map_le (L : E →L[ℝ] F) (K₁ K₂ : ConvexBody E) :
    dist (K₁.map L) (K₂.map L) ≤ ‖L‖ * dist K₁ K₂ := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  dsimp only
  rw [ConvexBody.supportFun_map, ConvexBody.supportFun_map]
  have hg_norm : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
  have hcomp : ‖g.comp L‖ ≤ ‖L‖ :=
    (ContinuousLinearMap.opNorm_comp_le g L).trans <| by
      simpa using mul_le_mul_of_nonneg_right hg_norm (norm_nonneg L)
  exact (abs_supportFun_sub_le_norm_mul_dist K₁ K₂ (g.comp L)).trans
    (mul_le_mul_of_nonneg_right hcomp dist_nonneg)

/-- `K ↦ K.map L` is `‖L‖₊`-Lipschitz with respect to the Hausdorff metric on convex bodies. -/
theorem lipschitzWith_map (L : E →L[ℝ] F) :
    LipschitzWith ‖L‖₊ (fun K : ConvexBody E ↦ K.map L) :=
  LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ dist_map_le L K₁ K₂

/-- `K ↦ K.map L` is continuous with respect to the Hausdorff metric on convex bodies. -/
theorem continuous_map (L : E →L[ℝ] F) :
    Continuous (fun K : ConvexBody E ↦ K.map L) :=
  (lipschitzWith_map L).continuous

/-- The image under `K ↦ K.map L` of all convex bodies contained in a compact set `C` is
compact in `ConvexBody F`. -/
theorem isCompact_image_map_setOf_subset (L : E →L[ℝ] F) {C : Set E} (hC : IsCompact C) :
    IsCompact ((fun K : ConvexBody E ↦ K.map L) ''
      {K : ConvexBody E | (K : Set E) ⊆ C}) :=
  (ConvexBody.isCompact_setOf_subset hC).image (continuous_map L)

/-- Blaschke selection transfer under continuous linear maps: every uniformly bounded sequence
of convex bodies in a finite-dimensional real normed space has a subsequence converging in
Hausdorff distance simultaneously with its images under `L`. -/
theorem blaschke_selection_map [FiniteDimensional ℝ E] {K : ℕ → ConvexBody E} {R : ℝ}
    (hR : 0 ≤ R) (hbdd : ∀ (n : ℕ) (x : E), x ∈ K n → ‖x‖ ≤ R) (L : E →L[ℝ] F) :
    ∃ (Klim : ConvexBody E) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (K ∘ φ) atTop (nhds Klim) ∧
      Tendsto (fun n ↦ (K (φ n)).map L) atTop (nhds (Klim.map L)) := by
  obtain ⟨Klim, φ, hφ, hlim⟩ := ConvexBody.blaschke_selection hR hbdd
  exact ⟨Klim, φ, hφ, hlim, ((continuous_map L).tendsto Klim).comp hlim⟩

end MapBlaschke

/-! ### Section 2: Polar Body Support-Gauge Duality, `GL(E)` Covariance & Polar Stability -/

section PolarDuality

variable {E : Type*} [NormedAddCommGroup E]

/-- An invertible continuous linear map preserves membership of the origin in the interior of a
convex body. -/
theorem zero_mem_interior_map_continuousLinearEquiv [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (K.map T.toContinuousLinearMap : Set E) := by
  rw [ConvexBody.coe_map]
  change (0 : E) ∈ interior (T.toHomeomorph '' (K : Set E))
  rw [← T.toHomeomorph.image_interior]
  exact ⟨0, hK, map_zero T⟩

/-- `GL(E)` covariance of the polar body: `(T K)° = (T⁻¹)^*(K°)` for every invertible
continuous linear operator `T` on a complete real inner product space. -/
theorem polarBody_map_continuousLinearEquiv [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E ≃L[ℝ] E) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearMap).polarBody
      (zero_mem_interior_map_continuousLinearEquiv T hK) =
      (K.polarBody hK).map
        (ContinuousLinearMap.adjoint T.symm.toContinuousLinearMap) := by
  ext y
  change y ∈ (K.map T.toContinuousLinearMap).polarBody _ ↔
    y ∈ (K.polarBody hK).map (ContinuousLinearMap.adjoint T.symm.toContinuousLinearMap)
  rw [ConvexBody.mem_polarBody, ConvexBody.mem_map]
  have hcomp₁ : (ContinuousLinearMap.adjoint T.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.adjoint T.toContinuousLinearMap) = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hT : T.toContinuousLinearMap.comp T.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E := by ext x; simp
    rw [hT, ContinuousLinearMap.adjoint_id]
  have hcomp₂ : (ContinuousLinearMap.adjoint T.toContinuousLinearMap).comp
      (ContinuousLinearMap.adjoint T.symm.toContinuousLinearMap) = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hT : T.symm.toContinuousLinearMap.comp T.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E := by ext x; simp
    rw [hT, ContinuousLinearMap.adjoint_id]
  constructor
  · intro hy
    refine ⟨ContinuousLinearMap.adjoint T.toContinuousLinearMap y, ?_,
      congrArg (fun f : E →L[ℝ] E ↦ f y) hcomp₁⟩
    rw [ConvexBody.mem_polarBody]
    intro x hx
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hy (T x) (ConvexBody.mem_map.mpr ⟨x, hx, rfl⟩)
  · rintro ⟨w, hw, rfl⟩ z hz
    obtain ⟨x, hx, rfl⟩ := ConvexBody.mem_map.mp hz
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hw_eq : ContinuousLinearMap.adjoint T.toContinuousLinearMap
        (ContinuousLinearMap.adjoint T.symm.toContinuousLinearMap w) = w :=
      congrArg (fun f : E →L[ℝ] E ↦ f w) hcomp₂
    rw [hw_eq]
    exact (ConvexBody.mem_polarBody.mp hw) x hx

/-- Positive scaling preserves membership of the origin in the interior of a convex body. -/
theorem zero_mem_interior_smul_of_pos [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c)
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior ((c • K : ConvexBody E) : Set E) := by
  rw [ConvexBody.coe_smul, interior_smul₀ hc.ne']
  exact ⟨0, hK, smul_zero c⟩

/-- Positive scaling covariance of the polar body: `(c • K)° = c⁻¹ • K°` for `c > 0`. -/
theorem polarBody_smul_of_pos [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c)
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (c • K).polarBody (zero_mem_interior_smul_of_pos hc hK) =
      c⁻¹ • (K.polarBody hK) := by
  ext y
  rw [ConvexBody.coe_polarBody, ConvexBody.coe_smul, ConvexBody.coe_smul,
    ConvexBody.coe_polarBody, InnerProductSpace.oneSidedPolar_smul hc]

/-- Transformation of the Minkowski gauge under an invertible continuous linear map:
`gauge (T K) y = gauge K (T⁻¹ y)`. -/
theorem gauge_map_continuousLinearEquiv [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (K : ConvexBody E) (y : E) :
    gauge ((K.map T.toContinuousLinearMap : ConvexBody E) : Set E) y =
      gauge (K : Set E) (T.symm y) := by
  simp only [gauge, ConvexBody.coe_map]
  congr 1; ext r
  constructor
  · rintro ⟨hr, _, ⟨x, hx, rfl⟩, hrz⟩
    exact ⟨hr, x, hx, by simpa [map_smul] using congrArg T.symm hrz⟩
  · rintro ⟨hr, x, hx, hrx⟩
    exact ⟨hr, T x, ⟨x, hx, rfl⟩, by simpa [map_smul] using congrArg T hrx⟩

/-- Membership in a convex body with `0 ∈ interior K` is characterized by the unit sublevel
set of its Minkowski gauge: `x ∈ K ↔ gauge K x ≤ 1`. -/
theorem mem_iff_gauge_le_one [InnerProductSpace ℝ E]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {x : E} :
    x ∈ K ↔ gauge (K : Set E) x ≤ 1 := by
  rw [ConvexBody.gauge_eq_innerSupportFun_polarBody K hK, ConvexBody.innerSupportFun_le_iff]
  constructor
  · intro hx y hy
    rw [real_inner_comm]
    exact (ConvexBody.mem_polarBody.mp hy) x hx
  · intro h
    have hx_pol : x ∈ InnerProductSpace.oneSidedPolar (K.polarBody hK : Set E) :=
      InnerProductSpace.mem_oneSidedPolar.mpr h
    rwa [ConvexBody.oneSidedPolar_polarBody K hK] at hx_pol

/-- Membership in the polar body `K°` is characterized by `K.innerSupportFun y ≤ 1`. -/
theorem mem_polarBody_iff_innerSupportFun_le_one [InnerProductSpace ℝ E]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {y : E} :
    y ∈ K.polarBody hK ↔ K.innerSupportFun y ≤ 1 := by
  rw [ConvexBody.mem_polarBody, ConvexBody.innerSupportFun_le_iff]

/-- **Polar body support-gauge duality**: for any convex body `K` in a real inner product space
with `0 ∈ interior K`, the support function of `K°` equals the Minkowski gauge of `K`, the
Minkowski gauge of `K°` equals the support function of `K`, polarity is involutive `(K°)° = K`,
and both `K` and `K°` are the unit sublevel sets of their respective dual functionals. -/
theorem polarBody_support_gauge_duality [InnerProductSpace ℝ E]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (∀ x : E, (K.polarBody hK).innerSupportFun x = gauge (K : Set E) x) ∧
    (∀ x : E, gauge (K.polarBody hK : Set E) x = K.innerSupportFun x) ∧
    ((K.polarBody hK).polarBody (K.zero_mem_interior_polarBody hK) = K) ∧
    (∀ x : E, x ∈ K ↔ gauge (K : Set E) x ≤ 1) ∧
    (∀ y : E, y ∈ K.polarBody hK ↔ K.innerSupportFun y ≤ 1) :=
  ⟨fun x ↦ (ConvexBody.gauge_eq_innerSupportFun_polarBody K hK x).symm,
    fun x ↦ ConvexBody.gauge_polarBody_eq_innerSupportFun K hK x,
    ConvexBody.polarBody_polarBody K hK,
    fun _ ↦ mem_iff_gauge_le_one hK,
    fun _ ↦ mem_polarBody_iff_innerSupportFun_le_one hK⟩

private theorem innerSupportFun_polarBody_sub_le_div_sq [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    (hrK : ConvexBody.closedBall (0 : E) _ hr.le ≤ K)
    (u : E) (hu : ‖u‖ ≤ 1) :
    (K.polarBody hK).innerSupportFun u - (L.polarBody hL).innerSupportFun u ≤
      dist K L / r ^ 2 := by
  obtain ⟨y, hy_mem, hy_eq⟩ := (K.polarBody hK).exists_mem_inner_eq_innerSupportFun u
  have hK_pol_le : K.polarBody hK ≤ ConvexBody.closedBall (0 : E) _ (inv_nonneg.mpr hr.le) := by
    rw [← ConvexBody.polarBody_closedBall hr]
    exact (ConvexBody.polarBody_le_polarBody_iff hK (ConvexBody.zero_mem_interior_closedBall hr)).2
      hrK
  have hy_norm : ‖y‖ ≤ r⁻¹ := by
    simpa [ConvexBody.mem_closedBall, dist_zero_right] using hK_pol_le hy_mem
  have hy_K : K.innerSupportFun y ≤ 1 := (mem_polarBody_iff_innerSupportFun_le_one hK).mp hy_mem
  have hdiff : |L.innerSupportFun y - K.innerSupportFun y| ≤ ‖y‖ * dist K L := by
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual L y,
      ConvexBody.innerSupportFun_eq_supportFun_toDual K y, dist_comm]
    simpa [(InnerProductSpace.toDual ℝ E).norm_map y] using
      abs_supportFun_sub_le_norm_mul_dist L K (InnerProductSpace.toDual ℝ E y)
  have hL_le : L.innerSupportFun y ≤ (r + dist K L) / r := by
    have h1 : L.innerSupportFun y - K.innerSupportFun y ≤ r⁻¹ * dist K L :=
      ((le_abs_self _).trans hdiff).trans (mul_le_mul_of_nonneg_right hy_norm dist_nonneg)
    have h2 : (r + dist K L) / r = 1 + r⁻¹ * dist K L := by field_simp [hr.ne']
    linarith
  set t : ℝ := r / (r + dist K L)
  have hrd_pos : 0 < r + dist K L := by linarith [dist_nonneg (x := K) (y := L)]
  have ht_pos : 0 < t := div_pos hr hrd_pos
  have hty_mem : t • y ∈ L.polarBody hL := by
    rw [mem_polarBody_iff_innerSupportFun_le_one hL,
      ConvexBody.innerSupportFun_smul_of_nonneg L y ht_pos.le]
    calc t * L.innerSupportFun y ≤ t * ((r + dist K L) / r) :=
          mul_le_mul_of_nonneg_left hL_le ht_pos.le
      _ = 1 := by dsimp [t]; field_simp [hr.ne', hrd_pos.ne']
  have hL_ge : t * ⟪y, u⟫_ℝ ≤ (L.polarBody hL).innerSupportFun u := by
    simpa [real_inner_smul_left] using
      ConvexBody.inner_le_innerSupportFun (K := L.polarBody hL) u hty_mem
  have h_inner_le : ⟪y, u⟫_ℝ ≤ r⁻¹ :=
    (real_inner_le_norm y u).trans <| by
      simpa using mul_le_mul hy_norm hu (norm_nonneg u) (inv_nonneg.mpr hr.le)
  have h1mt : 1 - t = dist K L / (r + dist K L) := by
    dsimp [t]; field_simp [hrd_pos.ne']; ring
  have h1mt_le : 1 - t ≤ dist K L / r := by
    rw [h1mt]
    exact div_le_div_of_nonneg_left dist_nonneg hr (by linarith [dist_nonneg (x := K) (y := L)])
  calc (K.polarBody hK).innerSupportFun u - (L.polarBody hL).innerSupportFun u
      ≤ (1 - t) * ⟪y, u⟫_ℝ := by linarith [hy_eq]
    _ ≤ (1 - t) * r⁻¹ := mul_le_mul_of_nonneg_left h_inner_le
        (by rw [h1mt]; exact div_nonneg dist_nonneg hrd_pos.le)
    _ ≤ (dist K L / r) * r⁻¹ := mul_le_mul_of_nonneg_right h1mt_le (inv_nonneg.mpr hr.le)
    _ = dist K L / r ^ 2 := by field_simp [hr.ne']

/-- Quantitative Lipschitz stability of the polar body map: if both `K` and `L` contain the
closed ball of radius `r > 0` centered at the origin, then
`dist (K°) (L°) ≤ dist K L / r ^ 2`. -/
theorem dist_polarBody_le_div_sq [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 < r) {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    (hrK : ConvexBody.closedBall (0 : E) _ hr.le ≤ K)
    (hrL : ConvexBody.closedBall (0 : E) _ hr.le ≤ L) :
    dist (K.polarBody hK) (L.polarBody hL) ≤ dist K L / r ^ 2 := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  set u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hu : ‖u‖ ≤ 1 := by
    simpa [u, Metric.mem_closedBall, dist_zero_right] using hf
  have hfu : InnerProductSpace.toDual ℝ E u = f :=
    (InnerProductSpace.toDual ℝ E).apply_symm_apply f
  rw [← hfu, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, abs_sub_le_iff]
  refine ⟨innerSupportFun_polarBody_sub_le_div_sq hr hK hL hrK u hu, ?_⟩
  rw [dist_comm]
  exact innerSupportFun_polarBody_sub_le_div_sq hr hL hK hrL u hu

/-- Simultaneous Blaschke selection for a uniformly pinched sequence of convex bodies and their
polar bodies: if `closedBall 0 r ⊆ K n ⊆ closedBall 0 R` for all `n`, then a subsequence
converges in Hausdorff distance to a limit `Klim` with `0 ∈ interior Klim` while its polar
bodies converge to `Klim°`. -/
theorem blaschke_selection_polarBody [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ℕ → ConvexBody E} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hball : ∀ n, ConvexBody.closedBall (0 : E) _ hr.le ≤ K n)
    (hbdd : ∀ (n : ℕ) (x : E), x ∈ K n → ‖x‖ ≤ R) :
    ∃ (Klim : ConvexBody E) (hKlim : (0 : E) ∈ interior (Klim : Set E)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (K ∘ φ) atTop (nhds Klim) ∧
      Tendsto (fun n ↦ (K (φ n)).polarBody
        (interior_mono (hball (φ n)) (ConvexBody.zero_mem_interior_closedBall hr)))
        atTop (nhds (Klim.polarBody hKlim)) := by
  obtain ⟨Klim, φ, hφ, hlim⟩ := ConvexBody.blaschke_selection hR hbdd
  have hball_lim : ConvexBody.closedBall (0 : E) _ hr.le ≤ Klim := by
    rw [ConvexBody.le_iff_forall_supportFun_le]
    intro f
    have hsup_tendsto :
        Tendsto (fun n ↦ (K (φ n)).supportFun f) atTop (nhds (Klim.supportFun f)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n ↦ ‖f‖ * dist (K (φ n)) Klim)
        (fun _ ↦ dist_nonneg)
        (fun n ↦ by
          rw [Real.dist_eq]
          exact abs_supportFun_sub_le_norm_mul_dist (K (φ n)) Klim f) ?_
      simpa using (tendsto_iff_dist_tendsto_zero.mp hlim).const_mul ‖f‖
    exact ge_of_tendsto hsup_tendsto (Eventually.of_forall fun n ↦
      (ConvexBody.le_iff_forall_supportFun_le.mp (hball (φ n))) f)
  have hKlim : (0 : E) ∈ interior (Klim : Set E) :=
    interior_mono hball_lim (ConvexBody.zero_mem_interior_closedBall hr)
  refine ⟨Klim, hKlim, φ, hφ, hlim, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (g := fun n ↦ dist (K (φ n)) Klim / r ^ 2)
    (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_polarBody_le_div_sq hr
      (interior_mono (hball (φ n)) (ConvexBody.zero_mem_interior_closedBall hr))
      hKlim (hball (φ n)) hball_lim)
    (by simpa using (tendsto_iff_dist_tendsto_zero.mp hlim).div_const (r ^ 2))

end PolarDuality

/-! ### Section 3: Affine Quermassintegrals, `SL(n)` / `GL(n)` Invariance & Mixed Scaling -/

section AffineQuermass

/-- Lutwak's `k`-th affine quermassintegral of a convex body `A` in `ℝ^n`:
$$\Phi_k(A) = \frac{\omega_n}{\omega_k}
  \left(\int_{\mathrm{Gr}_{n,k}} \lambda_k(P(A))^{-n}\,d\nu_{n,k}(P)\right)^{-1/n}.$$ -/
noncomputable def affineQuermass {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume k) *
    (∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
      ∂(MeasureTheory.grassmannianMeasure n k hk)) ^ (-(1 / (n : ℝ)))

/-- Definitional unfolding of `affineQuermass`. -/
theorem affineQuermass_def {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    affineQuermass k hk A =
      (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume k) *
        (∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
          ∂(MeasureTheory.grassmannianMeasure n k hk)) ^ (-(1 / (n : ℝ))) := (rfl)

/-- Nonnegativity of `affineQuermass`. -/
theorem affineQuermass_nonneg {n k : ℕ} (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ affineQuermass k hk A := by
  rw [affineQuermass_def]
  have hint_nn : 0 ≤ ∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
      ∂(MeasureTheory.grassmannianMeasure n k hk) :=
    MeasureTheory.integral_nonneg fun P ↦
      Real.rpow_nonneg (PaperLib.ConvexBody.projVolumeReal_nonneg k P.1 A) (-(n : ℝ))
  exact mul_nonneg
    (div_nonneg (EuclideanSpace.unitBallVolume_pos n).le
      (EuclideanSpace.unitBallVolume_pos k).le)
    (Real.rpow_nonneg hint_nn (-(1 / (n : ℝ))))

private theorem integral_projVolumeReal_rpow_neg_pos {n k : ℕ} (hk : k ≤ n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < ∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
      ∂(MeasureTheory.grassmannianMeasure n k hk) := by
  obtain ⟨R, hR_sub⟩ := A.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hA_sub : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 M :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  set B : ℝ := EuclideanSpace.unitBallVolume k * M ^ k
  have hB_pos : 0 < B := mul_pos (EuclideanSpace.unitBallVolume_pos k) (pow_pos hM_pos k)
  have hle : ∀ P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
      B ^ (-(n : ℝ)) ≤ (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ)) := fun P ↦
    Real.rpow_le_rpow_of_nonpos (PaperLib.ConvexBody.projVolumeReal_pos_of_volume_pos P hA)
      (PaperLib.ConvexBody.projVolumeReal_le_of_subset_closedBall P A hM_pos.le hA_sub)
      (neg_nonpos.mpr (Nat.cast_nonneg n))
  have hmono : ∫ _, B ^ (-(n : ℝ)) ∂(MeasureTheory.grassmannianMeasure n k hk) ≤
      ∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
        ∂(MeasureTheory.grassmannianMeasure n k hk) :=
    MeasureTheory.integral_mono (integrable_const _)
      (ConvexBody.integrable_projVolumeReal_rpow_neg hk hA) hle
  have hconst_val :
      ∫ _, B ^ (-(n : ℝ)) ∂(MeasureTheory.grassmannianMeasure n k hk) = B ^ (-(n : ℝ)) := by simp
  rw [hconst_val] at hmono
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hB_pos _) hmono

/-- Strict positivity of `affineQuermass` for every convex body of strictly positive volume. -/
theorem affineQuermass_pos_of_volume_pos {n k : ℕ} (hk : k ≤ n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < affineQuermass k hk A := by
  rw [affineQuermass_def]
  exact mul_pos
    (div_pos (EuclideanSpace.unitBallVolume_pos n) (EuclideanSpace.unitBallVolume_pos k))
    (Real.rpow_pos_of_pos (integral_projVolumeReal_rpow_neg_pos hk hA) _)

/-- Translation invariance of `affineQuermass`. -/
theorem affineQuermass_translate {n k : ℕ} (hk : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    affineQuermass k hk (ConvexBody.singleton z + A) = affineQuermass k hk A := by
  simp_rw [affineQuermass_def, PaperLib.ConvexBody.projVolumeReal_translate]

/-- Grinberg's `SL(n)` invariance of Lutwak's affine quermassintegral: if `|det T| = 1`, then
`affineQuermass k hk (A.map T) = affineQuermass k hk A`. -/
theorem affineQuermass_map_of_abs_det_eq_one {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    affineQuermass k hk (A.map T.toContinuousLinearMap) = affineQuermass k hk A := by
  rw [affineQuermass_def, affineQuermass_def, ← mapCLM_eq_map,
    ConvexBody.integral_projVolumeReal_rpow_neg_mapCLM hk T hdet A]

private theorem projVolumeReal_smul_of_pos {n k : ℕ}
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {c : ℝ} (hc : 0 < c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    PaperLib.ConvexBody.projVolumeReal k P.1 (c • A) =
      c ^ k * PaperLib.ConvexBody.projVolumeReal k P.1 A := by
  cases k with
  | zero =>
    have hP0 : P.1 = 0 := by
      have hmem : P.1 ∈ ({0} : Set _) := by
        simpa [MeasureTheory.projectionGrassmannian_zero] using P.2
      exact Set.mem_singleton_iff.mp hmem
    simp only [pow_zero, one_mul, PaperLib.ConvexBody.projVolumeReal_def, hP0]
    have h0_img : ∀ B : ConvexBody (EuclideanSpace ℝ (Fin n)),
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ''
          (B : Set (EuclideanSpace ℝ (Fin n)))) = {0} := fun B ↦ by
      ext y
      simp only [Set.mem_image, zero_apply, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨B.nonempty.some, B.nonempty.some_mem, hy.symm⟩⟩
    rw [h0_img (c • A), h0_img A]
  | succ m =>
    exact PaperLib.ConvexBody.projVolumeReal_smul_of_nonneg (Nat.succ_pos m) P hc.le A

/-- Positive homogeneity of `affineQuermass`: for `1 ≤ n` and `c > 0`,
`affineQuermass k hk (c • A) = c ^ k * affineQuermass k hk A`. -/
theorem affineQuermass_smul_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {c : ℝ} (hc : 0 < c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    affineQuermass k hk (c • A) = c ^ k * affineQuermass k hk A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hck_nonneg : 0 ≤ c ^ k := pow_nonneg hc.le k
  rw [affineQuermass_def, affineQuermass_def]
  have hfun : (fun P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
        (PaperLib.ConvexBody.projVolumeReal k P.1 (c • A)) ^ (-(n : ℝ))) =
      fun P ↦ (c ^ k) ^ (-(n : ℝ)) *
        (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ)) := by
    ext P
    rw [projVolumeReal_smul_of_pos P hc A,
      Real.mul_rpow hck_nonneg (PaperLib.ConvexBody.projVolumeReal_nonneg k P.1 A)]
  rw [hfun, MeasureTheory.integral_const_mul]
  have hint_nonneg : 0 ≤ ∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
      ∂(MeasureTheory.grassmannianMeasure n k hk) :=
    MeasureTheory.integral_nonneg fun P ↦
      Real.rpow_nonneg (PaperLib.ConvexBody.projVolumeReal_nonneg k P.1 A) _
  rw [Real.mul_rpow (Real.rpow_nonneg hck_nonneg _) hint_nonneg,
    ← Real.rpow_mul hck_nonneg]
  have hexp : (-(n : ℝ)) * (-(1 / (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
  rw [hexp, Real.rpow_one]
  ring

/-- Full `GL(n)` covariance of Lutwak's affine quermassintegral: for `1 ≤ n` and every
invertible linear map `T` on `ℝ^n`,
`affineQuermass k hk (A.map T) = |det T| ^ (k / n) * affineQuermass k hk A`. -/
theorem affineQuermass_map_gl {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    affineQuermass k hk (A.map T.toContinuousLinearMap) =
      |LinearMap.det T.toLinearMap| ^ ((k : ℝ) / (n : ℝ)) * affineQuermass k hk A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 :=
    (LinearMap.isUnit_det T.toLinearMap
      ⟨⟨T.toLinearMap, T.symm.toLinearMap, by ext x; simp, by ext x; simp⟩, rfl⟩).ne_zero
  set d : ℝ := |LinearMap.det T.toLinearMap|
  have hd_pos : 0 < d := abs_pos.mpr hdet_ne
  set c : ℝ := d ^ (1 / (n : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hd_pos _
  set S : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ c⁻¹ • T x
          invFun := fun y ↦ c • T.symm y
          map_add' := fun x y ↦ by rw [map_add, smul_add]
          map_smul' := fun r x ↦ by
            simp only [map_smul, RingHom.id_apply]
            exact smul_comm c⁻¹ r (T x)
          left_inv := fun x ↦ by
            dsimp only
            rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
              mul_inv_cancel₀ hc_pos.ne', one_smul]
          right_inv := fun y ↦ by
            dsimp only
            rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
              inv_mul_cancel₀ hc_pos.ne', one_smul] }
      continuous_toFun := T.continuous.const_smul c⁻¹
      continuous_invFun := T.symm.continuous.const_smul c }
  have hS_lin : S.toLinearMap = c⁻¹ • T.toLinearMap := by ext x; rfl
  have hS_det : |LinearMap.det S.toLinearMap| = 1 := by
    rw [hS_lin, LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, abs_pow,
      abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    have hc_pow : c ^ n = d := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    rw [inv_pow, hc_pow, inv_mul_cancel₀ hd_pos.ne']
  have hmap_eq : A.map T.toContinuousLinearMap = c • A.map S.toContinuousLinearMap := by
    ext y
    rw [ConvexBody.coe_map, ConvexBody.coe_smul, ConvexBody.coe_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨S x, ⟨x, hx, rfl⟩, ?_⟩
      change c • (c⁻¹ • T x) = T x
      rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change T x = c • (c⁻¹ • T x)
      rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  rw [hmap_eq, affineQuermass_smul_of_pos hn hk hc_pos,
    affineQuermass_map_of_abs_det_eq_one hk S hS_det A]
  congr 1
  dsimp [c]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div_mul_eq_div]

/-- **Affine quermassintegral `SL(n)`/`GL(n)` invariance and homogeneity**: combines
volume-preserving affine invariance, full `GL(n)` determinant homogeneity `|det T|^(k/n)`,
positive dilation homogeneity `c^k`, and translation invariance for Lutwak's affine
quermassintegrals. -/
theorem affineQuermass_sl_invariance_homogeneity {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (|LinearMap.det T.toLinearMap| = 1 →
      affineQuermass k hk (A.map T.toContinuousLinearMap) = affineQuermass k hk A) ∧
    (affineQuermass k hk (A.map T.toContinuousLinearMap) =
      |LinearMap.det T.toLinearMap| ^ ((k : ℝ) / (n : ℝ)) * affineQuermass k hk A) ∧
    (affineQuermass k hk (c • A) = c ^ k * affineQuermass k hk A) ∧
    (affineQuermass k hk (ConvexBody.singleton z + A) = affineQuermass k hk A) :=
  ⟨fun hdet ↦ affineQuermass_map_of_abs_det_eq_one hk T hdet A,
    affineQuermass_map_gl hn hk T A,
    affineQuermass_smul_of_pos hn hk hc A,
    affineQuermass_translate hk z A⟩

private theorem convexOn_rpow_neg_nat_Ici (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ici c) (fun t : ℝ ↦ t ^ (-(n : ℝ))) := by
  have hdiff : ∀ x ∈ interior (Set.Ici c),
      HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ))) (-(n : ℝ) * x ^ (-(n : ℝ) - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc (interior_subset hx)).ne')
  refine MonotoneOn.convexOn_of_deriv (convex_Ici c) ?_ ?_ ?_
  · intro x hx
    exact (Real.continuousAt_rpow_const x (-(n : ℝ))
      (Or.inl (lt_of_lt_of_le hc hx).ne')).continuousWithinAt
  · intro x hx
    exact (hdiff x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hdiff x hx).deriv, (hdiff y hy).deriv]
    exact mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc (interior_subset hx)) hxy
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (neg_nonpos.mpr (Nat.cast_nonneg n))

/-- **Lutwak's Jensen inequality**: the `k`-th affine quermassintegral is bounded above by the
classical `k`-th quermassintegral
`affineQuermass k hk A ≤ PaperLib.ConvexBody.quermassintegral k hk A`
for every positive-volume convex body `A` in `ℝ^n` (`1 ≤ n`). -/
theorem affineQuermass_le_quermassintegral {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    affineQuermass k hk A ≤ PaperLib.ConvexBody.quermassintegral k hk A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c, hc_pos, hc_le⟩ :=
    PaperLib.ConvexBody.exists_pos_le_projVolumeReal_of_volume_pos (k := k) hA
  set μ := MeasureTheory.grassmannianMeasure n k hk
  set f := fun P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
    PaperLib.ConvexBody.projVolumeReal k P.1 A
  set g : ℝ → ℝ := fun t ↦ t ^ (-(n : ℝ))
  have hg_cont : ContinuousOn g (Set.Ici c) := fun x hx ↦
    (Real.continuousAt_rpow_const x (-(n : ℝ))
      (Or.inl (lt_of_lt_of_le hc_pos hx).ne')).continuousWithinAt
  have hf_int : Integrable f μ := PaperLib.ConvexBody.integrable_projVolumeReal hk A
  have hjensen : g (∫ P, f P ∂μ) ≤ ∫ P, g (f P) ∂μ :=
    (convexOn_rpow_neg_nat_Ici n hc_pos).map_integral_le hg_cont isClosed_Ici
      (Eventually.of_forall fun P ↦ hc_le P) hf_int
      (ConvexBody.integrable_projVolumeReal_rpow_neg hk hA)
  have hint_f_pos : 0 < ∫ P, f P ∂μ := by
    have hle : ∫ _, c ∂μ ≤ ∫ P, f P ∂μ :=
      MeasureTheory.integral_mono (integrable_const c) hf_int hc_le
    have hconst : ∫ _, c ∂μ = c := by simp [μ]
    linarith
  have hpow_le : (∫ P, g (f P) ∂μ) ^ (-(1 / (n : ℝ))) ≤ (g (∫ P, f P ∂μ)) ^ (-(1 / (n : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hint_f_pos _) hjensen
      (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
  have hpow_eq : (g (∫ P, f P ∂μ)) ^ (-(1 / (n : ℝ))) = ∫ P, f P ∂μ := by
    dsimp [g]
    rw [← Real.rpow_mul hint_f_pos.le]
    have hexp : (-(n : ℝ)) * (-(1 / (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [affineQuermass_def, PaperLib.ConvexBody.quermassintegral_def]
  exact mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq)
    (div_nonneg (EuclideanSpace.unitBallVolume_pos n).le
      (EuclideanSpace.unitBallVolume_pos k).le)

/-- Exact evaluation of `affineQuermass` on a Euclidean closed ball of radius `r > 0`:
`affineQuermass k hk (closedBall 0 r) = unitBallVolume n * r ^ k`. -/
theorem affineQuermass_closedBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {r : ℝ} (hr : 0 < r) :
    affineQuermass k hk (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr.le) =
      EuclideanSpace.unitBallVolume n * r ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hval_pos : 0 < EuclideanSpace.unitBallVolume k * r ^ k :=
    mul_pos (EuclideanSpace.unitBallVolume_pos k) (pow_pos hr k)
  rw [affineQuermass_def]
  simp_rw [PaperLib.ConvexBody.projVolumeReal_closedBall _ hr.le]
  have huniv : (MeasureTheory.grassmannianMeasure n k hk).real Set.univ = 1 := by
    simp [Measure.real]
  rw [MeasureTheory.integral_const, huniv, one_smul, ← Real.rpow_mul hval_pos.le]
  have hexp : (-(n : ℝ)) * (-(1 / (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
  rw [hexp, Real.rpow_one]
  have hwk_ne : EuclideanSpace.unitBallVolume k ≠ 0 := (EuclideanSpace.unitBallVolume_pos k).ne'
  field_simp [hwk_ne]

/-- At the top index `k = n`, the affine quermassintegral equals the Lebesgue volume for every
positive-volume convex body in `ℝ^n` (`1 ≤ n`). -/
theorem affineQuermass_top {n : ℕ} (hn : 1 ≤ n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    affineQuermass n le_rfl A = volume.real (A : Set (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [affineQuermass_def]
  simp_rw [PaperLib.ConvexBody.projVolumeReal_top]
  have huniv : (MeasureTheory.grassmannianMeasure n n le_rfl).real Set.univ = 1 := by
    simp [Measure.real]
  rw [MeasureTheory.integral_const, huniv, one_smul, ← Real.rpow_mul hA.le]
  have hexp : (-(n : ℝ)) * (-(1 / (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
  rw [hexp, Real.rpow_one, div_self (EuclideanSpace.unitBallVolume_pos n).ne', one_mul]

/-- Monotonicity of `affineQuermass` with respect to inclusion on positive-volume convex
bodies. -/
theorem affineQuermass_mono {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {A B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hAB : A ≤ B)
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    affineQuermass k hk A ≤ affineQuermass k hk B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB : 0 < volume.real (B : Set (EuclideanSpace ℝ (Fin n))) :=
    lt_of_lt_of_le hA (MeasureTheory.measureReal_mono hAB B.isCompact.measure_lt_top.ne)
  have hint_le : ∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 B) ^ (-(n : ℝ))
        ∂(MeasureTheory.grassmannianMeasure n k hk) ≤
      ∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 A) ^ (-(n : ℝ))
        ∂(MeasureTheory.grassmannianMeasure n k hk) :=
    MeasureTheory.integral_mono
      (ConvexBody.integrable_projVolumeReal_rpow_neg hk hB)
      (ConvexBody.integrable_projVolumeReal_rpow_neg hk hA) fun P ↦
        Real.rpow_le_rpow_of_nonpos (PaperLib.ConvexBody.projVolumeReal_pos_of_volume_pos P hA)
          (PaperLib.ConvexBody.projVolumeReal_mono P hAB) (neg_nonpos.mpr (Nat.cast_nonneg n))
  rw [affineQuermass_def, affineQuermass_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (integral_projVolumeReal_rpow_neg_pos hk hB) hint_le
      (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le)))
    (div_nonneg (EuclideanSpace.unitBallVolume_pos n).le
      (EuclideanSpace.unitBallVolume_pos k).le)

/-- Equivalence between the Milman--Yehudayoff projection-average lower bound and the affine
isoperimetric lower bound `ω_n^(1 - k/n) * vol(K)^(k/n) ≤ affineQuermass k hk K`. -/
theorem milmanYehudayoffBound_iff_affineQuermass {n k : ℕ} (hk : k ≤ n) :
    (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) →
      (EuclideanSpace.unitBallVolume k /
        EuclideanSpace.unitBallVolume n ^ ((k : ℝ) / (n : ℝ))) *
          volume.real (K : Set (EuclideanSpace ℝ (Fin n))) ^ ((k : ℝ) / (n : ℝ)) ≤
        (∫ P, (PaperLib.ConvexBody.projVolumeReal k P.1 K) ^ (-(n : ℝ))
          ∂(grassmannianMeasure n k hk)) ^ (-(1 / (n : ℝ)))) ↔
      ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) →
        EuclideanSpace.unitBallVolume n ^ (1 - (k : ℝ) / (n : ℝ)) *
          volume.real (K : Set (EuclideanSpace ℝ (Fin n))) ^ ((k : ℝ) / (n : ℝ)) ≤
            affineQuermass k hk K := by
  have hwn_pos : 0 < EuclideanSpace.unitBallVolume n := EuclideanSpace.unitBallVolume_pos n
  have hwk_pos : 0 < EuclideanSpace.unitBallVolume k := EuclideanSpace.unitBallVolume_pos k
  have hratio_pos : 0 < EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume k :=
    div_pos hwn_pos hwk_pos
  have hlhs_eq :
      (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume k) *
        (EuclideanSpace.unitBallVolume k /
          EuclideanSpace.unitBallVolume n ^ ((k : ℝ) / (n : ℝ))) =
        EuclideanSpace.unitBallVolume n ^ (1 - (k : ℝ) / (n : ℝ)) := by
    rw [Real.rpow_sub hwn_pos, Real.rpow_one]
    have hwk_ne : EuclideanSpace.unitBallVolume k ≠ 0 := hwk_pos.ne'
    have hpow_ne : EuclideanSpace.unitBallVolume n ^ ((k : ℝ) / (n : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hwn_pos _).ne'
    field_simp [hwk_ne, hpow_ne]
  constructor
  · intro h K hK
    have hmul := mul_le_mul_of_nonneg_left (h K hK) hratio_pos.le
    rw [← mul_assoc, hlhs_eq] at hmul
    simpa only [affineQuermass_def] using hmul
  · intro h K hK
    have h' := h K hK
    rw [affineQuermass_def, ← hlhs_eq, mul_assoc] at h'
    exact le_of_mul_le_mul_left h' hratio_pos

private theorem vadd_eq_singleton_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (K : ConvexBody V) :
    x +ᵥ K = ConvexBody.singleton x + K := by
  ext y
  rw [ConvexBody.coe_vadd, ConvexBody.coe_add, ConvexBody.coe_singleton,
    Set.mem_vadd_set, Set.mem_add]
  simp [vadd_eq_add]

/-- Bridge unifying `ConvexBody.quermassintegralMixed` with `TauCeti`'s `ConvexBody.map`,
positive scaling, translation (`x +ᵥ K = singleton x + K`), and orthogonal isometries. -/
theorem quermassintegralMixed_scaling_isometry_bridge {n k : ℕ} (hk : k ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody.quermassintegralMixed k
      (c • (ConvexBody.singleton x + K.map U.toLinearIsometry.toContinuousLinearMap)) =
      c ^ (n - k) * ConvexBody.quermassintegralMixed k K := by
  rw [← vadd_eq_singleton_add, ConvexBody.quermassintegralMixed_smul hk hc,
    ConvexBody.quermassintegralMixed_vadd,
    ConvexBody.quermassintegralMixed_linearIsometryEquiv]

private theorem mixedQuermassintegral_smul_left {n k : ℕ} (hk : k < n)
    {c : ℝ} (hc : 0 ≤ c) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody.mixedQuermassintegral k (c • K) L =
      c ^ (n - 1 - k) * ConvexBody.mixedQuermassintegral k K L := by
  rw [ConvexBody.mixedQuermassintegral_def, ConvexBody.mixedQuermassintegral_def]
  set w : Fin n → ℝ := fun r ↦ if r.1 + k + 1 < n then c else 1
  have hw_nn : ∀ r : Fin n, 0 ≤ w r := fun r ↦ by dsimp [w]; split_ifs <;> linarith
  have hfun : (fun r : Fin n ↦
        if r.1 + k + 1 < n then c • K
        else if r.1 + k + 1 = n then L else ConvexBody.unitBall n) =
      fun r : Fin n ↦ w r • (if r.1 + k + 1 < n then K
        else if r.1 + k + 1 = n then L else ConvexBody.unitBall n) := by
    ext r; dsimp [w]; split_ifs <;> simp
  rw [hfun, ConvexBody.mixedVolume_smul _ hw_nn]
  congr 1
  have hcard : (Finset.univ.filter (fun r : Fin n ↦ r.1 + k + 1 < n)).card = n - 1 - k := by
    have hbij : (Finset.univ.filter (fun r : Fin n ↦ r.1 + k + 1 < n)).card =
        (Finset.range (n - 1 - k)).card := by
      refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro r hr
        rw [Finset.mem_range]
        have := (Finset.mem_filter.mp hr).2
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
    rw [hbij, Finset.card_range]
  dsimp [w]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]

/-- Bridge unifying `ConvexBody.mixedQuermassintegral` with `TauCeti`'s `ConvexBody.map`,
independent nonnegative scalings `a • K` and `b • L`, translations, and orthogonal
isometries. -/
theorem mixedQuermassintegral_scaling_isometry_bridge {n k : ℕ} (hk : k < n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody.mixedQuermassintegral k
      (a • (ConvexBody.singleton x + K.map U.toLinearIsometry.toContinuousLinearMap))
      (b • (ConvexBody.singleton y + L.map U.toLinearIsometry.toContinuousLinearMap)) =
      a ^ (n - 1 - k) * b * ConvexBody.mixedQuermassintegral k K L := by
  rw [← vadd_eq_singleton_add, ← vadd_eq_singleton_add,
    mixedQuermassintegral_smul_left hk ha,
    ConvexBody.mixedQuermassintegral_smul_right hk hb,
    ConvexBody.mixedQuermassintegral_vadd,
    ConvexBody.mixedQuermassintegral_linearIsometryEquiv]
  ring

end AffineQuermass

/-! ### Section 4: Alexandrov Second-Order Differentiability for Support & Gauge Functions -/

section AlexandrovTransfer

variable {E : Type*} [NormedAddCommGroup E]

private theorem convexOn_innerSupportFun_aux [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ConvexBody E) :
    ConvexOn ℝ Set.univ K.innerSupportFun := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_eq_supportFun_toDual, map_add, map_smul, map_smul]
  exact K.convexOn_supportFun.2 trivial trivial ha hb hab

/-- Convexity of the Minkowski gauge of any convex body containing the origin in its
interior. -/
theorem convexOn_gauge [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    ConvexOn ℝ Set.univ (gauge (K : Set E)) := by
  rw [funext (ConvexBody.gauge_eq_innerSupportFun_polarBody K hK)]
  exact convexOn_innerSupportFun_aux (K.polarBody hK)

private theorem tendsto_slope_innerSupportFun [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ConvexBody E} {u : E} (hd : DifferentiableAt ℝ K.innerSupportFun u) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (K.innerSupportFun (u + t • v) - K.innerSupportFun u))
      (𝓝[>] (0 : ℝ)) (nhds ⟪gradient K.innerSupportFun u, v⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hfd : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun u)
      ((fun t : ℝ ↦ u + t • v) 0) := by
    simpa using hd.hasFDerivAt
  have hgrad_eq : (fderiv ℝ K.innerSupportFun u) v = ⟪gradient K.innerSupportFun u, v⟫_ℝ := by
    rw [hd.hasFDerivAt.unique hd.hasGradientAt.hasFDerivAt, InnerProductSpace.toDual_apply_apply]
  have hderiv : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (u + t • v))
      ⟪gradient K.innerSupportFun u, v⟫_ℝ 0 := by
    rw [← hgrad_eq]
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right

/-- **Euler's first-order identity** for a differentiable support function:
`⟪gradient K.innerSupportFun u, u⟫_ℝ = K.innerSupportFun u`. -/
theorem inner_gradient_innerSupportFun_self [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ConvexBody E} {u : E} (hd : DifferentiableAt ℝ K.innerSupportFun u) :
    ⟪gradient K.innerSupportFun u, u⟫_ℝ = K.innerSupportFun u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (t • u))
      ⟪gradient K.innerSupportFun u, u⟫_ℝ 1 := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • u) u (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
    have hfd : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun u)
        ((fun t : ℝ ↦ t • u) 1) := by
      simpa using hd.hasFDerivAt
    have hgrad_eq : (fderiv ℝ K.innerSupportFun u) u = ⟪gradient K.innerSupportFun u, u⟫_ℝ := by
      rw [hd.hasFDerivAt.unique hd.hasGradientAt.hasFDerivAt, InnerProductSpace.toDual_apply_apply]
    rw [← hgrad_eq]
    exact hfd.comp_hasDerivAt (1 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (t • u)) (K.innerSupportFun u) 1 := by
    refine (by simpa using (hasDerivAt_id (1 : ℝ)).mul_const (K.innerSupportFun u) :
      HasDerivAt (fun t : ℝ ↦ t * K.innerSupportFun u)
        (K.innerSupportFun u) 1).congr_of_eventuallyEq
      ?_
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
    exact ConvexBody.innerSupportFun_smul_of_nonneg K u ht.le
  exact h1.unique h2

/-- At every point `u` where `K.innerSupportFun` is differentiable, its gradient lies in the
exposed support face of `K` in direction `u`. -/
theorem gradient_innerSupportFun_mem_supportFace [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ConvexBody E} {u : E} (hd : DifferentiableAt ℝ K.innerSupportFun u) :
    gradient K.innerSupportFun u ∈ K.supportFace (InnerProductSpace.toDual ℝ E u) := by
  rw [ConvexBody.mem_supportFace]
  refine ⟨?_, ?_⟩
  · have hle : ConvexBody.singleton (gradient K.innerSupportFun u) ≤ K := by
      rw [ConvexBody.le_iff_forall_supportFun_le]
      intro f
      set v : E := (InnerProductSpace.toDual ℝ E).symm f
      have hfv : InnerProductSpace.toDual ℝ E v = f :=
        (InnerProductSpace.toDual ℝ E).apply_symm_apply f
      have hsing : (ConvexBody.singleton (gradient K.innerSupportFun u)).supportFun f =
          ⟪gradient K.innerSupportFun u, v⟫_ℝ := by
        rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, Set.image_singleton,
          csSup_singleton, ← hfv, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hsing, ← hfv, ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
      refine le_of_tendsto (tendsto_slope_innerSupportFun hd v) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hsub : K.innerSupportFun (u + t • v) ≤
          K.innerSupportFun u + t * K.innerSupportFun v := by
        rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
          ConvexBody.innerSupportFun_eq_supportFun_toDual,
          ConvexBody.innerSupportFun_eq_supportFun_toDual, map_add, map_smul]
        exact (K.supportFun_add_le _ _).trans_eq <| by
          rw [K.supportFun_smul_of_nonneg _ ht_pos.le]
      calc t⁻¹ * (K.innerSupportFun (u + t • v) - K.innerSupportFun u)
          ≤ t⁻¹ * (t * K.innerSupportFun v) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
        _ = K.innerSupportFun v := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    exact hle (ConvexBody.mem_singleton.mpr rfl)
  · rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      inner_gradient_innerSupportFun_self hd,
      ConvexBody.innerSupportFun_eq_supportFun_toDual]

/-- At every point `u` where `K.innerSupportFun` is differentiable, the exposed support face
in direction `u` is the singleton `{gradient K.innerSupportFun u}`. -/
theorem supportFace_eq_singleton_gradient_of_differentiableAt
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ConvexBody E} {u : E}
    (hd : DifferentiableAt ℝ K.innerSupportFun u) :
    K.supportFace (InnerProductSpace.toDual ℝ E u) =
      {gradient K.innerSupportFun u} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    rw [ConvexBody.mem_supportFace, InnerProductSpace.toDual_apply_apply,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual] at hx
    have hinner_le : ∀ v : E, ⟪x, v⟫_ℝ ≤ ⟪gradient K.innerSupportFun u, v⟫_ℝ := fun v ↦ by
      refine ge_of_tendsto (tendsto_slope_innerSupportFun hd v) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hge : K.innerSupportFun u + t * ⟪x, v⟫_ℝ ≤ K.innerSupportFun (u + t • v) := by
        have h := ConvexBody.inner_le_innerSupportFun (K := K) (u + t • v) hx.1
        rw [inner_add_right, real_inner_smul_right, real_inner_comm, hx.2] at h
        exact h
      calc ⟪x, v⟫_ℝ = t⁻¹ * (t * ⟪x, v⟫_ℝ) := by
            rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
        _ ≤ t⁻¹ * (K.innerSupportFun (u + t • v) - K.innerSupportFun u) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
    have hnorm_le : ‖x - gradient K.innerSupportFun u‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      linarith [hinner_le (x - gradient K.innerSupportFun u)]
    have hnorm_zero : ‖x - gradient K.innerSupportFun u‖ = 0 := by
      nlinarith [norm_nonneg (x - gradient K.innerSupportFun u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  · rintro rfl
    exact gradient_innerSupportFun_mem_supportFace hd

/-- **Euler's second-order radial degeneracy**: any positive continuous linear operator `A`
realizing the second-order Alexandrov expansion of a convex body's support function at `u`
annihilates the radial direction `u`, i.e., `A u = 0`. -/
theorem alexandrov_hessian_apply_self_eq_zero [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ConvexBody E} {u : E} (hd : DifferentiableAt ℝ K.innerSupportFun u)
    {A : E →L[ℝ] E} (hA : A.IsPositive)
    (hexp : (fun v ↦ K.innerSupportFun v - K.innerSupportFun u -
        ⟪gradient K.innerSupportFun u, v - u⟫_ℝ - ⟪A (v - u), v - u⟫_ℝ / 2)
      =o[𝓝 u] fun v ↦ ‖v - u‖ ^ 2) :
    A u = 0 := by
  by_cases hu : u = 0
  · subst hu; exact map_zero A
  · have hray_tendsto : Tendsto (fun t : ℝ ↦ (1 + t) • u) (𝓝 (0 : ℝ)) (𝓝 u) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 + t) • u) :=
        (continuous_const.add continuous_id).smul continuous_const
      simpa using hcont.tendsto (0 : ℝ)
    have hsimp : (fun t : ℝ ↦ K.innerSupportFun ((1 + t) • u) - K.innerSupportFun u -
          ⟪gradient K.innerSupportFun u, (1 + t) • u - u⟫_ℝ -
          ⟪A ((1 + t) • u - u), (1 + t) • u - u⟫_ℝ / 2)
        =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ -(t ^ 2 / 2) * ⟪A u, u⟫_ℝ) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      have hsub : (1 + t) • u - u = t • u := by rw [add_smul, one_smul, add_sub_cancel_left]
      rw [ConvexBody.innerSupportFun_smul_of_nonneg K u (by linarith), hsub,
        real_inner_smul_right, inner_gradient_innerSupportFun_self hd, map_smul,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hden : (fun t : ℝ ↦ ‖(1 + t) • u - u‖ ^ 2) = fun t : ℝ ↦ t ^ 2 * ‖u‖ ^ 2 := by
      ext t
      have hsub : (1 + t) • u - u = t • u := by rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hray : (fun t : ℝ ↦ -(t ^ 2 / 2) * ⟪A u, u⟫_ℝ) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 2 * ‖u‖ ^ 2 :=
      (hexp.comp_tendsto hray_tendsto).congr' hsimp (EventuallyEq.of_eq hden)
    have hAu_u : ⟪A u, u⟫_ℝ = 0 := by
      have habs_le : ∀ ε > 0, |⟪A u, u⟫_ℝ| / 2 ≤ ε * ‖u‖ ^ 2 := by
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.eventually_nhds_iff.mp (Asymptotics.IsLittleO.bound hray hε)
        set t : ℝ := δ / 2
        have ht_pos : 0 < t := half_pos hδ_pos
        have hb := hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact half_lt_self hδ_pos)
        simp only [Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (div_nonneg (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 2)),
          abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖))] at hb
        exact le_of_mul_le_mul_left (by linarith : t ^ 2 * (|⟪A u, u⟫_ℝ| / 2) ≤
          t ^ 2 * (ε * ‖u‖ ^ 2)) (pow_pos ht_pos 2)
      have hu_pos : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
      refine abs_nonpos_iff.mp ?_
      by_contra hpos
      push Not at hpos
      have hcontra := habs_le _ (div_pos hpos (mul_pos (by norm_num : (0 : ℝ) < 4) hu_pos))
      have hsimp' : |⟪A u, u⟫_ℝ| / (4 * ‖u‖ ^ 2) * ‖u‖ ^ 2 = |⟪A u, u⟫_ℝ| / 4 := by
        field_simp [hu_pos.ne']
      linarith
    set a : ℝ := ⟪A (A u), A u⟫_ℝ
    set b : ℝ := ‖A u‖ ^ 2
    have ha_nn : 0 ≤ a := hA.inner_nonneg_left (A u)
    set t : ℝ := -b / (a + 1)
    have hquad : 0 ≤ ⟪A (u + t • A u), u + t • A u⟫_ℝ := hA.inner_nonneg_left (u + t • A u)
    have hsym : ⟪A (A u), u⟫_ℝ = b := by
      simpa [b, real_inner_self_eq_norm_sq] using hA.isSymmetric (A u) u
    have hexpand : ⟪A (u + t • A u), u + t • A u⟫_ℝ = 2 * t * b + t ^ 2 * a := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hAu_u, real_inner_self_eq_norm_sq, hsym]
      dsimp [a, b]; ring
    have ha1_pos : 0 < a + 1 := by linarith
    have hcalc : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      dsimp [t]; field_simp [ha1_pos.ne']; ring
    rw [hexpand, hcalc] at hquad
    have hnum_nonpos : b ^ 2 * (a + 2) ≤ 0 := by
      have h1 : 0 ≤ -(b ^ 2 * (a + 2)) :=
        (div_nonneg_iff.mp hquad).elim (fun h ↦ h.1) (fun h ↦ by nlinarith [pow_pos ha1_pos 2])
      linarith
    have hb_zero : b = 0 := by nlinarith
    exact norm_eq_zero.mp (by dsimp [b] at hb_zero; nlinarith [norm_nonneg (A u)])

/-- **Alexandrov second-order differentiability for support functions**: for any convex body
`K` in a finite-dimensional real inner product space with additive Haar measure `μ`, at
`μ`-almost every `u`, `K.innerSupportFun` is differentiable with gradient in the support face
`K.supportFace (toDual u)` and admits a unique positive Alexandrov Hessian `A`, which
moreover satisfies `A u = 0`. -/
theorem ae_alexandrov_hessian_innerSupportFun [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (K : ConvexBody E) :
    ∀ᵐ u ∂μ, DifferentiableAt ℝ K.innerSupportFun u ∧
      gradient K.innerSupportFun u ∈ K.supportFace (InnerProductSpace.toDual ℝ E u) ∧
      ∃! A : E →L[ℝ] E, A.IsPositive ∧ A u = 0 ∧
        (fun v ↦ K.innerSupportFun v - K.innerSupportFun u -
            ⟪gradient K.innerSupportFun u, v - u⟫_ℝ - ⟪A (v - u), v - u⟫_ℝ / 2)
          =o[𝓝 u] fun v ↦ ‖v - u‖ ^ 2 := by
  filter_upwards [(convexOn_innerSupportFun_aux K).ae_existsUnique_isPositive_isLittleO (μ := μ)]
    with u hu
  obtain ⟨hd, A, ⟨hA_pos, hA_exp⟩, hA_uniq⟩ := hu trivial
  exact ⟨hd, gradient_innerSupportFun_mem_supportFace hd, A,
    ⟨hA_pos, alexandrov_hessian_apply_self_eq_zero hd hA_pos hA_exp, hA_exp⟩,
    fun B ⟨hB_pos, _, hB_exp⟩ ↦ hA_uniq B ⟨hB_pos, hB_exp⟩⟩

/-- **Alexandrov second-order differentiability for Minkowski gauges**: for any convex body
`K` with `0 ∈ interior K` in a finite-dimensional real inner product space with additive Haar
measure `μ`, at `μ`-almost every `x`, `gauge (K : Set E)` is differentiable with gradient in
the polar support face `(K.polarBody hK).supportFace (toDual x)` and admits a unique positive
Alexandrov Hessian `A`, which moreover satisfies `A x = 0`. -/
theorem ae_alexandrov_hessian_gauge [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (gauge (K : Set E)) x ∧
      gradient (gauge (K : Set E)) x ∈
        (K.polarBody hK).supportFace (InnerProductSpace.toDual ℝ E x) ∧
      ∃! A : E →L[ℝ] E, A.IsPositive ∧ A x = 0 ∧
        (fun y ↦ gauge (K : Set E) y - gauge (K : Set E) x -
            ⟪gradient (gauge (K : Set E)) x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
          =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  rw [funext (ConvexBody.gauge_eq_innerSupportFun_polarBody K hK)]
  exact ae_alexandrov_hessian_innerSupportFun (μ := μ) (K.polarBody hK)

/-- **Alexandrov Hessian convex-body bridge**: for any convex body `K` containing the origin
in its interior in a finite-dimensional real inner product space with additive Haar measure
`μ`, at `μ`-almost every direction `u`, both the support function `K.innerSupportFun` and the
Minkowski gauge `gauge (K : Set E)` simultaneously admit exposed support-face gradients and
unique positive Alexandrov Hessians annihilating `u`. -/
theorem alexandrov_hessian_convexBody_bridge [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    ∀ᵐ u ∂μ,
      (DifferentiableAt ℝ K.innerSupportFun u ∧
        gradient K.innerSupportFun u ∈ K.supportFace (InnerProductSpace.toDual ℝ E u) ∧
        ∃! A : E →L[ℝ] E, A.IsPositive ∧ A u = 0 ∧
          (fun v ↦ K.innerSupportFun v - K.innerSupportFun u -
              ⟪gradient K.innerSupportFun u, v - u⟫_ℝ - ⟪A (v - u), v - u⟫_ℝ / 2)
            =o[𝓝 u] fun v ↦ ‖v - u‖ ^ 2) ∧
      (DifferentiableAt ℝ (gauge (K : Set E)) u ∧
        gradient (gauge (K : Set E)) u ∈
          (K.polarBody hK).supportFace (InnerProductSpace.toDual ℝ E u) ∧
        ∃! B : E →L[ℝ] E, B.IsPositive ∧ B u = 0 ∧
          (fun v ↦ gauge (K : Set E) v - gauge (K : Set E) u -
              ⟪gradient (gauge (K : Set E)) u, v - u⟫_ℝ - ⟪B (v - u), v - u⟫_ℝ / 2)
            =o[𝓝 u] fun v ↦ ‖v - u‖ ^ 2) :=
  (ae_alexandrov_hessian_innerSupportFun (μ := μ) K).and
    (ae_alexandrov_hessian_gauge (μ := μ) hK)

end AlexandrovTransfer

/-! ### Section 5: Non-Vacuity & Concrete Witnesses -/

section Witnesses

private theorem innerSupportFun_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) (x : E) :
    (ConvexBody.closedBall (0 : E) _ hr).innerSupportFun x = r * ‖x‖ := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall]
  simp [(InnerProductSpace.toDual ℝ E).norm_map]

/-- Concrete witness on `ℝ^2` for the disk of radius `2`: its polar body is the disk of
radius `1/2`, its Minkowski gauge is `‖x‖ / 2`, and its first and second affine
quermassintegrals equal `2 * π` and `4 * π`. -/
theorem exists_polarBody_duality_unitBall_witness :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))),
      K.polarBody hK = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), gauge (K : Set (EuclideanSpace ℝ (Fin 2))) x = ‖x‖ / 2) ∧
      affineQuermass 1 (by decide) K = 2 * Real.pi ∧
      affineQuermass 2 le_rfl K = 4 * Real.pi := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ h2.le,
    ConvexBody.zero_mem_interior_closedBall h2, ConvexBody.polarBody_closedBall h2, ?_, ?_, ?_⟩
  · intro x
    rw [ConvexBody.gauge_eq_innerSupportFun_polarBody _
        (ConvexBody.zero_mem_interior_closedBall h2),
      ConvexBody.polarBody_closedBall h2, innerSupportFun_closedBall_zero]
    ring
  · rw [affineQuermass_closedBall (by decide) (by decide) h2,
      EuclideanSpace.unitBallVolume_two]; ring
  · rw [affineQuermass_closedBall (by decide) le_rfl h2,
      EuclideanSpace.unitBallVolume_two]; ring

private theorem abs_norm_sub_quad_le_finTwo (v : EuclideanSpace ℝ (Fin 2))
    (hv : ‖v - (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2) :
    |‖v‖ - (1 + (v - (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) 0 +
      ((v - (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) 1) ^ 2 / 2)| ≤
      2 * ‖v - (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 3 := by
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set d : ℝ := ‖v - u‖; set h0 : ℝ := (v - u) 0; set h1 : ℝ := (v - u) 1
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hnorm_sq : d ^ 2 = h0 ^ 2 + h1 ^ 2 := by
    dsimp [d, h0, h1]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hh0_le : |h0| ≤ d :=
    le_of_sq_le_sq (by rw [sq_abs, hnorm_sq]; linarith [sq_nonneg h1]) hd_nn
  have hh1_sq : h1 ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg h0]
  have hv0 : v 0 = 1 + h0 := by have : h0 = v 0 - u 0 := rfl; linarith [hu0]
  have hv1 : v 1 = h1 := by have : h1 = v 1 - u 1 := rfl; linarith [hu1]
  have hv_norm_sq : ‖v‖ ^ 2 = (1 + h0) ^ 2 + h1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0, hv1]; simp [Real.norm_eq_abs, sq_abs]
  have h1h0 : 1 / 2 ≤ 1 + h0 := by linarith [neg_le_of_abs_le hh0_le]
  have hv_ge : 1 / 2 ≤ ‖v‖ := le_of_sq_le_sq
    (by rw [hv_norm_sq]; linarith [pow_le_pow_left₀ (by norm_num) h1h0 2, sq_nonneg h1])
    (norm_nonneg v)
  have hden_ge : 1 ≤ ‖v‖ + (1 + h0 + h1 ^ 2 / 2) := by linarith [sq_nonneg h1]
  have hrat : (‖v‖ - (1 + h0 + h1 ^ 2 / 2)) * (‖v‖ + (1 + h0 + h1 ^ 2 / 2)) =
      -(h0 * h1 ^ 2 + h1 ^ 4 / 4) := by
    have : ‖v‖ ^ 2 - (1 + h0 + h1 ^ 2 / 2) ^ 2 = -(h0 * h1 ^ 2 + h1 ^ 4 / 4) := by
      rw [hv_norm_sq]; ring
    linarith
  have habs_mul : |‖v‖ - (1 + h0 + h1 ^ 2 / 2)| * (‖v‖ + (1 + h0 + h1 ^ 2 / 2)) =
      |h0 * h1 ^ 2 + h1 ^ 4 / 4| := by
    rw [← abs_of_pos (by linarith : 0 < ‖v‖ + (1 + h0 + h1 ^ 2 / 2)), ← abs_mul, hrat, abs_neg]
  have habs_le : |‖v‖ - (1 + h0 + h1 ^ 2 / 2)| ≤ |h0| * h1 ^ 2 + h1 ^ 4 / 4 := by
    have h1_le := le_mul_of_one_le_right (abs_nonneg (‖v‖ - (1 + h0 + h1 ^ 2 / 2))) hden_ge
    have htri : |h0 * h1 ^ 2 + h1 ^ 4 / 4| ≤ |h0| * h1 ^ 2 + h1 ^ 4 / 4 :=
      (abs_add_le _ _).trans_eq <| by
        rw [abs_mul, abs_of_nonneg (sq_nonneg h1),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ h1 ^ 4 / 4)]
    linarith
  have hcubic : |h0| * h1 ^ 2 ≤ d ^ 3 := by
    simpa [pow_succ'] using mul_le_mul hh0_le hh1_sq (sq_nonneg h1) hd_nn
  have hquart : h1 ^ 4 / 4 ≤ d ^ 3 := by
    have h4 : h1 ^ 4 ≤ d ^ 4 := by linarith [pow_le_pow_left₀ (sq_nonneg h1) hh1_sq 2]
    have hd4 : d ^ 4 ≤ 4 * d ^ 3 := by
      simpa [pow_succ'] using
        mul_le_mul_of_nonneg_right (by linarith : d ≤ 4) (pow_nonneg hd_nn 3)
    linarith
  linarith

private theorem hasGradientAt_norm_unitVec_finTwo :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖)
      (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) := by
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hinner_u : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = v 0 := fun v ↦ by
    simp [u, EuclideanSpace.inner_single_left]
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds u
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < 2 * c / 3))] with v hv
  have hv_dist : ‖v - u‖ < min (1 / 2) (2 * c / 3) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hd_half : ‖v - u‖ ≤ 1 / 2 := (hv_dist.trans_le (min_le_left _ _)).le
  have hd_c : ‖v - u‖ ≤ 2 * c / 3 := (hv_dist.trans_le (min_le_right _ _)).le
  have hquad := abs_norm_sub_quad_le_finTwo v hd_half
  have hh1_sq : ((v - u) 1) ^ 2 ≤ ‖v - u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ((v - u) 0)]
  have hrew : ‖v‖ - ‖u‖ - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u) (v - u) =
      (‖v‖ - (1 + (v - u) 0 + ((v - u) 1) ^ 2 / 2)) + ((v - u) 1) ^ 2 / 2 := by
    rw [hu_norm, InnerProductSpace.toDual_apply_apply, hinner_u]; ring
  rw [Real.norm_eq_abs, hrew]
  have htri : |(‖v‖ - (1 + (v - u) 0 + ((v - u) 1) ^ 2 / 2)) + ((v - u) 1) ^ 2 / 2| ≤
      2 * ‖v - u‖ ^ 3 + ‖v - u‖ ^ 2 / 2 :=
    (abs_add_le _ _).trans <| by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((v - u) 1) ^ 2 / 2)]; linarith
  have hd3 : 2 * ‖v - u‖ ^ 3 ≤ ‖v - u‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * ‖v - u‖ ≤ 1) (sq_nonneg ‖v - u‖)]
  have h32 : 3 / 2 * ‖v - u‖ ^ 2 ≤ c * ‖v - u‖ := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 3 / 2 * ‖v - u‖ ≤ c) (norm_nonneg (v - u))]
  linarith

/-- Concrete non-degenerate witness on `ℝ^2` for the closed unit disk `B₂`: positive volume `π`,
self-polarity `B₂° = B₂`, affine quermassintegrals equal to `π`, and an explicit nonzero
positive Alexandrov Hessian `A (x₀, x₁) = (0, x₁)` at the unit direction `e₀ = (1, 0)`
satisfying `A e₀ = 0` and the exact second-order Taylor remainder `o(‖v - e₀‖²)`. -/
theorem exists_nondegenerate_affineQuermassAlexandrov_witness :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
      (u : EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      0 < volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      K.polarBody hK = K ∧
      affineQuermass 1 (by decide) K = Real.pi ∧
      affineQuermass 2 le_rfl K = Real.pi ∧
      u ≠ 0 ∧
      DifferentiableAt ℝ K.innerSupportFun u ∧
      gradient K.innerSupportFun u = u ∧
      u ∈ K.supportFace (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u) ∧
      A.IsPositive ∧
      A ≠ 0 ∧
      A u = 0 ∧
      (fun v ↦ K.innerSupportFun v - K.innerSupportFun u -
          ⟪gradient K.innerSupportFun u, v - u⟫_ℝ - ⟪A (v - u), v - u⟫_ℝ / 2)
        =o[𝓝 u] fun v ↦ ‖v - u‖ ^ 2 := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
  have hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    ConvexBody.zero_mem_interior_closedBall zero_lt_one
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e1) e1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := fun h ↦ by have : ‖u‖ = 0 := by simp [h]
                                   linarith
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hu_coord : u 0 = 1 ∧ u 1 = 0 := by simp [u]
  have he1_coord : e1 0 = 0 ∧ e1 1 = 1 := by simp [e1]
  have hinner_u : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = v 0 := fun v ↦ by
    simp [u, EuclideanSpace.inner_single_left]
  have hinner_e1 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪e1, v⟫_ℝ = v 1 := fun v ↦ by
    simp [e1, EuclideanSpace.inner_single_left]
  have hA_apply : ∀ v : EuclideanSpace ℝ (Fin 2), A v = v 1 • e1 := fun v ↦ by
    simp [A, InnerProductSpace.toDual_apply_apply, hinner_e1]
  have hA_inner : ∀ v w : EuclideanSpace ℝ (Fin 2), ⟪A v, w⟫_ℝ = v 1 * w 1 := fun v w ↦ by
    rw [hA_apply, real_inner_smul_left, hinner_e1]
  have hK_sup : K.innerSupportFun = fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ := by
    ext v; rw [innerSupportFun_closedBall_zero zero_le_one, one_mul]
  have hhasGrad : HasGradientAt K.innerSupportFun u u := by
    rw [hK_sup]; exact hasGradientAt_norm_unitVec_finTwo
  have hdiff : DifferentiableAt ℝ K.innerSupportFun u := hhasGrad.differentiableAt
  have hgrad : gradient K.innerSupportFun u = u := hhasGrad.gradient
  have hA_pos : A.IsPositive :=
    ⟨fun v w ↦ by
      change ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ
      rw [hA_inner, real_inner_comm, hA_inner, mul_comm],
      fun v ↦ by change 0 ≤ ⟪A v, v⟫_ℝ; rw [hA_inner]; exact mul_self_nonneg (v 1)⟩
  have hA_ne : A ≠ 0 := by
    intro h0; have h1 : A e1 = 0 := by simp [h0]
    rw [hA_apply, he1_coord.2, one_smul] at h1
    have : ‖e1‖ = 0 := by simp [h1]
    linarith
  have hA_u : A u = 0 := by rw [hA_apply, hu_coord.2, zero_smul]
  have hvol : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ConvexBody.coe_closedBall, Measure.real,
      EuclideanSpace.volume_closedBall_toReal_eq 2 zero_le_one,
      EuclideanSpace.unitBallVolume_two, one_pow, mul_one]; exact Real.pi_pos
  have hpol : K.polarBody hK = K := by
    have h := ConvexBody.polarBody_closedBall (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one
    convert h using 1; simp [K]
  have haq1 : affineQuermass 1 (by decide) K = Real.pi := by
    rw [affineQuermass_closedBall (by decide) (by decide) zero_lt_one,
      EuclideanSpace.unitBallVolume_two, pow_one, mul_one]
  have haq2 : affineQuermass 2 le_rfl K = Real.pi := by
    rw [affineQuermass_closedBall (by decide) le_rfl zero_lt_one,
      EuclideanSpace.unitBallVolume_two, one_pow, mul_one]
  have hface : u ∈ K.supportFace (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u) := by
    have hf := gradient_innerSupportFun_mem_supportFace hdiff; rwa [hgrad] at hf
  have hexp : (fun v ↦ K.innerSupportFun v - K.innerSupportFun u -
        ⟪gradient K.innerSupportFun u, v - u⟫_ℝ - ⟪A (v - u), v - u⟫_ℝ / 2)
      =o[𝓝 u] fun v ↦ ‖v - u‖ ^ 2 := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds u
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hc))] with v hv
    have hv_dist : ‖v - u‖ < min (1 / 2) (c / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hd_half : ‖v - u‖ ≤ 1 / 2 := (hv_dist.trans_le (min_le_left _ _)).le
    have hd_c : ‖v - u‖ ≤ c / 2 := (hv_dist.trans_le (min_le_right _ _)).le
    rw [hgrad, hK_sup]; dsimp only
    rw [hu_norm, hinner_u, hA_inner, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖v - u‖)]
    have hrew : ‖v‖ - 1 - (v - u) 0 - (v - u) 1 * (v - u) 1 / 2 =
        ‖v‖ - (1 + (v - u) 0 + ((v - u) 1) ^ 2 / 2) := by ring
    rw [hrew]
    have h2 : 2 * ‖v - u‖ ^ 3 ≤ c * ‖v - u‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * ‖v - u‖ ≤ c) (sq_nonneg ‖v - u‖)]
    exact (abs_norm_sub_quad_le_finTwo v hd_half).trans h2
  exact ⟨K, hK, u, A, hvol, hpol, haq1, haq2, hu_ne, hdiff, hgrad, hface,
    hA_pos, hA_ne, hA_u, hexp⟩

end Witnesses

end ConvexGeometry.BodyQuermassInterop

end
