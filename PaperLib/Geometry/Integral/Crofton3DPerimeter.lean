module

public import PaperLib.Geometry.Integral.Crofton3D
public import PaperLib.Geometry.Sphere.EquatorialFrame

import PaperLib.Geometry.Convex.Quermassintegral
import PaperLib.Geometry.Integral.BuffonNeedle
import PaperLib.Geometry.Integral.KinematicMeasure
import PaperLib.Geometry.Sphere.Girard
import PaperLib.Geometry.Sphere.PairJacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Three-Dimensional Plane-Slice Perimeter Crofton Formula

Building on `PaperLib.Geometry.Integral.Crofton3D` and the spherical pair Jacobian in
`PaperLib.Geometry.Sphere.PairJacobian`, this module proves the equatorial double-integral
reduction `IntegralGeometry.integral_toSphere_integral_orth_toSphere` on `S²` and establishes the
three-dimensional plane-slice perimeter Crofton formula `ConvexBody.crofton_plane_perimeter`:

$$\int_{\mathcal{E}_3} L_E(K \cap E)\, dE = \frac{\pi^2}{2}\, S(K).$$

## Main declarations

- `IntegralGeometry.integral_orth_toSphere_eq_integral_equator`: identifies great-circle spherical
  integration on `S((ℝ v)ᗮ)` with angular integration along `Geometry.Sphere.equatorVec v`.
- `IntegralGeometry.integral_toSphere_integral_orth_toSphere`: averages great-circle integrals over
  poles `v ∈ S²`, producing `2 * π` times the `S²` surface integral.
- `ConvexBody.crofton_plane_perimeter`: three-dimensional plane-slice perimeter Crofton formula
  equating `planeIntegral3D (fun E ↦ croftonPerimeter2D E (K ∩ E))` to `(π ^ 2 / 2) * S(K)`.
- `ConvexBody.crofton_plane_perimeter_closedBall`,
  `ConvexBody.crofton_plane_perimeter_singleton`: exact closed-ball (`2 * π ^ 3 * r ^ 2`) and
  singleton (`0`) evaluations.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace Topology

namespace IntegralGeometry

private lemma repr_symm_fin2_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis (Fin 2) ℝ W) (x : EuclideanSpace ℝ (Fin 2)) :
    b.repr.symm x = x 0 • b 0 + x 1 • b 1 := by
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, b.repr_symm_single, b.repr_symm_single]

private lemma integral_toSphere_orth_eq_integral_Ioc_polar (v : S2)
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ (v : E3))ᗮ)
    {h : E3 → ℝ} (hh : Measurable (fun u : S2 ↦ h (u : E3))) :
    ∫ w : sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1, h (w : E3) ∂(volume : Measure (ℝ ∙ (v : E3))ᗮ).toSphere =
      ∫ θ in Set.Ioc 0 (2 * Real.pi), h ((U (polarUnitVec θ) : (ℝ ∙ (v : E3))ᗮ) : E3) := by
  let g : sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1 → ℝ := fun w ↦ h (w : E3)
  let g₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun x ↦ g (U.sphereMeasurableEquiv x)
  let pMap : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ ⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩
  have hp_meas : Measurable pMap :=
    Continuous.measurable (continuous_polarUnitVec.subtype_mk _)
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → S2 := fun x ↦
    ⟨((U (x : EuclideanSpace ℝ (Fin 2)) : (ℝ ∙ (v : E3))ᗮ) : E3), by
      rw [mem_sphere_zero_iff_norm]
      change ‖(U (x : EuclideanSpace ℝ (Fin 2)) : (ℝ ∙ (v : E3))ᗮ)‖ = 1
      rw [U.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩
  have hι_cont : Continuous ι :=
    (continuous_subtype_val.comp (U.continuous.comp continuous_subtype_val)).subtype_mk _
  have hg₂_eq : g₂ = fun x ↦ h ((ι x : S2) : E3) := funext fun x ↦ by simp [g₂, g, ι]
  have hg₂_meas : Measurable g₂ := hg₂_eq ▸ hh.comp hι_cont.measurable
  rw [← U.measurePreserving_sphereMeasurableEquiv.integral_comp' (g := g)]
  change ∫ x, g₂ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = _
  rw [← map_polarUnitVec_restrict_Ioc_eq_toSphere,
    integral_map hp_meas.aemeasurable hg₂_meas.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  change h ((U.sphereMeasurableEquiv ⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩ :
    (ℝ ∙ (v : E3))ᗮ) : E3) = h ((U (polarUnitVec θ) : (ℝ ∙ (v : E3))ᗮ) : E3)
  rw [U.coe_sphereMeasurableEquiv_apply]

private lemma integral_Ioo_two_pi_abs_sin_sub (θ₁ : ℝ) :
    ∫ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi), |Real.sin (θ₂ - θ₁)| = 4 := by
  have hper : Function.Periodic (fun x : ℝ ↦ |Real.sin x|) Real.pi := fun x ↦ by
    dsimp only; rw [Real.sin_add_pi, abs_neg]
  have hper2 : Function.Periodic (fun x : ℝ ↦ |Real.sin x|) (2 * Real.pi) := by
    simpa [two_mul] using hper.nat_mul 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_comp_sub_right (fun x ↦ |Real.sin x|) θ₁,
    show 2 * Real.pi - θ₁ = (0 - θ₁) + 2 * Real.pi by ring,
    hper2.intervalIntegral_add_eq (0 - θ₁) 0, zero_add]
  have hsplit : ∫ x in (0 : ℝ)..(2 * Real.pi), |Real.sin x| =
      (∫ x in (0 : ℝ)..Real.pi, |Real.sin x|) +
        ∫ x in Real.pi..(2 * Real.pi), |Real.sin x| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sin.abs.intervalIntegrable _ _)
      (Real.continuous_sin.abs.intervalIntegrable _ _)).symm
  have h2 : ∫ x in Real.pi..(2 * Real.pi), |Real.sin x| =
      ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| := by
    rw [show (2 : ℝ) * Real.pi = Real.pi + Real.pi by ring,
      hper.intervalIntegral_add_eq Real.pi 0, zero_add]
  have h1 : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = 2 := by
    have hcongr : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = ∫ x in (0 : ℝ)..Real.pi, Real.sin x :=
      intervalIntegral.integral_congr fun x hx ↦
        abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (uIcc_of_le Real.pi_pos.le ▸ hx))
    have hder (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin x) x := by
      convert (Real.hasDerivAt_cos x).neg using 1; simp
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
      (Real.continuous_sin.intervalIntegrable _ _), Real.cos_pi, Real.cos_zero]
    norm_num
  rw [hsplit, h2, h1]; norm_num

/-- For every `v : S2` and `h : E3 → ℝ` measurable on `S2`, the `1`-sphere surface integral of
`h` over `sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1` equals the angular integral along
`Geometry.Sphere.equatorVec v` over `(0, 2π)`. -/
theorem integral_orth_toSphere_eq_integral_equator (v : S2)
    {h : E3 → ℝ} (hh : Measurable (fun u : S2 ↦ h (u : E3))) :
    ∫ w : sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1, h (w : E3) ∂(volume : Measure (ℝ ∙ (v : E3))ᗮ).toSphere =
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), h (Geometry.Sphere.equatorVec v θ : E3) := by
  let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ (v : E3))ᗮ :=
    (Geometry.Sphere.orthBasisFrame v).repr.symm
  rw [integral_toSphere_orth_eq_integral_Ioc_polar v U hh, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ congrArg h ?_
  have hrepr : U (polarUnitVec θ) =
      Real.cos θ • Geometry.Sphere.orthBasisFrame v 0 +
        Real.sin θ • Geometry.Sphere.orthBasisFrame v 1 := by
    dsimp only [U]
    rw [repr_symm_fin2_apply, polarUnitVec_apply_zero, polarUnitVec_apply_one]
  rw [hrepr, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    Geometry.Sphere.coe_equatorVec]

/-- Integrating the great-circle integral `∫_{w ∈ S((ℝ v)ᗮ)} h(w) dσ_v(w)` over all poles `v ∈ S²`
produces `2 * π * ∫_{u ∈ S²} h(u) dσ(u)` for every bounded `h : E3 → ℝ` measurable on `S2`. -/
theorem integral_toSphere_integral_orth_toSphere {h : E3 → ℝ} {C : ℝ}
    (hh : Measurable (fun u : S2 ↦ h (u : E3))) (hC : ∀ u : S2, ‖h (u : E3)‖ ≤ C) :
    ∫ v : S2, (∫ w : sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1, h (w : E3)
        ∂(volume : Measure (ℝ ∙ (v : E3))ᗮ).toSphere) ∂(volume : Measure E3).toSphere =
      2 * Real.pi * ∫ u : S2, h (u : E3) ∂(volume : Measure E3).toSphere := by
  simp_rw [integral_orth_toSphere_eq_integral_equator _ hh]
  let f : S2 → S2 → ℝ := fun u₁ _u₂ ↦ h (u₁ : E3)
  let σ : Measure S2 := (volume : Measure E3).toSphere
  have : IsFiniteMeasure σ :=
    ⟨by rw [InnerProductGeometry.toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩
  have hf : Integrable (Function.uncurry f) (σ.prod σ) :=
    Integrable.of_bound (hh.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC p.1)
  have hPJ := (Geometry.Sphere.integral_sphere_prod_eq_integral_equator hf).2
  have hLHS :
      ∫ v₁ : S2, ∫ v₂ : S2, f v₁ v₂ ∂σ ∂σ =
        4 * Real.pi * ∫ u : S2, h (u : E3) ∂σ := by
    have hinner (v₁ : S2) :
        ∫ _v₂ : S2, h (v₁ : E3) ∂σ = 4 * Real.pi * h (v₁ : E3) := by
      rw [integral_const, smul_eq_mul, Measure.real,
        InnerProductGeometry.toSphere_volume_univ_fin3_toReal]
    dsimp only [f]
    simp_rw [hinner]
    exact integral_const_mul (4 * Real.pi) _
  have hRHS :
      (1 / 2 : ℝ) * ∫ v : S2,
          ∫ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              |Real.sin (θ₂ - θ₁)| *
                f (Geometry.Sphere.equatorVec v θ₁) (Geometry.Sphere.equatorVec v θ₂)
                  ∂volume ∂volume ∂σ =
        2 * ∫ v : S2, ∫ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          h (Geometry.Sphere.equatorVec v θ₁ : E3) ∂volume ∂σ := by
    have hθ₂ (v : S2) (θ₁ : ℝ) :
        ∫ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            |Real.sin (θ₂ - θ₁)| * h (Geometry.Sphere.equatorVec v θ₁ : E3) =
          4 * h (Geometry.Sphere.equatorVec v θ₁ : E3) := by
      rw [integral_mul_const, integral_Ioo_two_pi_abs_sin_sub θ₁]
    dsimp only [f]
    simp_rw [hθ₂, integral_const_mul]
    ring
  linarith [hPJ, hLHS, hRHS]

end IntegralGeometry

namespace ConvexBody

open IntegralGeometry
open PaperLib.ConvexBody (projVolumeReal projVolumeReal_def measurable_projVolumeReal)

/-- **3D Crofton plane-perimeter formula**: the unoriented plane kinematic integral of the
`2`-dimensional slice perimeter `croftonPerimeter2D E (K ∩ E)` equals `(π ^ 2 / 2) * S(K)`. -/
theorem crofton_plane_perimeter (K : ConvexBody E3) :
    IntegralGeometry.planeIntegral3D
        (fun E ↦ IntegralGeometry.croftonPerimeter2D E ((K : Set E3) ∩ E)) =
      (Real.pi ^ 2 / 2) * K.surfaceArea3D := by
  rw [planeIntegral3D_def, surfaceArea3D_eq_inv_pi_mul_integral_projArea]
  -- Establish measurability and uniform bound of `u ↦ K.projArea u` on `S2` for any `K`.
  have hprojArea_meas : Measurable (fun u : S2 ↦ K.projArea (u : E3)) := by
    have hfin_orth (u : S2) : finrank ℝ (ℝ ∙ (u : E3))ᗮ = 2 := by
      have h := finrank_direction_planeSubspace3D u 0
      rwa [direction_planeSubspace3D] at h
    let orthProj : S2 → projectionGrassmannian E3 2 := fun u ↦
      ⟨(ℝ ∙ (u : E3))ᗮ.starProjection,
        starProjection_mem_projectionGrassmannian_iff.mpr (hfin_orth u)⟩
    have horthProj_apply : ∀ (u : S2) (x : E3),
        (orthProj u).1 x = x - ⟪(u : E3), x⟫_ℝ • (u : E3) := fun u x ↦ by
      have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hmem : x - ⟪(u : E3), x⟫_ℝ • (u : E3) ∈ (ℝ ∙ (u : E3))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
          real_inner_comm]
        ring
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun y hy ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
        rw [sub_sub_cancel, real_inner_smul_left, hy, mul_zero]
    have hcont_orthProj : Continuous orthProj := by
      refine Continuous.subtype_mk ?_ _
      have heq : (fun u : S2 ↦ (orthProj u).1) = fun u : S2 ↦
          ContinuousLinearMap.id ℝ E3 -
            ContinuousLinearMap.smulRight (innerSL ℝ (u : E3)) (u : E3) := by
        funext u; ext x; simp [horthProj_apply]
      rw [heq]
      have hbil : Continuous (fun p : StrongDual ℝ E3 × E3 ↦
          ContinuousLinearMap.smulRight p.1 p.2) :=
        (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E3) (F := E3)).continuous
      exact continuous_const.sub
        (hbil.comp (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk
          continuous_subtype_val))
    have hproj_eq : (fun u : S2 ↦ K.projArea (u : E3)) =
        fun u : S2 ↦ projVolumeReal 2 (orthProj u).1 K := by
      funext u
      have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hfin : finrank ℝ (ℝ ∙ (u : E3))ᗮ = 2 := hfin_orth u
      let ι : (ℝ ∙ (u : E3))ᗮ → E3 := Subtype.val
      have himg : ((orthProj u).1 '' (K : Set E3)) =
          ι '' (ι ⁻¹' ((ℝ ∙ (u : E3))ᗮ.starProjection '' (K : Set E3))) := by
        ext y; simp only [Set.mem_image, Set.mem_preimage, ι]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨y, hxy ▸ Submodule.starProjection_apply_mem _ x⟩,
            ⟨x, hx, hxy⟩, rfl⟩,
          fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ ↦ ⟨x, hx, hxz.trans hzy⟩⟩
      rw [projVolumeReal_def, K.projArea_def, hu, one_mul]
      conv_rhs => rw [himg]
      rw [isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hfin,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume, measureReal_def]
    rw [hproj_eq]
    exact (measurable_projVolumeReal K).comp hcont_orthProj.measurable
  obtain ⟨R_pa, hR_pa⟩ := K.isCompact.isBounded.subset_closedBall (0 : E3)
  let R_pa' : ℝ := max R_pa 0
  have hR_pa'_nn : 0 ≤ R_pa' := le_max_right R_pa 0
  have hK_pa : (K : Set E3) ⊆ Metric.closedBall 0 R_pa' :=
    hR_pa.trans (Metric.closedBall_subset_closedBall (le_max_left R_pa 0))
  let C_pa : ℝ := R_pa' ^ (finrank ℝ E3 - 1) *
    (Real.pi ^ (((finrank ℝ E3 - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((finrank ℝ E3 - 1 : ℕ) : ℝ) / 2 + 1))
  have hprojArea_bd : ∀ u : S2, ‖K.projArea (u : E3)‖ ≤ C_pa := fun u ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (K.projArea_nonneg (u : E3))]
    have hle := K.projArea_le_norm_mul hR_pa'_nn hK_pa (u : E3)
    rwa [mem_sphere_zero_iff_norm.mp u.2, one_mul] at hle
  let G : S2 → ℝ := fun v ↦ (1 / 2 : ℝ) *
    ∫ w : sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1, K.projArea (w : E3)
      ∂(volume : Measure (ℝ ∙ (v : E3))ᗮ).toSphere
  have hinner (v : S2) :
      ∫ t : ℝ, IntegralGeometry.croftonPerimeter2D (planeSubspace3D v t)
          ((K : Set E3) ∩ planeSubspace3D v t) = G v := by
    have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hfin : finrank ℝ (ℝ ∙ (v : E3))ᗮ = 2 := by
      have h := finrank_direction_planeSubspace3D v 0
      rwa [direction_planeSubspace3D] at h
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ (v : E3))ᗮ :=
      ((stdOrthonormalBasis ℝ (ℝ ∙ (v : E3))ᗮ).reindex (finCongr hfin)).repr.symm
    let C : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦
      {x : EuclideanSpace ℝ (Fin 2) | t • (v : E3) + (e x : E3) ∈ (K : Set E3)}
    have hC_comp (t : ℝ) : IsCompact (C t) := by
      have hiso : Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦ t • (v : E3) + (e x : E3)) :=
        (isometry_add_left (t • (v : E3))).comp (isometry_subtype_coe.comp e.isometry)
      exact hiso.isClosedEmbedding.isCompact_preimage K.isCompact
    have hC_conv (t : ℝ) : Convex ℝ (C t) := by
      intro x hx y hy a b ha hb hab
      change t • (v : E3) + (e (a • x + b • y) : E3) ∈ (K : Set E3)
      have heq : t • (v : E3) + (e (a • x + b • y) : E3) =
          a • (t • (v : E3) + (e x : E3)) + b • (t • (v : E3) + (e y : E3)) := by
        rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
          Submodule.coe_smul, smul_add, smul_add]
        calc t • (v : E3) + (a • (e x : E3) + b • (e y : E3))
            = (a + b) • (t • (v : E3)) + (a • (e x : E3) + b • (e y : E3)) := by
                rw [hab, one_smul]
          _ = a • (t • (v : E3)) + a • (e x : E3) + (b • (t • (v : E3)) + b • (e y : E3)) := by
                rw [add_smul]; abel
      rw [heq]
      exact K.convex hx hy ha hb hab
    have hcr (t : ℝ) :
        IntegralGeometry.croftonPerimeter2D (planeSubspace3D v t)
            ((K : Set E3) ∩ planeSubspace3D v t) =
          croftonPerimeter (C t) := by
      rw [croftonPerimeter2D_inter_self]
      have hp₀ : t • (v : E3) ∈ planeSubspace3D v t := smul_mem_planeSubspace3D v t
      let e' : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (planeSubspace3D v t).direction :=
        e.trans (LinearIsometryEquiv.ofEq _ _ (direction_planeSubspace3D v t).symm)
      have hset_eq : {x : EuclideanSpace ℝ (Fin 2) | t • (v : E3) + (e' x : E3) ∈ (K : Set E3)} =
          C t := rfl
      have hcr' : IsConvexRing2D
          {x : EuclideanSpace ℝ (Fin 2) | t • (v : E3) + (e' x : E3) ∈ (K : Set E3)} := by
        rw [hset_eq]
        exact isConvexRing_of_isCompact_convex (hC_comp t) (hC_conv t)
      exact croftonPerimeter2D_eq_croftonPerimeter_of_isConvexRing2D hp₀ e' hcr'
    simp_rw [hcr]
    obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E3)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hK_sub : (K : Set E3) ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
    let pt (θ s y : ℝ) : E3 := (e (planarRot θ (planarPt s y)) : E3)
    have hpt_norm (θ s y : ℝ) : ‖pt θ s y‖ ^ 2 = s ^ 2 + y ^ 2 := by
      dsimp only [pt]
      change ‖(e (planarRot θ (planarPt s y)) : (ℝ ∙ (v : E3))ᗮ)‖ ^ 2 = s ^ 2 + y ^ 2
      rw [e.norm_map, (planarRot θ).norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [planarPt_apply_zero, planarPt_apply_one, Real.norm_eq_abs, sq_abs]
    have hmem_bound (t θ s y : ℝ) (hm : t • (v : E3) + pt θ s y ∈ (K : Set E3)) :
        t ∈ Set.Icc (-R) R ∧ s ∈ Set.Icc (-R) R ∧ y ∈ Set.Icc (-R) R := by
      have hnorm : ‖t • (v : E3) + pt θ s y‖ ≤ R := mem_closedBall_zero_iff.mp (hK_sub hm)
      have horth : ⟪t • (v : E3), pt θ s y⟫_ℝ = 0 := by
        rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (e (planarRot θ (planarPt s y))).2, mul_zero]
      have hsq : t ^ 2 + s ^ 2 + y ^ 2 ≤ R ^ 2 := by
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        simp only [← sq] at hpyth
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, hpt_norm] at hpyth
        nlinarith [norm_nonneg (t • (v : E3) + pt θ s y)]
      refine ⟨abs_le.mp ((sq_le_sq₀ (abs_nonneg t) hR_pos.le).mp (by
          rw [sq_abs]; nlinarith [sq_nonneg s, sq_nonneg y])),
        abs_le.mp ((sq_le_sq₀ (abs_nonneg s) hR_pos.le).mp (by
          rw [sq_abs]; nlinarith [sq_nonneg t, sq_nonneg y])),
        abs_le.mp ((sq_le_sq₀ (abs_nonneg y) hR_pos.le).mp (by
          rw [sq_abs]; nlinarith [sq_nonneg t, sq_nonneg s]))⟩
    let S_full : Set ((ℝ × ℝ × ℝ) × ℝ) :=
      {p | p.1.1 ∈ Set.Icc (-R) R ∧ p.1.2.1 ∈ Set.Icc 0 Real.pi ∧ p.1.2.2 ∈ Set.Icc (-R) R ∧
        p.2 ∈ Set.Icc (-R) R ∧ p.1.1 • (v : E3) + pt p.1.2.1 p.1.2.2 p.2 ∈ (K : Set E3)}
    have hS_closed : IsClosed S_full := by
      have hcont_pt : Continuous
          (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1 • (v : E3) + pt p.1.2.1 p.1.2.2 p.2) := by
        have h1 : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1 • (v : E3)) :=
          continuous_fst.fst.smul continuous_const
        have hrot : Continuous
            (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ planarRot p.1.2.1 (planarPt p.1.2.2 p.2)) := by
          have heq : (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ planarRot p.1.2.1 (planarPt p.1.2.2 p.2)) =
              fun p ↦ planarPt (p.1.2.2 * Real.cos p.1.2.1 - p.2 * Real.sin p.1.2.1)
                (p.1.2.2 * Real.sin p.1.2.1 + p.2 * Real.cos p.1.2.1) := by
            funext p; exact planarRot_apply_planarPt _ _ _
          rw [heq]
          exact continuous_planarPt.comp
            (((continuous_fst.snd.snd.mul (Real.continuous_cos.comp continuous_fst.snd.fst)).sub
              (continuous_snd.mul (Real.continuous_sin.comp continuous_fst.snd.fst))).prodMk
            ((continuous_fst.snd.snd.mul (Real.continuous_sin.comp continuous_fst.snd.fst)).add
              (continuous_snd.mul (Real.continuous_cos.comp continuous_fst.snd.fst))))
        exact h1.add (continuous_subtype_val.comp (e.continuous.comp hrot))
      have heq_S : S_full =
          ((((fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1) ⁻¹' Set.Icc (-R) R) ∩
            ((fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.1) ⁻¹' Set.Icc 0 Real.pi)) ∩
            ((fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2) ⁻¹' Set.Icc (-R) R) ∩
            (Prod.snd ⁻¹' Set.Icc (-R) R)) ∩
            ((fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1 • (v : E3) + pt p.1.2.1 p.1.2.2 p.2) ⁻¹'
              (K : Set E3)) := by
        ext p; simp only [S_full, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
      rw [heq_S]
      exact ((((isClosed_Icc.preimage continuous_fst.fst).inter
        (isClosed_Icc.preimage continuous_fst.snd.fst)).inter
        (isClosed_Icc.preimage continuous_fst.snd.snd)).inter
        (isClosed_Icc.preimage continuous_snd)).inter
        (K.isClosed.preimage hcont_pt)
    have hS_comp : IsCompact S_full :=
      IsCompact.of_isClosed_subset
        (((isCompact_Icc (a := -R) (b := R)).prod
          ((isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).prod
            (isCompact_Icc (a := -R) (b := R)))).prod
          (isCompact_Icc (a := -R) (b := R)))
        hS_closed (fun ⟨⟨_, _, _⟩, _⟩ hp ↦ ⟨⟨hp.1, ⟨hp.2.1, hp.2.2.1⟩⟩, hp.2.2.2.1⟩)
    let S_proj : Set (ℝ × ℝ × ℝ) := Prod.fst '' S_full
    have hS_proj_comp : IsCompact S_proj := hS_comp.image continuous_fst
    have hS_proj_sub : S_proj ⊆ Set.Icc (-R) R ×ˢ Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R := by
      rintro ⟨t, θ, s⟩ ⟨⟨⟨_, _, _⟩, _⟩, hp, hpeq⟩
      rw [← hpeq]; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hmem_S_proj {t θ s : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
        (t, θ, s) ∈ S_proj ↔ ∃ y : ℝ, t • (v : E3) + pt θ s y ∈ (K : Set E3) := by
      constructor
      · rintro ⟨⟨⟨t', θ', s'⟩, y⟩, hp, hpeq⟩
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (hpeq : (t', θ', s') = (t, θ, s))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨y, hp.2.2.2.2⟩
      · rintro ⟨y, hy⟩
        obtain ⟨ht, hs, hyb⟩ := hmem_bound t θ s y hy
        exact ⟨((t, θ, s), y), ⟨ht, Set.Ioo_subset_Icc_self hθ, hs, hyb, hy⟩, rfl⟩
    have hslice_eq (t : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (s : ℝ) :
        (lineSliceEuler (C t) θ s : ℝ) = S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, θ, s) := by
      rw [lineSliceEuler_of_isCompact_convex (hC_comp t) (hC_conv t) θ s]
      have hiff : s ∈ lineProjCoord θ '' (complexEuclideanEquiv.symm '' C t) ↔
          (t, θ, s) ∈ S_proj := by
        rw [hmem_S_proj hθ]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hsp⟩
          rw [lineProjCoord_eq_inner_polarUnitVec, LinearIsometryEquiv.apply_symm_apply] at hsp
          have hp_eq : planarRot θ (planarPt s (-p 0 * Real.sin θ + p 1 * Real.cos θ)) = p := by
            rw [planarRot_apply_planarPt]
            have hsp' : p 0 * Real.cos θ + p 1 * Real.sin θ = s := by
              rw [← hsp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
              simp [polarUnitVec_apply_zero, polarUnitVec_apply_one, mul_comm]
            rw [← hsp']
            ext i; fin_cases i
            · change (planarPt _ _) 0 = p 0
              rw [planarPt_apply_zero]
              change (p 0 * Real.cos θ + p 1 * Real.sin θ) * Real.cos θ -
                (-p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.sin θ = p 0
              linear_combination p 0 * Real.cos_sq_add_sin_sq θ
            · change (planarPt _ _) 1 = p 1
              rw [planarPt_apply_one]
              change (p 0 * Real.cos θ + p 1 * Real.sin θ) * Real.sin θ +
                (-p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.cos θ = p 1
              linear_combination p 1 * Real.cos_sq_add_sin_sq θ
          refine ⟨-p 0 * Real.sin θ + p 1 * Real.cos θ, ?_⟩
          dsimp only [pt]; rwa [hp_eq]
        · rintro ⟨y, hy⟩
          refine ⟨complexEuclideanEquiv.symm (planarRot θ (planarPt s y)),
            ⟨planarRot θ (planarPt s y), hy, rfl⟩, ?_⟩
          rw [lineProjCoord_eq_inner_polarUnitVec, LinearIsometryEquiv.apply_symm_apply,
            planarRot_apply_planarPt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_two]
          simp only [polarUnitVec_apply_zero, polarUnitVec_apply_one, planarPt_apply_zero,
            planarPt_apply_one, star_trivial]
          linear_combination s * Real.cos_sq_add_sin_sq θ
      by_cases hs : (t, θ, s) ∈ S_proj
      · rw [Set.indicator_of_mem (hiff.mpr hs), Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem (mt hiff.mp hs), Set.indicator_of_notMem hs]
    have hint_S_proj : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
        S_proj.indicator (fun _ ↦ (1 : ℝ)) p)
        (volume.prod ((volume.restrict (Set.Ioo 0 Real.pi)).prod volume)) := by
      have hfin_box :
          (volume.prod ((volume.restrict (Set.Ioo 0 Real.pi)).prod volume))
            (Set.Icc (-R) R ×ˢ (Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R)) < ∞ := by
        rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
        exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
          (ENNReal.mul_lt_top ((measure_mono Set.inter_subset_left).trans_lt
            isCompact_Icc.measure_lt_top) isCompact_Icc.measure_lt_top)
      exact (integrable_indicator_iff hS_proj_comp.measurableSet).mpr
        (integrableOn_const ((measure_mono hS_proj_sub).trans_lt hfin_box).ne)
    have hFubini1 :
        ∫ t : ℝ, croftonPerimeter (C t) =
          ∫ p : ℝ × (ℝ × ℝ), S_proj.indicator (fun _ ↦ (1 : ℝ)) p
            ∂(volume.prod ((volume.restrict (Set.Ioo 0 Real.pi)).prod volume)) := by
      rw [integral_prod _ hint_S_proj]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hint_pair : Integrable (fun q : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, q))
          ((volume.restrict (Set.Ioo 0 Real.pi)).prod volume) := by
        have hbox : (volume.restrict (Set.Ioo 0 Real.pi)).prod volume
            (Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R) < ∞ := by
          rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
          exact ENNReal.mul_lt_top ((measure_mono Set.inter_subset_left).trans_lt
            isCompact_Icc.measure_lt_top) isCompact_Icc.measure_lt_top
        have hsub : {q : ℝ × ℝ | (t, q) ∈ S_proj} ⊆ Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R :=
          fun _ hq ↦ (hS_proj_sub hq).2
        have hm : MeasurableSet {q : ℝ × ℝ | (t, q) ∈ S_proj} :=
          hS_proj_comp.measurableSet.preimage (measurable_const.prodMk measurable_id)
        have hne : ((volume.restrict (Set.Ioo 0 Real.pi)).prod volume)
            {q : ℝ × ℝ | (t, q) ∈ S_proj} ≠ ∞ := ((measure_mono hsub).trans_lt hbox).ne
        rw [show (fun q : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, q)) =
            {q : ℝ × ℝ | (t, q) ∈ S_proj}.indicator (fun _ ↦ (1 : ℝ)) by ext; simp [Set.indicator]]
        exact (integrable_indicator_iff hm).mpr (integrableOn_const hne)
      change croftonPerimeter (C t) =
        ∫ q : ℝ × ℝ, S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, q)
          ∂((volume.restrict (Set.Ioo 0 Real.pi)).prod volume)
      rw [integral_prod _ hint_pair, croftonPerimeter_def]
      exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦
        integral_congr_ae (ae_of_all _ fun s ↦ hslice_eq t hθ s)
    have hint_ts_of (θ : ℝ) :
        Integrable (fun p : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (p.1, θ, p.2))
          (volume.prod volume) := by
      have hm : MeasurableSet {p : ℝ × ℝ | (p.1, θ, p.2) ∈ S_proj} :=
        hS_proj_comp.measurableSet.preimage
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      have hsub : {p : ℝ × ℝ | (p.1, θ, p.2) ∈ S_proj} ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R :=
        fun _ hp ↦ ⟨(hS_proj_sub hp).1, (hS_proj_sub hp).2.2⟩
      have hne : (volume.prod volume) {p : ℝ × ℝ | (p.1, θ, p.2) ∈ S_proj} ≠ ∞ :=
        ((measure_mono hsub).trans_lt (by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
            isCompact_Icc.measure_lt_top)).ne
      rw [show (fun p : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (p.1, θ, p.2)) =
          {p : ℝ × ℝ | (p.1, θ, p.2) ∈ S_proj}.indicator (fun _ ↦ (1 : ℝ)) by
        ext; simp [Set.indicator]]
      exact (integrable_indicator_iff hm).mpr (integrableOn_const hne)
    have hFubini2 :
        ∫ p : ℝ × (ℝ × ℝ), S_proj.indicator (fun _ ↦ (1 : ℝ)) p
            ∂(volume.prod ((volume.restrict (Set.Ioo 0 Real.pi)).prod volume)) =
          ∫ θ in Set.Ioo 0 Real.pi, ∫ t : ℝ, ∫ s : ℝ,
            S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, θ, s) := by
      let μθ := volume.restrict (Set.Ioo (0 : ℝ) Real.pi)
      rw [integral_prod _ (hint_S_proj : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
        S_proj.indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2.1, p.2.2)) (volume.prod (μθ.prod volume)))]
      have hswap1 (t : ℝ) :
          (∫ q : ℝ × ℝ, S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, q.1, q.2) ∂(μθ.prod volume)) =
            ∫ θ in Set.Ioo 0 Real.pi, ∫ s : ℝ, S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, θ, s) := by
        have hm : MeasurableSet {q : ℝ × ℝ | (t, q) ∈ S_proj} :=
          hS_proj_comp.measurableSet.preimage (measurable_const.prodMk measurable_id)
        have hbox : (μθ.prod volume) (Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R) < ∞ := by
          rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
          exact ENNReal.mul_lt_top ((measure_mono Set.inter_subset_left).trans_lt
            isCompact_Icc.measure_lt_top) isCompact_Icc.measure_lt_top
        have hsub : {q : ℝ × ℝ | (t, q) ∈ S_proj} ⊆ Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R :=
          fun _ hq ↦ (hS_proj_sub hq).2
        have hp : Integrable (fun q : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, q.1, q.2))
            (μθ.prod volume) := by
          rw [show (fun q : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, q.1, q.2)) =
              {q : ℝ × ℝ | (t, q) ∈ S_proj}.indicator (fun _ ↦ (1 : ℝ)) by
            ext; simp [Set.indicator]]
          exact (integrable_indicator_iff hm).mpr
            (integrableOn_const ((measure_mono hsub).trans_lt hbox).ne)
        exact integral_prod _ hp
      rw [integral_congr_ae (ae_of_all _ hswap1)]
      have hswap2 :
          Integrable (Function.uncurry fun (t : ℝ) (θ : ℝ) ↦
              ∫ s : ℝ, S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, θ, s))
            (volume.prod μθ) := by
        have hm_S : MeasurableSet {p : (ℝ × ℝ) × ℝ | (p.1.1, p.1.2, p.2) ∈ S_proj} :=
          hS_proj_comp.measurableSet.preimage
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hbox : ((volume.prod μθ).prod volume)
            ((Set.Icc (-R) R ×ˢ Set.Icc 0 Real.pi) ×ˢ Set.Icc (-R) R) < ∞ := by
          rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
            ((measure_mono Set.inter_subset_left).trans_lt isCompact_Icc.measure_lt_top))
            isCompact_Icc.measure_lt_top
        have hsub : {p : (ℝ × ℝ) × ℝ | (p.1.1, p.1.2, p.2) ∈ S_proj} ⊆
            (Set.Icc (-R) R ×ˢ Set.Icc 0 Real.pi) ×ˢ Set.Icc (-R) R :=
          fun _ hp ↦ ⟨⟨(hS_proj_sub hp).1, (hS_proj_sub hp).2.1⟩, (hS_proj_sub hp).2.2⟩
        have hint_12 : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
            S_proj.indicator (fun _ ↦ (1 : ℝ)) (p.1.1, p.1.2, p.2))
            ((volume.prod μθ).prod volume) := by
          rw [show (fun p : (ℝ × ℝ) × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (p.1.1, p.1.2, p.2)) =
              {p : (ℝ × ℝ) × ℝ | (p.1.1, p.1.2, p.2) ∈ S_proj}.indicator (fun _ ↦ (1 : ℝ)) by
            ext; simp [Set.indicator]]
          exact (integrable_indicator_iff hm_S).mpr
            (integrableOn_const ((measure_mono hsub).trans_lt hbox).ne)
        exact hint_12.integral_prod_left
      rw [integral_integral_swap hswap2]
    have hθ_eval {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
        (∫ t : ℝ, ∫ s : ℝ, S_proj.indicator (fun _ ↦ (1 : ℝ)) (t, θ, s)) =
          K.projArea (e (planarRot θ (planarPt 0 1)) : E3) := by
      let w₁ : EuclideanSpace ℝ (Fin 2) := planarRot θ (planarPt 1 0)
      let w₂ : EuclideanSpace ℝ (Fin 2) := planarRot θ (planarPt 0 1)
      let wθ : E3 := (e w₁ : E3)
      let uθ : E3 := (e w₂ : E3)
      have hw₁_norm : ‖w₁‖ = 1 := by
        dsimp only [w₁]
        rw [(planarRot θ).norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two, planarPt_apply_zero,
          planarPt_apply_one]
        norm_num
      have hw₂_norm : ‖w₂‖ = 1 := by
        dsimp only [w₂]
        rw [(planarRot θ).norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two, planarPt_apply_zero,
          planarPt_apply_one]
        norm_num
      have hw₁₂ : ⟪w₁, w₂⟫_ℝ = 0 := by
        dsimp only [w₁, w₂]
        rw [(planarRot θ).inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, planarPt_apply_zero, planarPt_apply_one]
        norm_num
      have huθ : ‖uθ‖ = 1 := by
        change ‖(e w₂ : (ℝ ∙ (v : E3))ᗮ)‖ = 1; rw [e.norm_map, hw₂_norm]
      have hwθ : ‖wθ‖ = 1 := by
        change ‖(e w₁ : (ℝ ∙ (v : E3))ᗮ)‖ = 1; rw [e.norm_map, hw₁_norm]
      have hvwθ : ⟪(v : E3), wθ⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e w₁).2
      have hvuθ : ⟪(v : E3), uθ⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e w₂).2
      have hwθuθ : ⟪wθ, uθ⟫_ℝ = 0 := by
        change ⟪(e w₁ : (ℝ ∙ (v : E3))ᗮ), e w₂⟫_ℝ = 0; rw [e.inner_map_map, hw₁₂]
      have huθ0 : uθ ≠ 0 := by rw [← norm_ne_zero_iff, huθ]; exact one_ne_zero
      have hfin_u : finrank ℝ (ℝ ∙ uθ)ᗮ = 2 := by
        have h := (ℝ ∙ uθ).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton huθ0, finrank_euclideanSpace_fin] at h; omega
      let v_sub : (ℝ ∙ uθ)ᗮ := ⟨(v : E3), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hvuθ⟩
      let w_sub : (ℝ ∙ uθ)ᗮ := ⟨wθ, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hwθuθ⟩
      have hb_sub : Orthonormal ℝ ![v_sub, w_sub] := by
        rw [orthonormal_iff_ite]
        intro i j; fin_cases i <;> fin_cases j
        · simp [v_sub, hv]
        · simp [v_sub, w_sub, Submodule.coe_inner, hvwθ]
        · simp [v_sub, w_sub, Submodule.coe_inner, real_inner_comm, hvwθ]
        · simp [w_sub, hwθ]
      have htop_u : ⊤ ≤ Submodule.span ℝ (Set.range ![v_sub, w_sub]) :=
        (Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hb_sub.linearIndependent, Fintype.card_fin, hfin_u])).ge
      let ob : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ uθ)ᗮ := OrthonormalBasis.mk hb_sub htop_u
      let ψe : (ℝ × ℝ) ≃ᵐ (ℝ ∙ uθ)ᗮ :=
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv.trans
            ob.repr.symm.toHomeomorph.toMeasurableEquiv)
      have hψ_mp : MeasurePreserving ψe (volume.prod volume) volume :=
        (ob.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 2))).comp
          (volume_preserving_finTwoArrow ℝ).symm
      have hψ_apply (t s : ℝ) : ((ψe (t, s) : (ℝ ∙ uθ)ᗮ) : E3) = t • (v : E3) + s • wθ := by
        change ((ob.repr.symm (WithLp.toLp 2 ![t, s]) : (ℝ ∙ uθ)ᗮ) : E3) = _
        rw [repr_symm_fin2_apply]; simp [ob, v_sub, w_sub]
      have hpt_split (s y : ℝ) : pt θ s y = s • wθ + y • uθ := by
        dsimp only [pt, wθ, uθ, w₁, w₂]
        have hlin : planarPt s y = s • planarPt 1 0 + y • planarPt 0 1 := by
          ext i; fin_cases i <;> simp [planarPt_apply_zero, planarPt_apply_one]
        rw [hlin, map_add, map_smul, map_smul, map_add, map_smul, map_smul]; rfl
      let S_u : Set (ℝ ∙ uθ)ᗮ := Subtype.val ⁻¹' ((ℝ ∙ uθ)ᗮ.starProjection '' (K : Set E3))
      have hmem_Su (t s : ℝ) : (t, θ, s) ∈ S_proj ↔ ψe (t, s) ∈ S_u := by
        rw [hmem_S_proj hθ]
        simp only [hpt_split, S_u, Set.mem_preimage, Set.mem_image, hψ_apply]
        constructor
        · rintro ⟨y, hyK⟩
          refine ⟨(t • (v : E3) + s • wθ) + y • uθ, by rwa [← add_assoc] at hyK, ?_⟩
          have hmem_ts : t • (v : E3) + s • wθ ∈ (ℝ ∙ uθ)ᗮ := by
            rw [← hψ_apply t s]; exact (ψe (t, s)).2
          rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hmem_ts,
            Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
        · rintro ⟨x, hxK, hxy⟩
          have hsub := (ℝ ∙ uθ)ᗮ.sub_starProjection_mem_orthogonal x
          rw [hxy, Submodule.orthogonal_orthogonal] at hsub
          obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hsub
          exact ⟨y, by rwa [show t • (v : E3) + (s • wθ + y • uθ) = x by rw [hy]; abel]⟩
      have hind_eq : (fun p : ℝ × ℝ ↦ S_proj.indicator (fun _ ↦ (1 : ℝ)) (p.1, θ, p.2)) =
          fun p : ℝ × ℝ ↦ S_u.indicator (fun _ ↦ (1 : ℝ)) (ψe p) := by
        funext p
        by_cases hp : (p.1, θ, p.2) ∈ S_proj
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hmem_Su p.1 p.2).mp hp)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hmem_Su p.1 p.2).mpr hp)]
      have hcomp_Su : IsCompact S_u := by
        have heq : S_u = (fun x : E3 ↦ (⟨(ℝ ∙ uθ)ᗮ.starProjection x,
            Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ uθ)ᗮ)) '' (K : Set E3) := by
          ext y
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
            fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
        rw [heq]; exact K.isCompact.image ((ℝ ∙ uθ)ᗮ.starProjection.continuous.subtype_mk _)
      rw [← integral_prod _ (hint_ts_of θ), hind_eq,
        hψ_mp.integral_comp' (g := S_u.indicator (fun _ ↦ (1 : ℝ))),
        integral_indicator hcomp_Su.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
        K.projArea_def, huθ, one_mul]
    have hθ_int_eq :
        ∫ θ in Set.Ioo 0 Real.pi, K.projArea (e (planarRot θ (planarPt 0 1)) : E3) = G v := by
      let rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        planarRot (Real.pi / 2)
      let eR : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ (v : E3))ᗮ := rot90.trans e
      have hrot_eq (θ : ℝ) : planarRot θ (planarPt 0 1) = rot90 (polarUnitVec θ) := by
        have hpv : polarUnitVec θ = planarPt (Real.cos θ) (Real.sin θ) := by
          ext i; fin_cases i <;>
            simp [polarUnitVec_apply_zero, polarUnitVec_apply_one, planarPt_apply_zero,
              planarPt_apply_one]
        rw [hpv, planarRot_apply_planarPt]
        dsimp only [rot90]
        rw [planarRot_apply_planarPt]
        ext i; fin_cases i <;>
          simp [planarPt_apply_zero, planarPt_apply_one, Real.cos_pi_div_two,
            Real.sin_pi_div_two]
      have hper (θ : ℝ) :
          K.projArea (e (planarRot (θ + Real.pi) (planarPt 0 1)) : E3) =
            K.projArea (e (planarRot θ (planarPt 0 1)) : E3) := by
        have hneg : planarRot (θ + Real.pi) (planarPt 0 1) = -planarRot θ (planarPt 0 1) := by
          rw [hrot_eq, hrot_eq, ← map_neg]
          congr 1
          ext i; fin_cases i <;>
            simp [polarUnitVec_apply_zero, polarUnitVec_apply_one, Real.cos_add_pi, Real.sin_add_pi]
        rw [hneg, map_neg, Submodule.coe_neg, K.projArea_neg]
      have hmeas_f :
          Measurable (fun θ : ℝ ↦ K.projArea (e (planarRot θ (planarPt 0 1)) : E3)) := by
        let γ : ℝ → S2 := fun θ ↦
          ⟨(e (planarRot θ (planarPt 0 1)) : E3), by
            rw [mem_sphere_zero_iff_norm, hrot_eq θ]
            change ‖(eR (polarUnitVec θ) : (ℝ ∙ (v : E3))ᗮ)‖ = 1
            rw [eR.norm_map, norm_polarUnitVec]⟩
        have hγ_cont : Continuous γ := by
          refine Continuous.subtype_mk ?_ _
          have heq : (fun θ : ℝ ↦ (e (planarRot θ (planarPt 0 1)) : E3)) =
              fun θ ↦ (eR (polarUnitVec θ) : E3) := by
            funext θ; rw [hrot_eq θ]; rfl
          rw [heq]
          exact continuous_subtype_val.comp (eR.continuous.comp continuous_polarUnitVec)
        exact hprojArea_meas.comp hγ_cont.measurable
      have hint_Ioc (a b : ℝ) :
          IntegrableOn (fun θ : ℝ ↦ K.projArea (e (planarRot θ (planarPt 0 1)) : E3))
            (Set.Ioc a b) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound hmeas_f.aestronglyMeasurable C_pa (ae_of_all _ fun θ ↦ ?_)
        let uθ : S2 := ⟨(e (planarRot θ (planarPt 0 1)) : E3), by
          rw [mem_sphere_zero_iff_norm, hrot_eq θ]
          change ‖(eR (polarUnitVec θ) : (ℝ ∙ (v : E3))ᗮ)‖ = 1
          rw [eR.norm_map, norm_polarUnitVec]⟩
        exact hprojArea_bd uθ
      have hsplit :
          ∫ θ in Set.Ioc 0 (2 * Real.pi), K.projArea (e (planarRot θ (planarPt 0 1)) : E3) =
            2 * ∫ θ in Set.Ioo 0 Real.pi, K.projArea (e (planarRot θ (planarPt 0 1)) : E3) := by
        have hIoc_split :
            Set.Ioc 0 (2 * Real.pi) = Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
          (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
        have hshift_int :
            ∫ θ in Set.Ioc Real.pi (2 * Real.pi),
                K.projArea (e (planarRot θ (planarPt 0 1)) : E3) =
              ∫ θ in Set.Ioc 0 Real.pi, K.projArea (e (planarRot θ (planarPt 0 1)) : E3) := by
          have hpre : (fun θ : ℝ ↦ θ + Real.pi) ⁻¹' Set.Ioc Real.pi (2 * Real.pi) =
              Set.Ioc 0 Real.pi := by
            ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          have hmp := measurePreserving_add_right volume Real.pi
          have hcomp := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight Real.pi)
            (fun θ : ℝ ↦ K.projArea (e (planarRot θ (planarPt 0 1)) : E3))
            (Set.Ioc Real.pi (2 * Real.pi))
          rw [hpre] at hcomp
          rw [← hcomp]
          exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hper θ
        rw [hIoc_split, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_Ioc 0 Real.pi) (hint_Ioc Real.pi (2 * Real.pi)),
          hshift_int, ← setIntegral_congr_set Ioo_ae_eq_Ioc, two_mul]
      have hmap_Ioc :
          ∫ θ in Set.Ioc 0 (2 * Real.pi), K.projArea (e (planarRot θ (planarPt 0 1)) : E3) =
            ∫ w : sphere (0 : (ℝ ∙ (v : E3))ᗮ) 1, K.projArea (w : E3)
              ∂(volume : Measure (ℝ ∙ (v : E3))ᗮ).toSphere := by
        rw [integral_toSphere_orth_eq_integral_Ioc_polar v eR hprojArea_meas]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ congrArg K.projArea ?_
        dsimp only [eR]
        rw [LinearIsometryEquiv.trans_apply, ← hrot_eq θ]
      dsimp only [G]
      linarith [hsplit, hmap_Ioc]
    rw [hFubini1, hFubini2, setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦ hθ_eval hθ),
      hθ_int_eq]
  simp_rw [hinner]
  dsimp only [G]
  rw [integral_const_mul, integral_toSphere_integral_orth_toSphere hprojArea_meas hprojArea_bd]
  field_simp [Real.pi_ne_zero]

/-- Closed-ball evaluation of `crofton_plane_perimeter` (`0 ≤ r`):
`planeIntegral3D (fun E ↦ croftonPerimeter2D E (B(x, r) ∩ E)) = 2 * π ^ 3 * r ^ 2`. -/
theorem crofton_plane_perimeter_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    IntegralGeometry.planeIntegral3D
        (fun E ↦ IntegralGeometry.croftonPerimeter2D E
          ((ConvexBody.closedBall x _ hr : Set E3) ∩ E)) =
      2 * Real.pi ^ 3 * r ^ 2 := by
  rw [crofton_plane_perimeter, surfaceArea3D_closedBall]
  ring

/-- Singleton evaluation of `crofton_plane_perimeter`:
`planeIntegral3D (fun E ↦ croftonPerimeter2D E ({x} ∩ E)) = 0`. -/
theorem crofton_plane_perimeter_singleton (x : E3) :
    IntegralGeometry.planeIntegral3D
        (fun E ↦ IntegralGeometry.croftonPerimeter2D E ((singleton x : Set E3) ∩ E)) = 0 := by
  rw [crofton_plane_perimeter, surfaceArea3D_singleton, mul_zero]

end ConvexBody

end
end
