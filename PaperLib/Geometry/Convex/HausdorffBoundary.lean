module

public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.DualCurvature.Measure
public import PaperLib.Geometry.Convex.RadialArea
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Weighted Radial Surface Integrals and Hausdorff Boundary Continuity for Convex Bodies

This module develops weighted radial change-of-variables formulas for integrals over boundaries of
compact convex bodies with respect to the $(n-1)$-dimensional Euclidean Hausdorff measure
`μHE[n - 1]`, outer unit normal convergence under Hausdorff convergence, and a dominated boundary
integral convergence theorem:

- **Pushforward measure and weighted radial change of variables**: for $n \ge 2$ and any compact
  convex body $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, the restriction of
  `μHE[n - 1]` to `frontier K` is the pushforward along `Convex.radialBoundaryMap K` of the
  weighted spherical measure
  $\frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)} \, d\sigma(u)$
  (`Convex.euclideanHausdorffMeasure_image_radialBoundaryMap`,
  `Convex.euclideanHausdorffMeasure_restrict_frontier_eq_map_radial`). This yields exact
  `ENNReal` `lintegral` (`Convex.setLIntegral_frontier_eq_lintegral_radial`), integrability
  (`Convex.integrableOn_frontier_iff_integrable_radial`), and Bochner integral
  (`Convex.setIntegral_frontier_eq_integral_radial`) change-of-variables formulas, the support-
  function Jacobian identity
  $\frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)} = \frac{\rho_K(u)^n}{h_K(\nu)}$
  (`Convex.radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun`), and the radial lower bound
  for nonnegative integrands (`Convex.setIntegral_frontier_ge_integral_radial_of_nonneg`).
- **Outer unit normal and radial-angle convergence**: if $K_m \to K$ in `ConvexBody E` and
  $x_m \to x$ with outer unit normals $\nu_m$ to $K_m$ at $x_m$ and unique outer unit normal $\nu$
  to $K$ at $x$, then $\nu_m \to \nu$ (`ConvexBody.tendsto_outerNormal_of_tendsto_hausdorff`).
  Consequently, for $0 \in \mathrm{int}(K)$, `Convex.radialGaussMap` converges a.e.
  (`Convex.ae_tendsto_radialGaussMap_of_tendsto`), and along countable families
  `Convex.radialCosAngle` converges a.e. (`Convex.ae_tendsto_radialCosAngle_of_tendsto`).
- **Boundary integral and perimeter convergence**: under $K_k \to K$ in
  `ConvexBody (EuclideanSpace ℝ (Fin n))` ($n \ge 2$, $0 \in \mathrm{int}(K)$), uniformly bounded
  measurable integrands $f_k$ converging continuously along boundary sequences $x_k \to x$ satisfy
  $\int_{\partial K_k} f_k \, d\mu_{\mathrm{HE}}^{n-1} \to
  \int_{\partial K} f \, d\mu_{\mathrm{HE}}^{n-1}$
  (`Convex.tendsto_setIntegral_frontier_of_tendsto_hausdorff`), specializing to continuous
  integrands (`Convex.tendsto_setIntegral_frontier_const_fun`) and continuity of the Euclidean
  boundary perimeter (`Convex.tendsto_euclideanHausdorffMeasure_frontier_of_tendsto_hausdorff`).
- **Planar disk boundary moment**: on the planar closed disk
  $\overline{B}(0, R) \subset \mathbb{R}^2$ ($R > 0$),
  `Convex.setIntegral_norm_sq_frontier_closedBall_fin_two` evaluates
  $\int_{\partial B_R} \|x\|^2 \, d\mu_{\mathrm{HE}}^1 = 2\pi R^3$.

## Main declarations

- `Convex.measurableEmbedding_radialBoundaryMap`,
  `Convex.euclideanHausdorffMeasure_image_radialBoundaryMap`,
  `Convex.euclideanHausdorffMeasure_restrict_frontier_eq_map_radial`,
  `Convex.setLIntegral_frontier_eq_lintegral_radial`,
  `Convex.integrableOn_frontier_iff_integrable_radial`,
  `Convex.setIntegral_frontier_eq_integral_radial`,
  `Convex.innerSupportFun_eq_radialFun_mul_radialCosAngle`,
  `Convex.radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun`,
  `Convex.setIntegral_frontier_ge_integral_radial_of_nonneg`.
- `ConvexBody.tendsto_outerNormal_of_tendsto_hausdorff`,
  `Convex.tendstoUniformly_innerSupportFun_of_tendsto`,
  `Convex.tendstoUniformly_radialBoundaryMap_of_tendsto`,
  `Convex.ae_tendsto_radialGaussMap_of_tendsto`,
  `Convex.ae_tendsto_radialCosAngle_of_tendsto`.
- `Convex.tendsto_setIntegral_frontier_of_tendsto_hausdorff`,
  `Convex.tendsto_setIntegral_frontier_const_fun`,
  `Convex.tendsto_euclideanHausdorffMeasure_frontier_of_tendsto_hausdorff`.
- `Convex.setIntegral_norm_sq_frontier_closedBall_fin_two`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology Function TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Weighted radial surface integral change of variables -/

namespace Convex

section RadialBoundaryMeasure

private lemma ne_zero_of_mem_unit_sphere {E : Type*} [NormedAddCommGroup E]
    (u : sphere (0 : E) 1) : (u : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma normDet_radial_tangent {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u g : E} (hu : ‖u‖ = 1) (hgu : ⟪g, u⟫ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (T : W →ₗ[ℝ] E) (hT_orth : ∀ w, ⟪u, T w⟫ = 0)
    (hW1 : 1 ≤ finrank ℝ W) (hdim : finrank ℝ W + 1 = finrank ℝ E) :
    (LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T).normDet =
      ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) * T.normDet := by
  let U : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hT_mem : ∀ w, T w ∈ U := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hT_orth w)
  let T₀ : W →ₗ[ℝ] U := T.codRestrict U hT_mem
  have hU_dim : finrank ℝ U = finrank ℝ W := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hu), ← hdim] at h
    exact Nat.add_right_cancel (by rw [add_comm] at h; exact h)
  let S : U →ₗ[ℝ] E :=
    LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp U.subtype) u + ρ • U.subtype
  have hcomp :
      LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T = S ∘ₗ T₀ := by
    ext w
    simp [S, T₀]
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq T₀ S hU_dim.symm, LinearMap.normDet_codRestrict]
  congr 1
  let A : U →L[ℝ] ℝ := (ρ⁻¹ • innerSL ℝ g).comp U.subtypeL
  have hS_eq : S = ρ • ((LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
      (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap ∘ₗ A.normalGraphL.toLinearMap) := by
    ext v
    have h1 : S v = ⟪g, (v : E)⟫ • u + ρ • (v : E) := rfl
    have h2 : (ρ • ((LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap ∘ₗ A.normalGraphL.toLinearMap)) v =
        ρ • (A v • u + (v : E)) := by
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        A.coe_normalGraphL, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
        Submodule.coe_subtype]
      have hfst : ((WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
          (TauCeti.normalGraphEmbedding A v)).1 = A v :=
        TauCeti.normalGraphEmbedding_fst A v
      have hsnd : ((WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
          (TauCeti.normalGraphEmbedding A v)).2 = v :=
        TauCeti.normalGraphEmbedding_snd A v
      rw [hfst, hsnd]
    rw [h1, h2, smul_add, smul_smul]
    congr 1
    have hAv : A v = ρ⁻¹ * ⟪g, (v : E)⟫ := rfl
    rw [hAv, mul_inv_cancel_left₀ hρ.ne']
  let P : WithLp 2 (ℝ × U) →ₗᵢ[ℝ] E :=
    { toLinearMap := (LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
      norm_map' := fun p ↦ by
        rcases p with ⟨⟨t, v⟩⟩
        have hvu : ⟪u, (v : E)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖t • u + (v : E)‖ ^ 2 = ‖WithLp.toLp 2 (t, v)‖ ^ 2
        rw [@norm_add_sq_real, inner_smul_left, hvu, mul_zero, mul_zero, add_zero, norm_smul, hu,
          mul_one, WithLp.prod_norm_sq_eq_of_L2]
        rfl }
  have hS_normDet : S.normDet = ρ ^ finrank ℝ U * Real.sqrt (1 + ‖A‖ ^ 2) := by
    have hP : (P : WithLp 2 (ℝ × U) →ₗ[ℝ] E) ∘ₗ A.normalGraphL.toLinearMap =
        (LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
          (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap ∘ₗ A.normalGraphL.toLinearMap := rfl
    have hP_dom : (P.toLinearMap.domRestrict A.normalGraphL.toLinearMap.range).normDet = 1 :=
      (P.comp A.normalGraphL.toLinearMap.range.subtypeₗᵢ).normDet_eq_one
    rw [hS_eq, LinearMap.normDet_smul, Real.norm_of_nonneg hρ.le, ← hP, LinearMap.normDet_comp,
      show ((↑P : WithLp 2 (ℝ × U) →ₗ[ℝ] E).domRestrict
        A.normalGraphL.toLinearMap.range).normDet = 1 from hP_dom,
      one_mul, ContinuousLinearMap.normDet_normalGraphL]
  have hgU : g ∈ U := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hgu
  have hA_norm : ‖A‖ = ρ⁻¹ * ‖g‖ := by
    let gU : U := ⟨g, hgU⟩
    have hA_eq : A = innerSL ℝ (ρ⁻¹ • gU) := by
      ext v
      change ρ⁻¹ * ⟪g, (v : E)⟫ = ⟪ρ⁻¹ • gU, v⟫
      rw [inner_smul_left]
      rfl
    rw [hA_eq, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    rfl
  rw [hS_normDet, hU_dim, hA_norm]
  have hpow : ρ ^ finrank ℝ W = ρ ^ (finrank ℝ W - 1) * ρ := by
    conv_lhs => rw [← Nat.sub_add_cancel hW1, pow_succ]
  rw [hpow, mul_assoc]
  congr 1
  rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (sq_nonneg ρ)]
  congr 1
  field_simp [hρ.ne']
  rw [Real.sq_sqrt (sq_nonneg ρ)]

private lemma lipschitzWith_stereoInvFunAux_comp_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    LipschitzWith 1 (stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → E)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ : E := stereoInvFunAux v (w₁ : E)
  set p₂ : E := stereoInvFunAux v (w₂ : E)
  have hnorm₁ : ‖p₁‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₁.2)
  have hnorm₂ : ‖p₂‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₂.2)
  have hw₁v : ⟪(w₁ : E), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₁.2
  have hw₂v : ⟪(w₂ : E), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₂.2
  have hvw₁ : ⟪v, (w₁ : E)⟫ = 0 := by rw [real_inner_comm]; exact hw₁v
  have hvw₂ : ⟪v, (w₂ : E)⟫ = 0 := by rw [real_inner_comm]; exact hw₂v
  set a₁ : ℝ := ‖(w₁ : E)‖ ^ 2 + 4
  set a₂ : ℝ := ‖(w₂ : E)‖ ^ 2 + 4
  have ha₁_pos : 0 < a₁ := by positivity
  have ha₂_pos : 0 < a₂ := by positivity
  have hinner : ⟪p₁, p₂⟫ =
      (a₁ * a₂)⁻¹ * (16 * ⟪(w₁ : E), (w₂ : E)⟫ +
        (‖(w₁ : E)‖ ^ 2 - 4) * (‖(w₂ : E)‖ ^ 2 - 4)) := by
    have hp₁ :
        p₁ = a₁⁻¹ • ((4 : ℝ) • (w₁ : E) + (‖(w₁ : E)‖ ^ 2 - 4) • v) :=
      stereoInvFunAux_apply (v := v) (w₁ : E)
    have hp₂ :
        p₂ = a₂⁻¹ • ((4 : ℝ) • (w₂ : E) + (‖(w₂ : E)‖ ^ 2 - 4) • v) :=
      stereoInvFunAux_apply (v := v) (w₂ : E)
    rw [hp₁, hp₂, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hw₁v, hvw₂,
      real_inner_self_eq_norm_sq, hv]
    simp only [RCLike.conj_to_real]
    field_simp [ha₁_pos.ne', ha₂_pos.ne']
    ring
  have hdist_sq :
      ‖p₁ - p₂‖ ^ 2 = (16 / (a₁ * a₂)) * ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [@norm_sub_sq_real, @norm_sub_sq_real, hnorm₁, hnorm₂, hinner]
    dsimp only [a₁, a₂]
    field_simp [ha₁_pos.ne', ha₂_pos.ne']
    ring
  have hle_sq : ‖p₁ - p₂‖ ^ 2 ≤ ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [hdist_sq]
    have h16 : 16 / (a₁ * a₂) ≤ 1 := by
      rw [div_le_one (mul_pos ha₁_pos ha₂_pos)]
      have h1 : 4 ≤ a₁ := by dsimp only [a₁]; linarith [sq_nonneg ‖(w₁ : E)‖]
      have h2 : 4 ≤ a₂ := by dsimp only [a₂]; linarith [sq_nonneg ‖(w₂ : E)‖]
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) h16
  exact le_of_sq_le_sq hle_sq (norm_nonneg _)

private lemma lintegral_radial_chart {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hs : MeasurableSet s)
    (hvs : ∀ u ∈ s, (u : EuclideanSpace ℝ (Fin n)) ≠ v) :
    μHE[n - 1] (radialBoundaryMap K '' s) =
      ∫⁻ u in s, ENNReal.ofReal ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) /
        radialCosAngle K u) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let W := (ℝ ∙ v)ᗮ
  set ψ : W → E := stereoInvFunAux v ∘ ((↑) : W → E)
  set ψS : W → sphere (0 : E) 1 := fun w ↦ ⟨ψ w, stereoInvFunAux_mem hv w.2⟩
  set φ : W → E := fun w ↦ radialBoundaryMap K (ψS w)
  have hW_dim : finrank ℝ W = n - 1 := by
    have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hv), finrank_euclideanSpace_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  have hW_pos : 1 ≤ finrank ℝ W := by omega
  have hdim_sum : finrank ℝ W + 1 = finrank ℝ E := by
    rw [hW_dim, finrank_euclideanSpace_fin]; omega
  have hψ_diff : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have hψ_inj : Injective ψ := Function.LeftInverse.injective (stereo_right_inv hv)
  have hψS_inj : Injective ψS := fun w₁ w₂ h ↦ hψ_inj (congrArg Subtype.val h)
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_stereoInvFunAux_comp_coe hv
  obtain ⟨C, hC⟩ := lipschitzWith_radialBoundaryMap hK hconv h0
  have hφ_lip : LipschitzWith (C * 1) φ := by
    refine hC.comp ?_
    exact LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Subtype.dist_eq]
      exact hψ_lip.dist_le_mul w₁ w₂
  have hψ_norm : ∀ w : W, ‖ψ w‖ = 1 := fun w ↦
    mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.2)
  have hψ_orth : ∀ w : W, ∀ ξ : W, ⟪ψ w, fderiv ℝ ψ w ξ⟫ = 0 := fun w ξ ↦
    IsLocalExtr.inner_fderiv_eq_zero
      (Or.inl (Eventually.of_forall fun y ↦ (hψ_norm w).trans_le (hψ_norm y).symm.le)) ξ
  set t : Set W := ψS ⁻¹' s
  have hψS_cont : Continuous ψS := hψ_diff.continuous.subtype_mk _
  have ht_meas : MeasurableSet t := hs.preimage hψS_cont.measurable
  have hψS_img : ψS '' t = s := by
    refine image_preimage_eq_of_subset fun u hu ↦ ?_
    refine ⟨stereoToFun v (u : E), Subtype.ext ?_⟩
    exact congrArg Subtype.val (stereo_left_inv hv (hvs u hu))
  have hφ_img : φ '' t = radialBoundaryMap K '' s := by
    rw [show φ = radialBoundaryMap K ∘ ψS from rfl, image_comp, hψS_img]
  have hφ_injOn : InjOn φ t :=
    ((injective_radialBoundaryMap hK h0).comp hψS_inj).injOn
  have harea_φ :=
    hφ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image ht_meas hφ_injOn
  rw [hW_dim, hφ_img] at harea_φ
  let G : E → ℝ≥0∞ := fun x ↦
    if hx : x ∈ sphere (0 : E) 1 then
      ENNReal.ofReal ((radialFun K x) ^ (n - 1) / radialCosAngle K ⟨x, hx⟩)
    else 0
  have hψ_img_coe : ψ '' t = ((↑) : sphere (0 : E) 1 → E) '' s := by
    rw [show ψ = ((↑) : sphere (0 : E) 1 → E) ∘ ψS from rfl, image_comp, hψS_img]
  have harea_ψ := hψ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul ht_meas hψ_inj.injOn G
  rw [hW_dim, hψ_img_coe] at harea_ψ
  have hRHS_eq :
      ∫⁻ y in ((↑) : sphere (0 : E) 1 → E) '' s, G y ∂μHE[n - 1] =
        ∫⁻ u in s, ENNReal.ofReal ((radialFun K (u : E)) ^ (n - 1) / radialCosAngle K u)
          ∂(volume : Measure E).toSphere := by
    have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
    rw [finrank_euclideanSpace_fin] at hrest
    have hs_sub : ((↑) : sphere (0 : E) 1 → E) '' s ⊆ sphere (0 : E) 1 := by
      rintro _ ⟨u, _, rfl⟩; exact u.2
    have hemb : MeasurableEmbedding ((↑) : sphere (0 : E) 1 → E) :=
      MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
    have h1 : (μHE[n - 1] : Measure E).restrict (((↑) : sphere (0 : E) 1 → E) '' s) =
        ((volume : Measure E).toSphere.restrict s).map ((↑) : sphere (0 : E) 1 → E) := by
      rw [← Measure.restrict_restrict_of_subset hs_sub, hrest]
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply hemb.measurable hA,
        Measure.map_apply hemb.measurable (hA.inter (hemb.measurableSet_image.mpr hs)),
        Measure.restrict_apply (hA.preimage hemb.measurable)]
      congr 1
      ext u
      simp
    rw [h1, hemb.lintegral_map]
    refine setLIntegral_congr_fun hs fun u _ ↦ ?_
    simp only [G, u.2, ↓reduceDIte]
    rfl
  rw [← hRHS_eq, harea_ψ, ← harea_φ]
  have hae_diff : ∀ᵐ w ∂(volume.restrict t), DifferentiableAt ℝ (radialExt K) (ψ w) := by
    set N : Set (sphere (0 : E) 1) := {u | ¬ DifferentiableAt ℝ (radialExt K) (u : E)}
    have hN_meas : MeasurableSet N :=
      ((measurableSet_of_differentiableAt ℝ (radialExt K)).preimage measurable_subtype_coe).compl
    have hN_zero : (volume : Measure E).toSphere N = 0 :=
      ae_iff.mp (ae_differentiableAt_radialExt hK hconv h0)
    have hN_haus : μHE[n - 1] (((↑) : sphere (0 : E) 1 → E) '' N) = 0 := by
      have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
      rw [finrank_euclideanSpace_fin] at hrest
      have hsub : ((↑) : sphere (0 : E) 1 → E) '' N ⊆ sphere (0 : E) 1 := by
        rintro _ ⟨u, _, rfl⟩; exact u.2
      have hmeas_img : MeasurableSet (((↑) : sphere (0 : E) 1 → E) '' N) :=
        (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr
          hN_meas
      calc μHE[n - 1] (((↑) : sphere (0 : E) 1 → E) '' N)
          = (μHE[n - 1] : Measure E).restrict (sphere (0 : E) 1)
              (((↑) : sphere (0 : E) 1 → E) '' N) := by
            rw [Measure.restrict_apply hmeas_img, inter_eq_left.mpr hsub]
        _ = (volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)
              (((↑) : sphere (0 : E) 1 → E) '' N) := by rw [hrest]
        _ = (volume : Measure E).toSphere N := by
            rw [Measure.map_apply measurable_subtype_coe hmeas_img,
              preimage_image_eq _ Subtype.val_injective]
        _ = 0 := hN_zero
    set B : Set W := ψS ⁻¹' N
    have hB_meas : MeasurableSet B := hN_meas.preimage hψS_cont.measurable
    have hB_area := hψ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hB_meas
      hψ_inj.injOn
    rw [hW_dim] at hB_area
    have hψB_sub : ψ '' B ⊆ ((↑) : sphere (0 : E) 1 → E) '' N := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨ψS w, hw, rfl⟩
    have hB_int_zero : ∫⁻ w in B, ENNReal.ofReal (fderiv ℝ ψ w).normDet = 0 := by
      rw [hB_area]
      exact measure_mono_null hψB_sub hN_haus
    have hB_ae_zero := (setLIntegral_eq_zero_iff' hB_meas
      ((ContinuousLinearMap.continuous_normDet.measurable.comp
        (measurable_fderiv ℝ ψ)).ennreal_ofReal.aemeasurable)).mp hB_int_zero
    have hB_ae : ∀ᵐ w ∂(volume : Measure W), w ∉ B := by
      filter_upwards [hB_ae_zero] with w hw hwB
      have hinj_w : Injective (fderiv ℝ ψ w) := injective_fderiv_stereoInvFunAux_comp_coe hv w
      have hpos_w : 0 < (fderiv ℝ ψ w).normDet := lt_of_le_of_ne
        (fderiv ℝ ψ w).normDet_nonneg (Ne.symm fun h0' ↦
          (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0') (LinearMap.ker_eq_bot.mpr hinj_w))
      exact (ENNReal.ofReal_pos.mpr hpos_w).ne' (hw hwB)
    exact ae_restrict_of_ae (hB_ae.mono fun w hw ↦ not_not.mp hw)
  refine setLIntegral_congr_fun_ae ht_meas ?_
  filter_upwards [(ae_restrict_iff' ht_meas).mp hae_diff] with w hdw hw_mem
  have hd : DifferentiableAt ℝ (radialExt K) (ψ w) := hdw hw_mem
  set u : sphere (0 : E) 1 := ψS w
  set ρ : ℝ := radialFun K (u : E)
  have hρ_pos : 0 < ρ := radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialExt K) (u : E))
  have hgu : ⟪g, (u : E)⟫ = 0 := inner_fderiv_radialExt_self K u
  have hφ_eq_ext : φ = fun y ↦ radialExt K (ψ y) • ψ y := funext fun y ↦ by
    simp only [φ, radialBoundaryMap_def, ψS, radialExt_of_mem_sphere K (hψ_norm y)]
  have hφ_fderiv : fderiv ℝ φ w =
      ((fderiv ℝ (radialExt K) (ψ w)).comp (fderiv ℝ ψ w)).smulRight (ψ w) +
        ρ • fderiv ℝ ψ w := by
    have hcomp : HasFDerivAt (fun y ↦ radialExt K (ψ y))
        ((fderiv ℝ (radialExt K) (ψ w)).comp (fderiv ℝ ψ w)) w :=
      hd.hasFDerivAt.comp w (hψ_diff w).hasFDerivAt
    have hsmul := hcomp.smul (hψ_diff w).hasFDerivAt
    change HasFDerivAt (fun y ↦ radialExt K (ψ y) • ψ y)
      (radialExt K (ψ w) • fderiv ℝ ψ w +
        ((fderiv ℝ (radialExt K) (ψ w)).comp (fderiv ℝ ψ w)).smulRight (ψ w)) w at hsmul
    rw [hφ_eq_ext, hsmul.fderiv, radialExt_of_mem_sphere K (hψ_norm w), add_comm]
  have hφ_lin : (fderiv ℝ φ w : W →ₗ[ℝ] E) =
      LinearMap.smulRight
          ((innerSL ℝ g).toLinearMap.comp (fderiv ℝ ψ w : W →ₗ[ℝ] E)) (u : E) +
        ρ • (fderiv ℝ ψ w : W →ₗ[ℝ] E) := by
    rw [hφ_fderiv]
    apply LinearMap.ext
    intro ξ
    change
      fderiv ℝ (radialExt K) (ψ w) (fderiv ℝ ψ w ξ) • ψ w + ρ • fderiv ℝ ψ w ξ =
        ⟪g, fderiv ℝ ψ w ξ⟫ • (u : E) + ρ • fderiv ℝ ψ w ξ
    rw [← InnerProductSpace.toDual_symm_apply]
  have hnormDet_φ : (fderiv ℝ φ w).normDet =
      ρ ^ (n - 1) / radialCosAngle K u * (fderiv ℝ ψ w).normDet := by
    have h1 := normDet_radial_tangent (u := (u : E)) (g := g) (hψ_norm w) hgu hρ_pos
      (fderiv ℝ ψ w : W →ₗ[ℝ] E) (hψ_orth w) hW_pos hdim_sum
    have h1' : (fderiv ℝ φ w).normDet =
        ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) *
          (fderiv ℝ ψ w).normDet := by
      simpa only [← hφ_lin] using h1
    rw [h1', radialCosAngle_eq_of_toDual hd, hW_dim]
    have hpow : ρ ^ (n - 1) = ρ ^ (n - 1 - 1) * ρ := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1), pow_succ]
    congr 1
    change ρ ^ (n - 1 - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) =
      ρ ^ (n - 1) / (ρ / Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2))
    rw [hpow]
    have hsq_pos : 0 < Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hρ_pos.ne', hsq_pos.ne']
  have hG_val : G (ψ w) = ENNReal.ofReal (ρ ^ (n - 1) / radialCosAngle K u) := by
    have hmem : ψ w ∈ sphere (0 : E) 1 := stereoInvFunAux_mem hv w.2
    simp only [G, hmem, ↓reduceDIte]
    rfl
  rw [hnormDet_φ, hG_val, mul_comm (ρ ^ (n - 1) / radialCosAngle K u),
    ENNReal.ofReal_mul (fderiv ℝ ψ w).normDet_nonneg]

/-- **Subset Euclidean radial surface area formula (`ENNReal` `lintegral` form)**: for $n \ge 2$,
any compact convex body $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, and any measurable
subset $s \subseteq S^{n-1}$, writing $\Phi_K(u) = \rho_K(u) u$ for `radialBoundaryMap K`,
$$\mu_{\mathrm{HE}}^{n-1}(\Phi_K(s)) = \int_s
  \mathrm{ofReal}\!\left(\frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)}\right) d\sigma(u).$$ -/
theorem euclideanHausdorffMeasure_image_radialBoundaryMap {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hs : MeasurableSet s) :
    μHE[n - 1] (radialBoundaryMap K '' s) =
      ∫⁻ u in s,
        ENNReal.ofReal ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) /
          radialCosAngle K u)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let v : E := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : ‖v‖ = 1 := by rw [PiLp.norm_single]; simp
  have hvneg : v ≠ -v := fun h ↦ by
    have h2 := congrArg (‖· + v‖) h
    simp [← two_smul ℝ v, norm_smul, hv] at h2
  let t : Set (sphere (0 : E) 1) := {u | (u : E) = v}
  have ht : MeasurableSet t := measurableSet_eq_fun measurable_subtype_coe measurable_const
  have hinj : Injective (radialBoundaryMap K) := injective_radialBoundaryMap hK h0
  have hdisj_s : Disjoint (s ∩ t) (s ∩ tᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hmeas_tc : MeasurableSet (radialBoundaryMap K '' (s ∩ tᶜ)) := by
    obtain ⟨C, hC⟩ := lipschitzWith_radialBoundaryMap hK hconv h0
    exact (hC.continuous.isClosedEmbedding hinj).measurableEmbedding.measurableSet_image.mpr
      (hs.inter ht.compl)
  rw [← inter_union_compl s t, image_union,
    measure_union (disjoint_image_of_injective hinj hdisj_s) hmeas_tc,
    lintegral_radial_chart hn hK hconv h0 (v := -v) (by simpa using hv) (hs.inter ht)
      (fun u hu ↦ hu.2.symm ▸ hvneg),
    lintegral_radial_chart hn hK hconv h0 hv (hs.inter ht.compl) (fun u hu ↦ hu.2),
    lintegral_union (hs.inter ht.compl) hdisj_s]

/-- For a compact convex set $K \subseteq E$ in a proper real normed space with
$0 \in \mathrm{int}(K)$, `Convex.radialBoundaryMap K` is a measurable embedding of the unit sphere
into $E$. -/
theorem measurableEmbedding_radialBoundaryMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) :
    MeasurableEmbedding (radialBoundaryMap K) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨_, hC⟩ := lipschitzWith_radialBoundaryMap hK hconv h0
  exact (hC.continuous.isClosedEmbedding (injective_radialBoundaryMap hK h0)).measurableEmbedding

private lemma measurable_radial_surface_density {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u) :=
  ((isStarBody_of_isCompact_convex hK hconv h0).continuous_radialFun.measurable.pow_const
    (n - 1)).div (measurable_radialCosAngle hK hconv h0)

private lemma radial_surface_density_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u :=
  div_pos (pow_pos (radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)) _)
    (radialCosAngle_pos hK h0 u)

private lemma toSphere_absolutelyContinuous_withDensity_radial {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≪
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity
        (fun u ↦ ENNReal.ofReal
          ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)) := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal
      ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)
  have hw_meas : Measurable w := (measurable_radial_surface_density hK hconv h0).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun s hs hws ↦ ?_
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hw_meas] at hws
  have hzero : ∀ᵐ u ∂(σ.restrict s), False := by
    filter_upwards [hws] with u hu
    have hpos : 0 < w u := ENNReal.ofReal_pos.mpr (radial_surface_density_pos hK h0 u)
    exact hpos.ne' hu
  rw [ae_iff] at hzero
  simpa [Measure.restrict_apply_univ] using hzero

/-- **Pushforward measure representation of Euclidean surface measure on a convex boundary**: for
$n \ge 2$ and any compact convex set $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, the
restriction of `μHE[n - 1]` to `frontier K` equals the pushforward along `radialBoundaryMap K` of
the spherical measure weighted by $\rho_K(u)^{n-1} / \cos\phi_K(u)$. -/
theorem euclideanHausdorffMeasure_restrict_frontier_eq_map_radial {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier K) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity
        (fun u ↦ ENNReal.ofReal
          ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u))).map
        (radialBoundaryMap K) := by
  have hemb := measurableEmbedding_radialBoundaryMap hK hconv h0
  ext t ht
  have hs : MeasurableSet (radialBoundaryMap K ⁻¹' t) := hemb.measurable ht
  rw [Measure.restrict_apply ht, Measure.map_apply hemb.measurable ht, withDensity_apply _ hs,
    ← euclideanHausdorffMeasure_image_radialBoundaryMap hn hK hconv h0 hs,
    Set.image_preimage_eq_inter_range, range_radialBoundaryMap hK hconv h0]

private lemma measurable_ofReal_radial_surface_density {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ENNReal.ofReal
        ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)) :=
  (measurable_radial_surface_density hK hconv h0).ennreal_ofReal

private lemma ofReal_radial_surface_density_lt_top {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      ENNReal.ofReal
        ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u) < ⊤ :=
  ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top

/-- **Weighted radial `lintegral` change-of-variables formula**: for $n \ge 2$, any compact convex
set $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, and any measurable
$g : \mathbb{R}^n \to \mathbb{R}_{\ge 0}^\infty$,
$$\int_{\partial K} g(x) \, d\mu_{\mathrm{HE}}^{n-1}(x) =
  \int_{S^{n-1}} g(\rho_K(u) u) \,
    \mathrm{ofReal}\!\left(\frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)}\right) d\sigma(u).$$ -/
theorem setLIntegral_frontier_eq_lintegral_radial {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in frontier K, g x ∂μHE[n - 1] =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (radialBoundaryMap K u) *
          ENNReal.ofReal
            ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hemb := measurableEmbedding_radialBoundaryMap hK hconv h0
  rw [euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn hK hconv h0,
    hemb.lintegral_map]
  change (∫⁻ u, (g ∘ radialBoundaryMap K) u ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_ofReal_radial_surface_density hK hconv h0) (hg.comp hemb.measurable)]
  congr 1
  ext u
  exact mul_comm _ _

/-- **Integrability equivalence for boundary and radial surface integrals**: for $n \ge 2$, any
compact convex set $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, and any
$f : \mathbb{R}^n \to \mathbb{R}$, $f$ is integrable on `frontier K` with respect to `μHE[n - 1]`
if and only if $u \mapsto f(\rho_K(u) u) \frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)}$ is integrable on
$S^{n-1}$. -/
theorem integrableOn_frontier_iff_integrable_radial {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IntegrableOn f (frontier K) μHE[n - 1] ↔
      Integrable
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          f (radialBoundaryMap K u) *
            ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hemb := measurableEmbedding_radialBoundaryMap hK hconv h0
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn hK hconv h0,
    hemb.integrable_map_iff,
    integrable_withDensity_iff (measurable_ofReal_radial_surface_density hK hconv h0)
      (ofReal_radial_surface_density_lt_top K)]
  refine integrable_congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (radial_surface_density_pos hK h0 u).le]

/-- **Weighted radial Bochner integral change-of-variables formula**: for $n \ge 2$, any compact
convex set $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, and any
$f : \mathbb{R}^n \to \mathbb{R}$,
$$\int_{\partial K} f(x) \, d\mu_{\mathrm{HE}}^{n-1}(x) =
  \int_{S^{n-1}} f(\rho_K(u) u) \, \frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)} \, d\sigma(u).$$ -/
theorem setIntegral_frontier_eq_integral_radial {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in frontier K, f x ∂μHE[n - 1] =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (radialBoundaryMap K u) *
          ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hemb := measurableEmbedding_radialBoundaryMap hK hconv h0
  rw [euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn hK hconv h0,
    hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_radial_surface_density hK hconv h0)
      (ofReal_radial_surface_density_lt_top K)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (radial_surface_density_pos hK h0 u).le, smul_eq_mul, mul_comm]

/-- For a convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$, at any differentiability point
$u \in S_E$ of `radialExt (K : Set E)` and any outer unit normal $\nu$ to $K$ at
`radialBoundaryMap (K : Set E) u`, the support function satisfies
$h_K(\nu) = \rho_K(u) \cos\phi_K(u)$. -/
theorem innerSupportFun_eq_radialFun_mul_radialCosAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {u : sphere (0 : E) 1}
    (hd : DifferentiableAt ℝ (radialExt (K : Set E)) u.1) {ν : E}
    (hν : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) ν) :
    K.innerSupportFun ν = radialFun (K : Set E) u.1 * radialCosAngle (K : Set E) u := by
  have hcos : radialCosAngle (K : Set E) u = ⟪u.1, ν⟫ :=
    radialCosAngle_eq_inner_of_support K.isCompact h0 hd hν.norm_eq_one fun y hy ↦ by
      rw [inner_sub_left, sub_nonpos, real_inner_comm ν y, real_inner_comm ν _]
      exact hν.inner_le hy
  have hsupp : K.innerSupportFun ν = ⟪radialBoundaryMap (K : Set E) u, ν⟫ :=
    le_antisymm
      (K.innerSupportFun_le_iff.mpr fun y hy ↦ by
        rw [real_inner_comm ν y, real_inner_comm ν _]
        exact hν.inner_le hy)
      (K.inner_le_innerSupportFun ν hν.mem)
  rw [hsupp, radialBoundaryMap_def, real_inner_smul_left, hcos]

/-- For a convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$, any exponent $m \ge 1$, any
differentiability point $u \in S_E$ of `radialExt (K : Set E)`, and any outer unit normal $\nu$ to
$K$ at `radialBoundaryMap (K : Set E) u`,
$$\frac{\rho_K(u)^{m-1}}{\cos\phi_K(u)} = \frac{\rho_K(u)^m}{h_K(\nu)}.$$ -/
theorem radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} (hm : 1 ≤ m) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {u : sphere (0 : E) 1}
    (hd : DifferentiableAt ℝ (radialExt (K : Set E)) u.1) {ν : E}
    (hν : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) ν) :
    radialFun (K : Set E) u.1 ^ (m - 1) / radialCosAngle (K : Set E) u =
      radialFun (K : Set E) u.1 ^ m / K.innerSupportFun ν := by
  have hρ_pos : 0 < radialFun (K : Set E) u.1 :=
    radialFun_pos_of_zero_mem_interior K.isCompact h0 (ne_zero_of_mem_unit_sphere u)
  have hm' : m = (m - 1) + 1 := by omega
  rw [innerSupportFun_eq_radialFun_mul_radialCosAngle K h0 hd hν]
  conv_rhs => rw [hm', pow_succ, mul_comm (radialFun (K : Set E) u.1 ^ (m - 1))]
  rw [mul_div_mul_left _ _ hρ_pos.ne']

/-- **Radial lower bound for nonnegative boundary integrals**: for $n \ge 2$, any compact convex
set $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, and any function
$f : \mathbb{R}^n \to \mathbb{R}$ that is nonnegative and integrable on `frontier K` with respect
to `μHE[n - 1]`,
$$\int_{S^{n-1}} f(\rho_K(u) u) \, \rho_K(u)^{n-1} \, d\sigma(u) \le
  \int_{\partial K} f(x) \, d\mu_{\mathrm{HE}}^{n-1}(x).$$ -/
theorem setIntegral_frontier_ge_integral_radial_of_nonneg {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_nonneg : ∀ x ∈ frontier K, 0 ≤ f x)
    (hf_int : IntegrableOn f (frontier K) μHE[n - 1]) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (radialBoundaryMap K u) * (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
    ∫ x in frontier K, f x ∂μHE[n - 1] := by
  rw [setIntegral_frontier_eq_integral_radial hn hK hconv h0 f]
  have hint_rhs := (integrableOn_frontier_iff_integrable_radial hn hK hconv h0 f).mp hf_int
  have hmem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      radialBoundaryMap K u ∈ frontier K := fun u ↦
    range_radialBoundaryMap hK hconv h0 ▸ mem_range_self u
  have hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (radialBoundaryMap K u) * (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) ≤
        f (radialBoundaryMap K u) *
          ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u) := by
    intro u
    have hcos_pos : 0 < radialCosAngle K u := radialCosAngle_pos hK h0 u
    have hcos_le : radialCosAngle K u ≤ 1 := radialCosAngle_le_one K u
    have hρ_nonneg : 0 ≤ (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) :=
      pow_nonneg (radialFun_nonneg K _) _
    refine mul_le_mul_of_nonneg_left ?_ (hf_nonneg _ (hmem u))
    exact (le_div_iff₀ hcos_pos).mpr (mul_le_of_le_one_right hρ_nonneg hcos_le)
  have hnonneg_lhs : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ f (radialBoundaryMap K u) * (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) :=
    fun u ↦ mul_nonneg (hf_nonneg _ (hmem u)) (pow_nonneg (radialFun_nonneg K _) _)
  have hlhs_eq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (radialBoundaryMap K u) * (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1)) =
      fun u ↦ (f (radialBoundaryMap K u) *
        ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)) *
        radialCosAngle K u := by
    ext u
    have hcos_ne : radialCosAngle K u ≠ 0 := (radialCosAngle_pos hK h0 u).ne'
    field_simp [hcos_ne]
  have hint_lhs : Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (radialBoundaryMap K u) * (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    refine hint_rhs.mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · rw [hlhs_eq]
      exact hint_rhs.aestronglyMeasurable.mul
        (measurable_radialCosAngle hK hconv h0).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hnonneg_lhs u)]
      exact hle u
  exact integral_mono hint_lhs hint_rhs hle

end RadialBoundaryMeasure

end Convex

/-! ### Section 2: Outer unit normal and radial-angle convergence under Hausdorff convergence -/

namespace ConvexBody

section OuterNormalConvergence

/-- **Outer unit normal convergence under Hausdorff convergence**: if $K_m \to K$ in
`ConvexBody E`, $x_m \to x$ in $E$, $\nu_m$ is eventually an outer unit normal to $K_m$ at $x_m$,
and $\nu$ is the unique outer unit normal to $K$ at $x$, then $\nu_m \to \nu$. -/
theorem tendsto_outerNormal_of_tendsto_hausdorff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E} {xseq νseq : ι → E} {x ν : E}
    (hK : Tendsto Kseq l (𝓝 K)) (hx : Tendsto xseq l (𝓝 x))
    (hν_seq : ∀ᶠ m in l, (Kseq m).IsOuterNormal (xseq m) (νseq m))
    (hν : K.IsOuterNormal x ν) (huniq : ∀ w : E, K.IsOuterNormal x w → w = ν) :
    Tendsto νseq l (𝓝 ν) := by
  refine (isCompact_sphere (0 : E) 1).tendsto_nhds_of_unique_mapClusterPt
    (hν_seq.mono fun m hm ↦ mem_sphere_zero_iff_norm.mpr hm.norm_eq_one) fun w hw_mem hw ↦ ?_
  apply huniq
  exact isOuterNormal_iff.mpr ⟨hν.mem_frontier, mem_sphere_zero_iff_norm.mp hw_mem, fun y hy ↦ by
  let yseq : ι → E := fun m ↦
    ((Kseq m).isCompact.exists_infDist_eq_dist (Kseq m).nonempty y).choose
  have hy_mem : ∀ m, yseq m ∈ (Kseq m : Set E) := fun m ↦
    ((Kseq m).isCompact.exists_infDist_eq_dist (Kseq m).nonempty y).choose_spec.1
  have hy_dist : ∀ m, dist y (yseq m) = Metric.infDist y (Kseq m : Set E) := fun m ↦
    ((Kseq m).isCompact.exists_infDist_eq_dist (Kseq m).nonempty y).choose_spec.2.symm
  have hy_tend : Tendsto yseq l (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hK ε hε] with m hm
    rw [dist_comm, hy_dist m]
    have hinf : Metric.infDist y (Kseq m : Set E) ≤
        Metric.hausdorffDist (K : Set E) (Kseq m : Set E) :=
      Metric.infDist_le_hausdorffDist_of_mem hy ConvexBody.hausdorffEDist_ne_top
    rw [ConvexBody.hausdorffDist_coe, dist_comm] at hinf
    exact hinf.trans_lt hm
  let l' : Filter ι := l ⊓ comap νseq (𝓝 w)
  have : l'.NeBot := by
    rw [MapClusterPt, ClusterPt] at hw
    rw [neBot_inf_comap_iff_map, inf_comm]
    exact hw
  have hν' : Tendsto νseq l' (𝓝 w) := tendsto_comap.mono_left inf_le_right
  have hx' : Tendsto xseq l' (𝓝 x) := hx.mono_left inf_le_left
  have hy' : Tendsto yseq l' (𝓝 y) := hy_tend.mono_left inf_le_left
  have hle' : ∀ᶠ m in l', ⟪νseq m, yseq m⟫ ≤ ⟪νseq m, xseq m⟫ :=
    (hν_seq.mono fun m hm ↦ hm.inner_le (hy_mem m)).filter_mono inf_le_left
  exact le_of_tendsto_of_tendsto (hν'.inner hy') (hν'.inner hx') hle'⟩

end OuterNormalConvergence

end ConvexBody

namespace Convex

section UniformAndRadialConvergence

/-- Uniform convergence of `ConvexBody.innerSupportFun` on the unit sphere under Hausdorff
convergence in `ConvexBody E`. -/
theorem tendstoUniformly_innerSupportFun_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E} (hK : Tendsto Kseq l (𝓝 K)) :
    TendstoUniformly (fun m (u : sphere (0 : E) 1) ↦ (Kseq m).innerSupportFun u.1)
      (fun u ↦ K.innerSupportFun u.1) l := by
  simpa only [supportFun_eq_innerSupportFun] using tendstoUniformly_supportFun_of_tendsto hK

/-- Uniform convergence of `Convex.radialBoundaryMap` on the unit sphere under Hausdorff
convergence $K_m \to K$ with $0 \in \mathrm{int}(K)$. -/
theorem tendstoUniformly_radialBoundaryMap_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E} (hK : Tendsto Kseq l (𝓝 K))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    TendstoUniformly (fun m (u : sphere (0 : E) 1) ↦ radialBoundaryMap (Kseq m : Set E) u)
      (fun u ↦ radialBoundaryMap (K : Set E) u) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_radialFun_of_tendsto hK h0) ε hε] with m hm u
  rw [dist_eq_norm, radialBoundaryMap_def, radialBoundaryMap_def, ← sub_smul, norm_smul,
    norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
  exact hm u

/-- Almost-everywhere convergence of the radial Gauss map `Convex.radialGaussMap` under Hausdorff
convergence $K_m \to K$ with $0 \in \mathrm{int}(K)$. -/
theorem ae_tendsto_radialGaussMap_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E} (hK : Tendsto Kseq l (𝓝 K))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∀ᵐ u : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      Tendsto (fun m ↦ (radialGaussMap (Kseq m) u : E)) l (𝓝 (radialGaussMap K u : E)) := by
  have hev0 : ∀ᶠ m in l, (0 : E) ∈ interior (Kseq m : Set E) :=
    (eventually_isOriginConvexBody_of_tendsto hK h0).mono fun _ hm ↦ hm.zero_mem_interior
  have hrb := tendstoUniformly_radialBoundaryMap_of_tendsto hK h0
  filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
  refine ConvexBody.tendsto_outerNormal_of_tendsto_hausdorff hK (hrb.tendsto_at u)
    (hev0.mono fun m hm ↦ isOuterNormal_radialGaussMap (Kseq m) hm u)
    (isOuterNormal_radialGaussMap K h0 u) fun w hw ↦ ?_
  have hw_eq := eq_of_isOuterNormal_radialBoundaryMap_of_differentiableAt K h0 hu
    (v₁ := ⟨w, mem_sphere_zero_iff_norm.mpr hw.norm_eq_one⟩)
    (v₂ := radialGaussMap K u) hw (isOuterNormal_radialGaussMap K h0 u)
  exact congrArg Subtype.val hw_eq

/-- Almost-everywhere convergence of `Convex.radialCosAngle` along any countable
Hausdorff-convergent family $K_m \to K$ with $0 \in \mathrm{int}(K)$. -/
theorem ae_tendsto_radialCosAngle_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {ι : Type*} [Countable ι] {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E} (hK : Tendsto Kseq l (𝓝 K))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∀ᵐ u : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      Tendsto (fun m ↦ radialCosAngle (Kseq m : Set E) u) l
        (𝓝 (radialCosAngle (K : Set E) u)) := by
  have hev0 : ∀ᶠ m in l, (0 : E) ∈ interior (Kseq m : Set E) :=
    (eventually_isOriginConvexBody_of_tendsto hK h0).mono fun _ hm ↦ hm.zero_mem_interior
  have hae_all : ∀ᵐ u : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      ∀ m : ι, (0 : E) ∈ interior (Kseq m : Set E) →
        DifferentiableAt ℝ (radialExt (Kseq m : Set E)) u.1 := by
    rw [ae_all_iff]
    intro m
    by_cases h0m : (0 : E) ∈ interior (Kseq m : Set E)
    · exact (ae_differentiableAt_radialExt_of_finiteDimensional (Kseq m) h0m).mono fun _ hu _ ↦ hu
    · exact ae_of_all _ fun _ h ↦ absurd h h0m
  filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0,
    ae_tendsto_radialGaussMap_of_tendsto hK h0, hae_all] with u hu hgauss hall
  have hcos_K : radialCosAngle (K : Set E) u = ⟪u.1, (radialGaussMap K u : E)⟫ := by
    have hnor := isOuterNormal_radialGaussMap K h0 u
    exact radialCosAngle_eq_inner_of_support K.isCompact h0 hu hnor.norm_eq_one fun y hy ↦ by
      rw [inner_sub_left, sub_nonpos, real_inner_comm (radialGaussMap K u).1 y,
        real_inner_comm (radialGaussMap K u).1 _]
      exact hnor.inner_le hy
  have hcos_seq : ∀ᶠ m in l,
      radialCosAngle (Kseq m : Set E) u = ⟪u.1, (radialGaussMap (Kseq m) u : E)⟫ := by
    filter_upwards [hev0] with m hm
    have hnor := isOuterNormal_radialGaussMap (Kseq m) hm u
    exact radialCosAngle_eq_inner_of_support (Kseq m).isCompact hm (hall m hm) hnor.norm_eq_one
      fun y hy ↦ by
        rw [inner_sub_left, sub_nonpos, real_inner_comm (radialGaussMap (Kseq m) u).1 y,
          real_inner_comm (radialGaussMap (Kseq m) u).1 _]
        exact hnor.inner_le hy
  rw [hcos_K]
  exact (tendsto_const_nhds.inner hgauss).congr' (hcos_seq.mono fun _ h ↦ h.symm)

end UniformAndRadialConvergence

/-! ### Section 3: Dominated boundary integral convergence and perimeter continuity -/

section BoundaryIntegralConvergence

private lemma frontier_nonempty_convexBody {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (frontier (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  let E := EuclideanSpace ℝ (Fin n)
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hclopen : IsClopen (K : Set E) := isClopen_iff_frontier_eq_empty.mpr h
  have huniv : (K : Set E) = univ :=
    (isClopen_iff.mp hclopen).resolve_left K.nonempty.ne_empty
  obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall (0 : E)
  let e : E := EuclideanSpace.single ⟨0, by omega⟩ (max R 0 + 1)
  have he_mem : e ∈ closedBall (0 : E) R := hR (huniv ▸ mem_univ e)
  rw [mem_closedBall_zero_iff] at he_mem
  have hnorm : ‖e‖ = max R 0 + 1 := by
    dsimp only [e]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  linarith [le_max_left R 0]

private lemma radial_surface_density_le_of_ball_bounds {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {r R : ℝ} (hr : 0 < r)
    (hrK : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ (K : Set (EuclideanSpace ℝ (Fin n))))
    (hKR : (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hd : DifferentiableAt ℝ (radialExt (K : Set (EuclideanSpace ℝ (Fin n)))) u.1) :
    (radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) ^ (n - 1) /
        radialCosAngle (K : Set (EuclideanSpace ℝ (Fin n))) u ≤
      R ^ n / r := by
  let E := EuclideanSpace ℝ (Fin n)
  have h0 : (0 : E) ∈ interior (K : Set E) :=
    interior_mono hrK (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr))
  set ν : E := (radialGaussMap K u).1
  have hν : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) ν :=
    isOuterNormal_radialGaussMap K h0 u
  rw [radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun hn K h0 hd hν]
  have hρ_le : radialFun (K : Set E) u.1 ≤ R := by
    have hmem : radialBoundaryMap (K : Set E) u ∈ closedBall (0 : E) R := hKR hν.mem
    simpa [mem_closedBall_zero_iff, norm_radialBoundaryMap] using hmem
  have hr_le_h : r ≤ K.innerSupportFun ν := by
    have hmem : r • ν ∈ (K : Set E) := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, hν.norm_eq_one, mul_one]
    have hle := K.inner_le_innerSupportFun ν hmem
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hν.norm_eq_one, one_pow, mul_one] at hle
  have hρ_nonneg : 0 ≤ radialFun (K : Set E) u.1 := radialFun_nonneg _ _
  calc (radialFun (K : Set E) u.1) ^ n / K.innerSupportFun ν
      ≤ R ^ n / K.innerSupportFun ν :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ_nonneg hρ_le n) (hr.le.trans hr_le_h)
    _ ≤ R ^ n / r :=
        div_le_div_of_nonneg_left (pow_nonneg (hρ_nonneg.trans hρ_le) n) hr hr_le_h

/-- **Dominated boundary integral convergence under Hausdorff convergence**: let $n \ge 2$, let
$K_k \to K$ in `ConvexBody (EuclideanSpace ℝ (Fin n))` with $0 \in \mathrm{int}(K)$, and let
$f_k, f : \mathbb{R}^n \to \mathbb{R}$ be such that each $f_k$ is `AEStronglyMeasurable` and
uniformly bounded by $C$ almost everywhere on `frontier K_k` with respect to `μHE[n - 1]`, and
$f_k(x_k) \to f(x)$ whenever $x_k \in \partial K_k$ converges to $x \in \partial K$. Then
$$\int_{\partial K_k} f_k(x) \, d\mu_{\mathrm{HE}}^{n-1}(x) \longrightarrow
  \int_{\partial K} f(x) \, d\mu_{\mathrm{HE}}^{n-1}(x).$$ -/
theorem tendsto_setIntegral_frontier_of_tendsto_hausdorff {n : ℕ} (hn : 2 ≤ n)
    {Kseq : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n))}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hK : Tendsto Kseq atTop (𝓝 K))
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hfseq_meas : ∀ k, AEStronglyMeasurable (fseq k)
      ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Kseq k : Set (EuclideanSpace ℝ (Fin n))))))
    (hfseq_bound : ∀ k, ∀ᵐ x ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Kseq k : Set (EuclideanSpace ℝ (Fin n)))), |fseq k x| ≤ C)
    (hf_conv : ∀ x ∈ frontier (K : Set (EuclideanSpace ℝ (Fin n))),
      ∀ xseq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ k, xseq k ∈ frontier (Kseq k : Set (EuclideanSpace ℝ (Fin n)))) →
        Tendsto xseq atTop (𝓝 x) →
        Tendsto (fun k ↦ fseq k (xseq k)) atTop (𝓝 (f x))) :
    Tendsto
      (fun k ↦ ∫ x in frontier (Kseq k : Set (EuclideanSpace ℝ (Fin n))), fseq k x ∂μHE[n - 1])
      atTop
      (𝓝 (∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))), f x ∂μHE[n - 1])) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure E).toSphere
  let Fseq : ℕ → sphere (0 : E) 1 → ℝ := fun k u ↦
    fseq k (radialBoundaryMap (Kseq k : Set E) u) *
      ((radialFun (Kseq k : Set E) u.1) ^ (n - 1) / radialCosAngle (Kseq k : Set E) u)
  let F : sphere (0 : E) 1 → ℝ := fun u ↦
    f (radialBoundaryMap (K : Set E) u) *
      ((radialFun (K : Set E) u.1) ^ (n - 1) / radialCosAngle (K : Set E) u)
  obtain ⟨r, hr, R, _, hballs⟩ :=
    eventually_closedBall_subset_and_subset_closedBall_of_tendsto hK h0
  have hev0 : ∀ᶠ k in atTop, (0 : E) ∈ interior (Kseq k : Set E) :=
    hballs.mono fun k hk ↦
      interior_mono hk.1 (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr))
  have hF_meas : ∀ᶠ k in atTop, AEStronglyMeasurable (Fseq k) σ := by
    filter_upwards [hev0] with k h0k
    have hemb := measurableEmbedding_radialBoundaryMap (Kseq k).isCompact (Kseq k).convex h0k
    have hmap := euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn (Kseq k).isCompact
      (Kseq k).convex h0k
    have hac := toSphere_absolutelyContinuous_withDensity_radial (Kseq k).isCompact
      (Kseq k).convex h0k
    have hcomp : AEStronglyMeasurable (fseq k ∘ radialBoundaryMap (Kseq k : Set E)) σ := by
      have h1 : AEStronglyMeasurable (fseq k)
          ((σ.withDensity (fun u ↦ ENNReal.ofReal
            ((radialFun (Kseq k : Set E) u.1) ^ (n - 1) / radialCosAngle (Kseq k : Set E) u))).map
            (radialBoundaryMap (Kseq k : Set E))) := hmap ▸ hfseq_meas k
      exact ((hemb.aestronglyMeasurable_map_iff.mp h1).mono_ac hac)
    exact hcomp.mul (measurable_radial_surface_density (Kseq k).isCompact (Kseq k).convex
      h0k).aestronglyMeasurable
  have hF_bound : ∀ᶠ k in atTop, ∀ᵐ u ∂σ, ‖Fseq k u‖ ≤ max C 0 * (R ^ n / r) := by
    filter_upwards [hballs, hev0] with k hbk h0k
    have hemb := measurableEmbedding_radialBoundaryMap (Kseq k).isCompact (Kseq k).convex h0k
    have hmap := euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn (Kseq k).isCompact
      (Kseq k).convex h0k
    have hac := toSphere_absolutelyContinuous_withDensity_radial (Kseq k).isCompact
      (Kseq k).convex h0k
    have hfb_w : ∀ᵐ u ∂(σ.withDensity (fun u ↦ ENNReal.ofReal
        ((radialFun (Kseq k : Set E) u.1) ^ (n - 1) / radialCosAngle (Kseq k : Set E) u))),
        |fseq k (radialBoundaryMap (Kseq k : Set E) u)| ≤ C :=
      ae_of_ae_map hemb.measurable.aemeasurable (hmap ▸ hfseq_bound k)
    have hfb : ∀ᵐ u ∂σ, |fseq k (radialBoundaryMap (Kseq k : Set E) u)| ≤ C := hac hfb_w
    filter_upwards [hfb, ae_differentiableAt_radialExt_of_finiteDimensional (Kseq k) h0k] with
      u hfu hdu
    have hdens_pos := radial_surface_density_pos (Kseq k).isCompact h0k u
    have hdens_le := radial_surface_density_le_of_ball_bounds (by omega : 1 ≤ n) hr hbk.1 hbk.2 hdu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdens_pos.le]
    exact mul_le_mul (hfu.trans (le_max_left C 0)) hdens_le hdens_pos.le (le_max_right C 0)
  have hF_tend : ∀ᵐ u ∂σ, Tendsto (fun k ↦ Fseq k u) atTop (𝓝 (F u)) := by
    have hrb := tendstoUniformly_radialBoundaryMap_of_tendsto hK h0
    have hrf := tendstoUniformly_radialFun_of_tendsto hK h0
    let p : ℕ → E := fun k ↦ (frontier_nonempty_convexBody hn (Kseq k)).choose
    have hp : ∀ k, p k ∈ frontier (Kseq k : Set E) := fun k ↦
      (frontier_nonempty_convexBody hn (Kseq k)).choose_spec
    filter_upwards [ae_tendsto_radialCosAngle_of_tendsto hK h0] with u hcos
    let xseq : ℕ → E := fun k ↦
      if (0 : E) ∈ interior (Kseq k : Set E) then radialBoundaryMap (Kseq k : Set E) u else p k
    have hxseq_mem : ∀ k, xseq k ∈ frontier (Kseq k : Set E) := fun k ↦ by
      dsimp only [xseq]
      split_ifs with h0k
      · exact range_radialBoundaryMap (Kseq k).isCompact (Kseq k).convex h0k ▸ mem_range_self u
      · exact hp k
    have hxseq_ev : xseq =ᶠ[atTop] fun k ↦ radialBoundaryMap (Kseq k : Set E) u :=
      hev0.mono fun k h0k ↦ by simp only [xseq, h0k, ↓reduceIte]
    have hxseq_tend : Tendsto xseq atTop (𝓝 (radialBoundaryMap (K : Set E) u)) :=
      (hrb.tendsto_at u).congr' (hxseq_ev.mono fun _ h ↦ h.symm)
    have hxK_mem : radialBoundaryMap (K : Set E) u ∈ frontier (K : Set E) :=
      range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u
    have hf_u : Tendsto (fun k ↦ fseq k (radialBoundaryMap (Kseq k : Set E) u)) atTop
        (𝓝 (f (radialBoundaryMap (K : Set E) u))) :=
      (hf_conv _ hxK_mem xseq hxseq_mem hxseq_tend).congr'
        (hxseq_ev.mono fun k hk ↦ by rw [hk])
    have hpow : Tendsto (fun k ↦ (radialFun (Kseq k : Set E) u.1) ^ (n - 1)) atTop
        (𝓝 ((radialFun (K : Set E) u.1) ^ (n - 1))) :=
      (hrf.tendsto_at u).pow (n - 1)
    have hcos_ne : radialCosAngle (K : Set E) u ≠ 0 := (radialCosAngle_pos K.isCompact h0 u).ne'
    exact hf_u.mul (hpow.div hcos hcos_ne)
  have hint_tend : Tendsto (fun k ↦ ∫ u, Fseq k u ∂σ) atTop (𝓝 (∫ u, F u ∂σ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0 * (R ^ n / r))
      hF_meas hF_bound (integrable_const _) hF_tend
  rw [setIntegral_frontier_eq_integral_radial hn K.isCompact K.convex h0 f]
  refine hint_tend.congr' ?_
  filter_upwards [hev0] with k h0k
  exact (setIntegral_frontier_eq_integral_radial hn (Kseq k).isCompact (Kseq k).convex h0k
    (fseq k)).symm

/-- **Boundary integral convergence for a fixed continuous integrand**: if $n \ge 2$,
$K_k \to K$ in `ConvexBody (EuclideanSpace ℝ (Fin n))` with $0 \in \mathrm{int}(K)$, and
$f : \mathbb{R}^n \to \mathbb{R}$ is continuous, then
$$\int_{\partial K_k} f(x) \, d\mu_{\mathrm{HE}}^{n-1}(x) \longrightarrow
  \int_{\partial K} f(x) \, d\mu_{\mathrm{HE}}^{n-1}(x).$$ -/
theorem tendsto_setIntegral_frontier_const_fun {n : ℕ} (hn : 2 ≤ n)
    {Kseq : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n))}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hK : Tendsto Kseq atTop (𝓝 K)) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Tendsto
      (fun k ↦ ∫ x in frontier (Kseq k : Set (EuclideanSpace ℝ (Fin n))), f x ∂μHE[n - 1])
      atTop
      (𝓝 (∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))), f x ∂μHE[n - 1])) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨r, _, R₀, _, hballs⟩ :=
    eventually_closedBall_subset_and_subset_closedBall_of_tendsto hK h0
  rw [Filter.eventually_atTop] at hballs
  obtain ⟨N, hN⟩ := hballs
  have hRad : ∀ k : ℕ, ∃ R_k : ℝ, (Kseq k : Set E) ⊆ closedBall (0 : E) R_k := fun k ↦
    (Kseq k).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun k ↦ (hRad k).choose)
  have hsub : ∀ k, (Kseq k : Set E) ⊆ closedBall (0 : E) R := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).2.trans (closedBall_subset_closedBall (le_max_left _ _))
    · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle : (hRad k).choose ≤ R :=
        (Finset.le_sup' (f := fun j ↦ (hRad j).choose) hmem).trans (le_max_right _ _)
      exact (hRad k).choose_spec.trans (closedBall_subset_closedBall hle)
  obtain ⟨C, _, hC⟩ := ((isCompact_closedBall (0 : E) R).image hf.abs).isBounded.exists_pos_norm_le
  refine tendsto_setIntegral_frontier_of_tendsto_hausdorff hn h0 hK (C := C)
    (fun _ ↦ hf.aestronglyMeasurable) (fun k ↦ ?_) (fun x _ xseq _ hxseq ↦
      (hf.tendsto x).comp hxseq)
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hx_mem : x ∈ closedBall (0 : E) R :=
    hsub k ((Kseq k).isClosed.closure_eq ▸ frontier_subset_closure hx)
  have hle := hC |f x| ⟨x, hx_mem, rfl⟩
  simpa [Real.norm_eq_abs] using hle

/-- **Continuity of Euclidean perimeter under Hausdorff convergence**: for $n \ge 2$, if
$K_k \to K$ in `ConvexBody (EuclideanSpace ℝ (Fin n))` with $0 \in \mathrm{int}(K)$, then
$$(\mu_{\mathrm{HE}}^{n-1}(\partial K_k)).\mathrm{toReal} \longrightarrow
  (\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal}.$$ -/
theorem tendsto_euclideanHausdorffMeasure_frontier_of_tendsto_hausdorff {n : ℕ} (hn : 2 ≤ n)
    {Kseq : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n))}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hK : Tendsto Kseq atTop (𝓝 K)) :
    Tendsto
      (fun k ↦ (μHE[n - 1] (frontier (Kseq k : Set (EuclideanSpace ℝ (Fin n))))).toReal)
      atTop
      (𝓝 ((μHE[n - 1] (frontier (K : Set (EuclideanSpace ℝ (Fin n))))).toReal)) := by
  have h := tendsto_setIntegral_frontier_const_fun hn h0 hK (f := fun _ ↦ (1 : ℝ)) continuous_const
  simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] using h

end BoundaryIntegralConvergence

/-! ### Section 4: Non-vacuity witness on $\mathbb{R}^2$ -/

section Witness

/-- Non-vacuity witness: for any closed disk $\overline{B}(0, R) \subset \mathbb{R}^2$ ($R > 0$),
the weighted radial surface integral formula evaluates
$\int_{\partial B_R} \|x\|^2 \, d\mu_{\mathrm{HE}}^1(x) = 2 \pi R^3$. -/
theorem setIntegral_norm_sq_frontier_closedBall_fin_two {R : ℝ} (hR : 0 < R) :
    ∫ x in frontier ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hR.le :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))),
      ‖x‖ ^ 2 ∂μHE[1] = 2 * Real.pi * R ^ 3 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let K : ConvexBody E := ConvexBody.closedBall (0 : E) _ hR.le
  have hK_coe : (K : Set E) = closedBall (0 : E) R := ConvexBody.coe_closedBall 0 _ hR.le
  have h0 : (0 : E) ∈ interior (K : Set E) := by
    rw [hK_coe]
    exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hR)
  have hint := setIntegral_frontier_eq_integral_radial (n := 2) le_rfl K.isCompact K.convex h0
    (fun x ↦ ‖x‖ ^ 2)
  rw [show (2 - 1 : ℕ) = 1 from rfl] at hint
  rw [hint]
  have hfun : (fun u : sphere (0 : E) 1 ↦
      ‖radialBoundaryMap (K : Set E) u‖ ^ 2 *
        ((radialFun (K : Set E) (u : E)) ^ 1 / radialCosAngle (K : Set E) u)) =
      fun _ ↦ R ^ 3 := by
    ext u
    rw [norm_radialBoundaryMap, hK_coe, pow_one,
      radialFun_closedBall hR.le (norm_eq_of_mem_sphere u),
      radialCosAngle_closedBall_fin_two hR u, div_one]
    ring
  rw [hfun, integral_const, smul_eq_mul]
  have huniv : ((volume : Measure E).toSphere univ).toReal = 2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hsimp :
        (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi := by
      norm_num [Real.Gamma_one]
    rw [Nat.cast_ofNat, hsimp, ENNReal.toReal_ofReal (by positivity)]
  change ((volume : Measure E).toSphere univ).toReal * R ^ 3 = 2 * Real.pi * R ^ 3
  rw [huniv]

end Witness

end Convex
