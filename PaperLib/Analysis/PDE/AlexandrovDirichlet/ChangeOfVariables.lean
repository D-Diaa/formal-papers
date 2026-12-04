/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.VagueContinuity
public import TauCeti.MeasureTheory.Function.AreaFormula.Real

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Cone
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.Analysis.Convex.MongeAmpere.Transport
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# `C^{1,1}` Area Formula, Singular Examples, and Alexandrov Change of Variables

Let `E` be a finite-dimensional real inner product space equipped with its Borel σ-algebra and
Lebesgue measure `volume`. This module establishes four complementary results for Aleksandrov
Monge–Ampère measures on open domains `Ω ⊆ E`:

1. **`C^{1,1}` representation and area formula**: for a convex `C¹` function `u` on `Ω` with
   locally Lipschitz gradient `∇ u`, the Monge–Ampère measure has density `det D²u` with respect to
   `volume.restrict Ω`, the gradient image satisfies the area formula
   `∫⁻ x in A, ENNReal.ofReal (fderiv ℝ (∇ u) x).det = volume (∇ u '' A)` on every null-measurable
   `A ⊆ Ω`, and strong convexity `D²u ≥ c I` yields `c ^ n • volume.restrict Ω ≤ MA_u`.
2. **Canonical singular Monge–Ampère measures**: explicit computations for the cone
   `x ↦ M * ‖x - x₀‖` (Dirac mass at the vertex) and the hyperplane ridge
   `x ↦ (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * |⟪x, e⟫ - c|` (Lebesgue measure plus `(n - 1)`-dimensional
   Hausdorff measure along the ridge hyperplane).
3. **Unweighted and gradient-weighted Alexandrov change of variables**: for a convex Aleksandrov
   solution `u` of `weightedMongeAmpereMeasure ϑ Ω u = f dx` on an open set `Ω`, the subgradient
   image `∂u(Ω)` is Borel measurable and every bounded Borel function `H` satisfies
   `∫ x in Ω, H (∇ u x) * f x = ∫ p in ∂u(Ω), H p * ϑ p`.
4. **Non-vacuity and sharpness witnesses**: a positive `EuclideanSpace ℝ (Fin 2)` quadratic witness
   for Alexandrov change of variables and a zero-dimensional sharpness counterexample showing that
   `[Nontrivial E]` is necessary for superadditivity of `mongeAmpereMeasure`.

## Main declarations

* `TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det_of_locallyLipschitzOn`: `C^{1,1}` density
  representation `MA_u = (det D²u) dx` on `Ω`.
* `TauCeti.setLIntegral_det_fderiv_gradient_eq_volume_image`: area formula for the gradient of a
  convex `C^{1,1}` function on null-measurable subsets of `Ω`.
* `TauCeti.smul_volume_restrict_le_mongeAmpereMeasure_of_locallyLipschitzOn`: strongly convex
  `C^{1,1}` Monge–Ampère lower bound `c ^ n • volume.restrict Ω ≤ MA_u`.
* `TauCeti.mongeAmpereMeasure_ite_mul_norm_sub`,
  `TauCeti.mongeAmpereMeasure_ite_mul_norm_sub_of_mem`: domain-restricted Monge–Ampère measure of
  a cone.
* `TauCeti.subdifferential_ite_ridge`, `TauCeti.mongeAmpereMeasure_ite_ridge`: subdifferential
  and Monge–Ampère measure of the hyperplane ridge potential.
* `TauCeti.measurableSet_subgradientImage_ite`: Borel measurability of the domain subgradient image
  `∂u(Ω)`.
* `TauCeti.integral_mul_eq_setIntegral_subgradientImage_of_weightedMongeAmpereMeasure_eq`,
  `TauCeti.integral_mul_eq_setIntegral_subgradientImage_of_mongeAmpereMeasure_eq`: gradient-weighted
  and unweighted Alexandrov change-of-variables formulas.
* `TauCeti.exists_quadratic_alexandrov_change_of_variables_witness`,
  `TauCeti.not_mongeAmpereMeasure_add_le_on_fin_zero`: concrete positive witness and
  `[Nontrivial E]` sharpness counterexample.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module ProbabilityTheory
open scoped Topology ENNReal NNReal Gradient RealInnerProductSpace Pointwise

namespace TauCeti

/-! ### `C^{1,1}` area-formula representation and strong convexity lower bound -/

section AreaFormulaC11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rademacher's theorem for a locally Lipschitz map on an open set `Ω`, together with a countable
covering by balls on which the map is Lipschitz and hence preserves Lebesgue null sets. -/
private theorem ae_differentiableAt_and_image_null_of_locallyLipschitzOn {Ω : Set E}
    (hΩ : IsOpen Ω) {g : E → E} (hLip : LocallyLipschitzOn Ω g) :
    (∀ᵐ z ∂(volume : Measure E), z ∈ Ω → DifferentiableAt ℝ g z) ∧
      ∀ N, volume N = 0 → volume (g '' (N ∩ Ω)) = 0 := by
  have hB_ex : ∀ x : Ω, ∃ r > 0, closedBall (x : E) r ⊆ Ω := fun ⟨x, hx⟩ ↦
    nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  choose r hr_pos hrΩ using hB_ex
  obtain ⟨T, hTc, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω ↦ ball (x : E) (r x)) (fun _ ↦ isOpen_ball)
  have hΩ_cov : Ω = ⋃ x : T, ball (x.1 : E) (r x.1) := by
    rw [biUnion_eq_iUnion] at hT_cov
    rw [hT_cov]
    exact Subset.antisymm (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
      (iUnion_subset fun x ↦ ball_subset_closedBall.trans (hrΩ x))
  have : Countable T := hTc.to_subtype
  have hLip_ball : ∀ x : T, ∃ K, LipschitzOnWith K g (closedBall (x.1 : E) (r x.1)) :=
    fun x ↦ LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
      (hLip.mono (hrΩ x.1))
  choose K hK using hLip_ball
  refine ⟨?_, fun N hN0 ↦ ?_⟩
  · have hall : ∀ x : T, ∀ᵐ z ∂(volume : Measure E),
        z ∈ ball (x.1 : E) (r x.1) → DifferentiableAt ℝ g z := fun x ↦ by
      filter_upwards [((hK x).mono ball_subset_closedBall).ae_differentiableWithinAt_of_mem
        (μ := volume)] with z hz hzB
      exact (hz hzB).differentiableAt (isOpen_ball.mem_nhds hzB)
    filter_upwards [ae_all_iff.2 hall] with z hz hzΩ
    rw [hΩ_cov, mem_iUnion] at hzΩ
    obtain ⟨x, hx⟩ := hzΩ
    exact hz x hx
  · have hcov_N : N ∩ Ω = ⋃ x : T, N ∩ ball (x.1 : E) (r x.1) := by
      rw [← inter_iUnion, ← hΩ_cov]
    rw [hcov_N, image_iUnion]
    refine measure_iUnion_null fun x ↦ ?_
    exact ((hK x).mono (inter_subset_right.trans ball_subset_closedBall)).addHaar_image_eq_zero
      volume volume le_rfl (measure_mono_null inter_subset_left hN0)

/-- **`C^{1,1}` Monge–Ampère representation.**
For `u : E → ℝ` convex on an open set `Ω` with `ContDiffOn ℝ 1 u Ω` and `∇ u` locally Lipschitz on
`Ω`, the Aleksandrov Monge–Ampère measure of `u` on `Ω` is `(det D²u) dx`. -/
theorem mongeAmpereMeasure_ite_eq_withDensity_det_of_locallyLipschitzOn {Ω : Set E}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    (hu1 : ContDiffOn ℝ 1 u Ω) (hLip : LocallyLipschitzOn Ω (∇ u)) :
    mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ (∇ u) x).det := by
  set f : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  have hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
  have hD : interior {x | f x ≠ ⊤} = Ω := by rw [setOf_ite_ne_top, hΩ.interior_eq]
  have hF : ∀ x ∈ Ω, (fun x' ↦ (f x').toReal) =ᶠ[𝓝 x] u :=
    fun x hx ↦ eventually_of_mem (hΩ.mem_nhds hx) fun x' hx' ↦ by simp [f, hx']
  have hsub_u : ∀ x ∈ Ω, subdifferential (innerₗ E) f x = {∇ u x} := by
    intro x hx
    have hxD : x ∈ interior {x | f x ≠ ⊤} := hD.symm ▸ hx
    have hd_u : DifferentiableAt ℝ u x :=
      (hu1.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
    have hdF : DifferentiableAt ℝ (fun x' ↦ (f x').toReal) x := hd_u.congr_of_eventuallyEq (hF x hx)
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rw [mem_singleton_iff, ← (hF x hx).gradient.self_of_nhds]
      exact (gradient_toReal_eq_of_mem_subdifferential hy
        (mem_interior_iff_mem_nhds.1 hxD) hdF).symm
    · rw [mem_singleton_iff] at hy
      rw [hy, ← (hF x hx).gradient.self_of_nhds]
      exact gradient_toReal_mem_subdifferential hf ite_ne_bot (interior_subset hxD) hdF
  obtain ⟨hae_diff, hnull_img⟩ := ae_differentiableAt_and_image_null_of_locallyLipschitzOn hΩ hLip
  have hH : ∀ᵐ z ∂(volume : Measure E), z ∈ interior {x | f x ≠ ⊤} →
      ∃ y, ∀ ε > 0, ∀ᶠ x' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ E) f x',
        ‖y' - y - fderiv ℝ (∇ u) z (x' - z)‖ ≤ ε * ‖x' - z‖ := by
    filter_upwards [hae_diff] with z hz hzD
    have hzΩ : z ∈ Ω := hD ▸ hzD
    refine ⟨∇ u z, fun ε hε ↦ ?_⟩
    have hb := (hz hzΩ).hasFDerivAt.isLittleO.bound hε
    filter_upwards [hb, hΩ.mem_nhds hzΩ] with x' hx' hx'Ω y' hy'
    rw [hsub_u x' hx'Ω, mem_singleton_iff] at hy'
    rwa [hy']
  have hac : mongeAmpereMeasure volume f ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun N hNm hN0 ↦ ?_
    rw [mongeAmpereMeasure_apply (ν := volume) volume hf ite_ne_bot AbsolutelyContinuous.rfl hNm,
      hD]
    have himg : subgradientImage (innerₗ E) f (N ∩ Ω) = ∇ u '' (N ∩ Ω) := by
      ext y
      simp only [mem_subgradientImage_iff, mem_image]
      refine exists_congr fun z ↦ and_congr_right fun hz ↦ ?_
      rw [hsub_u z hz.2, mem_singleton_iff, eq_comm]
    rw [himg]
    exact hnull_img N hN0
  rw [mongeAmpereMeasure_eq_singularPart_add_withDensity volume hf ite_ne_bot hH, hD,
    Measure.singularPart_eq_zero_of_ac hac, zero_add]

/-- **Area formula for the gradient of a convex `C^{1,1}` function.**
If `u : E → ℝ` is convex and `C¹` on an open set `Ω` with `∇ u` locally Lipschitz on `Ω`,
then for every Lebesgue null-measurable subset `A ⊆ Ω`,
`∫⁻ x in A, ENNReal.ofReal (fderiv ℝ (∇ u) x).det = volume (∇ u '' A)`. -/
theorem setLIntegral_det_fderiv_gradient_eq_volume_image {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (hu1 : ContDiffOn ℝ 1 u Ω)
    (hLip : LocallyLipschitzOn Ω (∇ u)) {A : Set E} (hAΩ : A ⊆ Ω)
    (hAm : NullMeasurableSet A volume) :
    ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ (∇ u) x).det = volume (∇ u '' A) := by
  classical
  set f : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  have hMA := mongeAmpereMeasure_ite_eq_withDensity_det_of_locallyLipschitzOn hΩ hu hu1 hLip
  obtain ⟨A₀, hA₀A, hA₀m, hA₀ae⟩ := hAm.exists_measurable_subset_ae_eq
  set A₁ := toMeasurable volume A ∩ Ω
  have hA₁m : MeasurableSet A₁ := (measurableSet_toMeasurable volume A).inter hΩ.measurableSet
  have hAA₁ : A ⊆ A₁ := subset_inter (subset_toMeasurable volume A) hAΩ
  have hA₁Ω : A₁ ⊆ Ω := inter_subset_right
  have hnull_diff : volume (A₁ \ A₀) = 0 := by
    have hsub : A₁ \ A₀ ⊆ toMeasurable volume A \ A₀ := sdiff_le_sdiff_right inter_subset_left
    refine measure_mono_null hsub ?_
    have hae₁ : (A₀ : Set E) =ᵐ[volume] toMeasurable volume A :=
      hA₀ae.trans (NullMeasurableSet.toMeasurable_ae_eq hAm).symm
    exact (ae_eq_set.1 hae₁).2
  have hBorel : ∀ {B : Set E}, MeasurableSet B → B ⊆ Ω →
      volume (∇ u '' B) = ∫⁻ x in B, ENNReal.ofReal (fderiv ℝ (∇ u) x).det := by
    intro B hBm hBΩ
    have hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
    have hD : interior {x | f x ≠ ⊤} = Ω := by rw [setOf_ite_ne_top, hΩ.interior_eq]
    have himg : subgradientImage (innerₗ E) f (B ∩ interior {x | f x ≠ ⊤}) = ∇ u '' B := by
      rw [hD, inter_eq_left.2 hBΩ]
      ext y
      simp only [mem_subgradientImage_iff, mem_image]
      refine exists_congr fun x ↦ and_congr_right fun hxB ↦ ?_
      have hxΩ := hBΩ hxB
      have hxD : x ∈ interior {x | f x ≠ ⊤} := hD.symm ▸ hxΩ
      have hF : (fun x' ↦ (f x').toReal) =ᶠ[𝓝 x] u :=
        eventually_of_mem (hΩ.mem_nhds hxΩ) fun x' hx' ↦ by simp [f, hx']
      have hd_u : DifferentiableAt ℝ u x :=
        (hu1.differentiableOn one_ne_zero x hxΩ).differentiableAt (hΩ.mem_nhds hxΩ)
      have hdF : DifferentiableAt ℝ (fun x' ↦ (f x').toReal) x := hd_u.congr_of_eventuallyEq hF
      refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · rw [← hF.gradient.self_of_nhds]
        exact gradient_toReal_eq_of_mem_subdifferential hy (mem_interior_iff_mem_nhds.1 hxD) hdF
      · rw [← hy, ← hF.gradient.self_of_nhds]
        exact gradient_toReal_mem_subdifferential hf ite_ne_bot (interior_subset hxD) hdF
    have hval := congrArg (fun μ : Measure E ↦ μ B) hMA
    simpa only [f, mongeAmpereMeasure_apply (ν := volume) volume hf ite_ne_bot
      AbsolutelyContinuous.rfl hBm, himg, withDensity_apply _ hBm,
      Measure.restrict_restrict hBm, inter_eq_left.2 hBΩ] using hval
  have himg_diff_zero : volume (∇ u '' (A₁ \ A₀)) = 0 := by
    rw [hBorel (hA₁m.diff hA₀m) (sdiff_subset.trans hA₁Ω)]
    simp [Measure.restrict_eq_zero.2 hnull_diff]
  have himg_eq : volume (∇ u '' A) = volume (∇ u '' A₀) := by
    refine le_antisymm ?_ (measure_mono (image_mono hA₀A))
    calc volume (∇ u '' A) ≤ volume (∇ u '' A₁) := measure_mono (image_mono hAA₁)
      _ ≤ volume (∇ u '' A₀ ∪ ∇ u '' (A₁ \ A₀)) := by
          refine measure_mono ?_
          rw [← image_union]
          exact image_mono fun x hx ↦ by by_cases hx0 : x ∈ A₀ <;> simp [hx, hx0]
      _ ≤ volume (∇ u '' A₀) + volume (∇ u '' (A₁ \ A₀)) := measure_union_le _ _
      _ = volume (∇ u '' A₀) := by rw [himg_diff_zero, add_zero]
  rw [himg_eq, hBorel hA₀m (hA₀A.trans hAΩ), setLIntegral_congr hA₀ae.symm]

/-- **Strongly convex `C^{1,1}` Monge–Ampère lower bound.**
If `u : E → ℝ` is convex and `C¹` on an open set `Ω` with `∇ u` locally Lipschitz on `Ω`, and
`c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ u) x v) v` for `volume.restrict Ω`-a.e. `x` and all `v` (with
`0 ≤ c`), then `c ^ finrank ℝ E • volume.restrict Ω ≤ mongeAmpereMeasure volume (ite Ω u)`. -/
theorem smul_volume_restrict_le_mongeAmpereMeasure_of_locallyLipschitzOn {Ω : Set E}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    (hu1 : ContDiffOn ℝ 1 u Ω) (hLip : LocallyLipschitzOn Ω (∇ u)) {c : ℝ} (hc : 0 ≤ c)
    (hcoerc : ∀ᵐ x ∂(volume.restrict Ω), ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ u) x v) v) :
    ENNReal.ofReal (c ^ finrank ℝ E) • volume.restrict Ω ≤
      mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
  rw [mongeAmpereMeasure_ite_eq_withDensity_det_of_locallyLipschitzOn hΩ hu hu1 hLip,
    ← withDensity_const]
  have hae_diff : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (∇ u) x :=
    (ae_restrict_iff' hΩ.measurableSet).2
      (ae_differentiableAt_and_image_null_of_locallyLipschitzOn hΩ hLip).1
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hae_diff, hcoerc] with x hxΩ hdiff hx_coerc
  apply ENNReal.ofReal_le_ofReal
  set H : E →ₗ[ℝ] E := (fderiv ℝ (∇ u) x).toLinearMap
  have hd_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    eventually_of_mem (hΩ.mem_nhds hxΩ) fun y hy ↦
      (hu1.differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)
  have hH_pos : H.IsPositive :=
    hu.isPositive_of_hasFDerivAt_gradient (hΩ.mem_nhds hxΩ) hd_nhds hdiff.hasFDerivAt
  let b := stdOrthonormalBasis ℝ E
  let P : E →ₗ[ℝ] E := c • LinearMap.id
  let Q : E →ₗ[ℝ] E := H - P
  have hP_pos : P.IsPositive := by
    refine ⟨fun v w ↦ by simp [P, real_inner_smul_left, real_inner_smul_right], fun v ↦ ?_⟩
    simp only [P, RCLike.re_to_real, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg hc (sq_nonneg _)
  have hQ_pos : Q.IsPositive := by
    refine ⟨fun v w ↦ ?_, fun v ↦ ?_⟩
    · simp only [Q, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hH_pos.1 v w,
        hP_pos.1 v w]
    · simp only [Q, RCLike.re_to_real, LinearMap.sub_apply, inner_sub_left, P,
        LinearMap.smul_apply, LinearMap.id_coe, id_eq, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hv := hx_coerc v
      have hsym : inner ℝ (H v) v = inner ℝ (fderiv ℝ (∇ u) x v) v := rfl
      linarith
  have hMP : (LinearMap.toMatrix b.toBasis b.toBasis P).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).2 hP_pos
  have hMQ : (LinearMap.toMatrix b.toBasis b.toBasis Q).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).2 hQ_pos
  have hdet_mat := hMP.det_le_det_add hMQ
  have hPQ : P + Q = H := add_sub_cancel P H
  rw [← map_add, hPQ, LinearMap.det_toMatrix, LinearMap.det_toMatrix] at hdet_mat
  simpa [P, H, LinearMap.det_smul, LinearMap.det_id] using hdet_mat

end AreaFormulaC11

/-! ### Singular Monge–Ampère examples: cone and hyperplane ridge -/

section SingularExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of `(1 / 2) * ‖x‖ ^ 2` and `(1 / 2) * |inner ℝ x e - c|` on `univ`. -/
private theorem convexOn_univ_quad_and_abs (e : E) (c : ℝ) :
    ConvexOn ℝ univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      ConvexOn ℝ univ (fun x : E ↦ (1 / 2 : ℝ) * |inner ℝ x e - c|) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · simp only [smul_eq_mul]
    have h1 : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        real_inner_smul_left, real_inner_smul_right]; ring
    have h2 := norm_sub_sq_real x y
    have hb_eq : b = 1 - a := by linarith
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [h1, h2, hb_eq]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]
  · simp only [smul_eq_mul]
    have hlin : inner ℝ (a • x + b • y) e - c =
        a * (inner ℝ x e - c) + b * (inner ℝ y e - c) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hc : (a + b) * c = c := by rw [hab, one_mul]
      linarith
    rw [hlin]
    have htri := (abs_add_le (a * (inner ℝ x e - c)) (b * (inner ℝ y e - c))).trans_eq <| by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith

variable [FiniteDimensional ℝ E]

/-- **Subdifferential of the hyperplane ridge.**
For a unit vector `e : E` (`‖e‖ = 1`), `c : ℝ`, an open set `Ω ⊆ E`, and `x ∈ Ω`, the
subdifferential of `z ↦ (1 / 2) * ‖z‖ ^ 2 + (1 / 2) * |inner ℝ z e - c|` restricted to `Ω` at `x`
is `{x + (1 / 2) • e}` when `c < inner ℝ x e`, `{x - (1 / 2) • e}` when `inner ℝ x e < c`, and
`{p | ∃ t ∈ Icc (-1 / 2) (1 / 2), p = x + t • e}` on the hyperplane `inner ℝ x e = c`. -/
theorem subdifferential_ite_ridge {e : E} (he : ‖e‖ = 1) (c : ℝ) {Ω : Set E}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    subdifferential (innerₗ E)
        (fun z ↦ if z ∈ Ω then
          (((1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * |inner ℝ z e - c| : ℝ) : EReal) else ⊤) x =
      if c < inner ℝ x e then {x + (1 / 2 : ℝ) • e}
      else if inner ℝ x e < c then {x - (1 / 2 : ℝ) • e}
      else {p : E | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), p = x + t • e} := by
  let u₁ : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let u₂ : E → ℝ := fun z ↦ (1 / 2 : ℝ) * |inner ℝ z e - c|
  let u : E → ℝ := fun z ↦ u₁ z + u₂ z
  obtain ⟨hu₁, hu₂⟩ := convexOn_univ_quad_and_abs e c
  have hu : ConvexOn ℝ univ u := hu₁.add hu₂
  -- Step 1: local agreement on `Ω ∈ 𝓝 x` equates `∂(ite Ω u) x` with `∂(coe ∘ u) x`.
  have hloc : subdifferential (innerₗ E) (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) x =
      subdifferential (innerₗ E) (fun z ↦ (u z : EReal)) x := by
    ext p
    rw [mem_subdifferential_iff, mem_subdifferential_coe_iff]
    simp only [ite_eq_left hx]
    refine ⟨fun hp z ↦ ?_, fun hp ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · refine hu.add_le_of_eventually_add_le (mem_univ x) ((innerₗ E).flip p) ?_ z (mem_univ z)
      rw [nhdsWithin_univ]
      filter_upwards [hΩ.mem_nhds hx] with z' hz'
      have hz'' := hp.2.2 z'
      rw [ite_eq_left hz', ← EReal.coe_add, EReal.coe_le_coe_iff] at hz''
      simpa only [LinearMap.flip_apply] using hz''
    · by_cases hz : z ∈ Ω
      · rw [ite_eq_left hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hp z
      · simp [hz]
  -- Step 2: Moreau–Rockafellar sum rule `∂(u₁ + u₂) x = ∂u₁ x + ∂u₂ x`.
  have hf₁ : Convex ℝ {p : E × ℝ | (u₁ p.1 : EReal) ≤ p.2} := by
    simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using hu₁.convex_epigraph
  have hf₂ : Convex ℝ {p : E × ℝ | (u₂ p.1 : EReal) ≤ p.2} := by
    simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using hu₂.convex_epigraph
  have hqual : ∃ x₀ : E, (u₁ x₀ : EReal) ≠ ⊤ ∧ (u₂ x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (u₂ w : EReal) ≤ M := by
    refine ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, u₂ 0 + 1, ?_⟩
    have hcont : Continuous u₂ :=
      continuous_const.mul ((continuous_id.inner continuous_const).sub continuous_const).abs
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds (lt_add_one (u₂ 0)))] with w hw
    exact EReal.coe_le_coe_iff.2 hw.le
  have hsum : subdifferential (innerₗ E) (fun z ↦ (u z : EReal)) x =
      subdifferential (innerₗ E) (fun z ↦ (u₁ z : EReal)) x +
        subdifferential (innerₗ E) (fun z ↦ (u₂ z : EReal)) x := by
    have heq : (fun z ↦ (u z : EReal)) = (fun z ↦ (u₁ z : EReal)) + fun z ↦ (u₂ z : EReal) := by
      ext z; simp [u, EReal.coe_add]
    rw [heq]
    exact subdifferential_innerₗ_add_eq hf₁ hf₂ (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) hqual x
  -- Step 3: `∂u₁ x = {x}` from `HasGradientAt u₁ x x`.
  have hsub₁ : subdifferential (innerₗ E) (fun z ↦ (u₁ z : EReal)) x = {x} := by
    have hgrad : HasGradientAt u₁ x x := by
      simpa [u₁] using hasGradientAt_mul_norm_sq_add (a := (1 : ℝ)) (c := (0 : ℝ)) x
    ext q
    rw [mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · have hg' := hasGradientAt_toReal_of_mem_subdifferential hq
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (by simpa using hgrad.differentiableAt)
      exact hg'.unique (by simpa using hgrad)
    · have hmem := gradient_toReal_mem_subdifferential hf₁ (fun _ ↦ EReal.coe_ne_bot _)
        (EReal.coe_ne_top (u₁ x)) (by simpa using hgrad.differentiableAt)
      simpa only [EReal.toReal_coe, hgrad.gradient, hq] using hmem
  -- Step 4: `∂u₂ x = {t • e | t ∈ [-1/2, 1/2] ∧ t * (⟪x, e⟫ - c) = (1/2) * |⟪x, e⟫ - c|}`.
  have hsub₂ : ∀ q : E, q ∈ subdifferential (innerₗ E) (fun z ↦ (u₂ z : EReal)) x ↔
      ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        t * (inner ℝ x e - c) = (1 / 2 : ℝ) * |inner ℝ x e - c| ∧ q = t • e := by
    intro q
    rw [mem_subdifferential_coe_iff]
    simp only [u₂, innerₗ_apply_apply]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · have horth : q ∈ ℝ ∙ e := by
        rw [← Submodule.orthogonal_orthogonal (ℝ ∙ e), Submodule.mem_orthogonal]
        intro v hv
        have hve : ∀ w : E, w ∈ (ℝ ∙ e)ᗮ → inner ℝ w q ≤ 0 := fun w hw ↦ by
          have hwe : inner ℝ w e = 0 := by
            rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
          have h1 := hq (x + w)
          rw [add_sub_cancel_left, inner_add_left, hwe, add_zero] at h1
          linarith
        exact le_antisymm (hve v hv) (by simpa [inner_neg_left] using hve (-v) (neg_mem hv))
      obtain ⟨t, ht_eq⟩ := Submodule.mem_span_singleton.1 horth
      have hqe : q = t • e := ht_eq.symm
      have h2 := hq (x + e)
      have h3 := hq (x - e)
      rw [add_sub_cancel_left, hqe, real_inner_smul_right, inner_add_left,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h2
      rw [sub_sub_cancel_left, hqe, inner_neg_left, real_inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h3
      have htri2 := abs_add_le (inner ℝ x e - c) 1
      have htri3 := abs_sub (inner ℝ x e - c) 1
      rw [abs_one] at htri2 htri3
      have ht_lo : -1 / 2 ≤ t := by
        have : inner ℝ x e - 1 - c = (inner ℝ x e - c) - 1 := by ring
        rw [this] at h3; linarith
      have ht_hi : t ≤ 1 / 2 := by
        have : inner ℝ x e + 1 - c = (inner ℝ x e - c) + 1 := by ring
        rw [this] at h2; linarith
      have habs_t : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, ht_hi⟩
      have h1 := hq (x + (c - inner ℝ x e) • e)
      have h1' : t * (inner ℝ x e - c) = (1 / 2 : ℝ) * |inner ℝ x e - c| := by
        rw [add_sub_cancel_left, hqe, real_inner_smul_left, real_inner_smul_right, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_one] at h1
        have hz : inner ℝ x e + (c - inner ℝ x e) - c = 0 := by ring
        rw [hz, abs_zero] at h1
        have h1a : (1 / 2 : ℝ) * |inner ℝ x e - c| ≤ t * (inner ℝ x e - c) := by linarith
        have h1b : t * (inner ℝ x e - c) ≤ (1 / 2 : ℝ) * |inner ℝ x e - c| :=
          (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_right habs_t (abs_nonneg _)))
        exact le_antisymm h1b h1a
      exact ⟨t, ⟨ht_lo, ht_hi⟩, h1', hqe⟩
    · rintro ⟨t, ht, htx, rfl⟩ z
      have habs_t : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      have h2 : inner ℝ (z - x) (t • e) = t * (inner ℝ z e - c) - t * (inner ℝ x e - c) := by
        rw [real_inner_smul_right, inner_sub_left]; ring
      have h3 : t * (inner ℝ z e - c) ≤ (1 / 2 : ℝ) * |inner ℝ z e - c| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right habs_t (abs_nonneg _)))
      linarith
  rw [hloc, hsum, hsub₁]
  ext p
  simp only [Set.singleton_add, mem_image, hsub₂]
  by_cases hgt : c < inner ℝ x e
  · rw [ite_eq_left hgt, mem_singleton_iff]
    refine ⟨?_, fun hp ↦ ⟨(1 / 2 : ℝ) • e, ⟨1 / 2, ⟨by norm_num, le_rfl⟩,
      by rw [abs_of_pos (by linarith)], rfl⟩, hp.symm⟩⟩
    rintro ⟨q, ⟨t, -, htx, rfl⟩, rfl⟩
    have hpos : 0 < inner ℝ x e - c := by linarith
    rw [abs_of_pos hpos] at htx
    have ht : t = 1 / 2 := mul_right_cancel₀ hpos.ne' htx
    rw [ht]
  · rw [ite_eq_right hgt]
    by_cases hlt : inner ℝ x e < c
    · rw [ite_eq_left hlt, mem_singleton_iff]
      refine ⟨?_, fun hp ↦ ⟨-(1 / 2 : ℝ) • e, ⟨-(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩,
        by rw [abs_of_neg (by linarith)]; ring, rfl⟩,
        by rw [hp, neg_smul, sub_eq_add_neg]⟩⟩
      rintro ⟨q, ⟨t, -, htx, rfl⟩, rfl⟩
      have hneg : inner ℝ x e - c < 0 := by linarith
      rw [abs_of_neg hneg] at htx
      have ht : t = -(1 / 2 : ℝ) := mul_right_cancel₀ hneg.ne (by linarith)
      rw [ht, neg_smul, sub_eq_add_neg]
    · rw [ite_eq_right hlt, mem_ofPred_eq]
      have heq : inner ℝ x e = c := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      refine ⟨?_, ?_⟩
      · rintro ⟨q, ⟨t, ht, -, rfl⟩, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t • e, ⟨t, ht, by simp [heq], rfl⟩, rfl⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **Domain-restricted Monge–Ampère measure of a cone.**
For an open convex set `Ω ⊆ E`, slope `0 ≤ M`, vertex `x₀ : E`, and `μ` absolutely continuous with
respect to an additive Haar measure `ν`, the Aleksandrov Monge–Ampère measure of `x ↦ M * ‖x - x₀‖`
restricted to `Ω` is `(μ (closedBall 0 M) • dirac x₀).restrict Ω`. -/
theorem mongeAmpereMeasure_ite_mul_norm_sub {μ ν : Measure E} [ν.IsAddHaarMeasure] (hμ : μ ≪ ν)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {M : ℝ} (hM : 0 ≤ M)
    (x₀ : E) :
    mongeAmpereMeasure μ
        (fun x ↦ if x ∈ Ω then ((M * ‖x - x₀‖ : ℝ) : EReal) else ⊤) =
      (μ (closedBall 0 M) • dirac x₀).restrict Ω := by
  classical
  have hcone_conv : ConvexOn ℝ univ fun x : E ↦ M * ‖x - x₀‖ := by
    simpa only [smul_eq_mul, dist_eq_norm] using (convexOn_dist x₀ convex_univ).smul hM
  have hrest := mongeAmpereMeasure_ite_eq_restrict μ hΩ hΩc (subset_univ Ω) hcone_conv
  simpa only [ite_eq_left (mem_univ _), mongeAmpereMeasure_mul_norm_sub hμ hM x₀] using hrest

/-- When the vertex `x₀` lies in the open convex domain `Ω`, the domain-restricted cone
`x ↦ M * ‖x - x₀‖` has Monge–Ampère measure `μ (closedBall 0 M) • dirac x₀`. -/
theorem mongeAmpereMeasure_ite_mul_norm_sub_of_mem {μ ν : Measure E} [ν.IsAddHaarMeasure]
    (hμ : μ ≪ ν) {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {M : ℝ} (hM : 0 ≤ M) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    mongeAmpereMeasure μ
        (fun x ↦ if x ∈ Ω then ((M * ‖x - x₀‖ : ℝ) : EReal) else ⊤) =
      μ (closedBall 0 M) • dirac x₀ := by
  classical
  rw [mongeAmpereMeasure_ite_mul_norm_sub hμ hΩ hΩc hM x₀, Measure.restrict_smul,
    restrict_dirac, ite_eq_left hx₀]

/-- **Monge–Ampère measure of the hyperplane ridge.**
For a unit vector `e : E` (`‖e‖ = 1`), `c : ℝ`, and an open convex domain `Ω ⊆ E`, the convex
ridge `u(x) = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * |inner ℝ x e - c|` has Monge–Ampère measure
`volume.restrict Ω + (μHE[finrank ℝ E - 1]).restrict ({x | inner ℝ x e = c} ∩ Ω)`. -/
theorem mongeAmpereMeasure_ite_ridge {e : E} (he : ‖e‖ = 1) (c : ℝ) {Ω : Set E}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) :
    mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then
          (((1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * |inner ℝ x e - c| : ℝ) : EReal) else ⊤) =
      volume.restrict Ω +
        (μHE[finrank ℝ E - 1]).restrict ({x : E | inner ℝ x e = c} ∩ Ω) := by
  let u : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * |inner ℝ x e - c|
  let H : Set E := {x : E | inner ℝ x e = c}
  have hu_conv : ConvexOn ℝ univ u :=
    (convexOn_univ_quad_and_abs e c).1.add (convexOn_univ_quad_and_abs e c).2
  have hHm : MeasurableSet H :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have huniv : mongeAmpereMeasure volume (fun x : E ↦ (u x : EReal)) =
      volume + (μHE[finrank ℝ E - 1]).restrict H := by
    have hf : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := by
      simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using hu_conv.convex_epigraph
    have hD : interior {x : E | (u x : EReal) ≠ ⊤} = univ := by
      simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, ofPred_true, interior_univ]
    have hsub : ∀ x : E, subdifferential (innerₗ E) (fun z : E ↦ (u z : EReal)) x =
        if c < inner ℝ x e then {x + (1 / 2 : ℝ) • e}
        else if inner ℝ x e < c then {x - (1 / 2 : ℝ) • e}
        else {p : E | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), p = x + t • e} := fun x ↦ by
      simpa only [ite_eq_left (mem_univ _)] using
        subdifferential_ite_ridge he c isOpen_univ (mem_univ x)
    have hH_null : volume H = 0 := by
      have hHeq : H = {x ∈ (univ : Set E) | inner ℝ e x ∈ ({c} : Set ℝ)} := by
        ext x; simp [H, real_inner_comm]
      rw [hHeq, volume_sep_inner_mem_eq_setLIntegral e he MeasurableSet.univ.nullMeasurableSet
        (measurableSet_singleton c)]
      simp [Measure.restrict_singleton]
    have hfin_orth : finrank ℝ (ℝ ∙ e)ᗮ = finrank ℝ E - 1 := by
      have he_ne : e ≠ 0 := fun h0 ↦ by simp [h0] at he
      have hspan : finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he_ne
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
      omega
    ext s hs
    rw [mongeAmpereMeasure_apply (ν := volume) volume hf (fun _ ↦ EReal.coe_ne_bot _)
      AbsolutelyContinuous.rfl hs, hD, inter_univ, add_apply, Measure.restrict_apply hs]
    let s_pos := s ∩ {x : E | c < inner ℝ x e}
    let s_neg := s ∩ {x : E | inner ℝ x e < c}
    let s_zero := s ∩ H
    have hs_pos_m : MeasurableSet s_pos := hs.inter
      (isOpen_lt continuous_const ((continuous_id : Continuous (id : E → E)).inner
        continuous_const)).measurableSet
    have hs_neg_m : MeasurableSet s_neg := hs.inter
      (isOpen_lt ((continuous_id : Continuous (id : E → E)).inner continuous_const)
        continuous_const).measurableSet
    have hs_union : s = s_pos ∪ s_neg ∪ s_zero := by
      ext x
      simp only [s_pos, s_neg, s_zero, H, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hx
        rcases lt_trichotomy c (inner ℝ x e) with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h.symm⟩
        · exact Or.inl (Or.inr ⟨hx, h⟩)
      · rintro ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx
    have himg_pos : subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_pos =
        (fun x ↦ x + (1 / 2 : ℝ) • e) '' s_pos := by
      ext p; simp only [mem_subgradientImage_iff, mem_image]
      refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
      have hxc : c < inner ℝ x e := hx.2
      rw [hsub x, ite_eq_left hxc, mem_singleton_iff, eq_comm]
    have himg_neg : subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_neg =
        (fun x ↦ x + -((1 / 2 : ℝ) • e)) '' s_neg := by
      ext p; simp only [mem_subgradientImage_iff, mem_image]
      refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
      have hxc : inner ℝ x e < c := hx.2
      rw [hsub x, ite_eq_right (not_lt_of_gt hxc), ite_eq_left hxc, mem_singleton_iff,
        sub_eq_add_neg, eq_comm]
    have himg_zero_pre :
        (orthogonalLineEquiv e he) ⁻¹'
          subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero =
        {y : (ℝ ∙ e)ᗮ | (y : E) + c • e ∈ s_zero} ×ˢ Icc (c - 1 / 2) (c + 1 / 2) := by
      ext ⟨y, τ⟩
      simp only [mem_preimage, orthogonalLineEquiv_apply, mem_subgradientImage_iff, mem_prod,
        mem_ofPred_eq, mem_Icc]
      have hye : inner ℝ (y : E) e = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
      constructor
      · rintro ⟨x, hx0, hpx⟩
        have hxe : inner ℝ x e = c := hx0.2
        rw [hsub x, ite_eq_right (by linarith), ite_eq_right (by linarith), mem_ofPred_eq] at hpx
        obtain ⟨t, ht, hpt⟩ := hpx
        have hτ_eq : τ = c + t := by
          have := congrArg (fun w ↦ inner ℝ w e) hpt
          simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, hye,
            hxe] at this
          linarith
        have hx_eq : x = (y : E) + c • e := by
          have h1 : (y : E) + (c + t) • e = x + t • e := hτ_eq ▸ hpt
          rw [add_smul, ← add_assoc] at h1
          exact (add_right_cancel h1).symm
        exact ⟨hx_eq ▸ hx0, by linarith [ht.1], by linarith [ht.2]⟩
      · rintro ⟨hy0, hτ1, hτ2⟩
        refine ⟨(y : E) + c • e, hy0, ?_⟩
        have hce : inner ℝ ((y : E) + c • e) e = c := by
          rw [inner_add_left, hye, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
          ring
        rw [hsub _, ite_eq_right (by linarith), ite_eq_right (by linarith), mem_ofPred_eq]
        refine ⟨τ - c, ⟨by linarith, by linarith⟩, ?_⟩
        rw [sub_smul]
        abel
    have himg_zero_m : MeasurableSet
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero) := by
      have hpre_m : MeasurableSet
          ({y : (ℝ ∙ e)ᗮ | (y : E) + c • e ∈ s_zero} ×ˢ Icc (c - 1 / 2) (c + 1 / 2)) :=
        ((hs.inter hHm).preimage (continuous_subtype_val.add continuous_const).measurable).prod
          measurableSet_Icc
      have heq_img : subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero =
          (orthogonalLineEquiv e he).symm ⁻¹'
            ((orthogonalLineEquiv e he) ⁻¹'
              subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero) := by
        ext p; simp
      rw [heq_img, himg_zero_pre]
      exact hpre_m.preimage (orthogonalLineEquiv e he).symm.continuous.measurable
    have himg_shift (v : E) {A : Set E} (hAm : MeasurableSet A) :
        MeasurableSet ((fun x ↦ x + v) '' A) ∧ volume ((fun x ↦ x + v) '' A) = volume A := by
      have heq : (fun x ↦ x + v) '' A = (fun x ↦ x + -v) ⁻¹' A := by
        ext z
        simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxv⟩ ↦ by rwa [← hxv, add_neg_cancel_right],
          fun hz ↦ ⟨z + -v, hz, by abel⟩⟩
      rw [heq]
      exact ⟨hAm.preimage (continuous_id.add continuous_const).measurable,
        measure_preimage_add_right (volume : Measure E) (-v) A⟩
    have himg_neg_m : MeasurableSet
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_neg) :=
      himg_neg ▸ (himg_shift _ hs_neg_m).1
    have hdisj_pn : Disjoint
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_pos)
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_neg) := by
      rw [himg_pos, himg_neg, disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hp⟩
      have h1 := congrArg (fun w ↦ inner ℝ w e) hp
      simp only [inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h1
      have hpos1 : c < inner ℝ x₁ e := hx₁.2
      have hneg2 : inner ℝ x₂ e < c := hx₂.2
      linarith
    have hdisj_pz : Disjoint
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_pos)
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero) := by
      rw [himg_pos, disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ hpz
      obtain ⟨x₂, hx₂, hp₂⟩ := (mem_subgradientImage_iff _).1 hpz
      have hx₂e : inner ℝ x₂ e = c := hx₂.2
      rw [hsub x₂, ite_eq_right (by linarith), ite_eq_right (by linarith), mem_ofPred_eq] at hp₂
      obtain ⟨t, ht, hpt⟩ := hp₂
      have h1 := congrArg (fun w ↦ inner ℝ w e) hpt
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one, hx₂e] at h1
      have hpos1 : c < inner ℝ x₁ e := hx₁.2
      linarith [ht.2]
    have hdisj_nz : Disjoint
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_neg)
        (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero) := by
      rw [himg_neg, disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ hpz
      obtain ⟨x₂, hx₂, hp₂⟩ := (mem_subgradientImage_iff _).1 hpz
      have hx₂e : inner ℝ x₂ e = c := hx₂.2
      rw [hsub x₂, ite_eq_right (by linarith), ite_eq_right (by linarith), mem_ofPred_eq] at hp₂
      obtain ⟨t, ht, hpt⟩ := hp₂
      have h1 := congrArg (fun w ↦ inner ℝ w e) hpt
      simp only [inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, hx₂e] at h1
      have hneg1 : inner ℝ x₁ e < c := hx₁.2
      linarith [ht.1]
    have hvol_pos : volume (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_pos) =
        volume s_pos := himg_pos ▸ (himg_shift _ hs_pos_m).2
    have hvol_neg : volume (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_neg) =
        volume s_neg := himg_neg ▸ (himg_shift _ hs_neg_m).2
    have hvol_zero : volume (subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero) =
        μHE[finrank ℝ E - 1] s_zero := by
      rw [← (measurePreserving_orthogonalLineEquiv e he).measure_preimage
        himg_zero_m.nullMeasurableSet, himg_zero_pre, Measure.prod_prod, Real.volume_Icc]
      have hlen : ENNReal.ofReal (c + 1 / 2 - (c - 1 / 2)) = 1 := by norm_num
      rw [hlen, mul_one]
      let T0 : Set (ℝ ∙ e)ᗮ := {y : (ℝ ∙ e)ᗮ | (y : E) + c • e ∈ s_zero}
      let ψ : (ℝ ∙ e)ᗮ → E := fun y ↦ (y : E) + c • e
      have hψ_iso : Isometry ψ := Isometry.of_dist_eq fun y₁ y₂ ↦ by
        simp [ψ, dist_add_right, Subtype.dist_eq]
      have hψ_img : ψ '' T0 = s_zero := by
        ext x
        simp only [ψ, T0, mem_image, mem_ofPred_eq]
        refine ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx0 ↦ ?_⟩
        have hxe : inner ℝ e x = c := by rw [real_inner_comm]; exact hx0.2
        exact ⟨((orthogonalLineEquiv e he).symm x).1,
          by simpa [orthogonalLineEquiv_symm_fst, hxe] using hx0,
          by simp [orthogonalLineEquiv_symm_fst, hxe]⟩
      change volume T0 = μHE[finrank ℝ E - 1] s_zero
      rw [← hfin_orth, ← hψ_img, hψ_iso.euclideanHausdorffMeasure_image,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hvol_s : volume s = volume s_pos + volume s_neg := by
      have hdisj1 : Disjoint s_pos s_neg := disjoint_left.2 fun x hx1 hx2 ↦ by
        have h1 : c < inner ℝ x e := hx1.2
        have h2 : inner ℝ x e < c := hx2.2
        exact lt_asymm h1 h2
      have hdisj2 : Disjoint (s_pos ∪ s_neg) s_zero := by
        rw [disjoint_left]
        rintro x (hx | hx) ⟨-, hx0⟩
        · exact ne_of_gt (hx.2 : c < inner ℝ x e) hx0
        · exact ne_of_lt (hx.2 : inner ℝ x e < c) hx0
      have hs0_null : volume s_zero = 0 := measure_mono_null inter_subset_right hH_null
      conv_lhs => rw [hs_union]
      rw [measure_union hdisj2 (hs.inter hHm), measure_union hdisj1 hs_neg_m, hs0_null, add_zero]
    have hsub_union : subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s =
        subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_pos ∪
          subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_neg ∪
          subgradientImage (innerₗ E) (fun z ↦ (u z : EReal)) s_zero := by
      conv_lhs => rw [hs_union]
      rw [subgradientImage_union, subgradientImage_union]
    rw [hsub_union, measure_union (hdisj_pz.union_left hdisj_nz) himg_zero_m,
      measure_union hdisj_pn himg_neg_m, hvol_pos, hvol_neg, hvol_zero, ← hvol_s]
  classical
  have hrest := mongeAmpereMeasure_ite_eq_restrict volume hΩ hΩc (subset_univ Ω) hu_conv
  simp only [ite_eq_left (mem_univ _)] at hrest
  rw [hrest, huniv, Measure.restrict_add, Measure.restrict_restrict hΩ.measurableSet, inter_comm]

end SingularExamples

/-! ### Unweighted and gradient-weighted Alexandrov change of variables -/

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Borel measurability of the domain subgradient image `∂u(Ω)`.**
For an open set `Ω ⊆ E` and `u : E → ℝ` convex on `Ω`, the subgradient image
`subgradientImage (innerₗ E) (ite Ω u) Ω` is a σ-compact (hence Borel measurable) subset of `E`. -/
theorem measurableSet_subgradientImage_ite {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    MeasurableSet
      (subgradientImage (innerₗ E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω) := by
  set f : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  have hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
  have hD : interior {x | f x ≠ ⊤} = Ω := by rw [setOf_ite_ne_top, hΩ.interior_eq]
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  obtain ⟨K, hK, hKΩ⟩ :=
    isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace Ω)
  rw [← hKΩ, subgradientImage_iUnion]
  refine MeasurableSet.iUnion fun n ↦ (isCompact_subgradientImage hf ite_ne_bot (hK n) ?_).isClosed
    |>.measurableSet
  rw [hD, ← hKΩ]
  exact subset_iUnion K n

/-- **Gradient-weighted Alexandrov change-of-variables formula.**
Let `Ω ⊆ E` be open, `u : E → ℝ` be convex on `Ω`, `f : E → ℝ` be nonnegative a.e. and integrable
on `Ω`, and `ϑ : E → ℝ` be measurable and nonnegative a.e. If `u` solves the weighted Monge–Ampère
equation `weightedMongeAmpereMeasure ϑ Ω u = (volume.restrict Ω).withDensity (ENNReal.ofReal ∘ f)`
in the Aleksandrov sense, then for every bounded Borel measurable `H : E → ℝ`,
`∫ x in Ω, H (∇ u x) * f x = ∫ p in ∂u(Ω), H p * ϑ p`. -/
theorem integral_mul_eq_setIntegral_subgradientImage_of_weightedMongeAmpereMeasure_eq
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    {f : E → ℝ} (hf_int : IntegrableOn f Ω volume) (hf0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x)
    {ϑ : E → ℝ} (hϑm : Measurable ϑ) (hϑ0 : ∀ᵐ p ∂(volume : Measure E), 0 ≤ ϑ p)
    (hMA : weightedMongeAmpereMeasure ϑ Ω u =
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (f x))
    {H : E → ℝ} (hHm : Measurable H) (hHbdd : ∃ C, ∀ p, ‖H p‖ ≤ C) :
    ∫ x in Ω, H (∇ u x) * f x =
      ∫ p in subgradientImage (innerₗ E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω,
        H p * ϑ p := by
  let F : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  have hF_conv : Convex ℝ {p : E × ℝ | F p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
  have hD : interior {x | F x ≠ ⊤} = Ω := by rw [setOf_ite_ne_top, hΩ.interior_eq]
  let Du := subgradientImage (innerₗ E) F Ω
  have hDu_m : MeasurableSet Du := measurableSet_subgradientImage_ite hΩ hu
  let μ := (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν := (volume.restrict Du).withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμ_ac : μ ≪ (volume : Measure E) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hν_ac : ν ≪ (volume : Measure E) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hMA_ν : mongeAmpereMeasure ν F = μ := by
    change mongeAmpereMeasure ν F = (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (f x)
    rw [← hMA, weightedMongeAmpereMeasure_def]
    ext s hs
    rw [mongeAmpereMeasure_apply (ν := volume) ν hF_conv ite_ne_bot hν_ac hs,
      mongeAmpereMeasure_apply (ν := volume) _ hF_conv ite_ne_bot
        (withDensity_absolutelyContinuous volume _) hs]
    let S := subgradientImage (innerₗ E) F (s ∩ interior {x | F x ≠ ⊤})
    have hS_sub : S ⊆ Du := by
      dsimp only [S, Du]
      rw [hD]
      exact subgradientImage_mono (innerₗ E) inter_subset_right
    have hSm : NullMeasurableSet S volume := nullMeasurableSet_subgradientImage hF_conv volume hs
    have hSm_Du : NullMeasurableSet S (volume.restrict Du) :=
      hSm.mono_ac Measure.restrict_le_self.absolutelyContinuous
    change ((volume.restrict Du).withDensity fun p ↦ ENNReal.ofReal (ϑ p)) S = _
    rw [withDensity_apply₀ _ hSm_Du, withDensity_apply₀ _ hSm,
      Measure.restrict_restrict_of_subset hS_sub]
  have hcov : ∀ᵐ p ∂ν, p ∈ subgradientImage (innerₗ E) F (interior {x | F x ≠ ⊤}) := by
    rw [hD, ae_iff]
    change ((volume.restrict Du).withDensity fun p ↦ ENNReal.ofReal (ϑ p)) Duᶜ = 0
    rw [withDensity_apply _ hDu_m.compl, Measure.restrict_restrict hDu_m.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hlaw : HasLaw (∇ fun x ↦ (F x).toReal) ν μ :=
    hasLaw_gradient_of_mongeAmpereMeasure_eq (ρ := volume) hF_conv ite_ne_bot hμ_ac hν_ac hMA_ν hcov
  obtain ⟨C, hC⟩ := hHbdd
  have hmap_int : ∫ x, H ((∇ fun z ↦ (F z).toReal) x) ∂μ = ∫ p, H p ∂ν := by
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      change ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (f x)) univ < ⊤
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal hf0).1 hf_int.hasFiniteIntegral⟩
    have hν_fin : IsFiniteMeasure ν := ⟨by
      rw [← hlaw.map_eq, map_apply₀ hlaw.aemeasurable MeasurableSet.univ.nullMeasurableSet]
      exact hμ_fin.measure_univ_lt_top⟩
    have hH_int : Integrable H ν :=
      Integrable.of_bound hHm.aestronglyMeasurable C (Eventually.of_forall hC)
    have hmap := integral_map hlaw.aemeasurable
      (hlaw.map_eq.symm ▸ hH_int.aestronglyMeasurable)
    exact (hlaw.map_eq ▸ hmap).symm
  have hlhs : ∫ x, H ((∇ fun z ↦ (F z).toReal) x) ∂μ = ∫ x in Ω, H (∇ u x) * f x := by
    have hFm : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict Ω) :=
      hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hFlt : ∀ᵐ x ∂(volume.restrict Ω), ENNReal.ofReal (f x) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    change ∫ x, H ((∇ fun z ↦ (F z).toReal) x) ∂((volume.restrict Ω).withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hFm hFlt]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hf0] with x hxΩ hfx0
    have hev : (fun z ↦ (F z).toReal) =ᶠ[𝓝 x] u :=
      eventually_of_mem (hΩ.mem_nhds hxΩ) fun z hz ↦ by simp [F, hz]
    rw [hev.gradient.self_of_nhds, ENNReal.toReal_ofReal hfx0, smul_eq_mul, mul_comm]
  have hrhs : ∫ p, H p ∂ν = ∫ p in Du, H p * ϑ p := by
    have hθm_r : Measurable fun p ↦ ENNReal.ofReal (ϑ p) := hϑm.ennreal_ofReal
    have hθlt : ∀ᵐ p ∂(volume.restrict Du), ENNReal.ofReal (ϑ p) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    change ∫ p, H p ∂((volume.restrict Du).withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul hθm_r hθlt]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hϑ0] with p hp0
    rw [ENNReal.toReal_ofReal hp0, smul_eq_mul, mul_comm]
  exact hlhs.symm.trans (hmap_int.trans hrhs)

/-- **Unweighted Alexandrov change-of-variables formula.**
Let `Ω ⊆ E` be open, `u : E → ℝ` be convex on `Ω`, and `f : E → ℝ` be nonnegative a.e. and
integrable on `Ω`. If `mongeAmpereMeasure volume (ite Ω u) = (volume.restrict Ω).withDensity
(ENNReal.ofReal ∘ f)`, then for every bounded Borel measurable `H : E → ℝ`,
`∫ x in Ω, H (∇ u x) * f x = ∫ p in ∂u(Ω), H p`. -/
theorem integral_mul_eq_setIntegral_subgradientImage_of_mongeAmpereMeasure_eq
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    {f : E → ℝ} (hf_int : IntegrableOn f Ω volume) (hf0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x)
    (hMA : mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (f x))
    {H : E → ℝ} (hHm : Measurable H) (hHbdd : ∃ C, ∀ p, ‖H p‖ ≤ C) :
    ∫ x in Ω, H (∇ u x) * f x =
      ∫ p in subgradientImage (innerₗ E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω, H p := by
  have hMA1 : weightedMongeAmpereMeasure (fun _ ↦ 1) Ω u =
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (f x) := by
    rwa [weightedMongeAmpereMeasure_one_eq]
  simpa only [mul_one] using
    integral_mul_eq_setIntegral_subgradientImage_of_weightedMongeAmpereMeasure_eq hΩ hu hf_int hf0
      measurable_const (Eventually.of_forall fun _ ↦ zero_le_one) hMA1 hHm hHbdd

end ChangeOfVariables

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic potential
`u(x) = (1 / 2) * ‖x‖ ^ 2` on the unit ball has unweighted Monge–Ampère measure
`volume.restrict (ball 0 1)` and satisfies the Alexandrov change-of-variables identity with strictly
positive subgradient-image volume. -/
theorem exists_quadratic_alexandrov_change_of_variables_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E₂ := ball 0 1
    let u : E₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ConvexOn ℝ Ω u ∧
      (∀ [DecidablePred (· ∈ Ω)],
        mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
          volume.restrict Ω ∧
        0 < ∫ _ in subgradientImage (innerₗ E₂)
          (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω, (1 : ℝ)) := by
  dsimp only
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E₂ := ball 0 1
  let u : E₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hu_grad : ∀ x : E₂, HasGradientAt u x x := fun x ↦ by
    simpa [u] using hasGradientAt_mul_norm_sq_add (a := (1 : ℝ)) (c := (0 : ℝ)) x
  have hgrad_eq : ∇ u = id := funext fun x ↦ (hu_grad x).gradient
  have hu_conv : ConvexOn ℝ Ω u :=
    (convexOn_univ_quad_and_abs (0 : E₂) 0).1.subset (subset_univ Ω) (convex_ball 0 1)
  refine ⟨hu_conv, fun [DecidablePred (· ∈ Ω)] ↦ ?_⟩
  have hd_u : DifferentiableOn ℝ u Ω :=
    fun x _ ↦ (hu_grad x).differentiableAt.differentiableWithinAt
  have hd2_u : DifferentiableOn ℝ (∇ u) Ω := by
    rw [hgrad_eq]; exact differentiable_id.differentiableOn
  have hMA : mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      volume.restrict Ω := by
    rw [mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball hu_conv hd_u hd2_u]
    have hdet1 : ∀ x : E₂, (fderiv ℝ (∇ u) x).det = 1 := fun x ↦ by
      rw [hgrad_eq, fderiv_id]; exact LinearMap.det_id
    simp [hdet1, Ω]
  refine ⟨hMA, ?_⟩
  have hMA_wd : mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      (volume.restrict Ω).withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ) := by
    simpa using hMA
  have hfin_Ω : volume Ω < ⊤ := measure_ball_lt_top
  have hcov := integral_mul_eq_setIntegral_subgradientImage_of_mongeAmpereMeasure_eq
    isOpen_ball hu_conv (integrableOn_const hfin_Ω.ne) (Eventually.of_forall fun _ ↦ zero_le_one)
    hMA_wd (H := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
  simp only [mul_one] at hcov
  rw [← hcov, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E₂) zero_lt_one).ne' hfin_Ω.ne

/-- Sharpness of `[Nontrivial E]` in `mongeAmpereMeasure_ite_add_le`: on the zero-dimensional
Euclidean space `EuclideanSpace ℝ (Fin 0)`, superadditivity fails for `u = 0` and `v = 0` because
`(MA_u + MA_v) {0} > MA_{u + v} {0}`. -/
theorem not_mongeAmpereMeasure_add_le_on_fin_zero :
    let E₀ := EuclideanSpace ℝ (Fin 0)
    ¬(mongeAmpereMeasure (volume : Measure E₀) (fun _ ↦ ((0 : ℝ) : EReal)) +
        mongeAmpereMeasure (volume : Measure E₀) (fun _ ↦ ((0 : ℝ) : EReal)) ≤
      mongeAmpereMeasure (volume : Measure E₀) (fun _ ↦ ((0 + 0 : ℝ) : EReal))) := by
  dsimp only
  let E₀ := EuclideanSpace ℝ (Fin 0)
  have hvol_pos : 0 < (volume : Measure E₀) {(0 : E₀)} := by
    have hball : closedBall (0 : E₀) 1 = {(0 : E₀)} :=
      eq_singleton_iff_unique_mem.2
        ⟨mem_closedBall_self zero_le_one, fun x _ ↦ Subsingleton.elim x 0⟩
    rw [← hball]
    exact measure_closedBall_pos volume 0 zero_lt_one
  have hvol_lt : (volume : Measure E₀) {(0 : E₀)} < ⊤ := measure_singleton_lt_top
  have h0 : mongeAmpereMeasure (volume : Measure E₀) (fun _ ↦ ((0 : ℝ) : EReal)) =
      (volume : Measure E₀) {(0 : E₀)} • dirac (0 : E₀) := by
    have h := mongeAmpereMeasure_mul_norm_sub (E := E₀) (μ := volume) (ν := volume)
      AbsolutelyContinuous.rfl le_rfl (0 : E₀)
    simpa only [zero_mul, closedBall_zero] using h
  rw [add_zero, h0]
  intro hle
  have hval := hle {(0 : E₀)}
  simp only [add_apply, smul_apply, dirac_apply_of_mem (mem_singleton (0 : E₀)), smul_eq_mul,
    mul_one] at hval
  have hlt : (volume : Measure E₀) {(0 : E₀)} <
      (volume : Measure E₀) {(0 : E₀)} + (volume : Measure E₀) {(0 : E₀)} :=
    ENNReal.lt_add_right hvol_lt.ne hvol_pos.ne'
  exact not_le_of_gt hlt hval

end Witnesses

end TauCeti

end
