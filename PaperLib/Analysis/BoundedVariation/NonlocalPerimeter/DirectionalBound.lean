/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Analysis.BoundedVariation.NonlocalPerimeter.Basic
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.MeasureTheory.Function.LocallyIntegrable
/-!
# Directional Variation Bounds and Nonlocal Perimeter Limsup Estimates

Sharp directional finite-difference estimates against the polar decomposition of $|Du|$, global
nonlocal perimeter bounds on convex open domains, and asymptotic $\limsup$ bounds on bounded
Lipschitz domains under standard Lean axioms.

## Main declarations
* `MeasureTheory.integral_mul_abs_inner_eq`, `MeasureTheory.integrable_abs_inner_polarDensity`,
  `MeasureTheory.integral_abs_sub_shift_le_polarDensity`: directional moment and translation bound.
* `MeasureTheory.nonlocalPerimeter_le_of_convex`,
  `MeasureTheory.isBoundedLipschitzDomain_ball_fin_one`: convex bound and 1D ball Lipschitz charts.
* `MeasureTheory.eventually_nonlocalPerimeter_le_add_of_isBoundedLipschitzDomain`,
  `MeasureTheory.limsup_nonlocalPerimeter_le_of_isBoundedLipschitzDomain`,
  `MeasureTheory.nonlocalPerimeter_directional_bound_witness`: Lipschitz $\limsup$ bound & witness.
-/
public section
noncomputable section
namespace MeasureTheory
open Filter Metric Set TauCeti TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology
section PolarDirectionalBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
/-- For a radial kernel $G$ and unit vector $e_0$, $\int_E G(z) |\langle z, v\rangle| \, d\mu(z) =
K_G(e_0) \|v\|$ for all $v \in E$. -/
theorem integral_mul_abs_inner_eq {G : E → ℝ} (hG : IsRadialKernel G) {e₀ : E} (he₀ : ‖e₀‖ = 1) (v
    : E) : ∫ z, G z * |⟪z, v⟫| ∂μ = nonlocalDirectionalIntegral μ G e₀ * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv)]
    have hfun : (fun z : E ↦ G z * |⟪z, v⟫|) = fun z ↦ ‖v‖ * (G z * |⟪z, u⟫|) := funext fun z ↦ by
      calc G z * |⟪z, v⟫| = G z * |⟪z, ‖v‖ • u⟫| := by rw [← hv_eq]
        _ = ‖v‖ * (G z * |⟪z, u⟫|) := by
          rw [real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg v)]; ring
    rw [hfun, integral_const_mul, ← nonlocalDirectionalIntegral_def,
      nonlocalDirectionalIntegral_eq_of_unit hG he₀ hu, mul_comm]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem local_fin_of_lt_top {Ω : Opens E} {u : E → ℝ} (hfin : totalVariationOn μ Ω u < ⊤) :
    ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ⊤ :=
  fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hfin.ne⟩

omit [μ.IsAddHaarMeasure] in
/-- When $u \in L^1_{\mathrm{loc}}(\Omega)$ has finite total variation on $\Omega$, the pairing $y
\mapsto |\langle h, \sigma_u(y)\rangle|$ is integrable with respect to $|Du|$. -/
theorem integrable_abs_inner_polarDensity {Ω : Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω
    μ) (hfin : totalVariationOn μ Ω u < ⊤) (h : E) : Integrable (fun y : Ω ↦ |⟪h, polarDensity μ Ω
    u y⟫|) (variationMeasure μ Ω u) := by
  have hloc := local_fin_of_lt_top hfin
  have : IsFiniteMeasure (variationMeasure μ Ω u) := ⟨by rw [variationMeasure_univ hu hloc]; exact
    hfin⟩
  refine Integrable.of_bound (((continuous_const.inner continuous_id).abs).measurable.comp
    measurable_polarDensity).aestronglyMeasurable ‖h‖ ?_
  filter_upwards [ae_norm_polarDensity_eq_one hu hloc] with y hy
  rw [Real.norm_eq_abs, abs_abs]; exact (abs_real_inner_le_norm h _).trans_eq (by rw [hy, mul_one])

private theorem integral_comp_add_sub_mul_eq_polarDensity {V Ω : Opens E} {h : E} {u : E → ℝ} (hu
    : LocallyIntegrableOn u Ω μ) (hfin : totalVariationOn μ Ω u < ⊤) (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1,
    MapsTo (· + t • h) (V : Set E) (Ω : Set E)) (g : 𝓓(V, ℝ)) (hg : ∀ x, ‖g x‖ ≤ 1) : ∫ x, (u (x +
    h) - u x) * g x ∂μ ≤ ∫ y : Ω, |⟪h, polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u := by
  have hloc := local_fin_of_lt_top hfin
  have hV0 : (V : Set E) ⊆ Ω := fun x hx ↦ by simpa using hVΩ 0 (by simp) hx
  have hV1 : MapsTo (· + h) (V : Set E) (Ω : Set E) := by simpa using hVΩ 1 (by simp)
  obtain ⟨Φ, hΦ⟩ := exists_testFunction_eq_intervalIntegral hVΩ g
  have hΦ1 : ∀ y, ‖Φ y‖ ≤ 1 := fun y ↦ by
    have hbd : ‖∫ t in (0 : ℝ)..1, g (y - t • h)‖ ≤ 1 * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hg _
    simpa [hΦ] using hbd
  have hΦ_deriv : ∀ y, lineDeriv ℝ (Φ : E → ℝ) y h = g y - g (y - h) := fun y ↦ by
    rw [funext hΦ]
    simpa using (g.continuous.hasLineDerivAt_intervalIntegral_comp_sub 0 1 y).lineDeriv
  have hg₀ : Integrable (fun x ↦ g x * u x) μ := by simpa using g.integrable_smul (hu.mono_set hV0)
  have hgh : Integrable (fun y ↦ g (y - h) * u y) μ := by
    simpa using TestFunction.integrable_smul (translateTestFunction hV1 g) hu
  have hgh' : Integrable (fun x ↦ g x * u (x + h)) μ := by simpa using hgh.comp_add_right h
  have htr : ∫ x, g x * u (x + h) ∂μ = ∫ y, g (y - h) * u y ∂μ := by
    simpa using integral_add_right_eq_self (μ := μ) (fun y ↦ g (y - h) * u y) h
  have hpair : ∫ x, (u (x + h) - u x) * g x ∂μ = -∫ y, lineDeriv ℝ (Φ : E → ℝ) y h * u y ∂μ := by
    simp only [hΦ_deriv]
    rw [show (fun x ↦ (u (x + h) - u x) * g x) = fun x ↦ g x * u (x + h) - g x * u x by ext x; ring,
      integral_sub hgh' hg₀, htr, ← integral_sub hgh hg₀, ← integral_neg]
    congr 1 with y; ring
  rw [hpair, integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hu hloc Φ h, neg_neg]
  have hint_rhs := integrable_abs_inner_polarDensity hu hfin h
  have hmeas_lhs : AEStronglyMeasurable (fun y : Ω ↦ Φ y * ⟪h, polarDensity μ Ω u y⟫)
    (variationMeasure μ Ω u) := ((Φ.continuous.comp continuous_subtype_val).measurable.mul
    ((continuous_const.inner continuous_id).measurable.comp
    measurable_polarDensity)).aestronglyMeasurable
  have hbd : ∀ y : Ω, |Φ y * ⟪h, polarDensity μ Ω u y⟫| ≤ |⟪h, polarDensity μ Ω u y⟫| := fun y ↦ by
    rw [abs_mul, ← Real.norm_eq_abs (Φ y)]; exact mul_le_of_le_one_left (abs_nonneg _) (hΦ1 y)
  exact integral_mono (hint_rhs.mono' hmeas_lhs (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
    (hbd y))) hint_rhs fun y ↦ (le_abs_self _).trans (hbd y)

/-- **Sharp directional translation estimate via the polar density.** Whenever $V + [0, 1] h
\subseteq \Omega$ and $|Du|(\Omega) < \infty$, $\int_V |u(x + h) - u(x)| \, d\mu(x) \le
\int_\Omega |\langle h, \sigma_u(y)\rangle| \, d|Du|(y)$. -/
theorem integral_abs_sub_shift_le_polarDensity {V Ω : Opens E} {h : E} {u : E → ℝ} (hu :
    LocallyIntegrableOn u Ω μ) (hfin : totalVariationOn μ Ω u < ⊤) (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1,
    MapsTo (· + t • h) (V : Set E) (Ω : Set E)) : ∫ x in (V : Set E), |u (x + h) - u x| ∂μ ≤ ∫ y :
    Ω, |⟪h, polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u := by
  have hV0 : (V : Set E) ⊆ Ω := fun x hx ↦ by simpa using hVΩ 0 (by simp) hx
  have hV1 : MapsTo (· + h) (V : Set E) (Ω : Set E) := by simpa using hVΩ 1 (by simp)
  set w : E → ℝ := fun x ↦ u (x + h) - u x
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  set F : E → ℝ →L[ℝ] ℝ := fun x ↦ L (w x)
  have hw : LocallyIntegrableOn w V μ := (hu.comp_add_right_of_mapsTo hV1).sub (hu.mono_set hV0)
  have hF : LocallyIntegrableOn F V μ := L.locallyIntegrableOn_comp hw
  set B : ℝ := ∫ y : Ω, |⟪h, polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u
  have hlint : ∫⁻ x in (V : Set E), ‖w x‖ₑ ∂μ ≤ ENNReal.ofReal B :=
    (lintegral_mono fun x ↦ by simp [F, L]).trans <|
      hF.iSup_ofReal_integral_apply_eq_setLIntegral_enorm.symm.trans_le
        (iSup₂_le fun g hg ↦ ENNReal.ofReal_le_ofReal <| by
          simpa only [F, L, w, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
            integral_comp_add_sub_mul_eq_polarDensity hu hfin hVΩ g hg)
  rw [show ∫ x in (V : Set E), |w x| ∂μ = (∫⁻ x in (V : Set E), ‖w x‖ₑ ∂μ).toReal by
    simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_eNorm hw.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal
    (integral_nonneg fun _ ↦ abs_nonneg _))

private theorem integral_polarDensity_kernel_eq {G : E → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z,
    0 ≤ G z) (hG_int : Integrable G μ) (hG_one : ∫ z, G z ∂μ = 1) (hG_mom : Integrable (fun z ↦ G
    z * ‖z‖) μ) {e₀ : E} (he₀ : ‖e₀‖ = 1) {Ω : Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω
    μ) (hfin : totalVariationOn μ Ω u < ⊤) : Integrable (fun z : E ↦ G z * ∫ y : Ω, |⟪z,
    polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u) μ ∧ nonlocalConstant μ G e₀ * ((1 / 2 : ℝ) * ∫
    z : E, G z * ∫ y : Ω, |⟪z, polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u ∂μ) =
    (totalVariationOn μ Ω u).toReal := by
  have hloc := local_fin_of_lt_top hfin
  set ν : Measure Ω := variationMeasure μ Ω u
  have hν_univ : ν univ = totalVariationOn μ Ω u := variationMeasure_univ hu hloc
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact hfin⟩
  let H : E × Ω → ℝ := fun p ↦ G p.1 * |⟪p.1, polarDensity μ Ω u p.2⟫|
  have hH_meas : AEStronglyMeasurable H (μ.prod ν) :=
    (hG_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul (AEStronglyMeasurable.congr
    (measurable_fst.aestronglyMeasurable.inner (measurable_polarDensity.comp
    measurable_snd).aestronglyMeasurable).norm (.of_forall fun _ ↦ Real.norm_eq_abs _))
  have hH_int : Integrable H (μ.prod ν) := by
    refine (hG_mom.mul_prod (integrable_const (1 : ℝ))).mono' hH_meas ?_
    filter_upwards [QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd
      (ae_norm_polarDensity_eq_one hu hloc)] with p hp
    dsimp only [Function.comp_apply] at hp; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn
      p.1), abs_abs, mul_one]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm p.1 _).trans_eq (by rw [hp,
      mul_one])) (hG_nn p.1)
  have hH_left_eq : (fun z : E ↦ G z * ∫ y : Ω, |⟪z, polarDensity μ Ω u y⟫| ∂ν) = fun z : E ↦ ∫ y
    : Ω, H (z, y) ∂ν := funext fun z ↦ (integral_const_mul (G z) _).symm
  refine ⟨hH_left_eq ▸ hH_int.integral_prod_left, ?_⟩
  rw [hH_left_eq, integral_integral_swap hH_int, integral_congr_ae (by
    filter_upwards [ae_norm_polarDensity_eq_one hu hloc] with y hy
    rw [integral_mul_abs_inner_eq hG he₀ (polarDensity μ Ω u y), hy, mul_one]),
    integral_const, smul_eq_mul, Measure.real_def, hν_univ, nonlocalConstant_def]
  field_simp [(nonlocalDirectionalIntegral_pos hG_nn hG_int hG_one hG_mom he₀).ne']

/-- **Global nonlocal perimeter bound on convex domains.** On any convex open set $\Omega
\subseteq E$, every $u \in L^1(\Omega) \cap \mathrm{BV}(\Omega)$ satisfies $C_G(e_0)
\mathcal{P}_{G, \varepsilon, \Omega}(u) \le |Du|(\Omega)$ for all $\varepsilon > 0$. -/
theorem nonlocalPerimeter_le_of_convex {G : E → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_int : Integrable G μ) (hG_one : ∫ z, G z ∂μ = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖)
    μ) {e₀ : E} (he₀ : ‖e₀‖ = 1) {ε : ℝ} (hε : 0 < ε) {Ω : Opens E} (hconv : Convex ℝ (Ω : Set E))
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) (hfin : totalVariationOn μ Ω u < ⊤) : nonlocalConstant μ
    G e₀ * nonlocalPerimeter μ G ε Ω u ≤ (totalVariationOn μ Ω u).toReal := by
  have hC_pos := nonlocalConstant_pos hG_nn hG_int hG_one hG_mom he₀
  obtain ⟨hpol_int, hpol_eq⟩ := integral_polarDensity_kernel_eq hG hG_nn hG_int hG_one hG_mom he₀
    hu.locallyIntegrableOn hfin
  rw [← hpol_eq, nonlocalPerimeter_eq_integral_shift hG_nn hG_int hε Ω.isOpen.measurableSet hu]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hC_pos.le
  refine integral_mono (integrable_nonlocalPerimeter_shift hG_nn hG_int hε Ω.isOpen.measurableSet
    hu) hpol_int fun z ↦ ?_
  rw [hG.neg z, integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (hG_nn z)
  let Vz : Opens E := ⟨(Ω : Set E) ∩ (fun x ↦ x + ε • z) ⁻¹' (Ω : Set E), Ω.isOpen.inter
    (Ω.isOpen.preimage (continuous_add_const _))⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • (ε • z)) (Vz : Set E) (Ω : Set E) := by
    rintro t ⟨ht0, ht1⟩ x ⟨hx0, hx1⟩; dsimp only
    rw [show x + t • (ε • z) = (1 - t) • x + t • (x + ε • z) by
      rw [sub_smul, one_smul, smul_add]; abel]
    exact hconv hx0 hx1 (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  have hscale : ∫ y : Ω, |⟪ε • z, polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u = ε * ∫ y : Ω,
    |⟪z, polarDensity μ Ω u y⟫| ∂variationMeasure μ Ω u := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [real_inner_smul_left, abs_mul, abs_of_pos hε])
  exact (mul_le_mul_of_nonneg_left (integral_abs_sub_shift_le_polarDensity hu.locallyIntegrableOn
    hfin hseg) (inv_nonneg.2 hε.le)).trans_eq (by rw [hscale, inv_mul_cancel_left₀ hε.ne'])
end PolarDirectionalBound
section BoundedLipschitzDomain

/-- For every center $x_0 \in \mathbb{R}^1$ and radius $R > 0$, the open ball $B(x_0, R) \subset
\mathbb{R}^1$ is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_ball_fin_one (x₀ : EuclideanSpace ℝ (Fin 1)) {R : ℝ} (hR : 0 < R)
    : IsBoundedLipschitzDomain (ball x₀ R) := by
  have hdist : ∀ a b : EuclideanSpace ℝ (Fin 1), dist a b = |a 0 - b 0| := fun a b ↦ by
    rw [dist_eq_norm]
    have hsq : ‖a - b‖ ^ 2 = |a 0 - b 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith [norm_nonneg (a - b), abs_nonneg (a 0 - b 0)]
  have hvert : ∀ y : EuclideanSpace ℝ (Fin 1), verticalCoord y = y 0 :=
    verticalCoord_apply_of_pos zero_lt_one
  have hsub0 : ∀ w : EuclideanSpace ℝ (Fin 0), w = 0 := fun w ↦ Subsingleton.elim w 0
  rw [isBoundedLipschitzDomain_iff]; refine ⟨isBounded_ball, R / 4, 1, ?_⟩
  rw [hasLipschitzBoundary_iff]
  refine ⟨zero_lt_one, by positivity, zero_lt_one, isOpen_ball, fun z hz ↦ ?_⟩
  rw [frontier_ball x₀ hR.ne', mem_sphere, hdist] at hz
  have hchart : ∀ (Q : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) (σ : ℝ), (σ = 1 ∨
    σ = -1) → (∀ y, (Q.symm y) 0 = σ * y 0) → z 0 - x₀ 0 = -σ * R →
    BoundaryGraphChart.MatchesCylinder ⟨z, Q, fun _ ↦ 0⟩ (R / 4) 1 (ball x₀ R) := by
    intro Q σ hσ hQsymm hzσ
    set C : BoundaryGraphChart 1 := ⟨z, Q, fun _ ↦ 0⟩
    have hfrom : ∀ y, (C.fromCoord y) 0 - x₀ 0 = σ * (y 0 - R) := fun y ↦ by
      simp only [C, BoundaryGraphChart.fromCoord_apply, PiLp.add_apply, hQsymm]
      rcases hσ with rfl | rfl <;> linarith
    have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [BoundaryGraphChart.matchesCylinder_iff]; refine ⟨?_, ?_⟩ <;> ext y
    · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ball, hdist, hfrom, abs_mul, habs_σ,
        one_mul, mem_boundaryCylinder, hsub0 (tangentialCoord y), norm_zero, hvert, mem_ofPred]
      refine ⟨fun ⟨hy_b, _, hy_c⟩ ↦ ⟨⟨by positivity, hy_c⟩, ?_⟩,
        fun ⟨⟨_, hy_c⟩, hy_pos⟩ ↦ ⟨abs_lt.2 ?_, by positivity, hy_c⟩⟩
      · cases abs_lt.1 (show |y 0| < R by linarith); cases abs_lt.1 hy_b; linarith
      · cases abs_lt.1 (show |y 0| < R by linarith); constructor <;> linarith
    · simp only [mem_inter_iff, C.mem_image_toCoord, frontier_ball x₀ hR.ne', mem_sphere, hdist,
        hfrom, abs_mul, habs_σ, one_mul, mem_boundaryCylinder, hsub0 (tangentialCoord y),
        norm_zero, hvert, mem_ofPred]
      refine ⟨fun ⟨hy_s, _, hy_c⟩ ↦ ⟨⟨by positivity, hy_c⟩, ?_⟩, fun ⟨⟨_, hy_c⟩, hy0⟩ ↦
        ⟨by rw [hy0, zero_sub, abs_neg, abs_of_pos hR], by positivity, hy_c⟩⟩
      cases abs_lt.1 (show |y 0| < R by linarith); rcases eq_or_eq_neg_of_abs_eq hy_s <;> linarith
  rcases eq_or_eq_neg_of_abs_eq hz with hz_pos | hz_neg
  · exact ⟨⟨z, LinearIsometryEquiv.neg ℝ, fun _ ↦ 0⟩, rfl, rfl, fun a b ↦ by simp [hsub0 (a - b)],
      hchart _ (-1) (Or.inr rfl) (fun y ↦ by simp) (by linarith)⟩
  · exact ⟨⟨z, LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0⟩, rfl, rfl, fun a b ↦ by
      simp [hsub0 (a - b)], hchart _ 1 (Or.inl rfl) (fun y ↦ by rw [one_mul]; rfl) (by linarith)⟩

private theorem setIntegral_abs_sub_shift_le_mul_totalVariationOn {E : Type*} [NormedAddCommGroup
    E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ :
    Measure E} [μ.IsAddHaarMeasure] {V W : Opens E} {h : E} {u : E → ℝ} (hu : LocallyIntegrableOn
    u W μ) (hfin : totalVariationOn μ W u < ⊤) (hVW : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) (V :
    Set E) (W : Set E)) : IntegrableOn (fun x ↦ |u (x + h) - u x|) (V : Set E) μ ∧ ∫ x in (V : Set
    E), |u (x + h) - u x| ∂μ ≤ ‖h‖ * (totalVariationOn μ W u).toReal := by
  have hV0 : (V : Set E) ⊆ W := fun x hx ↦ by simpa using hVW 0 (by simp) hx
  have hV1 : MapsTo (· + h) (V : Set E) (W : Set E) := by simpa using hVW 1 (by simp)
  have hw : LocallyIntegrableOn (fun x ↦ u (x + h) - u x) V μ := (hu.comp_add_right_of_mapsTo
    hV1).sub (hu.mono_set hV0)
  have hlint := setLIntegral_enorm_comp_add_sub_le_mul_totalVariationOn hu hVW
  have htop : ‖h‖ₑ * totalVariationOn μ W u < ⊤ := ENNReal.mul_lt_top (by simp) hfin
  have hint : IntegrableOn (fun x ↦ u (x + h) - u x) (V : Set E) μ := ⟨hw.aestronglyMeasurable,
    hlint.trans_lt htop⟩
  refine ⟨by simpa only [IntegrableOn, Real.norm_eq_abs] using hint.norm, ?_⟩
  rw [show ∫ x in (V : Set E), |u (x + h) - u x| ∂μ =
      (∫⁻ x in (V : Set E), ‖u (x + h) - u x‖ₑ ∂μ).toReal by
    simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_eNorm hw.aestronglyMeasurable]
  exact (ENNReal.toReal_mono htop.ne hlint).trans_eq <| by
    rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg h)]

private theorem mem_domain_of_ball_and_gt_profile {d : ℕ} (C : BoundaryGraphChart d) {r₀ M : ℝ} {Ω
    : Set (EuclideanSpace ℝ (Fin d))} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hC : C.MatchesCylinder r₀ M Ω)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ ball C.center r₀) : p ∈ Ω ↔ C.profile
    (tangentialCoord (C.toCoord p)) < verticalCoord (C.toCoord p) := by
  rw [BoundaryGraphChart.matchesCylinder_iff] at hC
  have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hp
  rw [← show C.toCoord p ∈ C.toCoord '' Ω ↔ p ∈ Ω by rw [C.mem_image_toCoord, C.fromCoord_toCoord]]
  refine ⟨fun hm ↦ ?_, fun hlt ↦ ?_⟩
  · have hmem : C.toCoord p ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := ⟨hm, hcyl⟩
    rw [hC.1] at hmem; exact hmem.2
  · have hmem : C.toCoord p ∈
        {y | y ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
      ⟨hcyl, hlt⟩
    rw [← hC.1] at hmem; exact hmem.1

/-- Sharp interior polar-density plus boundary-strip remainder bound on a Lipschitz domain. -/
private theorem lipschitz_domain_sharp_shift_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ
    (Fin d) → ℝ} (hu : IntegrableOn u Ω volume) (hfin : totalVariationOn volume Ω u < ⊤) : ∃ C_Ω :
    ℝ, 0 < C_Ω ∧ ∀ K_in : Set (EuclideanSpace ℝ (Fin d)), IsCompact K_in → K_in ⊆ (Ω : Set _) → ∃
    r : ℝ, 0 < r ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < r → ∫ x in (Ω : Set _) ∩ (· + h) ⁻¹' (Ω :
    Set _), |u (x + h) - u x| ∂volume ≤ (∫ y : Ω, |⟪h, polarDensity volume Ω u y⟫|
    ∂variationMeasure volume Ω u) + C_Ω * ‖h‖ * (variationMeasure volume Ω u ((↑) ⁻¹' ((Ω : Set _)
    \ K_in))).toReal := by
  classical
  obtain ⟨hbdd, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.1 hΩ
  obtain ⟨hd, hr₀, hM, hopen, hcharts⟩ := hasLipschitzBoundary_iff.1 hL
  have hfront_cpt : IsCompact (frontier (Ω : Set _)) := hbdd.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨S, hS_front, hS_cov⟩ := hfront_cpt.elim_nhds_subcover (fun z ↦ ball z (r₀ / 8)) fun z _
    ↦ ball_mem_nhds z (by positivity)
  let chartOf : (z : EuclideanSpace ℝ (Fin d)) → z ∈ S → BoundaryGraphChart d := fun z hz ↦
    (hcharts z (hS_front z hz)).choose
  have hchart_spec : ∀ z (hz : z ∈ S), (chartOf z hz).center = z ∧ (∀ a b, |(chartOf z hz).profile
    a - (chartOf z hz).profile b| ≤ M * ‖a - b‖) ∧ (chartOf z hz).MatchesCylinder r₀ M (Ω : Set _)
    := fun z hz ↦ by
    have hs := (hcharts z (hS_front z hz)).choose_spec; exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := closure (Ω : Set _) \ ⋃ z ∈ S, ball z (r₀ / 8)
  have hK₀_cpt : IsCompact K₀ := hbdd.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff
    (isOpen_biUnion fun _ _ ↦ isOpen_ball)) sdiff_subset
  have hK₀_sub : K₀ ⊆ (Ω : Set _) := fun x ⟨hxcl, hxn⟩ ↦ by
    by_contra hxΩ; exact hxn (hS_cov (by rw [frontier, hopen.interior_eq]; exact ⟨hxcl, hxΩ⟩))
  let C_Ω : ℝ := 1 + (S.card : ℝ) * (2 * M + 5)
  have hu₀ : Integrable ((Ω : Set _).indicator u) volume := (integrable_indicator_iff
    hopen.measurableSet).2 hu
  have htan_smul : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin d)),
      tangentialCoord (c • y) = c • tangentialCoord y := fun c y ↦ by
    ext i; simp [tangentialCoord_apply]
  have hvert_smul : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin d)),
      verticalCoord (c • y) = c * verticalCoord y := fun c y ↦ by simp [hd]
  have htoCoord_add : ∀ (C : BoundaryGraphChart d) (x w : EuclideanSpace ℝ (Fin d)), C.toCoord (x
    + w) = C.toCoord x + C.rotation w := fun C x w ↦ by
    rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply,
      show x + w - C.center = (x - C.center) + w by abel, map_add]
  let ed : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have hed_norm : ‖ed‖ = 1 := by
    have hsq : ‖ed‖ ^ 2 = 1 := by rw [norm_sq_euclideanSplitJoin hd]; simp
    nlinarith [norm_nonneg ed]
  refine ⟨C_Ω, by positivity, fun K_in hK_in_cpt hK_in_sub ↦ ?_⟩
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := K_in ∪ K₀
  have hK₁_cpt : IsCompact K₁ := hK_in_cpt.union hK₀_cpt
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw_Ω⟩ := hK₁_cpt.exists_cthickening_subset_open hopen
    (union_subset hK_in_sub hK₀_sub)
  let δ : ℝ := min (δ_raw / 3) (r₀ / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have h3δ_Ω : cthickening (3 * δ) K₁ ⊆ (Ω : Set _) :=
    (cthickening_mono (by linarith [min_le_left (δ_raw / 3) (r₀ / 8)]) K₁).trans hδ_raw_Ω
  let K_mid : Set (EuclideanSpace ℝ (Fin d)) := cthickening δ K₁
  let V_int : Opens (EuclideanSpace ℝ (Fin d)) := ⟨thickening (2 * δ) K₁, isOpen_thickening⟩
  let W_strip : Opens (EuclideanSpace ℝ (Fin d)) := ⟨(Ω : Set _) \ K₁, hopen.sdiff hK₁_cpt.isClosed⟩
  have hW_le_Ω : W_strip ≤ Ω := fun x hx ↦ hx.1
  have hW_loc : LocallyIntegrableOn u W_strip volume := hu.locallyIntegrableOn.mono_set
    (SetLike.coe_subset_coe.2 hW_le_Ω)
  have hW_fin : totalVariationOn volume W_strip u < ⊤ := (totalVariationOn_mono hW_le_Ω).trans_lt
    hfin
  refine ⟨δ / (M + 3), by positivity, fun h hh ↦ ?_⟩
  have hM3 : (0 : ℝ) < M + 3 := by positivity
  have hh_δ : (M + 3) * ‖h‖ < δ := (mul_lt_mul_of_pos_left hh hM3).trans_eq (by field_simp
    [hM3.ne'])
  have hh_chart : (M + 3) * ‖h‖ < r₀ / 2 := by linarith [min_le_right (δ_raw / 3) (r₀ / 8)]
  let f_diff : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |u (x + h) - u x|
  let Ωh := (Ω : Set _) ∩ (· + h) ⁻¹' (Ω : Set _)
  have hΩh_open : IsOpen Ωh := hopen.inter (hopen.preimage (continuous_add_const h))
  have hint_Ωh : IntegrableOn f_diff Ωh volume := (((hu₀.comp_add_right h).sub
    hu₀).norm).integrableOn.congr_fun (fun x hx ↦ by
        have hx2 : x + h ∈ (Ω : Set _) := hx.2; dsimp only [Pi.sub_apply, f_diff]
        rw [Real.norm_eq_abs, indicator_of_mem hx2, indicator_of_mem hx.1])
      hΩh_open.measurableSet
  have hV_seg : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) (V_int : Set _) (Ω : Set _) := by
    rintro t ⟨ht0, ht1⟩ x hx; change x ∈ thickening (2 * δ) K₁ at hx
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
    refine h3δ_Ω (closedBall_subset_cthickening hk (3 * δ) ?_)
    calc dist (x + t • h) k ≤ dist (x + t • h) x + dist x k := dist_triangle _ _ _
      _ ≤ t * ‖h‖ + 2 * δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]; linarith
      _ ≤ 3 * δ := by nlinarith [norm_nonneg h]
  obtain ⟨hintV, _⟩ := setIntegral_abs_sub_shift_le_mul_totalVariationOn hu.locallyIntegrableOn
    hfin hV_seg
  have hpolV := integral_abs_sub_shift_le_polarDensity hu.locallyIntegrableOn hfin hV_seg
  let B : (z : EuclideanSpace ℝ (Fin d)) → Opens _ := fun z ↦ ⟨(Ωh ∩ ball z (r₀ / 8)) \ K_mid,
    (hΩh_open.inter isOpen_ball).sdiff isClosed_cthickening⟩
  have hintB : ∀ z, IntegrableOn f_diff (B z : Set _) volume := fun z ↦ hint_Ωh.mono_set fun x hx
    ↦ hx.1.1
  have hB_bd : ∀ z ∈ S, ∫ x in (B z : Set _), f_diff x ∂volume ≤ (2 * M + 5) * ‖h‖ *
    (totalVariationOn volume W_strip u).toReal := fun z hz ↦ by
    obtain ⟨hcent, hlip, hC⟩ := hchart_spec z hz
    let C := chartOf z hz
    let s : ℝ := (M + 2) * ‖h‖
    have hs_nn : 0 ≤ s := mul_nonneg (by linarith) (norm_nonneg h)
    let v : EuclideanSpace ℝ (Fin d) := C.rotation.symm (s • ed)
    have hv_rot : C.rotation v = s • ed := C.rotation.apply_symm_apply _
    have hv_norm : ‖v‖ = s := by
      rw [C.rotation.symm.norm_map, norm_smul, hed_norm, mul_one, Real.norm_of_nonneg hs_nn]
    have hB_ball : ∀ x ∈ B z, x ∈ ball C.center (r₀ / 2) := fun x ⟨⟨_, hxb⟩, _⟩ ↦ hcent.symm ▸
      ball_subset_ball (by linarith) hxb
    have hball : ∀ x ∈ B z, ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ (M + 3) * ‖h‖ → x + w ∈ ball
      C.center r₀ := fun x hxB w hw ↦ by
      have hxball := hB_ball x hxB; rw [mem_ball, dist_eq_norm] at hxball ⊢
      calc ‖x + w - C.center‖ ≤ ‖x - C.center‖ + ‖w‖ := by
            simpa [show x + w - C.center = (x - C.center) + w by abel] using
              norm_add_le (x - C.center) w
        _ < r₀ := by linarith [hw.trans_lt hh_chart]
    have havoid : ∀ x ∈ B z, ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ (M + 3) * ‖h‖ → x + w ∈ (Ω :
      Set _) → x + w ∈ (W_strip : Set _) := fun x ⟨_, hxn⟩ w hw hxΩ ↦ ⟨hxΩ, fun hxwK₁ ↦ hxn
      (closedBall_subset_cthickening hxwK₁ δ <| by
        rw [mem_closedBall, dist_eq_norm, show x - (x + w) = -w by abel, norm_neg]
        exact hw.trans hh_δ.le)⟩
    have hray_Ω : ∀ p ∈ (Ω : Set _), p ∈ ball C.center r₀ → ∀ t : ℝ, 0 ≤ t → p + t • v ∈ ball
      C.center r₀ → p + t • v ∈ (Ω : Set _) := fun p hpΩ hpb t ht0 hptb ↦ by
      have hp_prof := (mem_domain_of_ball_and_gt_profile C hr₀ hM.le hC hpb).1 hpΩ
      rw [mem_domain_of_ball_and_gt_profile C hr₀ hM.le hC hptb, htoCoord_add, map_smul, hv_rot,
        smul_smul, tangentialCoord_add, htan_smul, tangentialCoord_euclideanSplitJoin, smul_zero,
        add_zero, verticalCoord_add, hvert_smul, verticalCoord_euclideanSplitJoin hd, mul_one]
      linarith [mul_nonneg ht0 hs_nn]
    have hshift_seg : ∀ (w step : EuclideanSpace ℝ (Fin d)), (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B z, x +
      w + t • step ∈ (W_strip : Set _)) → IntegrableOn (fun x ↦ |u (x + w + step) - u (x + w)|) (B
      z : Set _) volume ∧ ∫ x in (B z : Set _), |u (x + w + step) - u (x + w)| ∂volume ≤ ‖step‖ *
      (totalVariationOn volume W_strip u).toReal := fun w step hseg ↦ by
      let Bw : Opens _ :=
        ⟨(· - w) ⁻¹' (B z : Set _), (B z).isOpen.preimage (continuous_sub_right w)⟩
      obtain ⟨hint_Bw, hbd_Bw⟩ := setIntegral_abs_sub_shift_le_mul_totalVariationOn (V := Bw)
        hW_loc hW_fin fun t ht y hy ↦ by
          dsimp only; simpa [sub_add_cancel] using hseg t ht (y - w) hy
      have hind := (integrable_indicator_iff Bw.isOpen.measurableSet).2 hint_Bw
      have himg : (fun x ↦ x + w) '' (B z : Set _) = (Bw : Set _) := by
        ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
          rw [← hxy]; change (x + w) - w ∈ (B z : Set _); simpa using hx,
          fun hy ↦ ⟨y - w, hy, sub_add_cancel y w⟩⟩
      change ∫ x in (Bw : Set _), |u (x + step) - u x| ∂volume ≤ _ at hbd_Bw
      rw [← himg, (measurePreserving_add_right volume w).setIntegral_image_emb
        (Homeomorph.addRight w).measurableEmbedding] at hbd_Bw
      exact ⟨(hind.comp_add_right w).integrableOn.congr_fun (fun x hx ↦ indicator_of_mem (by
        change (x + w) - w ∈ (B z : Set _); simpa using hx) _) (B z).isOpen.measurableSet, hbd_Bw⟩
    obtain ⟨hint1, hbd1⟩ := setIntegral_abs_sub_shift_le_mul_totalVariationOn (V := B z)
      hW_loc hW_fin fun t ⟨ht0, _⟩ x hxB ↦ by
        have htw : ‖t • v‖ ≤ (M + 3) * ‖h‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht0, hv_norm]; nlinarith [norm_nonneg h]
        exact havoid x hxB (t • v) htw (hray_Ω x hxB.1.1.1 (ball_subset_ball (by linarith)
          (hB_ball x hxB)) t ht0 (hball x hxB _ htw))
    obtain ⟨hint2, hbd2⟩ := hshift_seg v h fun t ⟨ht0, ht1⟩ x hxB ↦ by
      rw [add_assoc]
      have hnorm_vt : ‖v + t • h‖ ≤ (M + 3) * ‖h‖ := (norm_add_le _ _).trans <| by
        rw [hv_norm, norm_smul, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg h]
      refine havoid x hxB (v + t • h) hnorm_vt ?_
      have hx_prof := (mem_domain_of_ball_and_gt_profile C hr₀ hM.le hC (ball_subset_ball (by
        linarith) (hB_ball x hxB))).1 hxB.1.1.1
      rw [mem_domain_of_ball_and_gt_profile C hr₀ hM.le hC (hball x hxB _ hnorm_vt), htoCoord_add,
        map_add, hv_rot, map_smul, tangentialCoord_add, tangentialCoord_add, htan_smul,
        tangentialCoord_euclideanSplitJoin, smul_zero, zero_add, verticalCoord_add,
        verticalCoord_add, hvert_smul, hvert_smul, verticalCoord_euclideanSplitJoin hd, mul_one]
      have htan_le : ‖tangentialCoord (t • C.rotation h)‖ ≤ ‖h‖ := (norm_tangentialCoord_le
        _).trans <| by
          rw [norm_smul, Real.norm_of_nonneg ht0, C.rotation.norm_map]; nlinarith [norm_nonneg h]
      have hprof_diff := hlip (tangentialCoord (C.toCoord x) + tangentialCoord (t • C.rotation h))
        (tangentialCoord (C.toCoord x))
      rw [add_sub_cancel_left] at hprof_diff
      have hvert_abs : |verticalCoord (C.rotation h)| ≤ ‖h‖ := by
        calc |verticalCoord (C.rotation h)| ≤ ‖C.rotation h‖ := by
              simpa [verticalCoord_apply_of_pos hd] using
                PiLp.norm_apply_le (C.rotation h) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
          _ = ‖h‖ := C.rotation.norm_map h
      nlinarith [(le_abs_self _).trans hprof_diff, mul_le_mul_of_nonneg_left htan_le hM.le,
        (abs_le.1 hvert_abs).1, norm_nonneg h]
    obtain ⟨hint3, hbd3⟩ := hshift_seg h v fun t ⟨ht0, ht1⟩ x hxB ↦ by
      have hnorm_htv : ‖h + t • v‖ ≤ (M + 3) * ‖h‖ := (norm_add_le _ _).trans <| by
        rw [norm_smul, Real.norm_of_nonneg ht0, hv_norm]; nlinarith [hs_nn]
      rw [add_assoc]; refine havoid x hxB (h + t • v) hnorm_htv ?_; rw [← add_assoc]
      exact hray_Ω (x + h) hxB.1.1.2 (hball x hxB h (by nlinarith [norm_nonneg h])) t ht0 (by
        simpa only [add_assoc] using hball x hxB (h + t • v) hnorm_htv)
    let f1 := fun x ↦ |u (x + v) - u x|
    let f2 := fun x ↦ |u (x + v + h) - u (x + v)|
    let f3 := fun x ↦ |u (x + h + v) - u (x + h)|
    have hint12 : IntegrableOn (fun x ↦ f1 x + f2 x) (B z : Set _) volume := hint1.add hint2
    have hint_sum : IntegrableOn (fun x ↦ (f1 x + f2 x) + f3 x) (B z : Set _) volume :=
      hint12.add hint3
    calc ∫ x in (B z : Set _), f_diff x ∂volume
        ≤ ∫ x in (B z : Set _), (f1 x + f2 x) + f3 x ∂volume :=
          setIntegral_mono_on (hintB z) hint_sum (B z).isOpen.measurableSet fun x _ ↦ by
            have h1 := abs_sub_le (u (x + h)) (u (x + v)) (u x)
            have h2 := abs_sub_le (u (x + h)) (u (x + v + h)) (u (x + v))
            have hvh : |u (x + h) - u (x + v + h)| = |u (x + h + v) - u (x + h)| := by
              rw [add_right_comm x v h, abs_sub_comm]
            dsimp only [f_diff, f1, f2, f3]; linarith
      _ = (∫ x in (B z : Set _), f1 x ∂volume + ∫ x in (B z : Set _), f2 x ∂volume) +
            ∫ x in (B z : Set _), f3 x ∂volume := by
          rw [integral_add hint12 hint3, integral_add hint1 hint2]
      _ ≤ (2 * M + 5) * ‖h‖ * (totalVariationOn volume W_strip u).toReal :=
          (add_le_add (add_le_add hbd1 hbd2) hbd3).trans_eq (by rw [hv_norm]; ring)
  have hiA : Integrable (Ωh.indicator f_diff) volume :=
    (integrable_indicator_iff hΩh_open.measurableSet).2 hint_Ωh
  have hiV : Integrable ((V_int : Set _).indicator f_diff) volume :=
    (integrable_indicator_iff V_int.isOpen.measurableSet).2 hintV
  have hfin_sum : ∀ T : Finset (EuclideanSpace ℝ (Fin d)), Integrable (fun x ↦ ∑ z ∈ T, (B z : Set
    _).indicator f_diff x) volume ∧ ∫ x, (∑ z ∈ T, (B z : Set _).indicator f_diff x) ∂volume = ∑ z
    ∈ T, ∫ x, (B z : Set _).indicator f_diff x ∂volume := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have ha_int : Integrable ((B a : Set _).indicator f_diff) volume :=
        (integrable_indicator_iff (B a).isOpen.measurableSet).2 (hintB a)
      simp only [Finset.sum_insert ha]
      exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
  have hcov_int : ∫ x in Ωh, f_diff x ∂volume ≤ ∫ x in (V_int : Set _), f_diff x ∂volume + ∑ z ∈
    S, ∫ x in (B z : Set _), f_diff x ∂volume := by
    rw [← integral_indicator hΩh_open.measurableSet, ← integral_indicator
      V_int.isOpen.measurableSet, Finset.sum_congr rfl fun z _ ↦ (integral_indicator (B
      z).isOpen.measurableSet).symm, ← (hfin_sum S).2, ← integral_add hiV (hfin_sum S).1]
    refine integral_mono hiA (hiV.add (hfin_sum S).1) fun x ↦ ?_
    have hV_nn : 0 ≤ (V_int : Set _).indicator f_diff x := indicator_nonneg (fun _ _ ↦ abs_nonneg
      _) x
    have hS_nn : 0 ≤ ∑ z ∈ S, (B z : Set _).indicator f_diff x := Finset.sum_nonneg fun z _ ↦
      indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
    by_cases hxA : x ∈ Ωh
    · rw [indicator_of_mem hxA]
      by_cases hxmid : x ∈ K_mid
      · have hxV : x ∈ (V_int : Set _) :=
          cthickening_subset_thickening' (mul_pos zero_lt_two hδ_pos) (by linarith) K₁ hxmid
        rw [indicator_of_mem hxV]; exact le_add_of_nonneg_right hS_nn
      · have hxU : x ∈ ⋃ z ∈ S, ball z (r₀ / 8) := by
          by_contra hxn
          exact hxmid (self_subset_cthickening _ (subset_union_right ⟨subset_closure hxA.1, hxn⟩))
        rw [mem_iUnion₂] at hxU; obtain ⟨z₀, hz₀S, hxz₀⟩ := hxU
        exact le_add_of_nonneg_of_le hV_nn <| (indicator_of_mem (show x ∈ (B z₀ : Set _) from
          ⟨⟨hxA, hxz₀⟩, hxmid⟩) f_diff).symm.trans_le (Finset.single_le_sum (f := fun z ↦ (B z :
          Set _).indicator f_diff x) (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) x) hz₀S)
    · rw [indicator_of_notMem hxA]; exact add_nonneg hV_nn hS_nn
  refine hcov_int.trans (add_le_add hpolV ?_)
  let W_in : Opens _ := ⟨(Ω : Set _) \ K_in, hopen.sdiff hK_in_cpt.isClosed⟩
  have hW_in_le : W_in ≤ Ω := fun x hx ↦ hx.1
  have htv_le : (totalVariationOn volume W_strip u).toReal ≤ (variationMeasure volume Ω u ((↑) ⁻¹'
    ((Ω : Set _) \ K_in))).toReal := by
    have hpre := variationMeasure_preimage_coe hu.locallyIntegrableOn (local_fin_of_lt_top hfin)
      hW_in_le
    change variationMeasure volume Ω u ((↑) ⁻¹' ((Ω : Set _) \ K_in)) =
      totalVariationOn volume W_in u at hpre
    rw [hpre]; exact ENNReal.toReal_mono ((totalVariationOn_mono hW_in_le).trans_lt hfin).ne
      (totalVariationOn_mono fun x ⟨hxΩ, hxn⟩ ↦ ⟨hxΩ, fun hxin ↦ hxn (Or.inl hxin)⟩)
  calc ∑ z ∈ S, ∫ x in (B z : Set _), f_diff x ∂volume
      ≤ ((S.card : ℝ) * (2 * M + 5)) * ‖h‖ * (totalVariationOn volume W_strip u).toReal :=
        (Finset.sum_le_sum hB_bd).trans_eq (by simp [mul_assoc])
    _ ≤ C_Ω * ‖h‖ * (variationMeasure volume Ω u ((↑) ⁻¹' ((Ω : Set _) \ K_in))).toReal :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [C_Ω]; linarith) (norm_nonneg h))
          htv_le ENNReal.toReal_nonneg (by positivity)

/-- **Eventual asymptotic nonlocal perimeter upper bound on bounded Lipschitz domains.** For every
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, $u \in L^1(\Omega)$ with $|Du|(\Omega) <
\infty$, and $\eta > 0$, one has $C_G(e_0) \mathcal{P}_{G, \varepsilon, \Omega}(u) \le
|Du|(\Omega) + \eta$ for all sufficiently small $\varepsilon > 0$. -/
theorem eventually_nonlocalPerimeter_le_add_of_isBoundedLipschitzDomain {d : ℕ} {Ω : Opens
    (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin
    d)))) {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_int : Integrable G volume) (hG_one : ∫ z, G z ∂volume = 1) (hG_mom : Integrable (fun z ↦ G
    z * ‖z‖) volume) {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) {u : EuclideanSpace ℝ (Fin
    d) → ℝ} (hu : IntegrableOn u Ω volume) (hfin : totalVariationOn volume Ω u < ⊤) {η : ℝ} (hη :
    0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u
    ≤ (totalVariationOn volume Ω u).toReal + η := by
  classical
  have hC_pos := nonlocalConstant_pos hG_nn hG_int hG_one hG_mom he₀
  obtain ⟨hpol_int, hpol_eq⟩ := integral_polarDensity_kernel_eq hG hG_nn hG_int hG_one hG_mom he₀
    hu.locallyIntegrableOn hfin
  obtain ⟨C_s, hC_s_pos, hsharp⟩ := lipschitz_domain_sharp_shift_bound hΩ hu hfin
  set ν : Measure Ω := variationMeasure volume Ω u
  have : IsFiniteMeasure ν :=
    ⟨by rw [variationMeasure_univ hu.locallyIntegrableOn (local_fin_of_lt_top hfin)]; exact hfin⟩
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let I : ℝ := ∫ x in (Ω : Set _), |u x| ∂volume
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ G z * ‖z‖
  have hm_nn : ∀ z, 0 ≤ m z := fun z ↦ mul_nonneg (hG_nn z) (norm_nonneg z)
  let η' : ℝ := η / (2 * nonlocalConstant volume G e₀); have hη'_pos : 0 < η' := by positivity
  have hcov_tendsto : Tendsto (fun n : ℕ ↦ (ν (compactCovering Ω n)ᶜ).toReal) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n : ℕ ↦ (isCompact_compactCovering Ω
      n).isClosed.measurableSet.compl.nullMeasurableSet) (fun _ _ h ↦ compl_subset_compl.2
      (compactCovering_subset Ω h)) ⟨0, measure_ne_top ν _⟩
    rw [← compl_iUnion, iUnion_compactCovering, compl_univ, measure_empty] at ht
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      ht
  have hcov_scaled : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * C_s * (∫ z, m z ∂volume) * (ν
      (compactCovering Ω n)ᶜ).toReal) atTop (𝓝 0) := by
    simpa using hcov_tendsto.const_mul _
  obtain ⟨n₀, hn₀⟩ := (hcov_scaled.eventually (gt_mem_nhds hη'_pos)).exists
  let K_in : Set (EuclideanSpace ℝ (Fin d)) := ((↑) : Ω → _) '' compactCovering Ω n₀
  have hpre_eq : ((↑) : Ω → _) ⁻¹' ((Ω : Set _) \ K_in) = (compactCovering Ω n₀)ᶜ := by
    ext y; simp [K_in]
  obtain ⟨r₀, hr₀_pos, hbd_sharp⟩ := hsharp K_in ((isCompact_compactCovering Ω n₀).image
    continuous_subtype_val) (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have htail_tendsto : Tendsto (fun R : ℝ ↦ ∫ z in (ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, m z
    ∂volume) atTop (𝓝 0) := by
    have hdct : Tendsto (fun R : ℝ ↦ ∫ z, (ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator m z
      ∂volume) atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂volume)) :=
      tendsto_integral_filter_of_dominated_convergence m (.of_forall fun _ ↦
      hG_mom.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl) (.of_forall fun R ↦
      .of_forall fun z ↦ by
          by_cases hz : z ∈ (ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (hm_nn z)]
          · simp [hz, hm_nn z]) hG_mom (.of_forall fun z ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_gt_atTop ‖z‖] with R hR
          simp [show z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R by simpa using hR])
    simpa [integral_indicator isOpen_ball.measurableSet.compl] using hdct
  have hfar_lim : Tendsto (fun ε : ℝ ↦ (I / r₀) * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin d)) (r₀
    / ε))ᶜ, m z ∂volume) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using (htail_tendsto.comp
      (Filter.Tendsto.const_mul_atTop hr₀_pos tendsto_inv_nhdsGT_zero)).const_mul (I / r₀)
  filter_upwards [self_mem_nhdsWithin, hfar_lim.eventually (gt_mem_nhds hη'_pos)] with ε hε hfar_lt
  have hu₀ : Integrable ((Ω : Set _).indicator u) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hu
  have hL1_shift_le : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ x in (Ω : Set _) ∩ (· + w) ⁻¹' (Ω : Set _), |u (x + w) - u x| ∂volume ≤ 2 * I := fun w ↦ by
    let u₀ := (Ω : Set _).indicator u
    have hu₀_eq : ∫ x, ‖u₀ x‖ ∂volume = I := by
      dsimp only [I]; rw [← integral_indicator Ω.isOpen.measurableSet]
      exact integral_congr_ae (.of_forall fun x ↦ by
        by_cases hx : x ∈ (Ω : Set _) <;> simp [u₀, hx, Real.norm_eq_abs])
    have hi_diff : Integrable (fun x ↦ ‖u₀ (x + w) - u₀ x‖) volume :=
      ((hu₀.comp_add_right w).sub hu₀).norm
    have hcongr : ∫ x in (Ω : Set _) ∩ (· + w) ⁻¹' (Ω : Set _), |u (x + w) - u x| ∂volume =
        ∫ x in (Ω : Set _) ∩ (· + w) ⁻¹' (Ω : Set _), ‖u₀ (x + w) - u₀ x‖ ∂volume :=
      setIntegral_congr_fun (Ω.isOpen.measurableSet.inter (Ω.isOpen.measurableSet.preimage
        (measurable_add_const w))) fun x hx ↦ by
          have hx1 : x ∈ (Ω : Set _) := hx.1; have hx2 : x + w ∈ (Ω : Set _) := hx.2
          dsimp only [u₀]; rw [Real.norm_eq_abs, indicator_of_mem hx2, indicator_of_mem hx1]
    calc ∫ x in (Ω : Set _) ∩ (· + w) ⁻¹' (Ω : Set _), |u (x + w) - u x| ∂volume
        = ∫ x in (Ω : Set _) ∩ (· + w) ⁻¹' (Ω : Set _), ‖u₀ (x + w) - u₀ x‖ ∂volume := hcongr
      _ ≤ ∫ x, ‖u₀ (x + w) - u₀ x‖ ∂volume :=
          setIntegral_le_integral hi_diff (.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ∫ x, ‖u₀ (x + w)‖ + ‖u₀ x‖ ∂volume :=
          integral_mono hi_diff ((hu₀.norm.comp_add_right w).add hu₀.norm) fun _ ↦ norm_sub_le _ _
      _ = 2 * I := by
          rw [integral_add (hu₀.norm.comp_add_right w) hu₀.norm,
            integral_add_right_eq_self (fun y ↦ ‖u₀ y‖) w, hu₀_eq]; ring
  let B_far := ball (0 : EuclideanSpace ℝ (Fin d)) (r₀ / ε)
  let c₁ : ℝ := C_s * (ν (compactCovering Ω n₀)ᶜ).toReal; let c₂ : ℝ := 2 * I / r₀
  have hc₁ : 0 ≤ c₁ := mul_nonneg hC_s_pos.le ENNReal.toReal_nonneg
  have hc₂ : 0 ≤ c₂ := div_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _))
    hr₀_pos.le
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∫ y : Ω, |⟪z, polarDensity volume Ω u y⟫| ∂ν
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ G z * Q z
  let Maj : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ P z + c₁ * m z + B_farᶜ.indicator (c₂ * m ·) z
  have hi2 : Integrable (fun z ↦ c₁ * m z) volume := hG_mom.const_mul c₁
  have hi3 : Integrable (B_farᶜ.indicator (fun w ↦ c₂ * m w)) volume :=
    (hG_mom.const_mul c₂).indicator isOpen_ball.measurableSet.compl
  have hF_le : ∀ z, G (-z) * (∫ x in (Ω : Set _) ∩ (fun x ↦ x + ε • z) ⁻¹' (Ω : Set _),
      ε⁻¹ * |u (x + ε • z) - u x| ∂volume) ≤ Maj z := fun z ↦ by
    rw [hG.neg z, integral_const_mul]
    set S : ℝ := ε⁻¹ * ∫ x in (Ω : Set _) ∩ (fun x ↦ x + ε • z) ⁻¹' (Ω : Set _),
      |u (x + ε • z) - u x| ∂volume
    have hS_le : S ≤ Q z + c₁ * ‖z‖ + B_farᶜ.indicator (fun w ↦ c₂ * ‖w‖) z := by
      have hn1 : 0 ≤ Q z := integral_nonneg fun _ ↦ abs_nonneg _
      have hn2 : 0 ≤ c₁ * ‖z‖ := mul_nonneg hc₁ (norm_nonneg z)
      have hn3 : 0 ≤ B_farᶜ.indicator (fun w ↦ c₂ * ‖w‖) z := indicator_nonneg (fun w _ ↦
        mul_nonneg hc₂ (norm_nonneg w)) z
      by_cases hzfar : z ∈ B_far
      · have hεz_lt : ‖ε • z‖ < r₀ := by
          rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
          exact (lt_div_iff₀ hε).1 (by simpa [B_far] using hzfar)
        have hbd := hbd_sharp (ε • z) hεz_lt; rw [hpre_eq] at hbd
        have hsc : Q (ε • z) = ε * Q z := by
          dsimp only [Q]; rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [real_inner_smul_left, abs_mul, abs_of_pos hε])
        have hz1 : S ≤ Q z + c₁ * ‖z‖ := (mul_le_mul_of_nonneg_left hbd (inv_nonneg.2
          hε.le)).trans_eq (by change ε⁻¹ * (Q (ε • z) + _) = _; rw [hsc, norm_smul,
            Real.norm_of_nonneg hε.le]; dsimp only [c₁]; field_simp [hε.ne'])
        linarith
      · have hz_ge : r₀ / ε ≤ ‖z‖ := not_lt.1 (by simpa [B_far] using hzfar)
        have hinv_le : ε⁻¹ ≤ ‖z‖ / r₀ := by
          rw [inv_eq_one_div, div_le_div_iff₀ hε hr₀_pos]; rw [div_le_iff₀ hε] at hz_ge; linarith
        have hz2 : S ≤ B_farᶜ.indicator (fun w ↦ c₂ * ‖w‖) z := by
          rw [indicator_of_mem hzfar]; exact (mul_le_mul hinv_le (hL1_shift_le (ε • z))
            (integral_nonneg fun _ ↦ abs_nonneg _) (div_nonneg (norm_nonneg z)
            hr₀_pos.le)).trans_eq (by dsimp only [c₂]; ring)
        linarith
    refine (mul_le_mul_of_nonneg_left hS_le (hG_nn z)).trans_eq ?_
    dsimp only [Maj, P, m]; by_cases hzfar : z ∈ B_far <;> simp [hzfar] <;> ring
  have h12 : Integrable (fun z ↦ P z + c₁ * m z) volume := hpol_int.add hi2
  have hint_le : nonlocalPerimeter volume G ε Ω u ≤ (1 / 2 : ℝ) * ∫ z, Maj z ∂volume := by
    rw [nonlocalPerimeter_eq_integral_shift hG_nn hG_int hε Ω.isOpen.measurableSet hu]
    exact mul_le_mul_of_nonneg_left (integral_mono (integrable_nonlocalPerimeter_shift hG_nn
      hG_int hε Ω.isOpen.measurableSet hu) (h12.add hi3) hF_le) (by norm_num)
  have hMaj_eval : (1 / 2 : ℝ) * ∫ z, Maj z ∂volume = ((1 / 2 : ℝ) * ∫ z, P z ∂volume) + ((1 /
      2 : ℝ) * C_s * (∫ z, m z ∂volume) * (ν (compactCovering Ω n₀)ᶜ).toReal) + ((I / r₀) * ∫ z in
      B_farᶜ, m z ∂volume) := by
    dsimp only [Maj]; rw [integral_add h12 hi3, integral_add hpol_int hi2, integral_const_mul,
      integral_indicator isOpen_ball.measurableSet.compl, integral_const_mul]; dsimp [c₁, c₂]; ring
  calc nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u
      ≤ nonlocalConstant volume G e₀ * (((1 / 2 : ℝ) * ∫ z, P z ∂volume) + 2 * η') :=
        mul_le_mul_of_nonneg_left (by linarith [hint_le, hMaj_eval, hn₀, hfar_lt]) hC_pos.le
    _ = (totalVariationOn volume Ω u).toReal + η := by
        rw [mul_add, hpol_eq]; dsimp only [η']; field_simp [hC_pos.ne']

/-- **Asymptotic nonlocal perimeter $\limsup$ bound on bounded Lipschitz domains.** On any bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, every $u \in L^1(\Omega)$ with $|Du|(\Omega) <
\infty$ satisfies $\limsup_{\varepsilon \to 0^+} C_G(e_0) \mathcal{P}_{G, \varepsilon, \Omega}(u)
\le |Du|(\Omega)$. -/
theorem limsup_nonlocalPerimeter_le_of_isBoundedLipschitzDomain {d : ℕ} {Ω : Opens (EuclideanSpace
    ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {G :
    EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z) (hG_int :
    Integrable G volume) (hG_one : ∫ z, G z ∂volume = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖)
    volume) {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IntegrableOn u Ω volume) (hfin : totalVariationOn volume Ω u < ⊤) : Filter.limsup (fun ε
    ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u) (𝓝[>] (0 : ℝ)) ≤
    (totalVariationOn volume Ω u).toReal := by
  have hC_pos := nonlocalConstant_pos hG_nn hG_int hG_one hG_mom he₀
  have hcobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ε ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u) :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ)) (.of_forall fun ε ↦
      mul_nonneg hC_pos.le (nonlocalPerimeter_nonneg hG_nn ε Ω u))
  exact le_of_forall_pos_le_add fun η hη ↦ limsup_le_of_le hcobdd
    (eventually_nonlocalPerimeter_le_add_of_isBoundedLipschitzDomain hΩ hG hG_nn hG_int hG_one
    hG_mom he₀ hu hfin hη)

/-- **One-dimensional step-jump witness on $B(0, 1) \subset \mathbb{R}^1$** instantiating convex
and bounded-Lipschitz nonlocal perimeter upper bounds. -/
theorem nonlocalPerimeter_directional_bound_witness :
    let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨B₁, isOpen_ball⟩
    let G : EuclideanSpace ℝ (Fin 1) → ℝ := B₁.indicator (fun _ ↦ (volume.real B₁)⁻¹)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := {x | 0 < x 0}.indicator 1
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧ IsRadialKernel G ∧
      0 < totalVariationOn volume Ω u ∧ totalVariationOn volume Ω u < ⊤ ∧
      (∀ ε > 0, nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u ≤
        (totalVariationOn volume Ω u).toReal) ∧
      Filter.limsup (fun ε ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u)
        (𝓝[>] (0 : ℝ)) ≤ (totalVariationOn volume Ω u).toReal := by
  intro B₁ Ω G e₀ u
  have hΩ : IsBoundedLipschitzDomain B₁ := isBoundedLipschitzDomain_ball_fin_one 0 zero_lt_one
  have hB_pos : 0 < volume B₁ := measure_ball_pos volume 0 zero_lt_one
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hBr_pos : 0 < volume.real B₁ := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  have hrad : IsRadialKernel G := fun x y hxy ↦ by
    have hmem : x ∈ B₁ ↔ y ∈ B₁ := by simp [B₁, hxy]
    by_cases hx : x ∈ B₁ <;> simp [G, hx, hmem.mp, mt hmem.mpr]
  have hG_nn : ∀ z, 0 ≤ G z := fun z ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.2 hBr_pos.le) z
  have hG_int : Integrable G volume :=
    (integrableOn_const (hs := hB_fin.ne)).integrable_indicator isOpen_ball.measurableSet
  have hG_one : ∫ z, G z ∂volume = 1 := by
    rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hBr_pos.ne']
  have hG_mom : Integrable (fun z ↦ G z * ‖z‖) volume := by
    rw [show (fun z ↦ G z * ‖z‖) = B₁.indicator (fun z ↦ (volume.real B₁)⁻¹ * ‖z‖) by
      ext z; by_cases hz : z ∈ B₁ <;> simp [G, hz],
      integrable_indicator_iff isOpen_ball.measurableSet]
    exact ((continuous_const.mul continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hu_int : IntegrableOn u Ω volume := (integrableOn_const (C := (1 : ℝ))
    (hs := hB_fin.ne)).indicator (isOpen_lt continuous_const
      (EuclideanSpace.proj 0).continuous).measurableSet
  have htv_eq : totalVariationOn volume Ω u = volume (ball (0 : EuclideanSpace ℝ (Fin
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1))) 1) := by
    rw [show u = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}.indicator 1 by rfl, ← perimeter_def,
      show {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} = {y | ⟪y, -e₀⟫ < ⟪(0 : _), -e₀⟫} by
        ext y; simp [e₀, inner_neg_right, EuclideanSpace.inner_single_right],
      perimeter_ball_setOf_inner_lt (by simp [he₀]) 0 zero_lt_one, ENNReal.ofReal_one, one_pow,
      one_mul]
  exact ⟨hΩ, hrad, htv_eq ▸ measure_ball_pos volume _ zero_lt_one, htv_eq ▸ measure_ball_lt_top,
    fun ε hε ↦ nonlocalPerimeter_le_of_convex hrad hG_nn hG_int hG_one hG_mom he₀ hε
      (convex_ball 0 1) hu_int (htv_eq ▸ measure_ball_lt_top),
    limsup_nonlocalPerimeter_le_of_isBoundedLipschitzDomain hΩ hrad hG_nn hG_int hG_one hG_mom he₀
      hu_int (htv_eq ▸ measure_ball_lt_top)⟩
end BoundedLipschitzDomain
end MeasureTheory
