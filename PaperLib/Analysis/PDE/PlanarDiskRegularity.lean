module

public import PaperLib.Analysis.PDE.PolarHarmonic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.GreenFunction.Disk
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Planar Disk Green-Potential Regularity and Kelvin Reflection

Classical elliptic regularity and boundary integration tools on planar disks in
`EuclideanSpace ℝ (Fin 2)`:

1. Sphere-to-polar integration (`setIntegral_sphere_eq_mul_intervalIntegral_polarUnitVec`),
   approximating sphere and ball integral limits
   (`tendsto_setIntegral_sphere_flux_of_continuousOn`, `tendsto_setIntegral_ball_of_integrableOn`),
   convolution norm bounds (`norm_convolution_lsmul_le_of_ball_bound`), and weak Gauss--Green
   divergence on open balls (`setIntegral_ball_trace_weakFDeriv_eq_sphere`).
2. Weak planar Poisson predicate (`IsWeakPoissonDisk`, `isWeakPoissonDisk_iff`), Kelvin reflection
   and `C¹(B̄) ∩ W^{2,2}(B)` regularity (`exists_kelvinExtension_of_isWeakPoissonDisk`), and the
   non-degenerate quadratic torsion witness (`isWeakPoissonDisk_unitDisk_quadratic`).
-/

@[expose] public section

noncomputable section

namespace PlanarPDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Pointwise
  RealInnerProductSpace

/-! ### 1. Sphere-to-Polar Integration and Weak Ball Gauss--Green Divergence -/

section PolarAndWeakDivergence

/-- A one-dimensional Euclidean Hausdorff integral over a planar circle `Metric.sphere a R` of
positive radius `R` equals `R` times the `[0, 2π]` polar integral along
`InnerProductSpace.polarUnitVec`. -/
theorem setIntegral_sphere_eq_mul_intervalIntegral_polarUnitVec
    (a : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ y in Metric.sphere a R, g y ∂μHE[1] =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (a + R • InnerProductSpace.polarUnitVec θ) := by
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 1 a hR g, pow_one,
    smul_eq_mul]
  congr 1
  have hmeas : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere 0 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map (↑) := by
    simpa only [finrank_euclideanSpace_fin, Nat.reduceSub] using
      TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin 2))
  rw [hmeas, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map,
    MvPolynomial.integral_toSphere_fin_two_eq
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ g (a + R • (y : _)))]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [TauCeti.circleSphereHomeomorph_coe, InnerProductSpace.polarUnitVec_def]

/-- Boundary flux integrals over concentric spheres `sphere a (r n)` converge to the flux integral
over `sphere a R` as `r n → R⁻` when `V` is continuous on `closedBall a R`. -/
theorem tendsto_setIntegral_sphere_flux_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (a : E) {R : ℝ} (hR : 0 < R) {V : E → E} (hV_cont : ContinuousOn V (Metric.closedBall a R))
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lt : ∀ n, r n < R) (hr_lim : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n ↦
        ∫ y in Metric.sphere a (r n), ⟪V y, (r n)⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1]) atTop
      (𝓝 (∫ y in Metric.sphere a R, ⟪V y, R⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1])) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hV_cont.norm
  have hscale : ∀ {ρ : ℝ}, 0 < ρ →
      ∫ y in Metric.sphere a ρ, ⟪V y, ρ⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1] =
        ρ ^ (finrank ℝ E - 1) *
          ∫ u in Metric.sphere (0 : E) 1, ⟪V (a + ρ • u), u⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
    intro ρ hρ
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one _ a hρ, smul_eq_mul]
    exact congrArg _ (setIntegral_congr_fun isClosed_sphere.measurableSet fun u _ ↦ by
      simp [inv_smul_smul₀ hρ.ne'])
  simp_rw [hscale (hr_pos _), hscale hR]
  refine (hr_lim.pow _).mul ?_
  have hμ1_fin : μHE[finrank ℝ E - 1] (Metric.sphere (0 : E) 1) < ⊤ := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere_zero_one]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top
  have hmem : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R → ∀ u ∈ Metric.sphere (0 : E) 1,
      a + ρ • u ∈ Metric.closedBall a R := fun hρ hρR u hu ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le,
      mem_sphere_zero_iff_norm.1 hu, mul_one]; exact hρR
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
    (fun n ↦ ((hV_cont.comp
      (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
      fun u hu ↦ by simpa using hmem (hr_pos n) (hr_lt n).le u hu).inner
      continuousOn_id).aestronglyMeasurable isClosed_sphere.measurableSet)
    (integrableOn_const (hs := hμ1_fin.ne))
    (fun n ↦ (ae_restrict_mem isClosed_sphere.measurableSet).mono fun u hu ↦
      (abs_real_inner_le_norm _ _).trans (by
        rw [mem_sphere_zero_iff_norm.1 hu, mul_one]
        exact (show ‖V (a + r n • u)‖ ≤ M by
          simpa using hM _ (hmem (hr_pos n) (hr_lt n).le u hu)).trans (le_max_left _ _))) ?_
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
  exact ((hV_cont _ (hmem hR le_rfl u hu)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.add (hr_lim.smul tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ hmem (hr_pos n) (hr_lt n).le u hu))).inner tendsto_const_nhds

/-- Volume integrals over concentric balls `ball a (r n)` converge to the integral over `ball a R`
as `r n → R⁻` for any `IntegrableOn` integrand. -/
theorem tendsto_setIntegral_ball_of_integrableOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (a : E) {R : ℝ} {g : E → ℝ} (hg : IntegrableOn g (Metric.ball a R) volume)
    {r : ℕ → ℝ} (hr_lt : ∀ n, r n < R) (hr_lim : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n ↦ ∫ x in Metric.ball a (r n), g x) atTop (𝓝 (∫ x in Metric.ball a R, g x)) := by
  simp_rw [show ∀ n, ∫ x in Metric.ball a (r n), g x =
      ∫ x in Metric.ball a R, (Metric.ball a (r n)).indicator g x from fun n ↦ by
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_right.2 (ball_subset_ball (hr_lt n).le)]]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_ball) hg.norm
    (fun n ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ Metric.ball a (r n) <;> simp [hx]) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact tendsto_const_nhds.congr' ((hr_lim.eventually (Ioi_mem_nhds (mem_ball.1 hx))).mono
    fun n hn ↦ (indicator_of_mem (mem_ball.2 hn) g).symm)

/-- Pointwise norm bound for convolution against a normalized bump kernel: if `‖g z‖ ≤ M`
on `Metric.ball y φ.rOut`, then `‖(φ.normed volume ⋆[lsmul, volume] g) y‖ ≤ M`. -/
theorem norm_convolution_lsmul_le_of_ball_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ContDiffBump (0 : E)} {g : E → F} {y : E} {M : ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hbd : ∀ z ∈ Metric.ball y φ.rOut, ‖g z‖ ≤ M) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y‖ ≤ M := by
  rw [convolution_def]
  have hle : ∀ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (g (y - t))‖ ≤
      φ.normed volume t * M := fun t ↦ by
    rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
    by_cases ht : t ∈ Metric.ball (0 : E) φ.rOut
    · refine mul_le_mul_of_nonneg_left (hbd (y - t) ?_) (φ.nonneg_normed t)
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_ball_zero_iff.1 ht
    · have h0 : φ.normed volume t = 0 :=
        Function.notMem_support.1 (by rwa [φ.support_normed_eq (μ := volume)])
      rw [h0, zero_mul, zero_mul]
  have hint_rhs : Integrable (fun t ↦ φ.normed volume t * M) volume :=
    (φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed).mul_const M
  have hmeas_lhs : AEStronglyMeasurable
      (fun t ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (g (y - t))) volume :=
    φ.continuous_normed.aestronglyMeasurable.smul
      (hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume y))
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (g (y - t))‖
      ≤ ∫ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (g (y - t))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, φ.normed volume t * M :=
        integral_mono (hint_rhs.mono' hmeas_lhs (ae_of_all _ hle)).norm hint_rhs hle
    _ = (∫ t, φ.normed volume t) * M := integral_mul_const M _
    _ = M := by rw [φ.integral_normed, one_mul]

/-- **Weak Gauss--Green divergence theorem on open Euclidean balls.** Let `E` be a
finite-dimensional real inner product space with `1 ≤ finrank ℝ E`, `a : E`, `0 < R`, and
`V : E → E` continuous on `Metric.closedBall a R` with weak Fréchet derivative `DV` integrable on
`Metric.ball a R`. Then `∫_{B(a, R)} tr(DV) = ∫_{∂B(a, R)} ⟪V y, R⁻¹ • (y - a)⟫ dμHE[d - 1]`. -/
theorem setIntegral_ball_trace_weakFDeriv_eq_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ finrank ℝ E) (a : E) {R : ℝ} (hR : 0 < R)
    {V : E → E} {DV : E → E →L[ℝ] E}
    (hV_cont : ContinuousOn V (Metric.closedBall a R))
    (hDV : TauCeti.HasWeakFDerivOn volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ V DV)
    (hDV_int : IntegrableOn DV (Metric.ball a R) volume) :
    ∫ x in Metric.ball a R, LinearMap.trace ℝ E (DV x : E →ₗ[ℝ] E) =
      ∫ y in Metric.sphere a R, ⟪V y, R⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
  let B : Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  let T : (E →L[ℝ] E) →L[ℝ] ℝ := TauCeti.traceCLM ℝ E
  have hV_int : IntegrableOn V (Metric.ball a R) volume :=
    (hV_cont.integrableOn_compact (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  have hV_ind : Integrable ((B : Set E).indicator V) volume :=
    hV_int.integrable_indicator isOpen_ball.measurableSet
  have hDV_ind : Integrable ((B : Set E).indicator DV) volume :=
    hDV_int.integrable_indicator isOpen_ball.measurableSet
  obtain ⟨M, hM⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hV_cont.norm
  have hball_r : ∀ {r : ℝ}, 0 < r → r < R →
      ∫ x in Metric.ball a r, LinearMap.trace ℝ E (DV x : E →ₗ[ℝ] E) =
        ∫ y in Metric.sphere a r, ⟪V y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
    intro r hr hrR
    let ε : ℕ → ℝ := fun n ↦ (R - r) / ((n : ℝ) + 2)
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (sub_pos.2 hrR) (by positivity)
    have hε_lt : ∀ n, ε n < R - r := fun n ↦ div_lt_self (sub_pos.2 hrR) (by linarith)
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      simpa [ε, div_eq_mul_inv] using (tendsto_const_nhds (x := R - r)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    let φ : ℕ → ContDiffBump (0 : E) := fun n ↦
      ⟨ε n / 2, ε n, half_pos (hε_pos n), half_lt_self (hε_pos n)⟩
    let Vn : ℕ → E → E := fun n ↦
      ((B : Set E).indicator V) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume
    let DVn : ℕ → E → E →L[ℝ] E := fun n ↦
      ((B : Set E).indicator DV) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume
    have hsub_n : ∀ n, ∀ x ∈ Metric.closedBall a r, Metric.closedBall x (φ n).rOut ⊆ B :=
      fun n x hx y hy ↦ mem_ball.2 ((dist_triangle y x a).trans_lt
        (by linarith [mem_closedBall.1 hx, mem_closedBall.1 hy, hε_lt n]))
    have hVn_smooth : ∀ n, ContDiff ℝ 1 (Vn n) := fun n ↦
      (φ n).hasCompactSupport_normed.contDiff_convolution_right _
        hV_ind.locallyIntegrable (φ n).contDiff_normed
    have hVn_div : ∀ n,
        ∫ x in Metric.ball a r, LinearMap.trace ℝ E (DVn n x : E →ₗ[ℝ] E) =
          ∫ y in Metric.sphere a r, ⟪Vn n y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1] := fun n ↦ by
      rw [← TauCeti.setIntegral_ball_trace_fderiv_eq_sphere h1 a hr (hVn_smooth n)]
      exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        rw [hDV.fderiv_indicator_convolution_normed (memLp_one_iff_integrable.2 hV_int)
          (memLp_one_iff_integrable.2 hDV_int) le_rfl le_rfl (φ n) x
          (hsub_n n x (ball_subset_closedBall hx))]
    have hLHS_lim : Tendsto (fun n ↦
        ∫ x in Metric.ball a r, LinearMap.trace ℝ E (DVn n x : E →ₗ[ℝ] E)) atTop
        (𝓝 (∫ x in Metric.ball a r, LinearMap.trace ℝ E (DV x : E →ₗ[ℝ] E))) := by
      have hL1 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 1) (by simp)
        (phi := φ) hε_lim (memLp_one_iff_integrable.2 hDV_ind)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1).const_mul ‖T‖)
      have hflip : DVn n = (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (B : Set E).indicator DV := convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)
      have hdiff_int : Integrable (DVn n - (B : Set E).indicator DV) volume :=
        (hflip ▸ ((φ n).continuous_normed.integrable_of_hasCompactSupport
          (φ n).hasCompactSupport_normed).integrable_convolution
          (ContinuousLinearMap.lsmul ℝ ℝ) hDV_ind).sub hDV_ind
      have h1_int : IntegrableOn (fun x ↦ T (DVn n x)) (Metric.ball a r) volume :=
        ((T.continuous.comp ((φ n).hasCompactSupport_normed.continuous_convolution_right _
          hDV_ind.locallyIntegrable (φ n).continuous_normed)).continuousOn.integrableOn_compact
          (isCompact_closedBall a r)).mono_set ball_subset_closedBall
      have h2_int : IntegrableOn (fun x ↦ T (DV x)) (Metric.ball a R) volume :=
        T.integrable_comp hDV_int
      rw [show (∫ x in Metric.ball a r, LinearMap.trace ℝ E (DVn n x : E →ₗ[ℝ] E)) -
          (∫ x in Metric.ball a r, LinearMap.trace ℝ E (DV x : E →ₗ[ℝ] E)) =
          ∫ x in Metric.ball a r, T ((DVn n - (B : Set E).indicator DV) x) from by
        simp_rw [← TauCeti.traceCLM_apply]
        change (∫ x in Metric.ball a r, T (DVn n x)) - (∫ x in Metric.ball a r, T (DV x)) = _
        rw [← integral_sub h1_int (h2_int.mono_set (ball_subset_ball hrR.le))]
        exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          change T (DVn n x) - T (DV x) = T (DVn n x - (B : Set E).indicator DV x)
          have hmem : x ∈ (B : Set E) := ball_subset_ball hrR.le hx
          rw [indicator_of_mem hmem, map_sub]]
      calc ‖∫ x in Metric.ball a r, T ((DVn n - (B : Set E).indicator DV) x)‖
          ≤ ∫ x in Metric.ball a r, ‖T‖ * ‖(DVn n - (B : Set E).indicator DV) x‖ :=
            (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
              (T.integrable_comp hdiff_int.integrableOn).norm
              (hdiff_int.integrableOn.norm.const_mul ‖T‖) measurableSet_ball
              fun x _ ↦ T.le_opNorm _)
        _ ≤ ‖T‖ * ∫ x, ‖(DVn n - (B : Set E).indicator DV) x‖ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hdiff_int.norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)) (norm_nonneg T)
        _ = ‖T‖ * (eLpNorm (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (B : Set E).indicator DV) - (B : Set E).indicator DV) 1 volume).toReal := by
            rw [← hflip, eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
              ← integral_norm_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
    have hRHS_lim : Tendsto (fun n ↦
        ∫ y in Metric.sphere a r, ⟪Vn n y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1]) atTop
        (𝓝 (∫ y in Metric.sphere a r, ⟪V y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[finrank ℝ E - 1])) := by
      have hμ_fin : μHE[finrank ℝ E - 1] (Metric.sphere a r) < ⊤ := by
        rw [TauCeti.euclideanHausdorffMeasure_sphere a hr]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
        (fun n ↦ ((hVn_smooth n).continuous.inner
          (continuous_const.smul (continuous_id.sub continuous_const))).aestronglyMeasurable)
        (integrableOn_const (hs := hμ_fin.ne))
        (fun n ↦ (ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦ by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mem_sphere_iff_norm.1 hy,
            inv_mul_cancel₀ hr.ne', mul_one, show Vn n y = ((φ n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (B : Set E).indicator V) y from
            congrFun (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)) y]
          refine norm_convolution_lsmul_le_of_ball_bound hV_ind.aestronglyMeasurable fun z hz ↦ ?_
          have hzB : z ∈ (B : Set E) := hsub_n n y (sphere_subset_closedBall hy)
            (ball_subset_closedBall hz)
          rw [indicator_of_mem hzB]
          exact (show ‖V z‖ ≤ M by simpa using hM z (ball_subset_closedBall hzB)).trans
            (le_max_left _ _)) ?_
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
      have hyB : y ∈ (B : Set E) := mem_ball.2 ((mem_sphere.1 hy).trans_lt hrR)
      have hcont_at : ContinuousAt ((B : Set E).indicator V) y :=
        ((hV_cont.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hyB)).congr
          (by filter_upwards [isOpen_ball.mem_nhds hyB] with z hz using
            (indicator_of_mem hz V).symm)
      have h := ContDiffBump.convolution_tendsto_right (l := atTop) (φ := φ) hε_lim
        (Eventually.of_forall fun _ ↦ hV_ind.aestronglyMeasurable)
        (hcont_at.tendsto.comp tendsto_snd) tendsto_const_nhds
      rw [indicator_of_mem hyB] at h
      exact (h.congr fun n ↦
        (congrFun (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)) y).symm).inner
        tendsto_const_nhds
    exact tendsto_nhds_unique (hLHS_lim.congr fun n ↦ hVn_div n) hRHS_lim
  let r : ℕ → ℝ := fun n ↦ R * (1 - ((n : ℝ) + 2)⁻¹)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos hR (sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith)))
  have hr_lt : ∀ n, r n < R := fun n ↦ by nlinarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have hr_lim : Tendsto r atTop (𝓝 R) := by
    simpa [r] using (tendsto_const_nhds (x := R)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have htr_int : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (DV x : E →ₗ[ℝ] E))
      (Metric.ball a R) volume := by
    change Integrable (fun x ↦ LinearMap.trace ℝ E (DV x : E →ₗ[ℝ] E))
      (volume.restrict (Metric.ball a R))
    simpa only [T, TauCeti.traceCLM_apply] using T.integrable_comp hDV_int
  exact tendsto_nhds_unique
    ((tendsto_setIntegral_ball_of_integrableOn a htr_int hr_lt hr_lim).congr fun n ↦
      hball_r (hr_pos n) (hr_lt n))
    (tendsto_setIntegral_sphere_flux_of_continuousOn a hR hV_cont hr_pos hr_lt hr_lim)

end PolarAndWeakDivergence

/-! ### 2. Weak Planar Poisson Solutions on Disks and Kelvin Reflection Regularity -/

section KelvinRegularity

/-- A function `u : EuclideanSpace ℝ (Fin 2) → ℝ` is a weak Dirichlet solution of `-Δu = f` on
`Metric.ball a R` with bounded measurable source `f` if `0 < R`, `u ∈ C¹(B) ∩ C⁰(B̄)`, `u = 0` on
`∂B`, `f` is measurable and bounded on `B`, and `∫_B ⟪∇u, ∇φ⟫ = ∫_B f φ` for every `φ ∈ 𝓓(B, ℝ)`. -/
def IsWeakPoissonDisk (a : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < R ∧ ContDiffOn ℝ 1 u (Metric.ball a R) ∧ ContinuousOn u (Metric.closedBall a R) ∧
    (∀ x ∈ Metric.sphere a R, u x = 0) ∧ Measurable f ∧
    (∃ M : ℝ, ∀ x ∈ Metric.ball a R, |f x| ≤ M) ∧
    ∀ φ : 𝓓(⟨Metric.ball a R, Metric.isOpen_ball⟩, ℝ),
      ∫ x in Metric.ball a R,
          ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
        ∫ x in Metric.ball a R, f x * φ x

/-- Characterization of `IsWeakPoissonDisk`. -/
theorem isWeakPoissonDisk_iff (a : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsWeakPoissonDisk a R u f ↔
      0 < R ∧ ContDiffOn ℝ 1 u (Metric.ball a R) ∧ ContinuousOn u (Metric.closedBall a R) ∧
        (∀ x ∈ Metric.sphere a R, u x = 0) ∧ Measurable f ∧
        (∃ M : ℝ, ∀ x ∈ Metric.ball a R, |f x| ≤ M) ∧
        ∀ φ : 𝓓(⟨Metric.ball a R, Metric.isOpen_ball⟩, ℝ),
          ∫ x in Metric.ball a R,
              ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
            ∫ x in Metric.ball a R, f x * φ x :=
  Iff.rfl

private lemma measurable_planarNewtonianKernel : Measurable TauCeti.planarNewtonianKernel := by
  rw [show TauCeti.planarNewtonianKernel = fun w ↦ -(2 * Real.pi)⁻¹ * Real.log ‖w‖ from
    funext TauCeti.planarNewtonianKernel_def]
  exact measurable_const.mul (Real.measurable_log.comp continuous_norm.measurable)

private lemma integrableOn_planarNewtonianKernel_sub_mul {z : ℂ} {s : Set ℂ} {g : ℂ → ℝ}
    {R₀ M : ℝ} (hs : MeasurableSet s) (hsub : ∀ w ∈ s, ‖w‖ ≤ R₀)
    (hg : Measurable g) (hbdd : ∀ w ∈ s, |g w| ≤ M) :
    IntegrableOn (fun w ↦ TauCeti.planarNewtonianKernel (z - w) * g w) s volume := by
  let K₀ : ℂ → ℝ := (Metric.closedBall (0 : ℂ) (‖z‖ + R₀)).indicator TauCeti.planarNewtonianKernel
  have hK₀ : Integrable K₀ volume :=
    (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
      (isCompact_closedBall 0 (‖z‖ + R₀))).integrable_indicator measurableSet_closedBall
  refine ((hK₀.comp_sub_left z).integrableOn.norm.const_mul M).mono'
    ((measurable_planarNewtonianKernel.comp (measurable_const.sub measurable_id)).mul
      hg).aestronglyMeasurable ((ae_restrict_mem hs).mono fun w hw ↦ ?_)
  have hmem : z - w ∈ Metric.closedBall (0 : ℂ) (‖z‖ + R₀) :=
    mem_closedBall_zero_iff.2 ((norm_sub_le z w).trans (add_le_add_right (hsub w hw) ‖z‖))
  simp only [K₀, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbdd w hw) (abs_nonneg _)

private lemma continuous_convolution_of_locallyIntegrable_of_bdd_compactSupport
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℂ → V} (hK : LocallyIntegrable K volume)
    {F : ℂ → ℝ} (hFm : AEStronglyMeasurable F volume)
    {M R₀ : ℝ} (hF_bdd : ∀ w, |F w| ≤ M)
    (hF_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) R₀ → F w = 0) :
    Continuous (K ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] F) := by
  rw [continuous_iff_continuousAt]; intro z₀
  let K₀ : ℂ → V := (Metric.closedBall (0 : ℂ) (‖z₀‖ + 1 + R₀)).indicator K
  have hK₀_int : Integrable K₀ volume :=
    (hK.integrableOn_isCompact (isCompact_closedBall 0 _)).integrable_indicator
      measurableSet_closedBall
  let k₀ : Lp V 1 volume := (memLp_one_iff_integrable.2 hK₀_int).toLp K₀
  have hlim_tr : Tendsto (fun z : ℂ ↦
      M * ‖(volume : Measure ℂ).translateLp 1 (z - z₀) k₀ - k₀‖) (𝓝 z₀) (𝓝 0) := by
    have hz0 : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
      simpa [sub_self] using (tendsto_id (x := 𝓝 z₀)).sub (tendsto_const_nhds (x := z₀))
    have h1 : Tendsto (fun z : ℂ ↦ (volume : Measure ℂ).translateLp 1 (z - z₀) k₀) (𝓝 z₀) (𝓝 k₀) :=
      by simpa [Measure.translateLp_zero, Function.comp_def] using
        ((Measure.continuous_translateLp (by simp) k₀).tendsto 0).comp hz0
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h1).const_mul M
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_tr
  filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
  have heq_conv : ∀ x ∈ Metric.ball z₀ 1,
      (K ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] F) x = ∫ w, F w • K₀ (x - w) := by
    intro x hx
    rw [convolution_def, show ∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ).flip (K t)) (F (x - t)) =
        ∫ w, F w • K (x - w) from by
      simpa [sub_sub_cancel] using integral_sub_left_eq_self (fun w ↦ F w • K (x - w)) volume x]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R₀
    · have hmem : x - w ∈ Metric.closedBall (0 : ℂ) (‖z₀‖ + 1 + R₀) := mem_closedBall_zero_iff.2 (by
        have : ‖x - z₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.1 hx
        linarith [norm_sub_norm_le x z₀, norm_sub_le x w, mem_closedBall_zero_iff.1 hw])
      simp [K₀, indicator_of_mem hmem]
    · simp [hF_supp w hw]
  have hint_x : ∀ x : ℂ, Integrable (fun w ↦ F w • K₀ (x - w)) volume := fun x ↦
    ((hK₀_int.comp_sub_left x).norm.const_mul M).mono'
      (hFm.smul (hK₀_int.comp_sub_left x).aestronglyMeasurable) (ae_of_all _ fun w ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hF_bdd w) (norm_nonneg _))
  rw [heq_conv z hz, heq_conv z₀ (mem_ball_self one_pos), ← integral_sub (hint_x z) (hint_x z₀)]
  have htr_int : Integrable (fun t ↦ K₀ (t + (z - z₀)) - K₀ t) volume :=
    (hK₀_int.comp_add_right (z - z₀)).sub hK₀_int
  have hdiff_ae : ⇑((volume : Measure ℂ).translateLp 1 (z - z₀) k₀ - k₀) =ᵐ[volume]
      fun t ↦ K₀ (t + (z - z₀)) - K₀ t := by
    filter_upwards [Lp.coeFn_sub ((volume : Measure ℂ).translateLp 1 (z - z₀) k₀) k₀,
      MemLp.coeFn_translateLp_toLp (memLp_one_iff_integrable.2 hK₀_int) (z - z₀),
      (memLp_one_iff_integrable.2 hK₀_int).coeFn_toLp] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  calc ‖∫ w, (F w • K₀ (z - w) - F w • K₀ (z₀ - w))‖
      ≤ ∫ w, M * ‖K₀ (z - w) - K₀ (z₀ - w)‖ :=
        (norm_integral_le_integral_norm _).trans (integral_mono ((hint_x z).sub (hint_x z₀)).norm
          (((hK₀_int.comp_sub_left z).sub (hK₀_int.comp_sub_left z₀)).norm.const_mul M) fun w ↦ by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hF_bdd w) (norm_nonneg _))
    _ = M * ∫ t, ‖K₀ (t + (z - z₀)) - K₀ t‖ := by
        rw [integral_const_mul, ← integral_sub_left_eq_self
          (fun t ↦ ‖K₀ (t + (z - z₀)) - K₀ t‖) volume z₀]
        exact congrArg (M * ·) (integral_congr_ae (ae_of_all _ fun w ↦ by ring_nf))
    _ = M * ‖(volume : Measure ℂ).translateLp 1 (z - z₀) k₀ - k₀‖ := by
        rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae,
          eLpNorm_one_eq_lintegral_eNorm htr_int.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm htr_int.aestronglyMeasurable]

private lemma contDiff_one_and_laplacian_planarNewtonianKernel_conv_of_bdd
    {F : ℂ → ℝ} (hFm : Measurable F) {M R₀ : ℝ}
    (hF_bdd : ∀ w, |F w| ≤ M) (hF_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) R₀ → F w = 0) :
    ContDiff ℝ 1 (TauCeti.planarNewtonianKernel ⋆ F) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ z, Δ φ z * (TauCeti.planarNewtonianKernel ⋆ F) z = -∫ z, φ z * F z := by
  have hFc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun w hw ↦
      by_contra fun hnot ↦ hw (hF_supp w hnot)
  have hF_int : Integrable F volume :=
    Integrable.mono' ((integrableOn_const (s := Metric.closedBall (0 : ℂ) R₀)
        (hs := measure_closedBall_lt_top.ne) (C := M)).integrable_indicator
        measurableSet_closedBall) hFm.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R₀
      · rw [indicator_of_mem hw, Real.norm_eq_abs]; exact hF_bdd w
      · rw [indicator_of_notMem hw, hF_supp w hw, norm_zero])
  have hcont_u : Continuous (TauCeti.planarNewtonianKernel ⋆ F) := by
    rw [show TauCeti.planarNewtonianKernel ⋆ F =
        TauCeti.planarNewtonianKernel ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] F from
      funext fun z ↦ by simp [convolution_def, mul_comm]]
    exact continuous_convolution_of_locallyIntegrable_of_bdd_compactSupport
      TauCeti.locallyIntegrable_planarNewtonianKernel hFm.aestronglyMeasurable hF_bdd hF_supp
  let D : ℂ → ℂ →L[ℝ] ℝ :=
    fderiv ℝ TauCeti.planarNewtonianKernel ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] F
  have hcont_D : Continuous D :=
    continuous_convolution_of_locallyIntegrable_of_bdd_compactSupport
      TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel
      hFm.aestronglyMeasurable hF_bdd hF_supp
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℂ)
      (TauCeti.planarNewtonianKernel ⋆ F) D := by
    refine TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul
      hcont_u.locallyIntegrable hcont_D.locallyIntegrable (fun φ hφ hφc v ↦ ?_) ⊤
    have hDv : ∀ x : ℂ, D x v = ((fun z ↦ fderiv ℝ TauCeti.planarNewtonianKernel z v) ⋆ F) x := by
      intro x
      let K₀ : ℂ → ℂ →L[ℝ] ℝ := (Metric.closedBall (0 : ℂ) (‖x‖ + R₀)).indicator
        (fderiv ℝ TauCeti.planarNewtonianKernel)
      have hK₀_int : Integrable K₀ volume :=
        (TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
          (isCompact_closedBall 0 (‖x‖ + R₀))).integrable_indicator measurableSet_closedBall
      have hi : Integrable
          (fun t ↦ F (x - t) • fderiv ℝ TauCeti.planarNewtonianKernel t) volume := by
        rw [show (fun t ↦ F (x - t) • fderiv ℝ TauCeti.planarNewtonianKernel t) =
            fun t ↦ F (x - t) • K₀ t from funext fun t ↦ by
          by_cases ht : x - t ∈ Metric.closedBall (0 : ℂ) R₀
          · have htm : t ∈ Metric.closedBall (0 : ℂ) (‖x‖ + R₀) := mem_closedBall_zero_iff.2 (by
              have : ‖t‖ = ‖x - (x - t)‖ := by ring_nf
              linarith [norm_sub_le x (x - t), mem_closedBall_zero_iff.1 ht])
            simp [K₀, indicator_of_mem htm]
          · simp [hF_supp (x - t) ht]]
        exact (hK₀_int.norm.const_mul M).mono'
          ((hFm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
            hK₀_int.aestronglyMeasurable) (ae_of_all _ fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hF_bdd _) (norm_nonneg _))
      rw [show D x = ∫ t, F (x - t) • fderiv ℝ TauCeti.planarNewtonianKernel t from by
        simp [D, convolution_def], ContinuousLinearMap.integral_apply hi, convolution_lsmul]
      simp only [smul_apply, smul_eq_mul, mul_comm]
    have hKv : LocallyIntegrable (fun z ↦ fderiv ℝ TauCeti.planarNewtonianKernel z v) volume := by
      rw [← locallyIntegrableOn_univ]
      simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
        (TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.locallyIntegrableOn univ)
    simp only [smul_eq_mul, hDv]
    rw [MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (hφc.fderiv_apply (𝕜 := ℝ) v) TauCeti.locallyIntegrable_planarNewtonianKernel hF_int hFc,
      MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub
        hφ.continuous hφc hKv hF_int hFc, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [mul_comm (fderiv ℝ φ _ v), mul_comm (φ _),
        TauCeti.integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul hφ hφc v t]; ring)
  refine ⟨?_, fun φ hφ hφc ↦ ?_⟩
  · have hc1 := hweak.contDiffOn_succ (n := (0 : ℕ∞)) hcont_u.continuousOn
      (contDiff_zero.2 hcont_D).contDiffOn
    rw [Opens.coe_top, contDiffOn_univ] at hc1; exact_mod_cast hc1
  · rw [MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub
        hφ.continuous_laplacian hφc.laplacian TauCeti.locallyIntegrable_planarNewtonianKernel
        hF_int hFc, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ hφc t]; ring)

private lemma hasFDerivAt_and_abs_det_kelvinInv {w : ℂ} (hw : w ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) L w ∧
      |LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)| = (‖w‖ ^ 4)⁻¹ := by
  let L_inv : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(w ^ 2)⁻¹)).restrictScalars ℝ
  let L : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearMap.comp L_inv
  have hd : HasFDerivAt (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) L w := by
    rw [show (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) = (Complex.conjLIE : ℂ → ℂ) ∘ (·⁻¹) from
      funext fun z ↦ by simp [map_inv₀]]
    exact Complex.conjLIE.toContinuousLinearMap.hasFDerivAt.comp w
      ((hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ)
  have hdet_inv : LinearMap.det (L_inv : ℂ →ₗ[ℝ] ℂ) = Complex.normSq (-(w ^ 2)⁻¹) := by
    have hL : (L_inv : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (-(w ^ 2)⁻¹) := by
      ext v; simp [L_inv, mul_comm]
    rw [hL, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  have hdet : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = -Complex.normSq (-(w ^ 2)⁻¹) := by
    change LinearMap.det ((Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ).comp (L_inv : ℂ →ₗ[ℝ] ℂ)) = _
    rw [LinearMap.det_comp, Complex.det_conjLIE, hdet_inv]; ring
  refine ⟨L, hd, ?_⟩
  rw [hdet, abs_neg, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_neg,
    Complex.normSq_inv, Complex.normSq_eq_norm_sq, norm_pow]; ring

private lemma integral_laplacian_mul_eq_neg_setIntegral_inner_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * u x =
      -∫ x in (Ω : Set E), ⟪gradient u x, gradient (φ : E → ℝ) x⟫_ℝ := by
  have h1 := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
    hu).integral_laplacian_smul_eq_neg_integral_inner φ
  simp only [smul_eq_mul] at h1
  rw [h1]; congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  · intro x hx
    have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds
        fun h ↦ hx (φ.tsupport_subset h)) fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    rw [h0.gradient_eq, show gradient (0 : E → ℝ) x = 0 by simp [gradient], inner_zero_left]

private lemma exists_kelvinExtension_unitDisk_complex
    {u f : ℂ → ℝ} (hu_c1 : ContDiffOn ℝ 1 u (Metric.ball 0 1))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 1))
    (hu_zero : ∀ z ∈ Metric.sphere (0 : ℂ) 1, u z = 0)
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, |f z| ≤ M)
    (hweak : ∀ φ : 𝓓(⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩, ℝ),
      ∫ z in Metric.ball (0 : ℂ) 1, ⟪gradient u z, gradient (φ : ℂ → ℝ) z⟫_ℝ =
        ∫ z in Metric.ball (0 : ℂ) 1, f z * φ z) :
    ∃ (uExt F : ℂ → ℝ),
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, uExt z = u z) ∧ ContDiff ℝ 1 uExt ∧
      Measurable F ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, F z = f z) ∧ (∀ z, |F z| ≤ M) ∧
      ∀ φ : 𝓓(⟨Metric.ball (0 : ℂ) (3 / 2), Metric.isOpen_ball⟩, ℝ),
        ∫ z in Metric.ball (0 : ℂ) (3 / 2), ⟪gradient uExt z, gradient (φ : ℂ → ℝ) z⟫_ℝ =
          ∫ z in Metric.ball (0 : ℂ) (3 / 2), F z * φ z := by
  let ι : ℂ → ℂ := fun w ↦ (starRingEnd ℂ w)⁻¹
  let A_in : Set ℂ := {y : ℂ | (1 / 4 : ℝ) < ‖y‖ ∧ ‖y‖ < 1}
  let A_out : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 4}
  have hA_out_open : IsOpen A_out :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hι_inv : ∀ w, ι (ι w) = w := fun w ↦ by simp [ι, map_inv₀]
  have hι_norm : ∀ w, ‖ι w‖ = ‖w‖⁻¹ := fun w ↦ by simp [ι]
  have hι_img : ι '' A_out = A_in := by
    ext y; constructor
    · rintro ⟨w, ⟨h1, h4⟩, rfl⟩
      exact ⟨by rw [hι_norm, one_div, inv_lt_inv₀ (by norm_num) (by linarith)]; exact h4,
        by rw [hι_norm]; exact inv_lt_one_of_one_lt₀ h1⟩
    · rintro ⟨h14, h1⟩
      exact ⟨ι y, ⟨by rw [hι_norm]; exact (one_lt_inv₀ (by linarith)).2 h1,
        by rw [hι_norm, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith⟩, hι_inv y⟩
  have hι_inj : InjOn ι A_out := fun w₁ _ w₂ _ h ↦ by simpa [hι_inv] using congrArg ι h
  let g₁ : ℂ → ℝ := (Metric.ball (0 : ℂ) 1).indicator f
  let r_fun : ℂ → ℝ := fun w ↦ (‖w‖ ^ 4)⁻¹ * f (ι w)
  let h_ref : ℂ → ℝ := A_out.indicator r_fun
  let F : ℂ → ℝ := fun w ↦ g₁ w - h_ref w
  have hr_meas : Measurable r_fun :=
    (continuous_norm.pow 4).measurable.inv.mul
      (hf_meas.comp Complex.conjCLE.continuous.measurable.inv)
  have hr_bdd : ∀ w ∈ A_out, |r_fun w| ≤ M := fun w hw ↦ by
    have hι_mem : ι w ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((hι_img ▸ mem_image_of_mem ι hw).2)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (pow_nonneg (norm_nonneg w) 4))]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ hw.1.le)) (hf_bdd _ hι_mem)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hF_meas : Measurable F :=
    (hf_meas.indicator measurableSet_ball).sub (hr_meas.indicator hA_out_open.measurableSet)
  have hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = f z := fun z hz ↦ by
    have hnot : z ∉ A_out := fun h ↦ by linarith [mem_ball_zero_iff.1 hz, h.1]
    simp [F, g₁, h_ref, hz, hnot]
  have hF_bdd : ∀ w, |F w| ≤ M := fun w ↦ by
    by_cases hw1 : w ∈ Metric.ball (0 : ℂ) 1
    · rw [hF_ball w hw1]; exact hf_bdd w hw1
    · by_cases hwo : w ∈ A_out
      · simp only [F, g₁, h_ref, indicator_of_notMem hw1, indicator_of_mem hwo, zero_sub, abs_neg]
        exact hr_bdd w hwo
      · simp [F, g₁, h_ref, hw1, hwo, hM]
  have hF_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) 4 → F w = 0 := fun w hw ↦ by
    have hw_gt : 4 < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
    simp [F, g₁, h_ref, show w ∉ Metric.ball (0 : ℂ) 1 by simp; linarith,
      show w ∉ A_out from fun h ↦ by linarith [h.2]]
  obtain ⟨hNF_c1, hNF_lap⟩ :=
    contDiff_one_and_laplacian_planarNewtonianKernel_conv_of_bdd hF_meas hF_bdd hF_supp
  let v₃ : ℂ → ℝ := fun z ↦
    ∫ y in Metric.ball (0 : ℂ) (1 / 4),
      TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y
  have hker_ne : ∀ z ∈ Metric.ball (0 : ℂ) 2, ∀ y ∈ Metric.ball (0 : ℂ) (1 / 4),
      (1 / 2 : ℝ) ≤ ‖1 - starRingEnd ℂ y * z‖ ∧ ‖1 - starRingEnd ℂ y * z‖ ≤ 3 / 2 := by
    intro z hz y hy
    have hprod : ‖starRingEnd ℂ y * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [mem_ball_zero_iff.1 hz, mem_ball_zero_iff.1 hy, norm_nonneg y, norm_nonneg z]
    exact ⟨by linarith [norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ y * z), norm_one (α := ℂ)],
      (norm_sub_le (1 : ℂ) (starRingEnd ℂ y * z)).trans (by rw [norm_one]; linarith)⟩
  let K_bd : ℝ := (2 * Real.pi)⁻¹ * Real.log 2
  have hK_bd_nn : 0 ≤ K_bd :=
    mul_nonneg (inv_nonneg.2 (by positivity)) (Real.log_nonneg (by norm_num))
  have hker_bd : ∀ z ∈ Metric.ball (0 : ℂ) 2, ∀ y ∈ Metric.ball (0 : ℂ) (1 / 4),
      |TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z)| ≤ K_bd := fun z hz y hy ↦ by
    obtain ⟨hlo, hhi⟩ := hker_ne z hz y hy
    rw [TauCeti.planarNewtonianKernel_def, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi))]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, Real.log_le_log (by linarith) (by linarith)⟩)
      (inv_nonneg.2 (by positivity))
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlo; rwa [one_div, Real.log_inv] at this
  have hv₃_cont : ContinuousOn v₃ (Metric.ball 0 2) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ K_bd * M)
      (fun z _ ↦ ((measurable_planarNewtonianKernel.comp (measurable_const.sub
        (Complex.conjCLE.continuous.measurable.mul measurable_const))).mul
        hf_meas).aestronglyMeasurable)
      (fun z hz ↦ (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hker_bd z hz y hy)
          (hf_bdd y (ball_subset_ball (by norm_num) hy)) (abs_nonneg _) hK_bd_nn)
      (integrableOn_const (hs := measure_ball_lt_top.ne))
      ((ae_restrict_mem measurableSet_ball).mono fun y hy z hz ↦ ?_)
    have hne : 1 - starRingEnd ℂ y * z ≠ 0 := fun h0 ↦ by
      have := (hker_ne z hz y hy).1; rw [h0, norm_zero] at this; linarith
    have hc : ContinuousAt TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) :=
      (TauCeti.contDiffAt_planarNewtonianKernel (n := 0) hne).continuousAt
    exact ((ContinuousAt.comp (g := TauCeti.planarNewtonianKernel)
      (f := fun w : ℂ ↦ 1 - starRingEnd ℂ y * w) hc (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have hv₃_harm : HarmonicOnNhd v₃ (Metric.ball 0 2) := by
    let B₂ : Opens ℂ := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := B₂) hv₃_cont).2
      (TauCeti.weaklyHarmonicOn_iff.2
        ⟨hv₃_cont.locallyIntegrableOn isOpen_ball.measurableSet, fun φ ↦ ?_⟩)
    simp only [smul_eq_mul]
    obtain ⟨C, hC⟩ :=
      (φ.contDiff.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support
        φ.hasCompactSupport.laplacian
    have hmeas_p : Measurable (Function.uncurry fun z y : ℂ ↦
        Δ (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y)) :=
      ((φ.contDiff.of_le (by simp)).continuous_laplacian.measurable.comp measurable_fst).mul
        ((measurable_planarNewtonianKernel.comp (measurable_const.sub
          ((Complex.conjCLE.continuous.measurable.comp measurable_snd).mul measurable_fst))).mul
          (hf_meas.comp measurable_snd))
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 2)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (1 / 4))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hprod_int : Integrable (Function.uncurry fun z y : ℂ ↦
        Δ (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y))
        ((volume.restrict (Metric.ball (0 : ℂ) 2)).prod
          (volume.restrict (Metric.ball (0 : ℂ) (1 / 4)))) := by
      refine Integrable.mono' (integrable_const (max C 0 * (K_bd * M)))
        hmeas_p.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas_p.norm measurable_const)]
      refine (ae_restrict_mem measurableSet_ball).mono fun z hz ↦
        (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_
      change |Δ (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y)| ≤ _
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((hC z).trans (le_max_left _ _)) (mul_le_mul (hker_bd z hz y hy)
        (hf_bdd y (ball_subset_ball (by norm_num) hy)) (abs_nonneg _) hK_bd_nn)
        (by positivity) (le_max_right _ _)
    have hsplit : ∀ g : ℂ → ℝ, ∫ z, Δ (φ : ℂ → ℝ) z * g z =
        ∫ z in Metric.ball (0 : ℂ) 2, Δ (φ : ℂ → ℝ) z * g z := fun g ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport
          fun h ↦ hz (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h)), zero_mul]).symm
    rw [hsplit v₃]; simp_rw [v₃, ← integral_const_mul]; rw [integral_integral_swap hprod_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hharm_y : HarmonicOnNhd
        (fun z : ℂ ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z)) B₂ := fun z hz ↦
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - starRingEnd ℂ y * w) z
        ).harmonicAt_planarNewtonianKernel (fun h0 ↦ by
          have := (hker_ne z hz y hy).1; rw [h0, norm_zero] at this; linarith)
    have hzero_y : ∫ z in Metric.ball (0 : ℂ) 2,
        Δ (φ : ℂ → ℝ) z * TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) = 0 := by
      rw [← hsplit]
      simpa only [smul_eq_mul] using
        hharm_y.weaklyHarmonicOn.integral_laplacian_smul_eq_zero (μ := volume) φ
    rw [show (∫ z in Metric.ball (0 : ℂ) 2,
          Δ (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y)) =
        (∫ z in Metric.ball (0 : ℂ) 2,
          Δ (φ : ℂ → ℝ) z * TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z)) * f y from by
      rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ by ring,
      hzero_y, zero_mul]
  let C₀ : ℝ := ∫ w in A_out, TauCeti.planarNewtonianKernel w * r_fun w
  let vTilde : ℂ → ℝ := fun z ↦ (TauCeti.planarNewtonianKernel ⋆ F) z - v₃ z + C₀
  have hvT_c1 : ContDiffOn ℝ 1 vTilde (Metric.ball 0 2) :=
    (hNF_c1.contDiffOn.sub (hv₃_harm.contDiffOn.of_le (by simp))).add contDiffOn_const
  have hvT_zero : ∀ z ∈ Metric.sphere (0 : ℂ) 1, vTilde z = 0 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hconv_split : (TauCeti.planarNewtonianKernel ⋆ F) z =
        (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarNewtonianKernel (z - y) * f y) -
        (∫ w in A_out, TauCeti.planarNewtonianKernel (z - w) * r_fun w) := by
      have hg₁_int : Integrable (fun y ↦ TauCeti.planarNewtonianKernel (z - y) * g₁ y) volume :=
        ((integrableOn_planarNewtonianKernel_sub_mul (z := z) (R₀ := 1) measurableSet_ball
          (fun y hy ↦ (mem_ball_zero_iff.1 hy).le) hf_meas hf_bdd).integrable_indicator
          measurableSet_ball).congr (ae_of_all _ fun y ↦ by
            by_cases hy : y ∈ Metric.ball (0 : ℂ) 1 <;> simp [g₁, hy])
      have hh_int : Integrable (fun w ↦ TauCeti.planarNewtonianKernel (z - w) * h_ref w) volume :=
        ((integrableOn_planarNewtonianKernel_sub_mul (z := z) (R₀ := 4) hA_out_open.measurableSet
          (fun w hw ↦ hw.2.le) hr_meas hr_bdd).integrable_indicator
          hA_out_open.measurableSet).congr (ae_of_all _ fun w ↦ by
            by_cases hw : w ∈ A_out <;> simp [h_ref, hw])
      rw [convolution_lsmul_swap, show (fun w ↦ TauCeti.planarNewtonianKernel (z - w) • F w) =
          fun w ↦ TauCeti.planarNewtonianKernel (z - w) * g₁ w -
            TauCeti.planarNewtonianKernel (z - w) * h_ref w from funext fun w ↦ by
          simp only [smul_eq_mul, F]; ring, integral_sub hg₁_int hh_int,
        show (∫ y, TauCeti.planarNewtonianKernel (z - y) * g₁ y) =
            ∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarNewtonianKernel (z - y) * f y from by
          rw [← integral_indicator measurableSet_ball]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by
            by_cases hy : y ∈ Metric.ball (0 : ℂ) 1 <;> simp [g₁, hy]),
        show (∫ w, TauCeti.planarNewtonianKernel (z - w) * h_ref w) =
            ∫ w in A_out, TauCeti.planarNewtonianKernel (z - w) * r_fun w from by
          rw [← integral_indicator hA_out_open.measurableSet]
          exact integral_congr_ae (ae_of_all _ fun w ↦ by
            by_cases hw : w ∈ A_out <;> simp [h_ref, hw])]
    have hA_out_sub : (∫ w in A_out, TauCeti.planarNewtonianKernel (z - w) * r_fun w) - C₀ =
        ∫ y in A_in, TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y := by
      have h1_int := integrableOn_planarNewtonianKernel_sub_mul (z := z) (R₀ := 4)
        hA_out_open.measurableSet (fun w hw ↦ hw.2.le) hr_meas hr_bdd
      have h2_int :
          IntegrableOn (fun w ↦ TauCeti.planarNewtonianKernel w * r_fun w) A_out volume := by
        simpa [TauCeti.planarNewtonianKernel_neg] using integrableOn_planarNewtonianKernel_sub_mul
          (z := 0) (R₀ := 4) hA_out_open.measurableSet (fun w hw ↦ hw.2.le) hr_meas hr_bdd
      rw [← integral_sub h1_int h2_int, ← hι_img,
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
          hA_out_open.measurableSet (f := ι) (f' := fun w ↦ fderiv ℝ ι w) (fun w hw ↦ by
            obtain ⟨L, hL, -⟩ := hasFDerivAt_and_abs_det_kelvinInv (w := w)
              (fun h0 ↦ by have := hw.1; rw [h0, norm_zero] at this; linarith)
            exact hL.hasFDerivWithinAt.congr_fderiv hL.fderiv.symm)
          hι_inj (fun y ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y)]
      refine setIntegral_congr_fun hA_out_open.measurableSet fun w hw ↦ ?_
      have hw0 : w ≠ 0 := fun h0 ↦ by have := hw.1; rw [h0, norm_zero] at this; linarith
      obtain ⟨L, hL, hdet⟩ := hasFDerivAt_and_abs_det_kelvinInv hw0
      have hzw : z - w ≠ 0 := fun h0 ↦ by linarith [hw.1, hz1, congrArg norm (sub_eq_zero.1 h0)]
      have halg : 1 - starRingEnd ℂ (ι w) * z = (-w⁻¹) * (z - w) := by
        simp only [ι, map_inv₀, Complex.conj_conj]; field_simp [hw0]; ring
      rw [hL.fderiv, hdet, smul_eq_mul, halg,
        TauCeti.planarNewtonianKernel_mul (neg_ne_zero.2 (inv_ne_zero hw0)) hzw,
        TauCeti.planarNewtonianKernel_neg, TauCeti.planarNewtonianKernel_def w⁻¹,
        TauCeti.planarNewtonianKernel_def w, norm_inv, Real.log_inv]
      simp only [r_fun]; ring
    have hK_eq : ∀ y, TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) =
        TauCeti.planarNewtonianKernel (z - y) := fun y ↦ by
      have hG0 := TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one (a := y) hz1
      rw [TauCeti.planarGreenKernel_def] at hG0; linarith
    have hball_ae : (Metric.ball (0 : ℂ) 1 : Set ℂ) =ᵐ[volume]
        A_in ∪ Metric.ball (0 : ℂ) (1 / 4) := by
      have hdiff : (Metric.ball (0 : ℂ) 1 : Set ℂ) \ (A_in ∪ Metric.ball (0 : ℂ) (1 / 4)) =
          Metric.sphere (0 : ℂ) (1 / 4) := by
        ext y; simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_union, mem_sphere_zero_iff_norm,
          A_in, mem_ofPred_eq, not_or, not_and, not_lt]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ le_antisymm (by by_contra h; linarith [h1 (not_le.1 h)]) h2,
          fun h ↦ ⟨by linarith, fun _ ↦ by linarith, by linarith⟩⟩
      exact MeasureTheory.ae_eq_set.2
        ⟨by rw [hdiff]; exact Measure.addHaar_sphere volume (0 : ℂ) (1 / 4),
          by
            rw [Set.sdiff_eq_empty.2 ?_, measure_empty]
            rintro y (⟨_, h1⟩ | h14)
            · exact mem_ball_zero_iff.2 h1
            · exact ball_subset_ball (by norm_num) h14⟩
    have hcomb_int : IntegrableOn (fun y ↦
        TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y)
        (Metric.ball (0 : ℂ) 1) volume := by
      simpa only [hK_eq] using integrableOn_planarNewtonianKernel_sub_mul (z := z) (R₀ := 1)
        measurableSet_ball (fun y hy ↦ (mem_ball_zero_iff.1 hy).le) hf_meas hf_bdd
    have hsum_ball : (∫ y in A_in, TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) * f y) +
        v₃ z = ∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarNewtonianKernel (z - y) * f y := by
      simp_rw [← hK_eq]
      rw [setIntegral_congr_set hball_ae, setIntegral_union
        (Set.disjoint_left.2 fun y (h1 : y ∈ A_in) h2 ↦ by linarith [h1.1, mem_ball_zero_iff.1 h2])
        measurableSet_ball (hcomb_int.mono_set fun y (hy : y ∈ A_in) ↦ mem_ball_zero_iff.2 hy.2)
        (hcomb_int.mono_set (ball_subset_ball (by norm_num)))]
    change (TauCeti.planarNewtonianKernel ⋆ F) z - v₃ z + C₀ = 0
    rw [hconv_split]; linarith [hA_out_sub, hsum_ball]
  have hint_lap : ∀ {Ω : Opens ℂ} (φ : 𝓓(Ω, ℝ)) {g : ℂ → ℝ}, ContinuousOn g Ω →
      Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z * g z) volume := fun {Ω} φ {g} hg ↦ by
    simpa [TestFunction.laplacianCLM_apply, smul_eq_mul] using
      TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℂ (𝓓(Ω, ℝ)) φ)
        (hg.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hvT_weak : ∀ φ : 𝓓(⟨Metric.ball (0 : ℂ) 2, Metric.isOpen_ball⟩, ℝ),
      ∫ z, Δ (φ : ℂ → ℝ) z * vTilde z = -∫ z, (φ : ℂ → ℝ) z * F z := fun φ ↦ by
    have h2 : ∫ z, Δ (φ : ℂ → ℝ) z * v₃ z = 0 := by
      simpa only [smul_eq_mul] using
        hv₃_harm.weaklyHarmonicOn.integral_laplacian_smul_eq_zero (μ := volume) φ
    have h3 : ∫ z, Δ (φ : ℂ → ℝ) z * C₀ = 0 := by
      have hconst : HarmonicOnNhd (fun _ : ℂ ↦ C₀) (Metric.ball 0 2) :=
        fun _ _ ↦ harmonicAt_const C₀
      simpa only [smul_eq_mul] using
        hconst.weaklyHarmonicOn.integral_laplacian_smul_eq_zero (μ := volume) φ
    have h12 : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel ⋆ F) z -
        Δ (φ : ℂ → ℝ) z * v₃ z) volume :=
      (hint_lap φ hNF_c1.continuous.continuousOn).sub (hint_lap φ hv₃_cont)
    rw [show (fun z ↦ Δ (φ : ℂ → ℝ) z * vTilde z) = fun z ↦
        (Δ (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel ⋆ F) z - Δ (φ : ℂ → ℝ) z * v₃ z) +
          Δ (φ : ℂ → ℝ) z * C₀ from funext fun z ↦ by simp only [vTilde]; ring,
      integral_add h12 (hint_lap φ continuousOn_const),
      integral_sub (hint_lap φ hNF_c1.continuous.continuousOn) (hint_lap φ hv₃_cont),
      hNF_lap (φ : ℂ → ℝ) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport,
      h2, h3, sub_zero, add_zero]
  have hvT_eq_u : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, vTilde z = u z := by
    let B₁ : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let B₂ : Opens ℂ := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    have hdiff_cont : ContinuousOn (vTilde - u) (Metric.closedBall 0 1) :=
      (hvT_c1.continuousOn.mono (closedBall_subset_ball (by norm_num))).sub hu_cont
    have hdiff_harm : HarmonicOnNhd (vTilde - u) B₁ :=
      (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume)
        (hdiff_cont.mono ball_subset_closedBall)).2 (TauCeti.weaklyHarmonicOn_iff.2
        ⟨(hdiff_cont.mono ball_subset_closedBall).locallyIntegrableOn isOpen_ball.measurableSet,
          fun φ ↦ by
            let φ₂ : 𝓓(B₂, ℝ) :=
              ⟨φ, φ.contDiff, φ.hasCompactSupport,
                φ.tsupport_subset.trans (ball_subset_ball (by norm_num))⟩
            have hΔvT : ∫ z, Δ (φ : ℂ → ℝ) z * vTilde z = -∫ z, (φ : ℂ → ℝ) z * f z := by
              have h := hvT_weak φ₂
              change ∫ z, Δ (φ : ℂ → ℝ) z * vTilde z = -∫ z, (φ : ℂ → ℝ) z * F z at h
              rw [h]; congr 1
              exact integral_congr_ae (ae_of_all _ fun z ↦ by
                by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
                · exact congrArg ((φ : ℂ → ℝ) z * ·) (hF_ball z hz)
                · simp [φ.zero_on_compl hz])
            have hΔu : ∫ z, Δ (φ : ℂ → ℝ) z * u z = -∫ z, (φ : ℂ → ℝ) z * f z := by
              rw [integral_laplacian_mul_eq_neg_setIntegral_inner_grad (Ω := B₁) hu_c1 φ]
              change -∫ z in Metric.ball (0 : ℂ) 1, ⟪gradient u z, gradient (φ : ℂ → ℝ) z⟫_ℝ = _
              rw [hweak φ]; congr 1; symm
              rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : ℂ) 1)]
              · exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ mul_comm _ _
              · intro z hz; simp [φ.zero_on_compl hz]
            simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
            rw [integral_sub
                (hint_lap φ (hvT_c1.continuousOn.mono (ball_subset_ball (by norm_num))))
                (hint_lap φ (hu_cont.mono ball_subset_closedBall)), hΔvT, hΔu, sub_self]⟩)
    have heq := TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier
      (U := Metric.ball (0 : ℂ) 1) isOpen_ball isBounded_ball hdiff_harm.contDiffOn contDiffOn_const
      (by rwa [closure_ball 0 one_ne_zero]) continuousOn_const
      (fun z hz ↦ by rw [(hdiff_harm z hz).2.eq_of_nhds, Pi.zero_apply,
        (harmonicAt_const (0 : ℝ)).2.eq_of_nhds, Pi.zero_apply])
      (fun z hz ↦ by rw [frontier_ball 0 one_ne_zero] at hz; simp [hvT_zero z hz, hu_zero z hz])
    intro z hz; have h0 := heq (by rwa [closure_ball 0 one_ne_zero]); simp only [Pi.sub_apply] at h0
    linarith
  obtain ⟨χ, hχ_smooth, -, hχ_one, -, hχ_supp⟩ :=
    (isCompact_closedBall (0 : ℂ) (3 / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2))
  let uExt : ℂ → ℝ := fun z ↦ χ z * vTilde z
  have huExt_c1 : ContDiff ℝ 1 uExt :=
    hvT_c1.contDiff_smul_of_tsupport_subset isOpen_ball
      (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have huExt_eq_vT : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 / 2), uExt z = vTilde z := fun z hz ↦ by
    have hχz : χ z = 1 := Set.mem_singleton_iff.1 (Set.mem_preimage.1 (interior_subset (hχ_one hz)))
    simp [uExt, hχz]
  refine ⟨uExt, F, fun z hz ↦ by
      rw [huExt_eq_vT z (closedBall_subset_closedBall (by norm_num) hz), hvT_eq_u z hz],
    huExt_c1, hF_meas, hF_ball, hF_bdd, fun φ ↦ ?_⟩
  let B₃₂ : Opens ℂ := ⟨Metric.ball 0 (3 / 2), Metric.isOpen_ball⟩
  let φ₂ : 𝓓(⟨Metric.ball (0 : ℂ) 2, Metric.isOpen_ball⟩, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (ball_subset_ball (by norm_num))⟩
  have hΔuExt : ∫ z, Δ (φ : ℂ → ℝ) z * uExt z = ∫ z, Δ (φ : ℂ → ℝ) z * vTilde z :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      by_cases hz : z ∈ Metric.ball (0 : ℂ) (3 / 2)
      · rw [huExt_eq_vT z (ball_subset_closedBall hz)]
      · rw [image_eq_zero_of_notMem_tsupport
          fun h ↦ hz (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h)),
          zero_mul, zero_mul])
  have hRHS :
      ∫ z in Metric.ball (0 : ℂ) (3 / 2), F z * (φ : ℂ → ℝ) z = ∫ z, (φ : ℂ → ℝ) z * F z := by
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : ℂ) (3 / 2))]
    · exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ mul_comm _ _
    · intro z hz; simp [φ.zero_on_compl hz]
  have hneg := hvT_weak φ₂
  change ∫ z, Δ (φ : ℂ → ℝ) z * vTilde z = -∫ z, (φ : ℂ → ℝ) z * F z at hneg
  rw [← hΔuExt, integral_laplacian_mul_eq_neg_setIntegral_inner_grad (Ω := B₃₂)
    huExt_c1.contDiffOn φ] at hneg
  change -∫ z in Metric.ball (0 : ℂ) (3 / 2),
    ⟪gradient uExt z, gradient (φ : ℂ → ℝ) z⟫_ℝ = _ at hneg
  rw [hRHS]; linarith

/-- **Kelvin reflection and `C¹(B̄) ∩ W^{2,2}(B)` regularity for weak planar Poisson solutions.**
Every weak solution `u` of `-Δu = f` on `Metric.ball a R ⊆ EuclideanSpace ℝ (Fin 2)` satisfying
`IsWeakPoissonDisk a R u f` admits a global `C¹(ℝ²)` extension `uExt` agreeing with `u` on
`Metric.closedBall a R` whose gradient admits an `L²(Metric.ball a R)` weak Fréchet derivative
`D2u` satisfying `-tr(D2u) = f` almost everywhere in `Metric.ball a R`. -/
theorem exists_kelvinExtension_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) :
    ∃ uExt : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x ∈ Metric.closedBall a R, uExt x = u x) ∧ ContDiff ℝ 1 uExt ∧
      ∃ D2u : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        TauCeti.HasWeakFDerivOn volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ (gradient uExt) D2u ∧
        MemLp D2u 2 (volume.restrict (Metric.ball a R)) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball a R),
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
            (D2u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = f x := by
  rcases h with ⟨hR, hu_c1, hu_cont, hu_zero, hf_meas, ⟨M, hf_bdd⟩, hweak⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let Φ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z ↦ a + R • e.symm z
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ R⁻¹ • e (x - a)
  have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x ↦ by
    simp only [Φ, Ψ, map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z ↦ by
    simp only [Φ, Ψ, add_sub_cancel_left, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hΦ_ball : ∀ {ρ : ℝ} {z : ℂ}, z ∈ Metric.ball (0 : ℂ) ρ ↔ Φ z ∈ Metric.ball a (R * ρ) :=
    fun {ρ z} ↦ by
      rw [mem_ball_zero_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR.le, e.symm.norm_map, mul_lt_mul_iff_right₀ hR]
  have hΦ_cball : ∀ {ρ : ℝ} {z : ℂ},
      z ∈ Metric.closedBall (0 : ℂ) ρ ↔ Φ z ∈ Metric.closedBall a (R * ρ) := fun {ρ z} ↦ by
    rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le, e.symm.norm_map, mul_le_mul_iff_right₀ hR]
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_const.add (e.symm.toContinuousLinearMap.contDiff.const_smul R)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    (e.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul R⁻¹
  have hΦ_grad : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ} {z : ℂ}, DifferentiableAt ℝ g (Φ z) →
      gradient (g ∘ Φ) z = R • e (gradient g (Φ z)) := fun {g z} hg ↦ by
    apply (toDual ℝ ℂ).injective; ext v
    have hΦd : HasFDerivAt Φ (R • e.symm.toContinuousLinearMap) z :=
      (e.symm.toContinuousLinearMap.hasFDerivAt.const_smul R).const_add a
    rw [toDual_gradient, (hg.hasFDerivAt.comp z hΦd).fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, toDual_apply_apply, real_inner_smul_left, e.inner_map_eq_flip,
      ← toDual_apply_apply (x := gradient g (Φ z)), toDual_gradient, map_smul, smul_eq_mul]; rfl
  have hΦ_int : ∀ {ρ : ℝ} (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      ∫ x in Metric.ball a (R * ρ), h x = R ^ 2 * ∫ z in Metric.ball (0 : ℂ) ρ, h (Φ z) := by
    intro ρ h
    have hadd := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      a).setIntegral_preimage_emb (measurableEmbedding_addLeft a) h (Metric.ball a (R * ρ))
    rw [preimage_add_ball, sub_self] at hadd
    have hsmul := Measure.setIntegral_comp_smul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ h (a + y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) hR
    have hsmul_ball : R • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R * ρ) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hR
      · intro hy; refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
        exact (inv_mul_lt_iff₀ hR).2 (mem_ball_zero_iff.1 hy)
    rw [hsmul_ball, finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
    have h1 : ∫ x in Metric.ball a (R * ρ), h x =
        R ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, h (a + R • y) := by
      rw [← hadd]; have := congrArg (R ^ 2 * ·) hsmul
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul] at this; exact this.symm
    rw [h1]; congr 1
    rw [show Metric.ball (0 : ℂ) ρ = e.symm ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ by
        ext z; simp, e.symm.measurePreserving.setIntegral_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding (fun y ↦ h (a + R • y)) _]
  have hweak_iff : ∀ {ρ : ℝ} {v g : EuclideanSpace ℝ (Fin 2) → ℝ},
      ContDiffOn ℝ 1 v (Metric.ball a (R * ρ)) →
      ((∀ φ : 𝓓(⟨Metric.ball a (R * ρ), Metric.isOpen_ball⟩, ℝ),
          ∫ x in Metric.ball a (R * ρ),
              ⟪gradient v x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
            ∫ x in Metric.ball a (R * ρ), g x * φ x) ↔
        ∀ ψ : 𝓓(⟨Metric.ball (0 : ℂ) ρ, Metric.isOpen_ball⟩, ℝ),
          ∫ z in Metric.ball (0 : ℂ) ρ, ⟪gradient (v ∘ Φ) z, gradient (ψ : ℂ → ℝ) z⟫_ℝ =
            ∫ z in Metric.ball (0 : ℂ) ρ, (R ^ 2 * g (Φ z)) * ψ z) := by
    intro ρ v g hv_c1
    let hhom : Homeomorph (EuclideanSpace ℝ (Fin 2)) ℂ :=
      ⟨⟨Ψ, Φ, hΦΨ, hΨΦ⟩, hΨ_cd.continuous, hΦ_cd.continuous⟩
    have hconv_pair : ∀ (φ : 𝓓(⟨Metric.ball a (R * ρ), Metric.isOpen_ball⟩, ℝ))
        (ψ : 𝓓(⟨Metric.ball (0 : ℂ) ρ, Metric.isOpen_ball⟩, ℝ)),
        (∀ z, (ψ : ℂ → ℝ) z = (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ z)) →
        (∫ x in Metric.ball a (R * ρ),
            ⟪gradient v x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
          ∫ z in Metric.ball (0 : ℂ) ρ, ⟪gradient (v ∘ Φ) z, gradient (ψ : ℂ → ℝ) z⟫_ℝ) ∧
        (∫ x in Metric.ball a (R * ρ), g x * φ x =
          ∫ z in Metric.ball (0 : ℂ) ρ, (R ^ 2 * g (Φ z)) * ψ z) := fun φ ψ hφψ ↦ by
      refine ⟨?_, ?_⟩
      · rw [hΦ_int, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        have hgu := hΦ_grad (g := v)
          ((hv_c1.contDiffAt (isOpen_ball.mem_nhds (hΦ_ball.1 hz))).differentiableAt one_ne_zero)
        have hgψ : gradient (ψ : ℂ → ℝ) z =
            R • e (gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ z)) := by
          rw [show (ψ : ℂ → ℝ) = (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ Φ from funext hφψ]
          exact hΦ_grad (φ.contDiff.differentiable (by simp) (Φ z))
        rw [hgu, hgψ, real_inner_smul_left, real_inner_smul_right, e.inner_map_map]; ring
      · rw [hΦ_int, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [hφψ z]; ring
    refine ⟨fun hE ψ ↦ ?_, fun hC φ ↦ ?_⟩
    · have hts : tsupport ((ψ : ℂ → ℝ) ∘ Ψ) ⊆ Metric.ball a (R * ρ) := fun x hx ↦ by
        rw [show (ψ : ℂ → ℝ) ∘ Ψ = (ψ : ℂ → ℝ) ∘ hhom from rfl,
          tsupport_comp_eq_preimage (ψ : ℂ → ℝ) hhom] at hx
        simpa [hhom, hΦΨ] using hΦ_ball.1 (ψ.tsupport_subset hx)
      let φ : 𝓓(⟨Metric.ball a (R * ρ), Metric.isOpen_ball⟩, ℝ) :=
        ⟨(ψ : ℂ → ℝ) ∘ Ψ, ψ.contDiff.comp hΨ_cd,
          (isCompact_closedBall a (R * ρ)).of_isClosed_subset (isClosed_tsupport _)
            (hts.trans ball_subset_closedBall), hts⟩
      obtain ⟨hL, hR'⟩ := hconv_pair φ ψ fun z ↦ by change (ψ : ℂ → ℝ) z = ψ (Ψ (Φ z)); rw [hΨΦ]
      rw [← hL, ← hR']; exact hE φ
    · have hts : tsupport ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ Φ) ⊆ Metric.ball (0 : ℂ) ρ :=
        fun z hz ↦ by
          rw [show (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ Φ =
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ hhom.symm from rfl,
            tsupport_comp_eq_preimage (φ : EuclideanSpace ℝ (Fin 2) → ℝ) hhom.symm] at hz
          exact hΦ_ball.2 (φ.tsupport_subset hz)
      let ψ : 𝓓(⟨Metric.ball (0 : ℂ) ρ, Metric.isOpen_ball⟩, ℝ) :=
        ⟨(φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ Φ, φ.contDiff.comp hΦ_cd,
          (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset (isClosed_tsupport _)
            (hts.trans ball_subset_closedBall), hts⟩
      obtain ⟨hL, hR'⟩ := hconv_pair φ ψ fun _ ↦ rfl
      rw [hL, hR']; exact hC ψ
  obtain ⟨uExt₀, F₀, huExt₀_eq, huExt₀_c1, hF₀_meas, -, hF₀_bdd, hExt₀_weak⟩ :=
    exists_kelvinExtension_unitDisk_complex (f := fun z ↦ R ^ 2 * f (Φ z))
      (hu_c1.comp (hΦ_cd.of_le (by simp)).contDiffOn fun z hz ↦ by simpa using hΦ_ball.1 hz)
      (hu_cont.comp hΦ_cd.continuous.continuousOn fun z hz ↦ by simpa using hΦ_cball.1 hz)
      (fun z hz ↦ hu_zero (Φ z) (by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
          e.symm.norm_map, mem_sphere_zero_iff_norm.1 hz, mul_one]))
      (measurable_const.mul (hf_meas.comp hΦ_cd.continuous.measurable))
      (by positivity : 0 ≤ R ^ 2 * max M 0)
      (fun z hz ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
        exact mul_le_mul_of_nonneg_left
          ((hf_bdd _ (by simpa using hΦ_ball.1 hz)).trans (le_max_left _ _)) (sq_nonneg R))
      ((hweak_iff (ρ := 1) (by rw [mul_one]; exact hu_c1)).1 (by rwa [mul_one]))
  let uExt : EuclideanSpace ℝ (Fin 2) → ℝ := uExt₀ ∘ Ψ
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (R ^ 2)⁻¹ * F₀ (Ψ x)
  have huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x := fun x hx ↦ by
    simpa [uExt, hΦΨ] using huExt₀_eq (Ψ x) (hΦ_cball.2 (by simpa [hΦΨ] using hx))
  have huExt_c1 : ContDiff ℝ 1 uExt := huExt₀_c1.comp (hΨ_cd.of_le (by simp))
  have hF_meas : Measurable F := measurable_const.mul (hF₀_meas.comp hΨ_cd.continuous.measurable)
  have hF_bdd : ∀ x, |F x| ≤ max M 0 := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg R))]
    exact (mul_le_mul_of_nonneg_left (hF₀_bdd _) (inv_nonneg.2 (sq_nonneg R))).trans_eq
      (inv_mul_cancel_left₀ (pow_ne_zero 2 hR.ne') _)
  let Ω₃₂ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a (R * (3 / 2)), Metric.isOpen_ball⟩
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (Ω₃₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have huExt_memLp : MemLp uExt 2 (volume.restrict Ω₃₂) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall a (R * (3 / 2))).exists_bound_of_continuousOn
      huExt_c1.continuous.continuousOn
    exact MemLp.of_bound huExt_c1.continuous.aestronglyMeasurable C
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx ↦ hC x (ball_subset_closedBall hx))
  have hgrad_memLp : MemLp (gradient uExt) 2 (volume.restrict Ω₃₂) := by
    have hcg := huExt_c1.continuous_gradient one_ne_zero
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall a (R * (3 / 2))).exists_bound_of_continuousOn hcg.continuousOn
    exact MemLp.of_bound hcg.aestronglyMeasurable C
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx ↦ hC x (ball_subset_closedBall hx))
  have hF_memLp : MemLp F 2 (volume.restrict Ω₃₂) :=
    MemLp.of_bound hF_meas.aestronglyMeasurable (max M 0)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bdd x)
  let U₁ : TauCeti.W1p volume Ω₃₂ 2 :=
    TauCeti.W1p.mk (huExt_memLp.toLp uExt) (hgrad_memLp.toLp (gradient uExt))
      (((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn huExt_c1.contDiffOn).congr_ae
        huExt_memLp.coeFn_toLp.symm).congr_ae_deriv
        (hgrad_memLp.coeFn_toLp.symm.fun_comp (innerSL ℝ)))
  have hExt_weak : ∀ φ : 𝓓(Ω₃₂, ℝ),
      ∫ x in Metric.ball a (R * (3 / 2)),
          ⟪gradient uExt x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
        ∫ x in Metric.ball a (R * (3 / 2)), F x * φ x :=
    (hweak_iff (ρ := 3 / 2) huExt_c1.contDiffOn).2 fun ψ ↦ by
      simp_rw [show uExt ∘ Φ = uExt₀ from funext fun z ↦ by simp [uExt, hΨΦ],
        show ∀ z, R ^ 2 * F (Φ z) = F₀ z from fun z ↦ by
          simp only [F, hΨΦ, mul_inv_cancel_left₀ (pow_ne_zero 2 hR.ne')]]
      exact hExt₀_weak ψ
  have hU₁_eq : ∀ v : TauCeti.W1p0 volume Ω₃₂ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 U₁
          (v : TauCeti.W1p volume Ω₃₂ 2) =
        ∫ x in Ω₃₂, (hF_memLp.toLp F) x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω₃₂ 2) x := by
    refine (TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (memLp_top_const (TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : EuclideanSpace ℝ (Fin 2)) 0)) (hF_memLp.toLp F) U₁).2 fun φ ↦ ?_
    change TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 U₁ _ = _
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    have hL : ∫ x in Ω₃₂, TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω₃₂ 2 φ) x)
          (TauCeti.W1p.gradient U₁ x) =
        ∫ x in Metric.ball a (R * (3 / 2)),
          ⟪gradient uExt x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      have hφ_g : ⇑(TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω₃₂ 2 φ)) =ᵐ[
          volume.restrict Ω₃₂] gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
      filter_upwards [hφ_g, hgrad_memLp.coeFn_toLp] with x h1 h2
      rw [TauCeti.W1p.gradient_mk, h1, h2, TauCeti.PDE.matrixBilinearForm_one_apply,
        real_inner_comm]
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        mul_comm]
    rw [hL]
    refine (hExt_weak φ).trans (integral_congr_ae ?_)
    filter_upwards [hF_memLp.coeFn_toLp] with x hx
    exact congrArg (· * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) hx.symm
  have hcl_sub : closure (B : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω₃₂ := by
    change closure (Metric.ball a R) ⊆ Metric.ball a (R * (3 / 2))
    rw [closure_ball a hR.ne']; exact closedBall_subset_ball (by linarith)
  have hcl_cpt : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin 2)))) := by
    change IsCompact (closure (Metric.ball a R))
    rw [closure_ball a hR.ne']; exact isCompact_closedBall a R
  obtain ⟨U₂, hU₂⟩ := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL
    (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (lam := 1) one_pos (fun ξ ↦ by
      rw [one_mul, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq])
    (b := 0) (c := 0) MemLp.zero MemLp.zero hU₁_eq hcl_cpt hcl_sub
  let D2u := TauCeti.Wkp.iteratedGradient 1 U₂
  have hBsub : (B : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω₃₂ := ball_subset_ball (by linarith)
  have hgrad_U2_ae : (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U₂) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict B] gradient uExt := by
    rw [TauCeti.Wkp.iteratedGradient_zero, hU₂]
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae
        (SetLike.coe_subset_coe.mp (subset_closure.trans hcl_sub)) U₁,
      ae_restrict_of_ae_restrict_of_subset hBsub hgrad_memLp.coeFn_toLp] with x h1 h2
    rw [h1, TauCeti.W1p.gradient_mk, h2]
  have hval_U2_ae : (TauCeti.Wkp.value 2 U₂ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict B]
      uExt := by
    rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one, hU₂]
    filter_upwards [TauCeti.W1p.value_restrictL_ae
        (SetLike.coe_subset_coe.mp (subset_closure.trans hcl_sub)) U₁,
      ae_restrict_of_ae_restrict_of_subset hBsub huExt_memLp.coeFn_toLp] with x h1 h2
    rw [h1, TauCeti.W1p.value_mk, h2]
  have hD2u_tr : ∀ᵐ x ∂volume.restrict (Metric.ball a R),
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (D2u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = f x := by
    have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hnf_int : IntegrableOn (-f) B volume :=
      (MemLp.of_bound hf_meas.neg.aestronglyMeasurable (max M 0)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [Pi.neg_apply, norm_neg, Real.norm_eq_abs]
          exact (hf_bdd x hx).trans (le_max_left _ _))).integrable one_le_two
    have htr_ae := (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff U₂
        hnf_int.locallyIntegrableOn).1 fun φ ↦ by
      have hsplit : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
          ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • g x =
            ∫ x in (B : Set (EuclideanSpace ℝ (Fin 2))),
              Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • g x := fun g ↦
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport
            fun h ↦ hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h)), zero_smul]).symm
      rw [hsplit (TauCeti.Wkp.value 2 U₂),
        integral_congr_ae (hval_U2_ae.mono fun x hx ↦ congrArg _ hx), ← hsplit uExt]
      simp only [smul_eq_mul]
      rw [integral_laplacian_mul_eq_neg_setIntegral_inner_grad (Ω := B) huExt_c1.contDiffOn φ]
      change -∫ x in Metric.ball a R,
          ⟪gradient uExt x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = _
      rw [setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
            fun y hy ↦ huExt_eq y (ball_subset_closedBall hy)).gradient_eq], hweak φ]
      symm; rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball a R)]
      · rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp only [Pi.neg_apply]; ring
      · intro x hx; simp [φ.zero_on_compl hx]
    filter_upwards [htr_ae] with x hx; simp only [Pi.neg_apply] at hx; linarith
  exact ⟨uExt, huExt_eq, huExt_c1, D2u,
    (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 U₂).congr_ae hgrad_U2_ae, Lp.memLp _, hD2u_tr⟩

/-- Non-degenerate unit-disk witness for `IsWeakPoissonDisk`: the quadratic torsion function
`u(x) = 1 - ‖x‖²` solves `-Δu = 4` weakly on `Metric.ball 0 1` with zero Dirichlet boundary
values. -/
theorem isWeakPoissonDisk_unitDisk_quadratic :
    IsWeakPoissonDisk (0 : EuclideanSpace ℝ (Fin 2)) 1 (fun x ↦ 1 - ‖x‖ ^ 2) (fun _ ↦ 4) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hu_eq : u = fun x ↦ (-2 : ℝ) / 2 * ‖x‖ ^ 2 + 1 := funext fun x ↦ by simp only [u]; ring
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq]
    exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).add contDiff_const
  have hΔu : ∀ x, Δ u x = -4 := fun x ↦ by
    have hgrad : gradient u = fun y ↦ (-2 : ℝ) • y := funext fun y ↦ by
      rw [hu_eq, TauCeti.gradient_mul_norm_sq_add]
    have hfd : fderiv ℝ (gradient u) x =
        (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [hgrad]; exact ((hasFDerivAt_id x).const_smul (-2 : ℝ)).fderiv
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero, hfd]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((-2 : ℝ) • LinearMap.id) = -4
    rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨one_pos, (hu_cd.of_le (by simp)).contDiffOn, hu_cd.continuous.continuousOn,
    fun x hx ↦ by simp [mem_sphere_zero_iff_norm.1 hx], measurable_const,
    ⟨4, fun _ _ ↦ by norm_num⟩, fun φ ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have h1 := integral_laplacian_mul_eq_neg_setIntegral_inner_grad (Ω := B)
    (hu_cd.of_le (by simp)).contDiffOn φ
  have hu2 : ContDiffOn ℝ 2 u B := (hu_cd.of_le (by simp)).contDiffOn
  have h2 := hu2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  simp only [smul_eq_mul, hΔu] at h2
  have h3 : ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (-4 : ℝ) =
      -∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (4 : ℝ) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1)
      (fun x hx ↦ by simp [φ.zero_on_compl hx]), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
  change ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x =
      -∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ at h1
  linarith

end KelvinRegularity

end PlanarPDE
