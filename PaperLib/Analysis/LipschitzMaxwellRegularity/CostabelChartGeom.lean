module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelStarDomain
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelSlobodeckij
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Local Chart Star-Domain Geometry and Radial Trace Bounds

This module provides:
1. **`exists_surface_l2_le_h1_of_smoothStarDomain`**: a uniform $H^1(D) \to L^2(\partial D)$
   trace inequality for $C^1(\mathbb{R}^3)$ vector fields on any `SmoothStarDomain`.
2. **Ellipsoid and chart star-radius geometry** (`ellipRad`, `chartStarSet`, `chartStarRad`) and
   **spherical radial mollification** (`mollifyRadial`) with uniform Lipschitz, $C^\infty$, and
   congruence estimates used by `CostabelLocalChart`.
-/

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

/-! ### Part 1: Radial-FTC $H^1(D) \to L^2(\partial D)$ Trace Inequality -/

private lemma ray_norm_sq_cube_le {F : Euclid3 → Euclid3} (hF : ContDiff ℝ 1 F)
    {rMax R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ rMax) (θ : sphere (0 : Euclid3) 1) :
    R ^ 3 * ‖F (R • (θ : Euclid3))‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..R,
        r ^ 2 * ((3 + rMax) * ‖F (r • (θ : Euclid3))‖ ^ 2 +
          rMax * ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2) := by
  have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  let h : ℝ → ℝ := fun r ↦ r ^ 3 * ‖F (r • (θ : Euclid3))‖ ^ 2
  let h' : ℝ → ℝ := fun r ↦
    3 * r ^ 2 * ‖F (r • (θ : Euclid3))‖ ^ 2 +
      r ^ 3 * (2 * ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ)
  have hderiv : ∀ r : ℝ, HasDerivAt h (h' r) r := fun r ↦ by
    have hray : HasDerivAt (fun t : ℝ ↦ t • (θ : Euclid3)) (θ : Euclid3) r := by
      simpa using (hasDerivAt_id r).smul_const (θ : Euclid3)
    have hFr : HasDerivAt (fun t : ℝ ↦ F (t • (θ : Euclid3)))
        (fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)) r :=
      (hF.differentiable one_ne_zero (r • (θ : Euclid3))).hasFDerivAt.comp_hasDerivAt r hray
    have hnormsq : HasDerivAt (fun t : ℝ ↦ ‖F (t • (θ : Euclid3))‖ ^ 2)
        (2 * ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ) r := by
      have h1 : (fun t : ℝ ↦ ‖F (t • (θ : Euclid3))‖ ^ 2) =
          fun t ↦ ⟪F (t • (θ : Euclid3)), F (t • (θ : Euclid3))⟫_ℝ :=
        funext fun t ↦ (real_inner_self_eq_norm_sq _).symm
      rw [h1]
      convert hFr.inner ℝ hFr using 1
      rw [real_inner_comm (fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)) (F (r • (θ : Euclid3)))]
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r)
    exact hpow.mul hnormsq
  have hF_c : Continuous F := hF.continuous
  have hdF_c : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hray_c : Continuous (fun r : ℝ ↦ r • (θ : Euclid3)) := continuous_id.smul continuous_const
  have hh'_c : Continuous h' := by
    refine ((continuous_const.mul (continuous_pow 2)).mul
      ((hF_c.comp hray_c).norm.pow 2)).add ((continuous_pow 3).mul (continuous_const.mul ?_))
    exact (hF_c.comp hray_c).inner ((hdF_c.comp hray_c).clm_apply continuous_const)
  have hftc : ∫ r in (0 : ℝ)..R, h' r = h R - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hh'_c.intervalIntegrable 0 R)
  have hh0 : h 0 = 0 := by simp [h]
  have hrhs_c : Continuous (fun r : ℝ ↦
      r ^ 2 * ((3 + rMax) * ‖F (r • (θ : Euclid3))‖ ^ 2 +
        rMax * ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2)) :=
    (continuous_pow 2).mul
      ((continuous_const.mul ((hF_c.comp hray_c).norm.pow 2)).add
        (continuous_const.mul ((hdF_c.comp hray_c).norm.pow 2)))
  calc R ^ 3 * ‖F (R • (θ : Euclid3))‖ ^ 2
      = h R - h 0 := by rw [hh0, sub_zero]
    _ = ∫ r in (0 : ℝ)..R, h' r := hftc.symm
    _ ≤ ∫ r in (0 : ℝ)..R,
          r ^ 2 * ((3 + rMax) * ‖F (r • (θ : Euclid3))‖ ^ 2 +
            rMax * ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hR_pos.le (hh'_c.intervalIntegrable 0 R)
          (hrhs_c.intervalIntegrable 0 R) fun r hr ↦ ?_
        have hr0 : 0 ≤ r := hr.1
        have hrM : r ≤ rMax := hr.2.trans hR_le
        have hcs : ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ ≤
            ‖F (r • (θ : Euclid3))‖ * ‖fderiv ℝ F (r • (θ : Euclid3))‖ := by
          calc ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ
              ≤ ‖F (r • (θ : Euclid3))‖ * ‖fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)‖ :=
                real_inner_le_norm _ _
            _ ≤ ‖F (r • (θ : Euclid3))‖ *
                  (‖fderiv ℝ F (r • (θ : Euclid3))‖ * ‖(θ : Euclid3)‖) :=
                mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
            _ = ‖F (r • (θ : Euclid3))‖ * ‖fderiv ℝ F (r • (θ : Euclid3))‖ := by
                rw [hθ1, mul_one]
        have hab : 2 * (‖F (r • (θ : Euclid3))‖ * ‖fderiv ℝ F (r • (θ : Euclid3))‖) ≤
            ‖F (r • (θ : Euclid3))‖ ^ 2 + ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2 := by
          nlinarith [sq_nonneg (‖F (r • (θ : Euclid3))‖ - ‖fderiv ℝ F (r • (θ : Euclid3))‖)]
        have hterm : r ^ 3 * (2 *
            ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ) ≤
            r ^ 2 * (rMax * (‖F (r • (θ : Euclid3))‖ ^ 2 +
              ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2)) := by
          have h1 : 2 * ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ ≤
              ‖F (r • (θ : Euclid3))‖ ^ 2 + ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2 := by
            linarith only [hcs, hab]
          have h2 : r * (2 *
              ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ) ≤
              rMax * (‖F (r • (θ : Euclid3))‖ ^ 2 + ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2) := by
            nlinarith [hr0, hrM, h1, sq_nonneg ‖F (r • (θ : Euclid3))‖,
              sq_nonneg ‖fderiv ℝ F (r • (θ : Euclid3))‖]
          calc r ^ 3 * (2 *
                ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ)
              = r ^ 2 * (r * (2 *
                  ⟪F (r • (θ : Euclid3)), fderiv ℝ F (r • (θ : Euclid3)) (θ : Euclid3)⟫_ℝ)) := by
                ring
            _ ≤ r ^ 2 * (rMax * (‖F (r • (θ : Euclid3))‖ ^ 2 +
                  ‖fderiv ℝ F (r • (θ : Euclid3))‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
        dsimp only [h']
        linarith only [hterm]

public section

/-- **Uniform $H^1(D) \to L^2(\partial D)$ trace bound on `SmoothStarDomain`**:
for fixed star parameters `(rMin, rMax, M)`, there is a constant $C_{\mathrm{tr}} > 0$ such that
every $C^1(\mathbb{R}^3)$ vector field $F$ satisfies
$$\int_{\partial D} \|F(Q)\|^2\,d\sigma_D(Q) \le
  C_{\mathrm{tr}} \left(\int_D \|F(y)\|^2\,dy + \int_D \|DF(y)\|^2\,dy\right).$$ -/
theorem exists_surface_l2_le_h1_of_smoothStarDomain {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ C_tr > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {F : Euclid3 → Euclid3}, ContDiff ℝ 1 F →
        ∫ Q, ‖F Q‖ ^ 2 ∂D.surfaceMeasure ≤
          C_tr * ((∫ y in D.openSet, ‖F y‖ ^ 2) + (∫ y in D.openSet, ‖fderiv ℝ F y‖ ^ 2)) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set C_g : ℝ := Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hCg_pos : 0 < C_g := div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  set C_tr : ℝ := C_g * (3 + rMax)
  have hCtr_pos : 0 < C_tr := mul_pos hCg_pos (by linarith only [hrMax])
  refine ⟨C_tr, hCtr_pos, fun D hDmin hDmax hDM {F} hF ↦ ?_⟩
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  let G : Euclid3 → ℝ := fun y ↦ (3 + rMax) * ‖F y‖ ^ 2 + rMax * ‖fderiv ℝ F y‖ ^ 2
  have hG_c : Continuous G :=
    (continuous_const.mul (hF.continuous.norm.pow 2)).add
      (continuous_const.mul ((hF.continuous_fderiv one_ne_zero).norm.pow 2))
  have hG_int : Integrable (D.openSet.indicator G) volume := by
    rw [integrable_indicator_iff D.isOpen_openSet.measurableSet]
    exact (hG_c.continuousOn.integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure
  have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := volume) _ hG_int
  rw [integral_indicator D.isOpen_openSet.measurableSet, finrank_euclideanSpace_fin] at hpol
  have hray_eq : ∀ θ : sphere (0 : Euclid3) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • D.openSet.indicator G (r • (θ : Euclid3))) =
        ∫ r in (0 : ℝ)..(D.ρ θ), r ^ 2 * G (r • (θ : Euclid3)) := fun θ ↦ by
    have hθ0 := SmoothStarDomain.sphere_ne_zero θ
    have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hρpos : 0 < D.ρ θ := D.ρ_pos hθ0
    have hzero_ge : ∀ r, r ∈ Ioi (0 : ℝ) \ Ioo 0 (D.ρ θ) →
        r ^ (3 - 1) • D.openSet.indicator G (r • (θ : Euclid3)) = 0 := by
      intro r ⟨hr0, hrn⟩
      have hnot : r • (θ : Euclid3) ∉ D.openSet := by
        rw [D.mem_openSet_iff_norm_lt (smul_ne_zero hr0.ne' hθ0), norm_smul,
          Real.norm_of_nonneg hr0.le, hθ1, mul_one, D.hρ_hom r hr0 θ hθ0]
        exact not_lt.mpr (by by_contra! hlt; exact hrn ⟨hr0, hlt⟩)
      rw [indicator_of_notMem hnot, smul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioo_subset_Ioi_self hzero_ge, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hρpos.le]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo_ae : ∀ᵐ r ∂volume, r ∈ Ioo (0 : ℝ) (D.ρ θ) →
        r ^ (3 - 1) • D.openSet.indicator G (r • (θ : Euclid3)) =
          r ^ 2 * G (r • (θ : Euclid3)) := ae_of_all _ fun r hr ↦ by
      have hmem : r • (θ : Euclid3) ∈ D.openSet := by
        rw [D.mem_openSet_iff_norm_lt (smul_ne_zero hr.1.ne' hθ0), norm_smul,
          Real.norm_of_nonneg hr.1.le, hθ1, mul_one, D.hρ_hom r hr.1 θ hθ0]
        exact hr.2
      rw [indicator_of_mem hmem]; simp [smul_eq_mul]
    have hne : ∀ᵐ r ∂volume, r ≠ 0 ∧ r ≠ D.ρ θ := by
      have h1 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      have h2 : volume ({D.ρ θ} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr h1, compl_mem_ae_iff.mpr h2] with r hr1 hr2
      exact ⟨hr1, hr2⟩
    filter_upwards [hIoo_ae, hne] with r h1 ⟨hr0, hrR⟩ hmem
    rw [uIoc_of_le hρpos.le] at hmem
    exact h1 ⟨hmem.1, lt_of_le_of_ne hmem.2 hrR⟩
  have hpol' : ∫ y in D.openSet, G y =
      ∫ θ : sphere (0 : Euclid3) 1,
        (∫ r in (0 : ℝ)..(D.ρ θ), r ^ 2 * G (r • (θ : Euclid3)))
        ∂(volume : Measure Euclid3).toSphere := by
    rw [hpol]; exact integral_congr_ae (ae_of_all _ hray_eq)
  have hsurf_int : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦
      D.surfaceJacobian θ * ‖F (D.bdryMap θ)‖ ^ 2) (volume : Measure Euclid3).toSphere :=
    (D.continuous_surfaceJacobian.mul
      ((hF.continuous.comp D.continuous_bdryMap).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpol_int : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦
      C_g * ∫ r in (0 : ℝ)..(D.ρ θ), r ^ 2 * G (r • (θ : Euclid3)))
      (volume : Measure Euclid3).toSphere := by
    have h1 : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦
        ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • D.openSet.indicator G (r • (θ : Euclid3)))
        (volume : Measure Euclid3).toSphere := by
      obtain ⟨hint, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere
        (D.openSet.indicator G) hG_int
      refine hint.integral_prod_left.congr (ae_of_all _ fun θ ↦ ?_)
      simpa [finrank_euclideanSpace_fin] using
        TauCeti.integral_volumeIoiPow (Module.finrank ℝ Euclid3 - 1)
          (fun r ↦ D.openSet.indicator G (r • (θ : Euclid3)))
    exact (h1.congr (ae_of_all _ hray_eq)).const_mul C_g
  have hpt : ∀ θ : sphere (0 : Euclid3) 1,
      D.surfaceJacobian θ * ‖F (D.bdryMap θ)‖ ^ 2 ≤
        C_g * ∫ r in (0 : ℝ)..(D.ρ θ), r ^ 2 * G (r • (θ : Euclid3)) := fun θ ↦ by
    have hθ0 := SmoothStarDomain.sphere_ne_zero θ
    have hng : ‖gradReal D.gauge θ‖ ≤ C_g := by
      have h1 := D.norm_gradReal_gauge_le hθ0
      rwa [hDmin, hDM] at h1
    have hρle : D.ρ θ ≤ rMax := by rw [← hDmax]; exact D.hρ_hi θ hθ0
    have hray := ray_norm_sq_cube_le hF (D.ρ_pos hθ0) hρle θ
    rw [D.surfaceJacobian_apply, D.bdryMap_apply]
    calc D.ρ θ ^ 3 * ‖gradReal D.gauge θ‖ * ‖F (D.ρ θ • (θ : Euclid3))‖ ^ 2
        = ‖gradReal D.gauge θ‖ * (D.ρ θ ^ 3 * ‖F (D.ρ θ • (θ : Euclid3))‖ ^ 2) := by ring
      _ ≤ C_g * (D.ρ θ ^ 3 * ‖F (D.ρ θ • (θ : Euclid3))‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hng (mul_nonneg (pow_nonneg (D.ρ_pos hθ0).le 3) (sq_nonneg _))
      _ ≤ C_g * ∫ r in (0 : ℝ)..(D.ρ θ), r ^ 2 * G (r • (θ : Euclid3)) :=
          mul_le_mul_of_nonneg_left hray hCg_pos.le
  have hF_int : IntegrableOn (fun y ↦ ‖F y‖ ^ 2) D.openSet volume :=
    ((hF.continuous.norm.pow 2).continuousOn.integrableOn_compact
      D.isCompact_closure_openSet).mono_set subset_closure
  have hdF_int : IntegrableOn (fun y ↦ ‖fderiv ℝ F y‖ ^ 2) D.openSet volume :=
    (((hF.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      D.isCompact_closure_openSet).mono_set subset_closure
  have hG_le : ∫ y in D.openSet, G y ≤
      (3 + rMax) * ((∫ y in D.openSet, ‖F y‖ ^ 2) + (∫ y in D.openSet, ‖fderiv ℝ F y‖ ^ 2)) := by
    have hsplit : ∫ y in D.openSet, G y =
        (3 + rMax) * (∫ y in D.openSet, ‖F y‖ ^ 2) +
          rMax * (∫ y in D.openSet, ‖fderiv ℝ F y‖ ^ 2) := by
      dsimp only [G]
      rw [integral_add (hF_int.const_mul _) (hdF_int.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hsplit]
    have hnn : 0 ≤ ∫ y in D.openSet, ‖fderiv ℝ F y‖ ^ 2 :=
      setIntegral_nonneg D.isOpen_openSet.measurableSet fun _ _ ↦ sq_nonneg _
    nlinarith only [hnn]
  calc ∫ Q, ‖F Q‖ ^ 2 ∂D.surfaceMeasure
      = ∫ θ : sphere (0 : Euclid3) 1,
          D.surfaceJacobian θ * ‖F (D.bdryMap θ)‖ ^ 2 ∂(volume : Measure Euclid3).toSphere :=
        D.integral_surfaceMeasure (fun Q ↦ ‖F Q‖ ^ 2)
    _ ≤ ∫ θ : sphere (0 : Euclid3) 1,
          C_g * (∫ r in (0 : ℝ)..(D.ρ θ), r ^ 2 * G (r • (θ : Euclid3)))
          ∂(volume : Measure Euclid3).toSphere :=
        integral_mono hsurf_int hpol_int hpt
    _ = C_g * ∫ y in D.openSet, G y := by rw [integral_const_mul, hpol']
    _ ≤ C_tr * ((∫ y in D.openSet, ‖F y‖ ^ 2) + (∫ y in D.openSet, ‖fderiv ℝ F y‖ ^ 2)) := by
        dsimp only [C_tr]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hG_le hCg_pos.le

end

/-! ### Part 2: Smooth Star Domains in Local Lipschitz Graph Charts -/

/-- Unit radial direction `‖x‖⁻¹ • x` (defined as `0` at the origin). -/
public def chartUnitDir (x : Euclid3) : Euclid3 :=
  ‖x‖⁻¹ • x

public theorem chartUnitDir_def (x : Euclid3) : chartUnitDir x = ‖x‖⁻¹ • x := by rfl

@[simp]
public theorem norm_chartUnitDir {x : Euclid3} (hx : x ≠ 0) : ‖chartUnitDir x‖ = 1 := by
  rw [chartUnitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

@[simp]
public theorem chartUnitDir_of_norm_one {x : Euclid3} (hx : ‖x‖ = 1) : chartUnitDir x = x := by
  rw [chartUnitDir_def, hx, inv_one, one_smul]

public theorem norm_chartUnitDir_sub_le {x y : Euclid3} (hx : 3 / 4 ≤ ‖x‖) (hy : 3 / 4 ≤ ‖y‖) :
    ‖chartUnitDir x - chartUnitDir y‖ ≤ (8 / 3) * ‖x - y‖ := by
  have hx_pos : 0 < ‖x‖ := by linarith only [hx]
  have hy_pos : 0 < ‖y‖ := by linarith only [hy]
  have hdecomp : chartUnitDir x - chartUnitDir y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    simp only [chartUnitDir_def, smul_sub, sub_smul]
    abel
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ = ‖x‖⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖ = (‖y‖ - ‖x‖) / ‖x‖ := by
      field_simp [hx_pos.ne', hy_pos.ne']
    have habs : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
      calc |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖x‖⁻¹ - ‖y‖⁻¹| * |‖y‖| := by rw [abs_of_nonneg hy_pos.le]
        _ = |(‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖| := (abs_mul _ _).symm
        _ = |‖y‖ - ‖x‖| / ‖x‖ := by rw [hdiff, abs_div, abs_of_nonneg hx_pos.le]
    rw [habs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x) (inv_nonneg.mpr hx_pos.le)
  have hinv : ‖x‖⁻¹ ≤ 4 / 3 := by
    rw [inv_le_iff_one_le_mul₀ hx_pos]; linarith only [hx]
  calc ‖chartUnitDir x - chartUnitDir y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ ≤ 2 * (‖x‖⁻¹ * ‖x - y‖) := by linarith only [h1, h2]
    _ ≤ (8 / 3) * ‖x - y‖ := by nlinarith only [hinv, norm_nonneg (x - y)]

public theorem abs_verticalCoord_le_norm (x : Euclid3) : |verticalCoord x| ≤ ‖x‖ := by
  simpa [verticalCoord_apply_of_pos (by norm_num : 0 < 3)] using PiLp.norm_apply_le x (2 : Fin 3)

public theorem norm_sq_split3 (x : Euclid3) :
    ‖x‖ ^ 2 = ‖tangentialCoord x‖ ^ 2 + verticalCoord x ^ 2 := by
  have h := norm_sq_euclideanSplitJoin (by norm_num : 0 < 3) (tangentialCoord x) (verticalCoord x)
  rwa [euclideanSplitJoin_tangentialCoord_verticalCoord] at h

/-- Radial function of the tall ellipsoid `‖w'‖² / a² + w₃² / b² < 1`. -/
public def ellipRad (a b : ℝ) (w : Euclid3) : ℝ :=
  ‖w‖ / Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2)

public theorem ellipRad_quad_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : Euclid3) :
    ‖w‖ ^ 2 / b ^ 2 ≤ ‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2 ∧
    ‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2 ≤ ‖w‖ ^ 2 / a ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  have ha2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
  rw [norm_sq_split3 w, add_div, add_div]
  refine ⟨add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ha2) le_rfl,
    add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ha2)⟩

public theorem ellipRad_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {w : Euclid3} (hw : w ≠ 0) :
    a ≤ ellipRad a b w ∧ ellipRad a b w ≤ b := by
  have hb : 0 < b := ha.trans_le hab
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨hlo, hhi⟩ := ellipRad_quad_bounds ha hab w
  have hsq_lo :
      ‖w‖ / b ≤ Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hwn.le hb.le), div_pow]
    exact Real.sqrt_le_sqrt hlo
  have hsq_hi :
      Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) ≤ ‖w‖ / a := by
    rw [← Real.sqrt_sq (div_nonneg hwn.le ha.le), div_pow]
    exact Real.sqrt_le_sqrt hhi
  have hsq_pos : 0 < Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) :=
    lt_of_lt_of_le (div_pos hwn hb) hsq_lo
  constructor
  · dsimp only [ellipRad]
    rw [le_div_iff₀ hsq_pos]
    calc a * Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2)
        ≤ a * (‖w‖ / a) := mul_le_mul_of_nonneg_left hsq_hi ha.le
      _ = ‖w‖ := mul_div_cancel₀ _ ha.ne'
  · dsimp only [ellipRad]
    rw [div_le_iff₀ hsq_pos]
    calc ‖w‖ = b * (‖w‖ / b) := (mul_div_cancel₀ _ hb.ne').symm
      _ ≤ b * Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_lo hb.le

public theorem ellipRad_tangential_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {w : Euclid3}
    (hw : ‖w‖ = 1) : ellipRad a b w * ‖tangentialCoord w‖ ≤ a := by
  have hb : 0 < b := ha.trans_le hab
  have hwn : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw; norm_num at hw
  have hq_pos : 0 < Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) := by
    obtain ⟨hlo, _⟩ := ellipRad_quad_bounds ha hab w
    rw [hw, one_pow] at hlo
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hlo)
  have h1 : ‖tangentialCoord w‖ / a ≤
      Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) ha.le), div_pow]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  dsimp only [ellipRad]
  rw [hw, one_div, inv_mul_le_iff₀ hq_pos]
  calc ‖tangentialCoord w‖ = a * (‖tangentialCoord w‖ / a) := (mul_div_cancel₀ _ ha.ne').symm
    _ ≤ a * Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) :=
        mul_le_mul_of_nonneg_left h1 ha.le
    _ = Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) * a :=
        mul_comm _ _

public theorem ellipRad_lipschitz_sphere {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {θ₁ θ₂ : Euclid3} (h₁ : ‖θ₁‖ = 1) (h₂ : ‖θ₂‖ = 1) :
    |ellipRad a b θ₁ - ellipRad a b θ₂| ≤ (2 * b ^ 3 / a ^ 2) * ‖θ₁ - θ₂‖ := by
  have hb : 0 < b := ha.trans_le hab
  let q : Euclid3 → ℝ := fun w ↦ ‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2
  have hq_lo : ∀ w : Euclid3, ‖w‖ = 1 → 1 / b ≤ Real.sqrt (q w) := fun w hw ↦ by
    obtain ⟨hlo, _⟩ := ellipRad_quad_bounds ha hab w
    rw [hw, one_pow] at hlo
    rw [← Real.sqrt_sq (div_nonneg zero_le_one hb.le), div_pow, one_pow]
    exact Real.sqrt_le_sqrt hlo
  have hs1 : 1 / b ≤ Real.sqrt (q θ₁) := hq_lo θ₁ h₁
  have hs2 : 1 / b ≤ Real.sqrt (q θ₂) := hq_lo θ₂ h₂
  have hs1_pos : 0 < Real.sqrt (q θ₁) := lt_of_lt_of_le (by positivity) hs1
  have hs2_pos : 0 < Real.sqrt (q θ₂) := lt_of_lt_of_le (by positivity) hs2
  have hq_diff : |q θ₁ - q θ₂| ≤ (4 / a ^ 2) * ‖θ₁ - θ₂‖ := by
    have ht_diff : |‖tangentialCoord θ₁‖ ^ 2 - ‖tangentialCoord θ₂‖ ^ 2| ≤ 2 * ‖θ₁ - θ₂‖ := by
      have hfac : ‖tangentialCoord θ₁‖ ^ 2 - ‖tangentialCoord θ₂‖ ^ 2 =
          (‖tangentialCoord θ₁‖ - ‖tangentialCoord θ₂‖) *
            (‖tangentialCoord θ₁‖ + ‖tangentialCoord θ₂‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have htsub : tangentialCoord θ₁ - tangentialCoord θ₂ = tangentialCoord (θ₁ - θ₂) := by
        ext i; simp
      have hle1 : |‖tangentialCoord θ₁‖ - ‖tangentialCoord θ₂‖| ≤ ‖θ₁ - θ₂‖ :=
        (abs_norm_sub_norm_le _ _).trans (by rw [htsub]; exact norm_tangentialCoord_le _)
      have hle2 : ‖tangentialCoord θ₁‖ + ‖tangentialCoord θ₂‖ ≤ 2 := by
        linarith only [norm_tangentialCoord_le θ₁, norm_tangentialCoord_le θ₂, h₁, h₂]
      nlinarith [norm_nonneg (θ₁ - θ₂), abs_nonneg (‖tangentialCoord θ₁‖ - ‖tangentialCoord θ₂‖)]
    have hv_diff : |verticalCoord θ₁ ^ 2 - verticalCoord θ₂ ^ 2| ≤ 2 * ‖θ₁ - θ₂‖ := by
      have hfac : verticalCoord θ₁ ^ 2 - verticalCoord θ₂ ^ 2 =
          (verticalCoord θ₁ - verticalCoord θ₂) * (verticalCoord θ₁ + verticalCoord θ₂) := by ring
      rw [hfac, abs_mul]
      have hv_sub : verticalCoord θ₁ - verticalCoord θ₂ = verticalCoord (θ₁ - θ₂) := by
        simp
      have hle1 : |verticalCoord θ₁ - verticalCoord θ₂| ≤ ‖θ₁ - θ₂‖ := by
        rw [hv_sub]; exact abs_verticalCoord_le_norm _
      have hle2 : |verticalCoord θ₁ + verticalCoord θ₂| ≤ 2 :=
        (abs_add_le _ _).trans (by
          linarith only [abs_verticalCoord_le_norm θ₁, abs_verticalCoord_le_norm θ₂, h₁, h₂])
      exact (mul_le_mul hle1 hle2 (abs_nonneg _) (norm_nonneg _)).trans (by linarith)
    have hsub : q θ₁ - q θ₂ =
        (‖tangentialCoord θ₁‖ ^ 2 - ‖tangentialCoord θ₂‖ ^ 2) / a ^ 2 +
          (verticalCoord θ₁ ^ 2 - verticalCoord θ₂ ^ 2) / b ^ 2 := by
      dsimp only [q]; ring
    have ha2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    calc |q θ₁ - q θ₂|
        ≤ |(‖tangentialCoord θ₁‖ ^ 2 - ‖tangentialCoord θ₂‖ ^ 2) / a ^ 2| +
            |(verticalCoord θ₁ ^ 2 - verticalCoord θ₂ ^ 2) / b ^ 2| := by
          rw [hsub]; exact abs_add_le _ _
      _ = |‖tangentialCoord θ₁‖ ^ 2 - ‖tangentialCoord θ₂‖ ^ 2| / a ^ 2 +
            |verticalCoord θ₁ ^ 2 - verticalCoord θ₂ ^ 2| / b ^ 2 := by
          rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < a ^ 2),
            abs_of_pos (by positivity : 0 < b ^ 2)]
      _ ≤ (2 * ‖θ₁ - θ₂‖) / a ^ 2 + (2 * ‖θ₁ - θ₂‖) / a ^ 2 := by
          refine add_le_add (div_le_div_of_nonneg_right ht_diff (by positivity)) ?_
          exact (div_le_div_of_nonneg_right hv_diff (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) ha2)
      _ = (4 / a ^ 2) * ‖θ₁ - θ₂‖ := by ring
  have hrec : ellipRad a b θ₁ - ellipRad a b θ₂ =
      (q θ₂ - q θ₁) / (Real.sqrt (q θ₁) * Real.sqrt (q θ₂) *
        (Real.sqrt (q θ₁) + Real.sqrt (q θ₂))) := by
    have he1 : ellipRad a b θ₁ = 1 / Real.sqrt (q θ₁) := by dsimp only [ellipRad, q]; rw [h₁]
    have he2 : ellipRad a b θ₂ = 1 / Real.sqrt (q θ₂) := by dsimp only [ellipRad, q]; rw [h₂]
    rw [he1, he2]
    have hq1_nn : 0 ≤ q θ₁ := by dsimp only [q]; positivity
    have hq2_nn : 0 ≤ q θ₂ := by dsimp only [q]; positivity
    have hsum_pos : 0 < Real.sqrt (q θ₁) + Real.sqrt (q θ₂) := by positivity
    field_simp [hs1_pos.ne', hs2_pos.ne', hsum_pos.ne']
    nlinarith [Real.sq_sqrt hq1_nn, Real.sq_sqrt hq2_nn]
  have hden_ge : 2 / b ^ 3 ≤
      Real.sqrt (q θ₁) * Real.sqrt (q θ₂) * (Real.sqrt (q θ₁) + Real.sqrt (q θ₂)) := by
    have hprod : 1 / b ^ 2 ≤ Real.sqrt (q θ₁) * Real.sqrt (q θ₂) := by
      calc 1 / b ^ 2 = (1 / b) * (1 / b) := by ring
        _ ≤ Real.sqrt (q θ₁) * Real.sqrt (q θ₂) := mul_le_mul hs1 hs2 (by positivity) hs1_pos.le
    have hsum : 2 / b ≤ Real.sqrt (q θ₁) + Real.sqrt (q θ₂) := by
      have : 2 / b = 1 / b + 1 / b := by ring
      linarith only [this, hs1, hs2]
    calc 2 / b ^ 3 = (1 / b ^ 2) * (2 / b) := by ring
      _ ≤ Real.sqrt (q θ₁) * Real.sqrt (q θ₂) * (Real.sqrt (q θ₁) + Real.sqrt (q θ₂)) :=
          mul_le_mul hprod hsum (by positivity) (mul_pos hs1_pos hs2_pos).le
  have hden_pos : 0 < Real.sqrt (q θ₁) * Real.sqrt (q θ₂) *
      (Real.sqrt (q θ₁) + Real.sqrt (q θ₂)) := by positivity
  rw [hrec, abs_div, abs_of_pos hden_pos, abs_sub_comm]
  calc |q θ₁ - q θ₂| /
        (Real.sqrt (q θ₁) * Real.sqrt (q θ₂) * (Real.sqrt (q θ₁) + Real.sqrt (q θ₂)))
      ≤ ((4 / a ^ 2) * ‖θ₁ - θ₂‖) / (2 / b ^ 3) :=
        div_le_div₀ (by positivity) hq_diff (by positivity) hden_ge
    _ = (2 * b ^ 3 / a ^ 2) * ‖θ₁ - θ₂‖ := by field_simp [ha.ne', hb.ne']; ring

/-- Ray-to-intersection distance of `E_R ∩ {y₃ ≥ ψ(y')}` seen from `p_c = (0, h)`. -/
public def chartStarSet (a b h : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ)
    (θ : Euclid3) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ t ≤ R * ellipRad a b θ ∧ ψ (t • tangentialCoord θ) ≤ h + t * verticalCoord θ}

/-- Radial distance from `p_c = (0, h)` to the boundary of `E_R ∩ {y₃ ≥ ψ(y')}`
along direction `θ`. -/
public def chartStarRad (a b h : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ)
    (θ : Euclid3) : ℝ :=
  sSup (chartStarSet a b h ψ R θ)

public theorem chartStarSet_closed_bdd {a b h : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M R : ℝ}
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖) (θ : Euclid3) :
    IsClosed (chartStarSet a b h ψ R θ) ∧ BddAbove (chartStarSet a b h ψ R θ) := by
  have hψ_c : Continuous ψ := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (max M 0 + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hψ_lip y x
    rw [dist_eq_norm] at hy
    calc |ψ y - ψ x| ≤ M * ‖y - x‖ := h1
      _ ≤ (max M 0 + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [le_max_left M 0]) (norm_nonneg _)
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) :=
          mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ⟨R * ellipRad a b θ, fun _ ht ↦ ht.2.1⟩⟩
  have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
  have h2 : IsClosed {t : ℝ | t ≤ R * ellipRad a b θ} := isClosed_le continuous_id continuous_const
  have h3 : IsClosed {t : ℝ | ψ (t • tangentialCoord θ) ≤ h + t * verticalCoord θ} :=
    isClosed_le (hψ_c.comp (continuous_id.smul continuous_const))
      (continuous_const.add (continuous_id.mul continuous_const))
  exact h1.inter (h2.inter h3)

public theorem chartStarRad_mem_and_bounds {a b h M R : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) (hh : h = (4 * M + 6) * a) (hR_lo : 3 / 4 ≤ R) (hR_hi : R ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ0 : ψ 0 = 0)
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖) {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    chartStarRad a b h ψ R θ ∈ chartStarSet a b h ψ R θ ∧
    (3 / 4) * a ≤ chartStarRad a b h ψ R θ ∧
    chartStarRad a b h ψ R θ ≤ R * ellipRad a b θ ∧
    chartStarRad a b h ψ R θ ≤ b := by
  have hθ0 : θ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hθ; norm_num at hθ
  obtain ⟨hE_lo, hE_hi⟩ := ellipRad_bounds ha hab hθ0
  obtain ⟨hcl, hbdd⟩ := chartStarSet_closed_bdd (a := a) (b := b) (h := h) (R := R) hψ_lip θ
  have h34_mem : (3 / 4) * a ∈ chartStarSet a b h ψ R θ := by
    refine ⟨by positivity, ?_, ?_⟩
    · exact mul_le_mul hR_lo hE_lo ha.le (by linarith only [hR_lo])
    · have hψ_le : ψ (((3 / 4) * a) • tangentialCoord θ) ≤ M * ((3 / 4) * a) := by
        have h1 := hψ_lip (((3 / 4) * a) • tangentialCoord θ) 0
        rw [hψ0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
        have h2 : |ψ (((3 / 4) * a) • tangentialCoord θ)| ≤ M * ((3 / 4) * a) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity)
              ((norm_tangentialCoord_le θ).trans_eq hθ)) hM)
        exact (le_abs_self _).trans h2
      have hv_ge : -(1 : ℝ) ≤ verticalCoord θ := by
        have h1 := abs_verticalCoord_le_norm θ
        rw [hθ] at h1
        exact (abs_le.mp h1).1
      have hmul : -((3 / 4) * a) ≤ ((3 / 4) * a) * verticalCoord θ := by nlinarith only [ha, hv_ge]
      nlinarith only [hh, ha, hM, hψ_le, hmul]
  have hne : (chartStarSet a b h ψ R θ).Nonempty := ⟨(3 / 4) * a, h34_mem⟩
  have hmem : chartStarRad a b h ψ R θ ∈ chartStarSet a b h ψ R θ :=
    hcl.csSup_mem hne hbdd
  have hge : (3 / 4) * a ≤ chartStarRad a b h ψ R θ := le_csSup hbdd h34_mem
  have hle_b : chartStarRad a b h ψ R θ ≤ b :=
    hmem.2.1.trans (by nlinarith only [hR_hi, hE_lo, hE_hi, ha, hab])
  exact ⟨hmem, hge, hmem.2.1, hle_b⟩

public theorem chartStarRad_strict_inside {a b h M R : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) (hh : h = (4 * M + 6) * a) (hR_lo : 3 / 4 ≤ R) (hR_hi : R ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ0 : ψ 0 = 0)
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖) {θ : Euclid3} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < chartStarRad a b h ψ R θ) :
    t < R * ellipRad a b θ ∧ ψ (t • tangentialCoord θ) < h + t * verticalCoord θ := by
  obtain ⟨hmem, hge, hleE, _⟩ := chartStarRad_mem_and_bounds ha hab hM hh hR_lo hR_hi hψ0 hψ_lip hθ
  have hT_pos : 0 < chartStarRad a b h ψ R θ := lt_of_lt_of_le (by positivity) hge
  set T : ℝ := chartStarRad a b h ψ R θ
  set lam : ℝ := t / T
  have hlam0 : 0 ≤ lam := div_nonneg ht0 hT_pos.le
  have hlam1 : lam < 1 := (div_lt_one hT_pos).mpr ht_lt
  have ht_eq : t = lam * T := (div_mul_cancel₀ t hT_pos.ne').symm
  have hT_tang : T * ‖tangentialCoord θ‖ ≤ a := by
    calc T * ‖tangentialCoord θ‖
        ≤ (R * ellipRad a b θ) * ‖tangentialCoord θ‖ :=
          mul_le_mul_of_nonneg_right hleE (norm_nonneg _)
      _ = R * (ellipRad a b θ * ‖tangentialCoord θ‖) := by ring
      _ ≤ 1 * a := mul_le_mul hR_hi (ellipRad_tangential_le ha hab hθ)
          (mul_nonneg (ha.le.trans (ellipRad_bounds ha hab
            (fun h0 ↦ by rw [h0, norm_zero] at hθ; norm_num at hθ)).1) (norm_nonneg _))
          zero_le_one
      _ = a := one_mul a
  have hψT_abs : |ψ (T • tangentialCoord θ)| ≤ M * a := by
    have h1 := hψ_lip (T • tangentialCoord θ) 0
    rw [hψ0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hT_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hT_tang hM)
  have hψ_diff : |ψ (T • tangentialCoord θ) - ψ (t • tangentialCoord θ)| ≤ (1 - lam) * (M * a) := by
    have hsub : T • tangentialCoord θ - t • tangentialCoord θ =
        ((1 - lam) * T) • tangentialCoord θ := by
      rw [← sub_smul, ht_eq]; congr 1; ring
    have h1 := hψ_lip (T • tangentialCoord θ) (t • tangentialCoord θ)
    rw [hsub, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by linarith only [hlam1]) hT_pos.le)] at h1
    calc |ψ (T • tangentialCoord θ) - ψ (t • tangentialCoord θ)|
        ≤ M * ((1 - lam) * T * ‖tangentialCoord θ‖) := h1
      _ = (1 - lam) * (M * (T * ‖tangentialCoord θ‖)) := by ring
      _ ≤ (1 - lam) * (M * a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_tang hM)
            (by linarith only [hlam1])
  have hmargin : 0 < (1 - lam) * (h - 2 * M * a) := by
    have hh2 : 0 < h - 2 * M * a := by nlinarith only [hh, ha, hM]
    exact mul_pos (by linarith only [hlam1]) hh2
  have hT_ineq : 0 ≤ h + T * verticalCoord θ - ψ (T • tangentialCoord θ) := by
    linarith only [hmem.2.2]
  have hψT_le : ψ (T • tangentialCoord θ) ≤ M * a := (le_abs_self _).trans hψT_abs
  have hdiff_le : ψ (t • tangentialCoord θ) - ψ (T • tangentialCoord θ) ≤ (1 - lam) * (M * a) := by
    have h := (abs_le.mp hψ_diff).1; linarith only [h]
  refine ⟨ht_lt.trans_le hleE, ?_⟩
  have hcomb : h + t * verticalCoord θ - ψ (t • tangentialCoord θ) =
      (1 - lam) * h + lam * (h + T * verticalCoord θ - ψ (T • tangentialCoord θ)) -
        (1 - lam) * ψ (T • tangentialCoord θ) -
        (ψ (t • tangentialCoord θ) - ψ (T • tangentialCoord θ)) := by
    rw [ht_eq]; ring
  nlinarith only [hcomb, hmargin, hlam0, hlam1, hT_ineq, hψT_le, hdiff_le]

public theorem chartStarRad_eq_of_lt {a b h M R : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖) {θ : Euclid3}
    (hlt : chartStarRad a b h ψ R θ < R * ellipRad a b θ)
    (hmem : chartStarRad a b h ψ R θ ∈ chartStarSet a b h ψ R θ) :
    h + chartStarRad a b h ψ R θ * verticalCoord θ =
      ψ (chartStarRad a b h ψ R θ • tangentialCoord θ) := by
  have hψ_c : Continuous ψ := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (max M 0 + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hy
    calc |ψ y - ψ x| ≤ M * ‖y - x‖ := hψ_lip y x
      _ ≤ (max M 0 + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [le_max_left M 0]) (norm_nonneg _)
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  by_contra hne
  have hstrict : ψ (chartStarRad a b h ψ R θ • tangentialCoord θ) <
      h + chartStarRad a b h ψ R θ * verticalCoord θ :=
    lt_of_le_of_ne hmem.2.2 (Ne.symm hne)
  have hcont : Continuous (fun t : ℝ ↦ h + t * verticalCoord θ - ψ (t • tangentialCoord θ)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).sub
      (hψ_c.comp (continuous_id.smul continuous_const))
  have hopen : IsOpen {t : ℝ | 0 < h + t * verticalCoord θ - ψ (t • tangentialCoord θ)} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp hopen (chartStarRad a b h ψ R θ) (sub_pos.mpr hstrict)
  set t' : ℝ := chartStarRad a b h ψ R θ +
    min (δ / 2) ((R * ellipRad a b θ - chartStarRad a b h ψ R θ) / 2)
  have ht'_gt : chartStarRad a b h ψ R θ < t' := by
    have : 0 < min (δ / 2) ((R * ellipRad a b θ - chartStarRad a b h ψ R θ) / 2) :=
      lt_min (by linarith) (by linarith)
    linarith
  have ht'_mem : t' ∈ chartStarSet a b h ψ R θ := by
    refine ⟨by linarith only [hmem.1, ht'_gt], ?_, ?_⟩
    · have := min_le_right (δ / 2) ((R * ellipRad a b θ - chartStarRad a b h ψ R θ) / 2)
      linarith
    · have hdist : dist t' (chartStarRad a b h ψ R θ) < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left (δ / 2) ((R * ellipRad a b θ - chartStarRad a b h ψ R θ) / 2)
        linarith
      have hpos := hball hdist
      dsimp only [mem_ofPred_eq] at hpos
      linarith
  have hle := le_csSup
    (chartStarSet_closed_bdd (a := a) (b := b) (h := h) (R := R) hψ_lip θ).2 ht'_mem
  change t' ≤ chartStarRad a b h ψ R θ at hle
  linarith only [ht'_gt, hle]

public theorem chartStarRad_lipschitz_sphere {a b h M R : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) (hh : h = (4 * M + 6) * a) (hR_lo : 3 / 4 ≤ R) (hR_hi : R ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ0 : ψ 0 = 0)
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖)
    {θ₁ θ₂ : Euclid3} (h₁ : ‖θ₁‖ = 1) (h₂ : ‖θ₂‖ = 1) :
    |chartStarRad a b h ψ R θ₁ - chartStarRad a b h ψ R θ₂| ≤
      max (2 * b ^ 3 / a ^ 2) (3 * (M + 1) * b) * ‖θ₁ - θ₂‖ := by
  have hstep : ∀ {u₁ u₂ : Euclid3}, ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      chartStarRad a b h ψ R u₁ ≤ chartStarRad a b h ψ R u₂ →
      chartStarRad a b h ψ R u₂ - chartStarRad a b h ψ R u₁ ≤
        max (2 * b ^ 3 / a ^ 2) (3 * (M + 1) * b) * ‖u₁ - u₂‖ := by
    intro u₁ u₂ hu₁ hu₂ hle
    set t₁ : ℝ := chartStarRad a b h ψ R u₁
    set t₂ : ℝ := chartStarRad a b h ψ R u₂
    obtain ⟨hm₁, hg₁, he₁, hb₁⟩ :=
      chartStarRad_mem_and_bounds ha hab hM hh hR_lo hR_hi hψ0 hψ_lip hu₁
    obtain ⟨hm₂, _, he₂, hb₂⟩ := chartStarRad_mem_and_bounds ha hab hM hh hR_lo hR_hi hψ0 hψ_lip hu₂
    by_cases hhit : t₁ = R * ellipRad a b u₁
    · have hE := ellipRad_lipschitz_sphere ha hab hu₁ hu₂
      have hdiff : t₂ - t₁ ≤ R * (ellipRad a b u₂ - ellipRad a b u₁) := by
        linarith only [he₂, hhit]
      have hR_le : R * (ellipRad a b u₂ - ellipRad a b u₁) ≤
          (2 * b ^ 3 / a ^ 2) * ‖u₁ - u₂‖ := by
        have h1 : ellipRad a b u₂ - ellipRad a b u₁ ≤ |ellipRad a b u₁ - ellipRad a b u₂| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : ellipRad a b u₂ - ellipRad a b u₁ ≤ (2 * b ^ 3 / a ^ 2) * ‖u₁ - u₂‖ :=
          h1.trans hE
        have hnn : 0 ≤ (2 * b ^ 3 / a ^ 2) * ‖u₁ - u₂‖ := by
          have hb : 0 < b := ha.trans_le hab; positivity
        nlinarith only [hR_lo, hR_hi, h2, hnn, hdiff, hle]
      exact hdiff.trans (hR_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    · have hlt : t₁ < R * ellipRad a b u₁ := lt_of_le_of_ne he₁ hhit
      have heq₁ : h + t₁ * verticalCoord u₁ = ψ (t₁ • tangentialCoord u₁) :=
        chartStarRad_eq_of_lt hψ_lip hlt hm₁
      have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by positivity) hg₁
      have ht₁_tang : t₁ * ‖tangentialCoord u₁‖ ≤ a := by
        calc t₁ * ‖tangentialCoord u₁‖
            ≤ (R * ellipRad a b u₁) * ‖tangentialCoord u₁‖ :=
              mul_le_mul_of_nonneg_right he₁ (norm_nonneg _)
          _ = R * (ellipRad a b u₁ * ‖tangentialCoord u₁‖) := by ring
          _ ≤ 1 * a := mul_le_mul hR_hi (ellipRad_tangential_le ha hab hu₁)
              (mul_nonneg (ha.le.trans (ellipRad_bounds ha hab
                (fun h0 ↦ by rw [h0, norm_zero] at hu₁; norm_num at hu₁)).1) (norm_nonneg _))
              zero_le_one
          _ = a := one_mul a
      have hψ₁_le : ψ (t₁ • tangentialCoord u₁) ≤ M * a := by
        have h1 := hψ_lip (t₁ • tangentialCoord u₁) 0
        rw [hψ0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht₁_pos.le] at h1
        exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left ht₁_tang hM))
      have hcone : (3 * M + 6) * ‖tangentialCoord u₁‖ ≤ -verticalCoord u₁ := by
        have h1 : (3 * M + 6) * a ≤ t₁ * (-verticalCoord u₁) := by
          nlinarith only [heq₁, hψ₁_le, hh, ha, hM]
        have h2 : (3 * M + 6) * (t₁ * ‖tangentialCoord u₁‖) ≤ t₁ * (-verticalCoord u₁) :=
          (mul_le_mul_of_nonneg_left ht₁_tang (by linarith only [hM])).trans h1
        nlinarith only [h2, ht₁_pos]
      have hv_neg : -verticalCoord u₁ ≥ 1 / 2 := by
        have h1 : 6 * ‖tangentialCoord u₁‖ ≤ -verticalCoord u₁ := by
          nlinarith only [hcone, hM, norm_nonneg (tangentialCoord u₁)]
        have hsq := norm_sq_split3 u₁
        rw [hu₁, one_pow] at hsq
        nlinarith only [h1, hsq, norm_nonneg (tangentialCoord u₁)]
      have hslope : verticalCoord u₁ + M * ‖tangentialCoord u₁‖ ≤ -(1 / 3) := by
        nlinarith only [hcone, hv_neg, hM, norm_nonneg (tangentialCoord u₁)]
      have hv_diff : verticalCoord u₂ - verticalCoord u₁ ≤ ‖u₁ - u₂‖ := by
        have hsub : verticalCoord u₂ - verticalCoord u₁ = -verticalCoord (u₁ - u₂) := by
          simp
        rw [hsub]
        exact (neg_le_abs _).trans (abs_verticalCoord_le_norm _)
      have hψ_diff : ψ (t₁ • tangentialCoord u₁) - ψ (t₂ • tangentialCoord u₂) ≤
          M * ((t₂ - t₁) * ‖tangentialCoord u₁‖ + t₂ * ‖u₁ - u₂‖) := by
        have h1 :=
          (le_abs_self _).trans (hψ_lip (t₁ • tangentialCoord u₁) (t₂ • tangentialCoord u₂))
        have hvec : t₁ • tangentialCoord u₁ - t₂ • tangentialCoord u₂ =
            (t₁ - t₂) • tangentialCoord u₁ + t₂ • tangentialCoord (u₁ - u₂) := by
          have hts : tangentialCoord u₁ - tangentialCoord u₂ = tangentialCoord (u₁ - u₂) := by
            ext i; simp
          rw [← hts, sub_smul, smul_sub]; abel
        have hnorm : ‖t₁ • tangentialCoord u₁ - t₂ • tangentialCoord u₂‖ ≤
            (t₂ - t₁) * ‖tangentialCoord u₁‖ + t₂ * ‖u₁ - u₂‖ := by
          rw [hvec]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hle]), neg_sub]
          · rw [norm_smul, Real.norm_of_nonneg hm₂.1]
            exact mul_le_mul_of_nonneg_left (norm_tangentialCoord_le _) hm₂.1
        exact h1.trans (mul_le_mul_of_nonneg_left hnorm hM)
      have hcomb : 0 ≤ (t₂ - t₁) * (verticalCoord u₁ + M * ‖tangentialCoord u₁‖) +
          (M + 1) * t₂ * ‖u₁ - u₂‖ := by
        have h0 : 0 ≤ (h + t₂ * verticalCoord u₂ - ψ (t₂ • tangentialCoord u₂)) -
            (h + t₁ * verticalCoord u₁ - ψ (t₁ • tangentialCoord u₁)) := by
          linarith only [heq₁, hm₂.2.2]
        nlinarith only [h0, hv_diff, hψ_diff, hm₂.1]
      have hdt : t₂ - t₁ ≤ 3 * (M + 1) * b * ‖u₁ - u₂‖ := by
        have h1 : (t₂ - t₁) * (verticalCoord u₁ + M * ‖tangentialCoord u₁‖) ≤
            (t₂ - t₁) * (-(1 / 3)) :=
          mul_le_mul_of_nonneg_left hslope (by linarith only [hle])
        have h2 : (M + 1) * t₂ * ‖u₁ - u₂‖ ≤ (M + 1) * b * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb₂ (by linarith only [hM])) (norm_nonneg _)
        linarith only [hcomb, h1, h2]
      exact hdt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rcases le_total (chartStarRad a b h ψ R θ₁) (chartStarRad a b h ψ R θ₂) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]
    exact hstep h₁ h₂ hle
  · rw [abs_of_nonneg (by linarith only [hle]), norm_sub_rev]
    exact hstep h₂ h₁ hle

/-! ### Part 3: Spherical 3D Bump Mollification -/

private def radialExt (g : Euclid3 → ℝ) (z : Euclid3) : ℝ :=
  min 1 (2 * ‖z‖) * g (chartUnitDir z)

private lemma continuous_radialExt {g : Euclid3 → ℝ} {L : ℝ}
    (hg_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → |g θ₁ - g θ₂| ≤ L * ‖θ₁ - θ₂‖)
    {B : ℝ} (hg_bdd : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |g θ| ≤ B) :
    Continuous (radialExt g) := by
  have hg_c_sphere : ContinuousOn (fun z : Euclid3 ↦ g (chartUnitDir z)) ({(0 : Euclid3)}ᶜ) := by
    intro z hz
    have hzu : ‖chartUnitDir z‖ = 1 := norm_chartUnitDir hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have huc : ContinuousAt chartUnitDir z :=
      (continuous_norm.continuousAt.inv₀ hzn.ne').smul continuous_id.continuousAt
    refine Metric.continuousAt_iff.mpr (fun ε hε ↦ ?_) |>.continuousWithinAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp huc (ε / (max L 0 + 1)) (by positivity)
    refine ⟨min δ (‖z‖ / 2), lt_min hδ (by positivity), fun w hw ↦ ?_⟩
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have h1 : ‖z‖ < ‖z‖ / 2 := by
        have := hw.trans_le (min_le_right _ _)
        rwa [h0, dist_zero_left] at this
      linarith [norm_pos_iff.mpr hz]
    have hwu : ‖chartUnitDir w‖ = 1 := norm_chartUnitDir hw0
    rw [Real.dist_eq]
    have hdu : ‖chartUnitDir w - chartUnitDir z‖ < ε / (max L 0 + 1) := by
      rw [← dist_eq_norm]; exact hball (hw.trans_le (min_le_left _ _))
    calc |g (chartUnitDir w) - g (chartUnitDir z)|
        ≤ L * ‖chartUnitDir w - chartUnitDir z‖ := hg_lip hwu hzu
      _ ≤ (max L 0 + 1) * ‖chartUnitDir w - chartUnitDir z‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [le_max_left L 0]) (norm_nonneg _)
      _ < (max L 0 + 1) * (ε / (max L 0 + 1)) := mul_lt_mul_of_pos_left hdu (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (2 * (max B 0 + 1)), by positivity,
      fun w hw ↦ ?_⟩
    rw [dist_zero_right] at hw
    rw [Real.dist_eq]
    have hrad0 : radialExt g 0 = 0 := by
      dsimp only [radialExt]; rw [norm_zero, mul_zero, min_eq_right zero_le_one, zero_mul]
    rw [hrad0, sub_zero]
    by_cases hw0 : w = 0
    · simp [hw0, radialExt, hε]
    · have h1 : |min 1 (2 * ‖w‖) * g (chartUnitDir w)| ≤ (2 * ‖w‖) * B := by
        rw [abs_mul, abs_of_nonneg (le_min zero_le_one (by positivity))]
        exact mul_le_mul (min_le_right _ _) (hg_bdd (norm_chartUnitDir hw0))
          (abs_nonneg _) (by positivity)
      have h2 : (2 * ‖w‖) * B ≤ 2 * (max B 0 + 1) * ‖w‖ := by
        nlinarith only [le_max_left B 0, norm_nonneg w]
      calc |radialExt g w| ≤ 2 * (max B 0 + 1) * ‖w‖ := h1.trans h2
        _ < 2 * (max B 0 + 1) * (ε / (2 * (max B 0 + 1))) :=
            mul_lt_mul_of_pos_left hw (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  · have h1 : ContinuousAt (fun w : Euclid3 ↦ min 1 (2 * ‖w‖)) z :=
      continuousAt_const.min (continuousAt_const.mul continuous_norm.continuousAt)
    have h2 : ContinuousAt (fun w : Euclid3 ↦ g (chartUnitDir w)) z :=
      (hg_c_sphere z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)
    exact h1.mul h2

/-- Smooth mollification of the homogeneous radial extension of a spherical function `g`. -/
public def mollifyRadial (φ : ContDiffBump (0 : Euclid3)) (g : Euclid3 → ℝ) (x : Euclid3) : ℝ :=
  (φ.normed volume ⋆[lsmul ℝ ℝ, volume] radialExt g) x

public theorem contDiff_mollifyRadial (φ : ContDiffBump (0 : Euclid3)) {g : Euclid3 → ℝ}
    {L B : ℝ}
    (hg_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → |g θ₁ - g θ₂| ≤ L * ‖θ₁ - θ₂‖)
    (hg_bdd : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |g θ| ≤ B) :
    ContDiff ℝ ∞ (mollifyRadial φ g) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
    (continuous_radialExt hg_lip hg_bdd).locallyIntegrable

public theorem mollifyRadial_dist_le (φ : ContDiffBump (0 : Euclid3)) (hφ : φ.rOut ≤ 1 / 8)
    {g : Euclid3 → ℝ} {L B : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → |g θ₁ - g θ₂| ≤ L * ‖θ₁ - θ₂‖)
    (hg_bdd : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |g θ| ≤ B)
    {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    |mollifyRadial φ g θ - g θ| ≤ 3 * L * φ.rOut := by
  have hcont := continuous_radialExt hg_lip hg_bdd
  have h1 := φ.dist_normed_convolution_le (μ := volume) hcont.aestronglyMeasurable
    (x₀ := θ) (ε := 3 * L * φ.rOut) fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have hyn : 3 / 4 ≤ ‖y‖ := by
        have htri : ‖θ‖ - ‖y - θ‖ ≤ ‖y‖ := by linarith only [norm_sub_norm_le θ y, norm_sub_rev θ y]
        linarith only [htri, hθ, hy, hφ]
      have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hyn; linarith
      have hmin_y : min 1 (2 * ‖y‖) = 1 := min_eq_left (by linarith only [hyn])
      have hmin_θ : min 1 (2 * ‖θ‖) = 1 := min_eq_left (by linarith only [hθ])
      rw [Real.dist_eq, radialExt, radialExt, hmin_y, hmin_θ, one_mul, one_mul,
        chartUnitDir_of_norm_one hθ]
      have hdu : ‖chartUnitDir y - θ‖ ≤ (8 / 3) * ‖y - θ‖ := by
        have h1 := norm_chartUnitDir_sub_le (x := y) (y := θ) hyn (by linarith only [hθ])
        rwa [chartUnitDir_of_norm_one hθ] at h1
      calc |g (chartUnitDir y) - g θ|
          ≤ L * ‖chartUnitDir y - θ‖ := hg_lip (norm_chartUnitDir hy0) hθ
        _ ≤ L * ((8 / 3) * ‖y - θ‖) := mul_le_mul_of_nonneg_left hdu hL
        _ ≤ 3 * L * φ.rOut := by nlinarith only [hL, hy, norm_nonneg (y - θ)]
  have hmin_θ : min 1 (2 * ‖θ‖) = 1 := min_eq_left (by linarith only [hθ])
  simpa [Real.dist_eq, mollifyRadial, radialExt, hmin_θ, chartUnitDir_of_norm_one hθ] using h1

public theorem norm_fderiv_mollifyRadial_le (φ : ContDiffBump (0 : Euclid3)) (hφ : φ.rOut ≤ 1 / 8)
    {g : Euclid3 → ℝ} {L B : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → |g θ₁ - g θ₂| ≤ L * ‖θ₁ - θ₂‖)
    (hg_bdd : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |g θ| ≤ B)
    {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    ‖fderiv ℝ (mollifyRadial φ g) θ‖ ≤ (8 / 3) * L := by
  have hcont := continuous_radialExt hg_lip hg_bdd
  have hcd := contDiff_mollifyRadial φ hg_lip hg_bdd
  have hconv : ConvolutionExists (φ.normed volume) (radialExt g) (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable hcont
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hdiff_v : ∀ {x y : Euclid3}, 7 / 8 ≤ ‖x‖ → 7 / 8 ≤ ‖y‖ →
      |mollifyRadial φ g x - mollifyRadial φ g y| ≤ (8 / 3) * L * ‖x - y‖ := by
    intro x y hx hy
    have hsub : mollifyRadial φ g x - mollifyRadial φ g y =
        ∫ t, φ.normed volume t * (radialExt g (x - t) - radialExt g (y - t)) := by
      dsimp only [mollifyRadial]
      rw [convolution_def, convolution_def,
        ← integral_sub (hconv x).integrable (hconv y).integrable]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [mul_sub]
    rw [hsub]
    calc |∫ t, φ.normed volume t * (radialExt g (x - t) - radialExt g (y - t))|
        ≤ ∫ t, φ.normed volume t * ((8 / 3) * L * ‖x - y‖) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
            (ae_of_all _ fun t ↦ ?_)
          rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
          by_cases ht : t ∈ ball (0 : Euclid3) φ.rOut
          · rw [mem_ball_zero_iff] at ht
            have hxt : 3 / 4 ≤ ‖x - t‖ := by
              have := norm_sub_norm_le x t; linarith only [this, hx, ht, hφ]
            have hyt : 3 / 4 ≤ ‖y - t‖ := by
              have := norm_sub_norm_le y t; linarith only [this, hy, ht, hφ]
            have hxt0 : x - t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxt; linarith
            have hyt0 : y - t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hyt; linarith
            have hmx : min 1 (2 * ‖x - t‖) = 1 := min_eq_left (by linarith only [hxt])
            have hmy : min 1 (2 * ‖y - t‖) = 1 := min_eq_left (by linarith only [hyt])
            have hrg : |radialExt g (x - t) - radialExt g (y - t)| ≤ (8 / 3) * L * ‖x - y‖ := by
              rw [radialExt, radialExt, hmx, hmy, one_mul, one_mul]
              have hdu := norm_chartUnitDir_sub_le hxt hyt
              rw [sub_sub_sub_cancel_right] at hdu
              exact (hg_lip (norm_chartUnitDir hxt0) (norm_chartUnitDir hyt0)).trans
                (by nlinarith only [hL, hdu])
            exact mul_le_mul_of_nonneg_left hrg (φ.nonneg_normed t)
          · have h0 : φ.normed volume t = 0 := by
              by_contra hne
              exact ht (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
            rw [h0, zero_mul, zero_mul]
      _ = (8 / 3) * L * ‖x - y‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  have hderiv : HasDerivAt (fun t : ℝ ↦ mollifyRadial φ g (θ + t • v))
      (fderiv ℝ (mollifyRadial φ g) θ v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add θ
    have hf : HasFDerivAt (mollifyRadial φ g)
        (fderiv ℝ (mollifyRadial φ g) θ) (θ + (0 : ℝ) • v) := by
      simpa using (hcd.differentiable (by simp) θ).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  have hslope := hderiv.tendsto_slope_zero_right
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ * (mollifyRadial φ g (θ + t • v) -
      mollifyRadial φ g θ)‖) (𝓝[>] 0) (𝓝 ‖fderiv ℝ (mollifyRadial φ g) θ v‖) := by
    simpa [slope_def_field, div_eq_inv_mul] using hslope.norm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ * (mollifyRadial φ g (θ + t • v) - mollifyRadial φ g θ)‖ ≤ (8 / 3) * L * ‖v‖ := by
    have hmem : Ioo (0 : ℝ) ((1 / 8) / (‖v‖ + 1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with t ⟨ht0, ht_hi⟩
    have htv_norm : ‖t • v‖ < 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖v‖ < ((1 / 8) / (‖v‖ + 1)) * (‖v‖ + 1) := by
            have h1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith only [ht0]
            exact h1.trans_lt (mul_lt_mul_of_pos_right ht_hi (by positivity))
        _ = 1 / 8 := div_mul_cancel₀ _ (by positivity)
    have hnorm_ge : 7 / 8 ≤ ‖θ + t • v‖ := by
      have h1 : ‖θ‖ - ‖t • v‖ ≤ ‖θ + t • v‖ := by
        simpa [sub_neg_eq_add] using norm_sub_norm_le θ (-(t • v))
      linarith only [h1, hθ, htv_norm]
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), Real.norm_eq_abs]
    have hd := hdiff_v (x := θ + t • v) (y := θ) hnorm_ge (by linarith only [hθ])
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hd
    calc t⁻¹ * |mollifyRadial φ g (θ + t • v) - mollifyRadial φ g θ|
        ≤ t⁻¹ * ((8 / 3) * L * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht0.le)
      _ = (8 / 3) * L * ‖v‖ := by field_simp [ht0.ne']
  exact le_of_tendsto hnorm_lim hev

public theorem mollifyRadial_congr_ball (φ : ContDiffBump (0 : Euclid3))
    {g₁ g₂ : Euclid3 → ℝ} {θ : Euclid3}
    (heq : ∀ y ∈ ball θ φ.rOut, g₁ (chartUnitDir y) = g₂ (chartUnitDir y)) :
    mollifyRadial φ g₁ θ = mollifyRadial φ g₂ θ := by
  dsimp only [mollifyRadial]
  rw [convolution_def, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ ball (0 : Euclid3) φ.rOut
  · have hy : θ - t ∈ ball θ φ.rOut := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_ball_zero_iff.mp ht
    simp only [lsmul_apply, smul_eq_mul, radialExt, heq (θ - t) hy]
  · have h0 : φ.normed volume t = 0 := by
      by_contra hne
      exact ht (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
    simp [h0]

@[simp]
public theorem mollifyRadial_const_mul (φ : ContDiffBump (0 : Euclid3)) (R : ℝ)
    (g : Euclid3 → ℝ) (x : Euclid3) :
    mollifyRadial φ (fun z ↦ R * g z) x = R * mollifyRadial φ g x := by
  dsimp only [mollifyRadial]
  rw [convolution_def, convolution_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [lsmul_apply, smul_eq_mul, radialExt]; ring

public theorem mollifyRadial_bounds (φ : ContDiffBump (0 : Euclid3)) (hφ : φ.rOut ≤ 1 / 8)
    {g : Euclid3 → ℝ} {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → |g θ₁ - g θ₂| ≤ L * ‖θ₁ - θ₂‖)
    (hg_lo : ∀ {θ : Euclid3}, ‖θ‖ = 1 → a ≤ g θ)
    (hg_hi : ∀ {θ : Euclid3}, ‖θ‖ = 1 → g θ ≤ b)
    {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    a ≤ mollifyRadial φ g θ ∧ mollifyRadial φ g θ ≤ b := by
  have hg_bdd : ∀ {u : Euclid3}, ‖u‖ = 1 → |g u| ≤ b := fun hu ↦
    abs_le.mpr ⟨by linarith only [ha, hg_lo hu, hab], hg_hi hu⟩
  have hcont := continuous_radialExt hg_lip hg_bdd
  have hconv : ConvolutionExists (φ.normed volume) (radialExt g) (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable hcont
  have hsupp_val : ∀ t ∈ ball (0 : Euclid3) φ.rOut,
      a ≤ radialExt g (θ - t) ∧ radialExt g (θ - t) ≤ b := fun t ht ↦ by
    rw [mem_ball_zero_iff] at ht
    have hyn : 3 / 4 ≤ ‖θ - t‖ := by
      have := norm_sub_norm_le θ t; linarith only [this, hθ, ht, hφ]
    have hy0 : θ - t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hyn; linarith
    have hmin : min 1 (2 * ‖θ - t‖) = 1 := min_eq_left (by linarith only [hyn])
    rw [radialExt, hmin, one_mul]
    exact ⟨hg_lo (norm_chartUnitDir hy0), hg_hi (norm_chartUnitDir hy0)⟩
  constructor
  · calc a = ∫ t, φ.normed volume t * a := by rw [integral_mul_const, φ.integral_normed, one_mul]
      _ ≤ ∫ t, φ.normed volume t * radialExt g (θ - t) := by
          refine integral_mono (φ.integrable_normed.mul_const a) (hconv θ).integrable fun t ↦ ?_
          by_cases ht : t ∈ ball (0 : Euclid3) φ.rOut
          · exact mul_le_mul_of_nonneg_left (hsupp_val t ht).1 (φ.nonneg_normed t)
          · have h0 : φ.normed volume t = 0 := by
              by_contra hne
              exact ht (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
            rw [h0, zero_mul, zero_mul]
      _ = mollifyRadial φ g θ := by rfl
  · calc mollifyRadial φ g θ
        = ∫ t, φ.normed volume t * radialExt g (θ - t) := by rfl
      _ ≤ ∫ t, φ.normed volume t * b := by
          refine integral_mono (hconv θ).integrable (φ.integrable_normed.mul_const b) fun t ↦ ?_
          by_cases ht : t ∈ ball (0 : Euclid3) φ.rOut
          · exact mul_le_mul_of_nonneg_left (hsupp_val t ht).2 (φ.nonneg_normed t)
          · have h0 : φ.normed volume t = 0 := by
              by_contra hne
              exact ht (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
            rw [h0, zero_mul, zero_mul]
      _ = b := by rw [integral_mul_const, φ.integral_normed, one_mul]


public theorem ellipRad_unitDir {a b : ℝ} {w : Euclid3} (hw : w ≠ 0) :
    ellipRad a b (chartUnitDir w) =
      ‖w‖ / Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) := by
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  dsimp only [ellipRad]; rw [chartUnitDir_def]
  have h1 : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn_pos.le), inv_mul_cancel₀ hwn_pos.ne']
  have h2 : tangentialCoord (‖w‖⁻¹ • w) = ‖w‖⁻¹ • tangentialCoord w := by ext i; simp
  have h3 : verticalCoord (‖w‖⁻¹ • w) = ‖w‖⁻¹ * verticalCoord w := by
    simp
  rw [h1, h2, h3, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn_pos.le),
    mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hwn_pos.le)]
  field_simp [hwn_pos.ne']

@[simp]
public theorem mem_chartStarSet_iff {a b h : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    {θ : Euclid3} {t : ℝ} :
    t ∈ chartStarSet a b h ψ R θ ↔
      0 ≤ t ∧ t ≤ R * ellipRad a b θ ∧ ψ (t • tangentialCoord θ) ≤ h + t * verticalCoord θ :=
  by rfl

public theorem chartUnitDir_smul {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    chartUnitDir (t • x) = chartUnitDir x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [chartUnitDir_def, chartUnitDir_def, norm_smul, Real.norm_of_nonneg ht.le, mul_inv,
    smul_smul, mul_comm t⁻¹ ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

public theorem contDiffOn_chartUnitDir : ContDiffOn ℝ ∞ chartUnitDir ({(0 : Euclid3)}ᶜ) := by
  have hnorm : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦ ‖x‖) ({(0 : Euclid3)}ᶜ) :=
    fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  exact (hnorm.inv fun x hx ↦ norm_ne_zero_iff.mpr hx).smul contDiffOn_id

/-- Tangent-plane orthogonal projection `v ↦ v - ⟪θ, v⟫ • θ` at a unit vector `θ`. -/
public def chartTangentProj (θ : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  ContinuousLinearMap.id ℝ Euclid3 - (innerSL ℝ θ).smulRight θ

public theorem chartTangentProj_apply (θ v : Euclid3) :
    chartTangentProj θ v = v - ⟪θ, v⟫_ℝ • θ := by rfl

public theorem norm_chartTangentProj_le {θ : Euclid3} (hθ : ‖θ‖ = 1) (v : Euclid3) :
    ‖chartTangentProj θ v‖ ≤ ‖v‖ := by
  rw [chartTangentProj_apply]
  have hsq : ‖v - ⟪θ, v⟫_ℝ • θ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs,
      inner_smul_right, real_inner_comm v θ]
    nlinarith [sq_nonneg ⟪θ, v⟫_ℝ]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) hsq

public theorem hasFDerivAt_chartUnitDir_of_norm_one {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    HasFDerivAt chartUnitDir (chartTangentProj θ) θ := by
  have hnorm : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖) (innerSL ℝ θ) θ := by
    have hcomp := (Real.hasDerivAt_sqrt (by rw [hθ]; norm_num : ‖θ‖ ^ 2 ≠ 0)).comp_hasFDerivAt θ
      (hasStrictFDerivAt_norm_sq θ).hasFDerivAt
    have heq : (Real.sqrt ∘ fun y : Euclid3 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    have hderiv : (1 / (2 * Real.sqrt (‖θ‖ ^ 2))) • (2 • innerSL ℝ θ) = innerSL ℝ θ := by
      ext v
      simp only [hθ, one_pow, Real.sqrt_one, smul_apply, innerSL_apply_apply,
        nsmul_eq_mul, smul_eq_mul]
      ring
    rw [heq, hderiv] at hcomp
    exact hcomp
  have hinv : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖⁻¹) (-(innerSL ℝ θ)) θ := by
    have h1 := (hasDerivAt_inv (by rw [hθ]; exact one_ne_zero : ‖θ‖ ≠ 0)).comp_hasFDerivAt θ hnorm
    have hderiv : (-(‖θ‖ ^ 2)⁻¹) • innerSL ℝ θ = -(innerSL ℝ θ) := by
      ext v
      simp only [hθ, one_pow, inv_one, smul_apply, neg_apply, smul_eq_mul, neg_one_mul]
    rw [hderiv] at h1
    exact h1
  have hsmul := hinv.smul (hasFDerivAt_id θ)
  dsimp only [id_eq] at hsmul
  have hderiv : ‖θ‖⁻¹ • ContinuousLinearMap.id ℝ Euclid3 +
      (-(innerSL ℝ θ)).smulRight θ = chartTangentProj θ := by
    ext v
    simp only [chartTangentProj_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, hθ, inv_one, one_smul, neg_smul, sub_eq_add_neg]
  rw [hderiv] at hsmul
  exact hsmul

public theorem le_chartStarRad {a b h : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    {θ : Euclid3} {t : ℝ} (hbdd : BddAbove (chartStarSet a b h ψ R θ))
    (ht : t ∈ chartStarSet a b h ψ R θ) : t ≤ chartStarRad a b h ψ R θ :=
  le_csSup hbdd ht


end MeasureTheory
