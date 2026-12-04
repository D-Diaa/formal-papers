module

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Analysis.PDE.PlanarDiskRegularity
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Planar Disk Pohozaev Identities and Harmonic Cauchy-Data Continuation

Classical `C²` Bernoulli-type and weak `C¹(B̄) ∩ W^{2,2}(B)` Pohozaev identities, boundary flux
identities, and harmonic Cauchy-data unique continuation across a circle in
`EuclideanSpace ℝ (Fin 2)`:

1. Classical `C²` ball Pohozaev identity with Bernoulli function
   (`ball_pohozaev_identity_bernoulli`).
2. Boundary flux and weak disk Pohozaev identities (`disk_flux_identity_of_isWeakPoissonDisk`,
   `disk_flux_identity_polar_of_isWeakPoissonDisk`, `disk_pohozaev_identity_weak`,
   `disk_pohozaev_identity_weak_polar`).
3. Harmonic Cauchy-data unique continuation across a circle
   (`harmonic_eq_log_of_constant_cauchy_data_on_sphere`).
-/

@[expose] public section

noncomputable section

namespace PlanarPDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Pointwise
  RealInnerProductSpace

/-! ### 3. Classical `C²` Ball Pohozaev Identity with Bernoulli Function -/

section ClassicalBernoulliPohozaev

private lemma trace_fderiv_pohozaevQuad
    {a : EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ⟪y - a, gradient u y⟫_ℝ • gradient u y -
            (1 / 2 : ℝ) • (‖gradient u y‖ ^ 2 • (y - a))) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      ⟪x - a, gradient u x⟫_ℝ * Δ u x := by
  let g := gradient u
  let Hx := fderiv ℝ g x
  have hg_c1 : ContDiff ℝ 1 g := hu.gradient_right (m := 1) le_rfl
  have hg_d : HasFDerivAt g Hx x := (hg_c1.differentiable one_ne_zero x).hasFDerivAt
  have hxa_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := (hasFDerivAt_id x).sub_const a
  have h1_d : HasFDerivAt (fun y ↦ ⟪y - a, g y⟫_ℝ • g y)
      ((innerSL ℝ (g x) + (innerSL ℝ (x - a)).comp Hx).smulRight (g x) + ⟪x - a, g x⟫_ℝ • Hx) x :=
    (((hxa_d.inner ℝ hg_d).congr_fderiv (by
      ext v; simp only [add_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
      rw [real_inner_comm (g x) v, add_comm])).smul hg_d).congr_fderiv (add_comm _ _)
  have h2_d : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) • (‖g y‖ ^ 2 • (y - a)))
      ((1 / 2 : ℝ) • (((2 : ℝ) • (innerSL ℝ (g x)).comp Hx).smulRight (x - a) +
        ‖g x‖ ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x := by
    have hnorm : HasFDerivAt (fun y ↦ ‖g y‖ ^ 2) ((2 : ℝ) • (innerSL ℝ (g x)).comp Hx) x :=
      ((hasStrictFDerivAt_norm_sq (g x)).hasFDerivAt.comp x hg_d).congr_fderiv (by
        ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul])
    exact ((hnorm.smul hxa_d).const_smul (1 / 2 : ℝ)).congr_fderiv (by rw [add_comm])
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ⟪y - a, gradient u y⟫_ℝ • gradient u y -
        (1 / 2 : ℝ) • (‖gradient u y‖ ^ 2 • (y - a))) _ x := h1_d.sub h2_d
  rw [hd.fderiv]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hHx_symm : ∀ v w : EuclideanSpace ℝ (Fin 2), ⟪Hx v, w⟫_ℝ = ⟪v, Hx w⟫_ℝ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun y ↦ hu.differentiable two_ne_zero y) hg_d
  have htr_H : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (Hx : _ →ₗ[ℝ] _) = Δ u x := by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hsum : ∀ i : Fin 2,
      ⟪b i, ((((innerSL ℝ (g x) + (innerSL ℝ (x - a)).comp Hx).smulRight (g x) +
          ⟪x - a, g x⟫_ℝ • Hx) -
        (1 / 2 : ℝ) • (((2 : ℝ) • (innerSL ℝ (g x)).comp Hx).smulRight (x - a) +
          ‖g x‖ ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :
          _ →L[ℝ] _) (b i)⟫_ℝ =
      ⟪g x, b i⟫_ℝ * ⟪b i, g x⟫_ℝ + ⟪Hx (x - a), b i⟫_ℝ * ⟪b i, g x⟫_ℝ +
        ⟪x - a, g x⟫_ℝ * ⟪b i, Hx (b i)⟫_ℝ -
        ⟪Hx (g x), b i⟫_ℝ * ⟪b i, x - a⟫_ℝ - (1 / 2 : ℝ) * ‖g x‖ ^ 2 * ⟪b i, b i⟫_ℝ := fun i ↦ by
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_sub_right, inner_add_right, inner_smul_right, smul_eq_mul]
    rw [show ⟪x - a, Hx (b i)⟫_ℝ = ⟪Hx (x - a), b i⟫_ℝ by
        rw [real_inner_comm, hHx_symm (b i) (x - a), real_inner_comm],
      show ⟪g x, Hx (b i)⟫_ℝ = ⟪Hx (g x), b i⟫_ℝ by
        rw [real_inner_comm, hHx_symm (b i) (g x), real_inner_comm],
      ← inner_sub_right (b i) x a]; ring
  simp only [ContinuousLinearMap.coe_coe, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ i : Fin 2, ⟪g x, b i⟫_ℝ * ⟪b i, g x⟫_ℝ) = ‖g x‖ ^ 2 by
      simpa [real_inner_comm, real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner (g x) (g x),
    show (∑ i : Fin 2, ⟪Hx (x - a), b i⟫_ℝ * ⟪b i, g x⟫_ℝ) = ⟪Hx (x - a), g x⟫_ℝ by
      simpa [real_inner_comm] using b.sum_inner_mul_inner (Hx (x - a)) (g x),
    show (∑ i : Fin 2, ⟪x - a, g x⟫_ℝ * ⟪b i, Hx (b i)⟫_ℝ) = ⟪x - a, g x⟫_ℝ * Δ u x by
      rw [← Finset.mul_sum, ← htr_H, LinearMap.trace_eq_sum_inner _ b]; rfl,
    show (∑ i : Fin 2, ⟪Hx (g x), b i⟫_ℝ * ⟪b i, x - a⟫_ℝ) = ⟪Hx (x - a), g x⟫_ℝ by
      rw [show (∑ i : Fin 2, ⟪Hx (g x), b i⟫_ℝ * ⟪b i, x - a⟫_ℝ) = ⟪Hx (g x), x - a⟫_ℝ by
        simpa [real_inner_comm] using b.sum_inner_mul_inner (Hx (g x)) (x - a),
        hHx_symm (g x) (x - a), real_inner_comm],
    show (∑ i : Fin 2, (1 / 2 : ℝ) * ‖g x‖ ^ 2 * ⟪b i, b i⟫_ℝ) = ‖g x‖ ^ 2 by
      rw [← Finset.mul_sum]; simp [b.orthonormal.1]; ring]
  ring

/-- **Classical `C²` planar ball Pohozaev identity with Bernoulli function.** For `r > 0`,
`u ∈ C²(ℝ²)`, and `H ∈ C¹(ℝ²)` satisfying `∇H = (-Δu) ∇u` everywhere, the volume integral
`2 ∫_{B(0, r)} H` equals `(r / 2)` times the boundary integral over `Metric.sphere 0 r` of
`⟪∇u, r⁻¹ • x⟫² - ⟪∇u, r⁻¹ • rotQuarterFinTwoₗᵢ x⟫² + 2 H`. -/
theorem ball_pohozaev_identity_bernoulli
    {r : ℝ} (hr : 0 < r) {u H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hH : ContDiff ℝ 1 H)
    (hgradH : ∀ x, gradient H x = (-Δ u x) • gradient u x) :
    2 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, H x =
      (r / 2) * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        (⟪gradient u x, r⁻¹ • x⟫_ℝ ^ 2 -
          ⟪gradient u x, r⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ x⟫_ℝ ^ 2 +
          2 * H x) ∂μHE[1] := by
  let V₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    ⟪y - 0, gradient u y⟫_ℝ • gradient u y - (1 / 2 : ℝ) • (‖gradient u y‖ ^ 2 • (y - 0))
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ V₁ y + H y • y
  have hg_c1 : ContDiff ℝ 1 (gradient u) := hu.gradient_right (m := 1) le_rfl
  have hV₁_c1 : ContDiff ℝ 1 V₁ :=
    (((contDiff_id.sub contDiff_const).inner ℝ hg_c1).smul hg_c1).sub
      (((by simpa [real_inner_self_eq_norm_sq] using hg_c1.inner ℝ hg_c1 :
        ContDiff ℝ 1 fun y ↦ ‖gradient u y‖ ^ 2).smul
        (contDiff_id.sub contDiff_const)).const_smul (1 / 2 : ℝ))
  have hdiv : ∀ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ V x : _ →ₗ[ℝ] _) =
      2 * H x := fun x ↦ by
    have hV₂_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ H y • y)
        ((innerSL ℝ (gradient H x)).smulRight x +
          H x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (((hH.differentiable one_ne_zero x).hasFDerivAt.congr_fderiv (by
        ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])).smul
        (hasFDerivAt_id x)).congr_fderiv (add_comm _ _)
    have htr_V₂ : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        ((((innerSL ℝ (gradient H x)).smulRight x +
          H x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
        ⟪gradient H x, x⟫_ℝ + 2 * H x := by
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      rw [LinearMap.trace_eq_sum_inner _ b]
      simp only [ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_right,
        inner_smul_right, Finset.sum_add_distrib]
      rw [show (∑ i : Fin 2, ⟪gradient H x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) = ⟪gradient H x, x⟫_ℝ by
          simpa [real_inner_comm] using b.sum_inner_mul_inner (gradient H x) x,
        show (∑ i : Fin 2, H x * ⟪b i, b i⟫_ℝ) = 2 * H x by
          rw [← Finset.mul_sum]; simp [b.orthonormal.1]; ring]
    have hV_d : HasFDerivAt V (fderiv ℝ V₁ x + ((innerSL ℝ (gradient H x)).smulRight x +
        H x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
      (hV₁_c1.differentiable one_ne_zero x).hasFDerivAt.add hV₂_d
    rw [hV_d.fderiv]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) ((fderiv ℝ V₁ x : _ →ₗ[ℝ] _) + _) = _
    rw [map_add, trace_fderiv_pohozaevQuad hu x, htr_V₂, sub_zero, hgradH x,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm (gradient u x) x]; ring
  have hgg := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere
    (E := EuclideanSpace ℝ (Fin 2)) (by simp) 0 hr (hV₁_c1.add (hH.smul contDiff_id))
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, sub_zero] at hgg
  have hV_eq : (fun x ↦ V₁ x + (H • id) x) = V := rfl
  rw [hV_eq] at hgg
  rw [← integral_const_mul, show (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, 2 * H x) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ V x : _ →ₗ[ℝ] _) from
    setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hdiv x).symm, hgg, ← integral_const_mul]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
  let ν : EuclideanSpace ℝ (Fin 2) := r⁻¹ • x
  let τ : EuclideanSpace ℝ (Fin 2) := r⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ x
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mem_sphere_zero_iff_norm.1 hx,
      inv_mul_cancel₀ hr.ne']
  have hpyth : ‖gradient u x‖ ^ 2 = ⟪gradient u x, ν⟫_ℝ ^ 2 + ⟪gradient u x, τ⟫_ℝ ^ 2 := by
    have hv0 : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hν_norm; rw [EuclideanSpace.norm_sq_eq] at this
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs,
      show τ 0 = -ν 1 by simp [τ, ν, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero],
      show τ 1 = ν 0 by simp [τ, ν, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]]
    nlinarith [hv0]
  have hx_eq : x = r • ν := by simp [ν, smul_smul, mul_inv_cancel₀ hr.ne']
  simp only [V₁, sub_zero, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [show ⟪x, gradient u x⟫_ℝ = r * ⟪gradient u x, ν⟫_ℝ by
      rw [hx_eq, real_inner_smul_left, real_inner_comm],
    show ⟪x, r⁻¹ • x⟫_ℝ = r by
      rw [hx_eq, real_inner_smul_left, show r⁻¹ • (r • ν) = ν by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul],
        real_inner_self_eq_norm_sq, hν_norm]; ring,
    show ⟪(H • id) x, r⁻¹ • x⟫_ℝ = H x * r by
      change ⟪H x • x, r⁻¹ • x⟫_ℝ = H x * r
      rw [real_inner_smul_left, hx_eq, real_inner_smul_left, show r⁻¹ • (r • ν) = ν by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul],
        real_inner_self_eq_norm_sq, hν_norm]; ring]
  change (r * ⟪gradient u x, ν⟫_ℝ) * ⟪gradient u x, ν⟫_ℝ -
      (1 / 2 : ℝ) * (‖gradient u x‖ ^ 2 * r) + H x * r =
    r / 2 * (⟪gradient u x, ν⟫_ℝ ^ 2 - ⟪gradient u x, τ⟫_ℝ ^ 2 + 2 * H x)
  rw [hpyth]; ring

end ClassicalBernoulliPohozaev

/-! ### 4. Flux Identity and Weak Disk Pohozaev Identity -/

section FluxAndWeakPohozaev

/-- If `uExt ∈ C¹(ℝ²)` is nonnegative on `ball a R` and vanishes on `sphere a R`, then at every
`y ∈ sphere a R` the outward normal derivative equals `-‖gradient uExt y‖`. -/
private lemma inner_gradient_unitNormal_eq_neg_norm_on_sphere
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) {uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_c1 : ContDiff ℝ 1 uExt) (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ uExt x)
    (hu_zero : ∀ y ∈ Metric.sphere a R, uExt y = 0)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.sphere a R) :
    ⟪gradient uExt y, R⁻¹ • (y - a)⟫_ℝ = -‖gradient uExt y‖ := by
  let ν : EuclideanSpace ℝ (Fin 2) := R⁻¹ • (y - a)
  let τ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.rotQuarterFinTwoₗᵢ ν
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), mem_sphere_iff_norm.1 hy,
      inv_mul_cancel₀ hR.ne']
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hν_norm; rw [EuclideanSpace.norm_sq_eq] at this
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  have hντ : ⟪ν, τ⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, τ,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
    ring
  have hτ_norm : ‖τ‖ = 1 := by simpa [τ] using hν_norm
  have htang : ⟪gradient uExt y, τ⟫_ℝ = 0 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ a + R • (Real.cos t • ν + Real.sin t • τ)
    have hγ0 : γ 0 = y := by
      simp [γ, ν, smul_smul, mul_inv_cancel₀ hR.ne']
    have hγ_sphere : ∀ t, γ t ∈ Metric.sphere a R := fun t ↦ by
      rw [mem_sphere_iff_norm, show γ t - a = R • (Real.cos t • ν + Real.sin t • τ) by simp [γ],
        norm_smul, Real.norm_of_nonneg hR.le]
      have h1 : ‖Real.cos t • ν + Real.sin t • τ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul (Real.cos t) ν, norm_smul (Real.sin t) τ,
          Real.norm_eq_abs, Real.norm_eq_abs, hν_norm, hτ_norm, mul_one, mul_one, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hντ]
        nlinarith [Real.cos_sq_add_sin_sq t]
      rw [show ‖Real.cos t • ν + Real.sin t • τ‖ = 1 by
        nlinarith [norm_nonneg (Real.cos t • ν + Real.sin t • τ)], mul_one]
    have hγ_d : HasDerivAt γ (R • τ) 0 := by
      have h1 := ((Real.hasDerivAt_cos 0).smul_const ν).add ((Real.hasDerivAt_sin 0).smul_const τ)
      convert (h1.const_smul R).const_add a using 1
      simp
    have hcomp : HasDerivAt (uExt ∘ γ) (R * ⟪gradient uExt y, τ⟫_ℝ) 0 := by
      have hu_d : HasFDerivAt uExt (innerSL ℝ (gradient uExt y)) (γ 0) := by
        rw [hγ0]; exact (huExt_c1.differentiable one_ne_zero y).hasFDerivAt.congr_fderiv (by
          ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
      simpa [real_inner_smul_right] using hu_d.comp_hasDerivAt 0 hγ_d
    have hconst : HasDerivAt (uExt ∘ γ) 0 0 := by
      simpa [Function.comp_def, fun t ↦ hu_zero (γ t) (hγ_sphere t)] using
        hasDerivAt_const (0 : ℝ) (0 : ℝ)
    nlinarith [hcomp.unique hconst]
  have hrad_le : ⟪gradient uExt y, ν⟫_ℝ ≤ 0 := by
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y + t • ν
    have hρ_d : HasDerivAt ρ ν 0 := by
      simpa [ρ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y
    have hu_d : HasFDerivAt uExt (innerSL ℝ (gradient uExt y)) (ρ 0) := by
      simpa [ρ] using (huExt_c1.differentiable one_ne_zero y).hasFDerivAt.congr_fderiv (by
        ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
    have hcomp : HasDerivAt (uExt ∘ ρ) ⟪gradient uExt y, ν⟫_ℝ 0 := by
      simpa using hu_d.comp_hasDerivAt 0 hρ_d
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Iio (0 : ℝ)) ↦ ne_of_lt ht)
    have hle : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • ((uExt ∘ ρ) (0 + t) - (uExt ∘ ρ) 0) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hR)] with t ⟨ht1, ht2⟩
      have hy_sub : y - a = R • ν := by simp [ν, smul_smul, mul_inv_cancel₀ hR.ne']
      have hmem : ρ t ∈ Metric.ball a R := by
        rw [mem_ball, dist_eq_norm, show ρ t - a = (R + t) • ν by
          rw [show ρ t - a = (y - a) + t • ν by simp only [ρ]; abel, hy_sub, add_smul],
          norm_smul, Real.norm_of_nonneg (by linarith), hν_norm, mul_one]; linarith
      rw [zero_add, smul_eq_mul, Function.comp_apply, Function.comp_apply, show ρ 0 = y by simp [ρ],
        hu_zero y hy, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht2.le) (hu_nn _ hmem)
    exact le_of_tendsto hlim hle
  have hpyth : ‖gradient uExt y‖ ^ 2 = ⟪gradient uExt y, ν⟫_ℝ ^ 2 + ⟪gradient uExt y, τ⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs,
      show τ 0 = -ν 1 by simp [τ, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero],
      show τ 1 = ν 0 by simp [τ, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]]
    nlinarith [hν_sq]
  rw [htang, zero_pow two_ne_zero, add_zero] at hpyth
  nlinarith [norm_nonneg (gradient uExt y)]

/-- **Flux identity for weak planar Poisson solutions on a disk.** If `u` satisfies
`IsWeakPoissonDisk a R u f` with `u ≥ 0` on `ball a R`, and `uExt ∈ C¹(ℝ²)` extends `u` from
`closedBall a R`, then `∫_{B(a, R)} f = ∫_{∂B(a, R)} ‖∇uExt‖ dμHE[1]`. -/
theorem disk_flux_identity_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    ∫ x in Metric.ball a R, f x =
      ∫ x in Metric.sphere a R, ‖gradient uExt x‖ ∂μHE[1] := by
  have hR : 0 < R := h.1
  have hu_zero : ∀ x ∈ Metric.sphere a R, u x = 0 := h.2.2.2.1
  obtain ⟨uExt', huExt'_eq, -, D2u, hD2u, hD2u_Lp, hD2u_tr⟩ :=
    exists_kelvinExtension_of_isWeakPoissonDisk h
  have hgrad_eq : ∀ x ∈ Metric.ball a R, gradient uExt' x = gradient uExt x := fun x hx ↦
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
      rw [huExt'_eq y (ball_subset_closedBall hy),
        huExt_eq y (ball_subset_closedBall hy)]).gradient_eq
  have : IsFiniteMeasure (volume.restrict (Metric.ball a R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgg := setIntegral_ball_trace_weakFDeriv_eq_sphere
    (E := EuclideanSpace ℝ (Fin 2)) (by simp) a hR
    (huExt_c1.continuous_gradient one_ne_zero).continuousOn
    (hD2u.congr_ae ((ae_restrict_mem measurableSet_ball).mono hgrad_eq))
    (hD2u_Lp.integrable one_le_two)
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at hgg
  have hLHS : ∫ x in Metric.ball a R, f x =
      -∫ x in Metric.ball a R,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (D2u x : _ →ₗ[ℝ] _) := by
    rw [← integral_neg]; exact integral_congr_ae (hD2u_tr.mono fun x hx ↦ hx.symm)
  rw [hLHS, hgg, ← integral_neg]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
  rw [inner_gradient_unitNormal_eq_neg_norm_on_sphere hR huExt_c1
    (fun x hx ↦ by rw [huExt_eq x (ball_subset_closedBall hx)]; exact hu_nn x hx)
    (fun z hz ↦ by rw [huExt_eq z (sphere_subset_closedBall hz)]; exact hu_zero z hz) hy, neg_neg]

/-- Polar form of `disk_flux_identity_of_isWeakPoissonDisk`. -/
theorem disk_flux_identity_polar_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    ∫ x in Metric.ball a R, f x =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖gradient uExt (a + R • InnerProductSpace.polarUnitVec θ)‖ := by
  rw [disk_flux_identity_of_isWeakPoissonDisk h hu_nn huExt_eq huExt_c1,
    setIntegral_sphere_eq_mul_intervalIntegral_polarUnitVec a h.1]

/-- Stampacchia chain rule for composing a Lipschitz primitive `H(s) = ∫₀ˢ G` with a `C¹` function
`u` on a planar disk: `HasFDerivAt (H ∘ u) (G (u x) • fderiv ℝ u x) x` a.e. on `ball a R`. -/
private lemma ae_hasFDerivAt_comp_primitive_of_contDiff
    {a : EuclideanSpace ℝ (Fin 2)} {R M₀ C : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {G' : ℝ → ℝ} (hM₀ : 0 ≤ M₀) (hG_meas : Measurable G')
    (hG_nn : ∀ s, 0 ≤ G' s) (hG_bdd : ∀ s ∈ Icc 0 (M₀ + 1), G' s ≤ C)
    (hu_c1 : ContDiff ℝ 1 u) (hu_rng : ∀ x ∈ Metric.ball a R, 0 ≤ u x ∧ u x ≤ M₀) :
    ∀ᵐ x ∂volume.restrict (Metric.ball a R),
      HasFDerivAt ((fun s ↦ ∫ t in (0 : ℝ)..s, G' t) ∘ u) (G' (u x) • fderiv ℝ u x) x := by
  let H : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, G' t
  have hG_int : IntervalIntegrable G' volume 0 (M₀ + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      hG_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn s)]; exact hG_bdd s ⟨hs.1.le, hs.2⟩)
  have hH_lip : ∀ s₁ ∈ Icc 0 (M₀ + 1), ∀ s₂ ∈ Icc 0 (M₀ + 1), |H s₂ - H s₁| ≤ C * |s₂ - s₁| := by
    intro s₁ hs₁ s₂ hs₂
    have h1 : IntervalIntegrable G' volume 0 s₁ :=
      hG_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by linarith)]; exact hs₁))
    have h2 : IntervalIntegrable G' volume s₁ s₂ :=
      hG_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact hs₁)
        (by rw [uIcc_of_le (by linarith)]; exact hs₂))
    rw [show H s₂ - H s₁ = ∫ t in s₁..s₂, G' t by
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn t)]
    have hsub : uIcc s₁ s₂ ⊆ Icc 0 (M₀ + 1) := by
      rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ M₀ + 1)]
      exact uIcc_subset_uIcc (by rwa [uIcc_of_le (by linarith)])
        (by rwa [uIcc_of_le (by linarith)])
    exact hG_bdd t (hsub (uIoc_subset_uIcc ht))
  let N : Set ℝ := {s : ℝ | s ∈ Icc 0 (M₀ + 1) ∧ ¬ HasDerivAt H (G' s) s}
  have hN_null : volume N = 0 := by
    rw [show N = {s : ℝ | ¬ (s ∈ Icc 0 (M₀ + 1) → HasDerivAt H (G' s) s)} by
      ext s; simp only [N, mem_ofPred_eq, not_imp]]
    rw [← ae_iff]
    filter_upwards [hG_int.ae_hasDerivAt_integral] with s hs hsm
    exact hs (by rwa [uIcc_of_le (by linarith)]) 0
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  let N' : Set ℝ := toMeasurable volume N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'_null : volume N' = 0 := by rw [measure_toMeasurable, hN_null]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hstrip_null : volume {y : EuclideanSpace ℝ (Fin 2) | ⟪b 0, y⟫_ℝ ∈ N'} = 0 := by
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hmp : MeasurePreserving (Complex.measurableEquivRealProd ∘ e) volume volume :=
      Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving
    have hpre : (Complex.measurableEquivRealProd ∘ e) ⁻¹' (N' ×ˢ (univ : Set ℝ)) =
        {y : EuclideanSpace ℝ (Fin 2) | ⟪b 0, y⟫_ℝ ∈ N'} := by
      ext y
      have hre : (e y).re = y 0 := by
        have h0 := Complex.orthonormalBasisOneI.repr_apply_apply (e y) 0
        rw [LinearIsometryEquiv.apply_symm_apply] at h0
        simpa [Complex.orthonormalBasisOneI, Complex.inner] using h0.symm
      have h0 : ⟪b 0, y⟫_ℝ = y 0 := by simp [b, PiLp.inner_apply]
      simp [Complex.measurableEquivRealProd, hre, h0]
    rw [← hpre, hmp.measure_preimage (hN'_meas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, hN'_null, zero_mul]
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ Metric.ball a R | u x ∈ N' ∧ fderiv ℝ u x ≠ 0}
  have hS_null : volume S = 0 := by
    refine measure_null_of_locally_null S fun x₀ hx₀ ↦ ?_
    have hex_i : ∃ i : Fin 2, fderiv ℝ u x₀ (b i) ≠ 0 := by
      by_contra h; push Not at h; apply hx₀.2.2; ext v
      have hv : v = ⟪b 0, v⟫_ℝ • b 0 + ⟪b 1, v⟫_ℝ • b 1 := by
        simpa [Fin.sum_univ_two] using (b.sum_repr' v).symm
      rw [hv, map_add, map_smul, map_smul, h 0, h 1]; simp
    obtain ⟨i, hi⟩ := hex_i
    let j : Fin 2 := 1 - i
    have hij : i ≠ j := by fin_cases i <;> decide
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ u x • b 0 + ⟪b j, x⟫_ℝ • b 1
    have hΦ_c1 : ContDiff ℝ 1 Φ :=
      (hu_c1.smul contDiff_const).add (((innerSL ℝ (b j)).contDiff).smul contDiff_const)
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (fderiv ℝ u x₀).smulRight (b 0) + (innerSL ℝ (b j)).smulRight (b 1)
    have hΦ_d0 : HasFDerivAt Φ L x₀ :=
      ((hu_c1.differentiable one_ne_zero x₀).hasFDerivAt.smul_const (b 0)).add
        ((innerSL ℝ (b j)).hasFDerivAt.smul_const (b 1))
    have hL_inj : Function.Injective
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
      have hLv : L v = 0 := hv
      have h0 : fderiv ℝ u x₀ v = 0 := by
        have := congrArg (⟪b 0, ·⟫_ℝ) hLv
        simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
          inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, b.orthonormal.1,
          b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)] at this
        linarith
      have h1 : ⟪b j, v⟫_ℝ = 0 := by
        have := congrArg (⟪b 1, ·⟫_ℝ) hLv
        simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1, b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)] at this
        linarith
      have hv_eq : v = ⟪b i, v⟫_ℝ • b i + ⟪b j, v⟫_ℝ • b j := by
        have hv' := (b.sum_repr' v).symm
        fin_cases i
        · simp only [Fin.sum_univ_two, Fin.isValue] at hv'
          simpa [j] using hv'
        · simp only [Fin.sum_univ_two, Fin.isValue, add_comm (⟪b 0, v⟫_ℝ • b 0)] at hv'
          simpa [j] using hv'
      rw [hv_eq, h1, zero_smul, add_zero] at h0 ⊢
      rw [map_smul, smul_eq_mul] at h0
      rw [(mul_eq_zero.1 h0).resolve_right hi, zero_smul]
    let Le : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofInjectiveEndo (L : _ →ₗ[ℝ] _) hL_inj).toContinuousLinearEquiv
    have hΦ_d0' : HasFDerivAt Φ (Le : _ →L[ℝ] _) x₀ := hΦ_d0
    let e_loc := hΦ_c1.contDiffAt.toOpenPartialHomeomorph Φ hΦ_d0' one_ne_zero
    have hdet_eq : ∀ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          ⟪b 0, A (b 0)⟫_ℝ * ⟪b 1, A (b 1)⟫_ℝ - ⟪b 0, A (b 1)⟫_ℝ * ⟪b 1, A (b 0)⟫_ℝ := fun A ↦ by
      rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    have hdet_cont : Continuous (fun x ↦ LinearMap.det
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
      simp_rw [hdet_eq]
      have hfd := hΦ_c1.continuous_fderiv one_ne_zero
      fun_prop
    have hdet0 : LinearMap.det
        (fderiv ℝ Φ x₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [hΦ_d0.fderiv]
      intro h0
      have h1 : LinearMap.det
          ((Le.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = 1 := by
        convert LinearMap.det_id (M := EuclideanSpace ℝ (Fin 2))
        exact LinearMap.ext fun v ↦ Le.symm_apply_apply v
      rw [LinearMap.det_comp, h0, mul_zero] at h1
      exact zero_ne_one h1
    let W := e_loc.source ∩ {x | LinearMap.det
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0}
    have hW_open : IsOpen W := e_loc.open_source.inter (isOpen_ne.preimage hdet_cont)
    have hx₀W : x₀ ∈ W :=
      ⟨hΦ_c1.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ_d0' one_ne_zero, hdet0⟩
    refine ⟨W ∩ u ⁻¹' N', ?_, ?_⟩
    · exact mem_nhdsWithin.2 ⟨W, hW_open, hx₀W, fun x ⟨hxW, hxS⟩ ↦ ⟨hxW, hxS.2.1⟩⟩
    · let SW := W ∩ u ⁻¹' N'
      have hSW_meas : MeasurableSet SW :=
        hW_open.measurableSet.inter (hu_c1.continuous.measurable hN'_meas)
      have himg_sub : Φ '' SW ⊆ {y | ⟪b 0, y⟫_ℝ ∈ N'} := by
        rintro _ ⟨x, ⟨_, hxu⟩, rfl⟩
        simp only [mem_ofPred_eq, Φ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), one_pow, mul_one,
          mul_zero, add_zero]
        exact hxu
      have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := volume) hSW_meas
        (fun x _ ↦ (hΦ_c1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (e_loc.injOn.mono fun x hx ↦ hx.1.1) (fun _ ↦ (1 : ℝ≥0∞))
      simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, mul_one] at hlin
      have hzero : ∫⁻ x in SW, ENNReal.ofReal |LinearMap.det
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 0 := by
        rw [← hlin]; exact measure_mono_null himg_sub hstrip_null
      have hpos : ∀ x ∈ SW, 0 < ENNReal.ofReal |LinearMap.det
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| := fun x hx ↦
        ENNReal.ofReal_pos.2 (abs_pos.2 hx.1.2)
      have hae0 := (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.comp
        (continuous_abs.comp hdet_cont)).measurable).1 hzero
      have hcont_ae : ∀ᵐ x ∂volume.restrict SW, False := by
        filter_upwards [hae0, ae_restrict_mem hSW_meas] with x h0 hx
        exact (hpos x hx).ne' h0
      rwa [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hcont_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (show ∀ᵐ x, x ∉ S by simpa [ae_iff] using hS_null)] with x hx hnotS
  by_cases hN' : u x ∈ N'
  · have hfd0 : fderiv ℝ u x = 0 := by_contra fun hne ↦ hnotS ⟨hx, hN', hne⟩
    rw [hfd0, smul_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hu0 : (fun h ↦ u (x + h) - u x) =o[𝓝 0] (fun h ↦ h) := by
      have := (hu_c1.differentiable one_ne_zero x).hasFDerivAt
      rw [hfd0, hasFDerivAt_iff_isLittleO_nhds_zero] at this
      simpa using this
    have hbig : (fun h ↦ H (u (x + h)) - H (u x)) =O[𝓝 0] (fun h ↦ u (x + h) - u x) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [(continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa using hx))] with h hh
      simp only [Real.norm_eq_abs]
      have hx_m := hu_rng x hx
      have hxh_m := hu_rng (x + h) hh
      exact hH_lip (u x) ⟨hx_m.1, by linarith⟩ (u (x + h)) ⟨hxh_m.1, by linarith⟩
    exact (hbig.trans_isLittleO hu0).congr_left fun h ↦ by simp [H]
  · have hHd : HasDerivAt H (G' (u x)) (u x) := by
      by_contra hnd
      exact hN' (subset_toMeasurable volume N
        ⟨⟨(hu_rng x hx).1, by linarith [(hu_rng x hx).2]⟩, hnd⟩)
    exact hHd.comp_hasFDerivAt x (hu_c1.differentiable one_ne_zero x).hasFDerivAt

/-- Interior mollification step for the weak Pohozaev identity on a sub-ball `ball a r`
(`0 < r < R`). -/
private lemma pohozaev_mollified_ball_identity
    {a : EuclideanSpace ℝ (Fin 2)} {R r C Mg : ℝ} (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    {uExt g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D2u : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (huExt_c1 : ContDiff ℝ 1 uExt)
    (hD2u' : TauCeti.HasWeakFDerivOn volume ⟨Metric.ball a R, Metric.isOpen_ball⟩
      (gradient uExt) D2u)
    (hD2u_int : IntegrableOn D2u (Metric.ball a R) volume)
    (hD2u_tr : ∀ᵐ x ∂volume.restrict (Metric.ball a R),
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (D2u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = g x)
    (hng_int : IntegrableOn (fun x ↦ -g x) (Metric.ball a R) volume)
    (hng_bd : ∀ x ∈ Metric.ball a R, ‖-g x‖ ≤ C)
    (hMg : ∀ x ∈ Metric.closedBall a R, ‖gradient uExt x‖ ≤ Mg) :
    ∫ x in Metric.ball a r, ⟪x - a, gradient uExt x⟫_ℝ * (-g x) =
      ∫ y in Metric.sphere a r,
        ⟪⟪y - a, gradient uExt y⟫_ℝ • gradient uExt y -
          (1 / 2 : ℝ) • (‖gradient uExt y‖ ^ 2 • (y - a)), r⁻¹ • (y - a)⟫_ℝ ∂μHE[1] := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  let Mg' := max Mg 0
  let V₁ : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun v y ↦
    ⟪y - a, gradient v y⟫_ℝ • gradient v y - (1 / 2 : ℝ) • (‖gradient v y‖ ^ 2 • (y - a))
  have huExt_int : IntegrableOn uExt (Metric.ball a R) volume :=
    (huExt_c1.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  have hgrad_int : IntegrableOn (gradient uExt) (Metric.ball a R) volume :=
    ((huExt_c1.continuous_gradient one_ne_zero).continuousOn.integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  have hfd_int : IntegrableOn (fun x ↦ innerSL ℝ (gradient uExt x)) (Metric.ball a R) volume :=
    (((innerSL ℝ).continuous.comp
      (huExt_c1.continuous_gradient one_ne_zero)).continuousOn.integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  have huExt_ind : Integrable ((B : Set _).indicator uExt) volume :=
    huExt_int.integrable_indicator isOpen_ball.measurableSet
  have hgrad_ind : Integrable ((B : Set _).indicator (gradient uExt)) volume :=
    hgrad_int.integrable_indicator isOpen_ball.measurableSet
  have hng_ind : Integrable ((B : Set _).indicator (fun x ↦ -g x)) volume :=
    hng_int.integrable_indicator isOpen_ball.measurableSet
  let ε : ℕ → ℝ := fun n ↦ (R - r) / (2 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (sub_pos.2 hrR) (by positivity)
  have hε_lt : ∀ n, ε n < (R - r) / 2 := fun n ↦ by
    rw [show ε n = ((R - r) / 2) / ((n : ℝ) + 2) by simp only [ε, div_div]]
    exact div_lt_self (half_pos (sub_pos.2 hrR)) (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hε_eq : ε = fun n : ℕ ↦ ((R - r) / 2) * ((n : ℝ) + 2)⁻¹ := funext fun n ↦ by
      simp only [ε, div_eq_mul_inv, mul_inv]; ring
    rw [hε_eq]
    simpa using (tendsto_const_nhds (x := (R - r) / 2)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := fun n ↦
    ⟨ε n / 2, ε n, half_pos (hε_pos n), half_lt_self (hε_pos n)⟩
  let un : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦
    ((B : Set _).indicator uExt) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      (φ n).normed volume
  let gn : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun n ↦
    ((B : Set _).indicator (gradient uExt)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      (φ n).normed volume
  let fn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦
    ((B : Set _).indicator (fun y ↦ -g y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      (φ n).normed volume
  have hsub_mid : ∀ n, ∀ x ∈ Metric.ball a ((R + r) / 2), Metric.closedBall x (φ n).rOut ⊆ B :=
    fun n x hx y hy ↦ mem_ball.2 ((dist_triangle y x a).trans_lt
      (by linarith [mem_ball.1 hx, mem_closedBall.1 hy, hε_lt n]))
  have hun_c2 : ∀ n, ContDiff ℝ 2 (un n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_right _
      huExt_ind.locallyIntegrable (φ n).contDiff_normed
  have hclm_conv : ∀ {F G' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] (L : F →L[ℝ] G')
      {h : EuclideanSpace ℝ (Fin 2) → F} (hh : Integrable h volume) (n : ℕ)
      (x : EuclideanSpace ℝ (Fin 2)),
      L ((h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume) x) =
        ((L ∘ h) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume) x := by
    intro F G' _ _ _ _ _ _ L h hh n x
    obtain ⟨K, hK⟩ := ((φ n).continuous_normed (μ := volume)).bounded_above_of_compact_support
      (φ n).hasCompactSupport_normed
    have hi : Integrable (fun t ↦ (φ n).normed volume (x - t) • h t) volume :=
      (hh.norm.const_mul (max K 0)).mono'
        ((((φ n).continuous_normed (μ := volume)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hh.aestronglyMeasurable) (ae_of_all _ fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((φ n).nonneg_normed _)]
        have hKt : (φ n).normed volume (x - t) ≤ K := by
          have := hK (x - t); rwa [Real.norm_eq_abs, abs_of_nonneg ((φ n).nonneg_normed _)] at this
        exact mul_le_mul_of_nonneg_right (hKt.trans (le_max_left _ _)) (norm_nonneg _))
    rw [convolution_def, convolution_def]
    simp_rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    rw [← L.integral_comp_comm hi]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [map_smul])
  have hgrad_un : ∀ n, ∀ x ∈ Metric.ball a ((R + r) / 2), gradient (un n) x = gn n x := by
    intro n x hx
    have hfd := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := B)
      huExt_c1.contDiffOn).fderiv_indicator_convolution_normed
      (memLp_one_iff_integrable.2 huExt_int) (memLp_one_iff_integrable.2 hfd_int)
      le_rfl le_rfl (φ n) x (hsub_mid n x hx)
    have hcomp := hclm_conv (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
      (hfd_int.integrable_indicator (s := (B : Set _)) isOpen_ball.measurableSet) n x
    rw [gradient, hfd]
    refine hcomp.trans ?_
    exact congrFun (congrArg (fun k ↦
      k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume)
      (funext fun y ↦ by
        by_cases hy : y ∈ (B : Set _)
        · simp only [Function.comp_apply, indicator_of_mem hy]
          change (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (innerSL ℝ (gradient uExt y)) =
            gradient uExt y
          exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_eq.2
            (by ext w; rw [toDual_apply_apply, innerSL_apply_apply])
        · simp [hy])) x
  have hlap_un : ∀ n, ∀ x ∈ Metric.ball a r, Δ (un n) x = fn n x := by
    intro n x hx
    have hfdeq : fderiv ℝ (gradient (un n)) x = fderiv ℝ (gn n) x :=
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
        (hgrad_un n)).fderiv_eq
    have hfd2 := hD2u'.fderiv_indicator_convolution_normed
      (memLp_one_iff_integrable.2 hgrad_int) (memLp_one_iff_integrable.2 hD2u_int)
      le_rfl le_rfl (φ n) x (hsub_mid n x (ball_subset_ball (by linarith) hx))
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero, hfdeq, hfd2,
      ← TauCeti.traceCLM_apply]
    have hcomp := hclm_conv (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)))
      (hD2u_int.integrable_indicator (s := (B : Set _)) isOpen_ball.measurableSet) n x
    refine hcomp.trans ?_
    change ((⇑(TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))) ∘ (B : Set _).indicator D2u)
        ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume) x =
      (((B : Set _).indicator (fun y ↦ -g y))
        ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume) x
    rw [convolution_def, convolution_def]
    refine integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_ball] at hD2u_tr
    filter_upwards [hD2u_tr] with t ht
    by_cases htb : t ∈ (B : Set _)
    · simp only [Function.comp_apply, indicator_of_mem htb, TauCeti.traceCLM_apply]
      have := ht htb; simp [show (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))) ↑(D2u t) = -g t by
        linarith]
    · simp [htb]
  have hdiv_n : ∀ n, ∫ x in Metric.ball a r, ⟪x - a, gn n x⟫_ℝ * fn n x =
      ∫ y in Metric.sphere a r, ⟪V₁ (un n) y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[1] := fun n ↦ by
    have hg_c1 : ContDiff ℝ 1 (gradient (un n)) := (hun_c2 n).gradient_right (m := 1) le_rfl
    have hV₁_c1 : ContDiff ℝ 1 (V₁ (un n)) :=
      (((contDiff_id.sub contDiff_const).inner ℝ hg_c1).smul hg_c1).sub
        (((by simpa [real_inner_self_eq_norm_sq] using hg_c1.inner ℝ hg_c1 :
          ContDiff ℝ 1 fun y ↦ ‖gradient (un n) y‖ ^ 2).smul
          (contDiff_id.sub contDiff_const)).const_smul (1 / 2 : ℝ))
    have hgg := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere
      (E := EuclideanSpace ℝ (Fin 2)) (by simp) a hr hV₁_c1
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at hgg
    rw [← hgg]
    exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      rw [trace_fderiv_pohozaevQuad (hun_c2 n) x,
        hgrad_un n x (ball_subset_ball (by linarith) hx), hlap_un n x hx]
  have hgn_bd : ∀ n, ∀ y ∈ Metric.closedBall a r, ‖gn n y‖ ≤ Mg' := fun n y hy ↦ by
    rw [show gn n y = ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((B : Set _).indicator (gradient uExt))) y from
      congrFun (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)) y]
    exact norm_convolution_lsmul_le_of_ball_bound hgrad_ind.aestronglyMeasurable fun z hz ↦ by
      have hzB : z ∈ (B : Set _) := hsub_mid n y (closedBall_subset_ball (by linarith) hy)
        (ball_subset_closedBall hz)
      rw [indicator_of_mem hzB]
      exact (hMg z (ball_subset_closedBall hzB)).trans (le_max_left _ _)
  have hfn_bd : ∀ n, ∀ y ∈ Metric.closedBall a r, ‖fn n y‖ ≤ C := fun n y hy ↦ by
    rw [show fn n y = ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((B : Set _).indicator (fun z ↦ -g z))) y from
      congrFun (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)) y]
    exact norm_convolution_lsmul_le_of_ball_bound hng_ind.aestronglyMeasurable fun z hz ↦ by
      have hzB : z ∈ (B : Set _) := hsub_mid n y (closedBall_subset_ball (by linarith) hy)
        (ball_subset_closedBall hz)
      rw [indicator_of_mem hzB]; exact hng_bd z hzB
  have hgn_lim : ∀ y ∈ Metric.closedBall a r, Tendsto (fun n ↦ gn n y) atTop
      (𝓝 (gradient uExt y)) := fun y hy ↦ by
    have hyB : y ∈ (B : Set _) := closedBall_subset_ball hrR hy
    have hca : ContinuousAt ((B : Set _).indicator (gradient uExt)) y :=
      ((huExt_c1.continuous_gradient one_ne_zero).continuousAt).congr
        (by filter_upwards [isOpen_ball.mem_nhds hyB] with z hz using (indicator_of_mem hz _).symm)
    have h := ContDiffBump.convolution_tendsto_right (l := atTop) (φ := φ) hε_lim
      (Eventually.of_forall fun _ ↦ hgrad_ind.aestronglyMeasurable)
      (hca.tendsto.comp tendsto_snd) tendsto_const_nhds
    rw [indicator_of_mem hyB] at h
    exact h.congr fun n ↦ (congrFun (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)) y).symm
  have hgn_c : ∀ n, Continuous (gn n) := fun n ↦
    (φ n).hasCompactSupport_normed.continuous_convolution_right _
      hgrad_ind.locallyIntegrable (φ n).continuous_normed
  have hfn_c : ∀ n, Continuous (fn n) := fun n ↦
    (φ n).hasCompactSupport_normed.continuous_convolution_right _
      hng_ind.locallyIntegrable (φ n).continuous_normed
  have hLHS_lim : Tendsto (fun n ↦ ∫ x in Metric.ball a r, ⟪x - a, gn n x⟫_ℝ * fn n x) atTop
      (𝓝 (∫ x in Metric.ball a r, ⟪x - a, gradient uExt x⟫_ℝ * (-g x))) := by
    have hL1 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 1) (by simp)
      (phi := φ) hε_lim (memLp_one_iff_integrable.2 hng_ind)
    have hterm1 : Tendsto (fun n ↦ ∫ x in Metric.ball a r, ‖gn n x - gradient uExt x‖) atTop
        (𝓝 0) := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball a r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Mg')
        (fun n ↦
          ((hgn_c n).sub (huExt_c1.continuous_gradient one_ne_zero)).norm.aestronglyMeasurable)
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (fun n ↦ (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hxb := ball_subset_closedBall (ball_subset_ball hrR.le hx)
          exact (norm_sub_le (gn n x) (gradient uExt x)).trans (by
            have h1 := hgn_bd n x (ball_subset_closedBall hx)
            have h2 := (hMg x hxb).trans (le_max_left Mg 0)
            change ‖gn n x‖ ≤ Mg' at h1; change ‖gradient uExt x‖ ≤ Mg' at h2
            linarith))
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          tendsto_iff_norm_sub_tendsto_zero.1 (hgn_lim x (ball_subset_closedBall hx)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun n ↦ R * C * (∫ x in Metric.ball a r, ‖gn n x - gradient uExt x‖) +
        R * Mg' * (eLpNorm (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (B : Set _).indicator (fun y ↦ -g y)) -
          (B : Set _).indicator (fun y ↦ -g y)) 1 volume).toReal) atTop (𝓝 0) := by
      simpa [mul_zero] using (hterm1.const_mul (R * C)).add
        (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1).const_mul (R * Mg'))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0
    have hfn_flip : fn n = (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (B : Set _).indicator (fun y ↦ -g y) := convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)
    have hdiff_f : Integrable (fn n - (B : Set _).indicator (fun y ↦ -g y)) volume :=
      (hfn_flip ▸ ((φ n).continuous_normed.integrable_of_hasCompactSupport
        (φ n).hasCompactSupport_normed).integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hng_ind).sub hng_ind
    have h1_int : IntegrableOn (fun x ↦ ⟪x - a, gn n x⟫_ℝ * fn n x) (Metric.ball a r) volume :=
      ((((continuous_id.sub continuous_const).inner (hgn_c n)).mul
        (hfn_c n)).continuousOn.integrableOn_compact (isCompact_closedBall a r)).mono_set
        ball_subset_closedBall
    have h2_int : IntegrableOn (fun x ↦ ⟪x - a, gradient uExt x⟫_ℝ * (-g x))
        (Metric.ball a r) volume := by
      have h2_c : Continuous (fun x ↦ ⟪x - a, gradient uExt x⟫_ℝ) :=
        (continuous_id.sub continuous_const).inner (huExt_c1.continuous_gradient one_ne_zero)
      have h2_R : IntegrableOn (fun x ↦ ⟪x - a, gradient uExt x⟫_ℝ * (-g x))
          (Metric.ball a R) volume :=
        (hng_int.norm.const_mul (R * Mg')).mono'
          (h2_c.aestronglyMeasurable.mul hng_int.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (mem_ball_iff_norm.1 hx).le ((hMg x (ball_subset_closedBall hx)).trans
                (le_max_left _ _)) (norm_nonneg _) hR.le)) (norm_nonneg _))
      exact h2_R.mono_set (ball_subset_ball hrR.le)
    have hgdiff_int : IntegrableOn (fun x ↦ ‖gn n x - gradient uExt x‖)
        (Metric.ball a r) volume :=
      (((hgn_c n).sub (huExt_c1.continuous_gradient one_ne_zero)).norm.continuousOn
        |>.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
    rw [← integral_sub h1_int h2_int]
    calc ‖∫ x in Metric.ball a r, (⟪x - a, gn n x⟫_ℝ * fn n x -
            ⟪x - a, gradient uExt x⟫_ℝ * (-g x))‖
        ≤ ∫ x in Metric.ball a r, (R * C * ‖gn n x - gradient uExt x‖ +
            R * Mg' * ‖(fn n - (B : Set _).indicator (fun y ↦ -g y)) x‖) := by
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
            (h1_int.sub h2_int).norm ((hgdiff_int.const_mul _).add
              (hdiff_f.integrableOn.norm.const_mul _)) measurableSet_ball fun x hx ↦ ?_)
          have hxB : x ∈ (B : Set _) := ball_subset_ball hrR.le hx
          have hxa : ‖x - a‖ ≤ R := (mem_ball_iff_norm.1 hxB).le
          simp only [Pi.sub_apply]
          rw [indicator_of_mem hxB, show ⟪x - a, gn n x⟫_ℝ * fn n x -
              ⟪x - a, gradient uExt x⟫_ℝ * (-g x) =
              ⟪x - a, gn n x - gradient uExt x⟫_ℝ * fn n x +
              ⟪x - a, gradient uExt x⟫_ℝ * (fn n x - (-g x)) by rw [inner_sub_right]; ring]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            refine (mul_le_mul ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hxa (norm_nonneg _)))
              (hfn_bd n x (ball_subset_closedBall hx)) (norm_nonneg _)
              (mul_nonneg hR.le (norm_nonneg _))).trans_eq (by ring)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul hxa ((hMg x (ball_subset_closedBall hxB)).trans (le_max_left _ _))
                (norm_nonneg _) hR.le)) (norm_nonneg _)
      _ = R * C * (∫ x in Metric.ball a r, ‖gn n x - gradient uExt x‖) +
            R * Mg' * (∫ x in Metric.ball a r,
              ‖(fn n - (B : Set _).indicator (fun y ↦ -g y)) x‖) := by
          rw [integral_add (hgdiff_int.const_mul _) (hdiff_f.integrableOn.norm.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ R * C * (∫ x in Metric.ball a r, ‖gn n x - gradient uExt x‖) +
            R * Mg' * (eLpNorm (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (B : Set _).indicator (fun y ↦ -g y)) -
              (B : Set _).indicator (fun y ↦ -g y)) 1 volume).toReal := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hR.le (le_max_right _ _)))
          rw [← hfn_flip, eLpNorm_one_eq_lintegral_eNorm hdiff_f.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hdiff_f.aestronglyMeasurable]
          exact setIntegral_le_integral hdiff_f.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hRHS_lim : Tendsto (fun n ↦
        ∫ y in Metric.sphere a r, ⟪V₁ (un n) y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[1]) atTop
      (𝓝 (∫ y in Metric.sphere a r, ⟪V₁ uExt y, r⁻¹ • (y - a)⟫_ℝ ∂μHE[1])) := by
    have hμ_fin : μHE[1] (Metric.sphere a r) < ⊤ := by
      have := TauCeti.euclideanHausdorffMeasure_sphere (E := EuclideanSpace ℝ (Fin 2)) a hr
      simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at this; rw [this]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    have hcont_n : ∀ n, Continuous (fun y ↦ ⟪V₁ (un n) y, r⁻¹ • (y - a)⟫_ℝ) := fun n ↦ by
      have hcg : Continuous (gradient (un n)) := (hun_c2 n).continuous_gradient (by simp)
      dsimp only [V₁]; fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R * Mg' ^ 2)
      (fun n ↦ (hcont_n n).aestronglyMeasurable) (integrableOn_const (hs := hμ_fin.ne))
      (fun n ↦ (ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦ ?_) ?_
    · have hgn_eq :=
        hgrad_un n y (closedBall_subset_ball (by linarith) (sphere_subset_closedBall hy))
      have hyn : ‖y - a‖ = r := mem_sphere_iff_norm.1 hy
      have hnorm_u : ‖r⁻¹ • (y - a)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hyn, inv_mul_cancel₀ hr.ne']
      have hgn_y : ‖gn n y‖ ≤ Mg' := hgn_bd n y (sphere_subset_closedBall hy)
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hnorm_u, mul_one]; simp only [V₁, hgn_eq]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖⟪y - a, gn n y⟫_ℝ • gn n y‖ ≤ R * Mg' ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1a : |⟪y - a, gn n y⟫_ℝ| ≤ R * Mg' := (abs_real_inner_le_norm _ _).trans
          (by rw [hyn]; exact mul_le_mul hrR.le hgn_y (norm_nonneg _) hR.le)
        exact (mul_le_mul h1a hgn_y (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 : ‖(1 / 2 : ℝ) • (‖gn n y‖ ^ 2 • (y - a))‖ ≤ R * Mg' ^ 2 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (sq_nonneg _), hyn]
        nlinarith [sq_le_sq.2 (show |‖gn n y‖| ≤ |Mg'| by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_max_right _ _)]; exact hgn_y)]
      linarith
    · filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
      have hgl := (hgn_lim y (sphere_subset_closedBall hy)).congr fun n ↦
        (hgrad_un n y (closedBall_subset_ball (by linarith) (sphere_subset_closedBall hy))).symm
      exact (((tendsto_const_nhds.inner hgl).smul hgl).sub
        (tendsto_const_nhds.smul ((hgl.norm.pow 2).smul tendsto_const_nhds))).inner
        tendsto_const_nhds
  simpa only [V₁] using tendsto_nhds_unique (hLHS_lim.congr fun n ↦ hdiv_n n) hRHS_lim

/-- **Weak disk Pohozaev identity for planar semilinear Poisson equations.** For `G : ℝ → ℝ`
measurable, nonnegative, and bounded on bounded `[0, M]` intervals, let `H(s) = ∫₀ˢ G`. If `u ≥ 0`
on `ball a R` satisfies `IsWeakPoissonDisk a R u (G ∘ u)` and `uExt ∈ C¹(ℝ²)` extends `u` from
`closedBall a R`, then `2 ∫_{B(a, R)} H(u) = (R / 2) ∫_{∂B(a, R)} ‖∇uExt‖² dμHE[1]`. -/
theorem disk_pohozaev_identity_weak
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    2 * ∫ x in Metric.ball a R, (∫ t in (0 : ℝ)..(u x), G t) =
      (R / 2) * ∫ x in Metric.sphere a R, ‖gradient uExt x‖ ^ 2 ∂μHE[1] := by
  let H : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, G t
  have hR : 0 < R := h.1
  have hu_zero : ∀ x ∈ Metric.sphere a R, u x = 0 := h.2.2.2.1
  have : IsFiniteMeasure (volume.restrict (Metric.ball a R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨M₀, hM₀_bd⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
    huExt_c1.continuous.continuousOn
  have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  have huExt_rng : ∀ x ∈ Metric.ball a R, 0 ≤ uExt x ∧ uExt x ≤ max M₀ 0 := fun x hx ↦ by
    rw [huExt_eq x (ball_subset_closedBall hx)]
    have hbd : |u x| ≤ M₀ := by
      simpa [Real.norm_eq_abs, huExt_eq x (ball_subset_closedBall hx)] using
        hM₀_bd x (ball_subset_closedBall hx)
    exact ⟨hu_nn x hx, (le_abs_self _).trans (hbd.trans (le_max_left _ _))⟩
  have huExt_cball_rng : ∀ x ∈ Metric.closedBall a R, uExt x ∈ Icc 0 (max M₀ 0 + 1) := by
    intro x hx
    by_cases hxb : x ∈ Metric.ball a R
    · exact ⟨(huExt_rng x hxb).1, by linarith [(huExt_rng x hxb).2]⟩
    · have hxs : x ∈ Metric.sphere a R := by
        rw [mem_sphere_iff_norm]; rw [mem_closedBall_iff_norm] at hx
        rw [mem_ball_iff_norm, not_lt] at hxb; exact le_antisymm hx hxb
      rw [huExt_eq x hx, hu_zero x hxs]; exact ⟨le_rfl, by linarith⟩
  obtain ⟨C₀, hC₀⟩ := hG_bdd (max M₀ 0 + 1) (by linarith)
  let C := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hG_C : ∀ s ∈ Icc 0 (max M₀ 0 + 1), G s ≤ C := fun s hs ↦ (hC₀ s hs).trans (le_max_left _ _)
  have hG_int : IntervalIntegrable G volume 0 (max M₀ 0 + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      hG_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn s)]; exact hG_C s ⟨hs.1.le, hs.2⟩)
  have hH_lip : LipschitzOnWith C.toNNReal H (Icc 0 (max M₀ 0 + 1)) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro s₁ hs₁ s₂ hs₂
    have h1 : IntervalIntegrable G volume 0 s₁ := hG_int.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le (by linarith)]))
    have h2 : IntervalIntegrable G volume s₁ s₂ := hG_int.mono_set
      (uIcc_subset_uIcc (by rwa [uIcc_of_le (by linarith)]) (by rwa [uIcc_of_le (by linarith)]))
    rw [Real.coe_toNNReal C hC_nn, Real.norm_eq_abs, Real.norm_eq_abs,
      show H s₁ - H s₂ = -(∫ t in s₁..s₂, G t) by
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2], abs_neg, abs_sub_comm,
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn t)]
    have hsub_t : uIcc s₁ s₂ ⊆ Icc 0 (max M₀ 0 + 1) := by
      rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ max M₀ 0 + 1)]
      exact uIcc_subset_uIcc
        ((uIcc_of_le (by linarith : (0 : ℝ) ≤ max M₀ 0 + 1)).symm ▸ hs₁)
        ((uIcc_of_le (by linarith : (0 : ℝ) ≤ max M₀ 0 + 1)).symm ▸ hs₂)
    exact hG_C t (hsub_t (uIoc_subset_uIcc ht))
  have hHu_cont : ContinuousOn (H ∘ uExt) (Metric.closedBall a R) :=
    hH_lip.continuousOn.comp huExt_c1.continuous.continuousOn huExt_cball_rng
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
    (huExt_c1.continuous_gradient one_ne_zero).continuousOn
  let Mg' := max Mg 0
  -- Part A: Divergence theorem on `V₂(x) = H(uExt x) • (x - a)`.
  have hPartA :
      ∫ x in Metric.ball a R, (G (u x) * ⟪x - a, gradient uExt x⟫_ℝ + 2 * H (u x)) = 0 := by
    let V₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ H (uExt x) • (x - a)
    let DV₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (G (uExt x) • fderiv ℝ uExt x).smulRight (x - a) +
        H (uExt x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hV₂_cont : ContinuousOn V₂ (Metric.closedBall a R) :=
      hHu_cont.smul (continuous_id.sub continuous_const).continuousOn
    obtain ⟨MH, hMH⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hHu_cont.norm
    have hV₂_llip : LocallyLipschitzOn (Metric.ball a R) V₂ := by
      intro x hx
      obtain ⟨K, t, ht, hKt⟩ := huExt_c1.contDiffAt.exists_lipschitzOnWith
      obtain ⟨δ, hδ, hδ_sub⟩ :=
        Metric.mem_nhds_iff.1 (Filter.inter_mem ht (isOpen_ball.mem_nhds hx))
      have hHu_lip : LipschitzOnWith (C.toNNReal * K) (H ∘ uExt) (Metric.ball x δ) :=
        hH_lip.comp (hKt.mono (hδ_sub.trans inter_subset_left))
          fun y hy ↦ huExt_cball_rng y (ball_subset_closedBall (hδ_sub hy).2)
      refine ⟨(C.toNNReal * K) * R.toNNReal + (max MH 0).toNNReal, Metric.ball x δ,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),
        lipschitzOnWith_iff_norm_sub_le.2 fun y hy z hz ↦ ?_⟩
      rw [show V₂ y - V₂ z = (H (uExt y) - H (uExt z)) • (y - a) + H (uExt z) • (y - z) by
        simp only [V₂, sub_smul, smul_sub]; abel]
      have h1 : ‖(H (uExt y) - H (uExt z)) • (y - a)‖ ≤
          ((C.toNNReal * K : ℝ≥0) : ℝ) * R * ‖y - z‖ := by
        rw [norm_smul]
        exact (mul_le_mul (lipschitzOnWith_iff_norm_sub_le.1 hHu_lip hy hz)
          (mem_ball_iff_norm.1 (hδ_sub hy).2).le (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      have h2 : ‖H (uExt z) • (y - z)‖ ≤ max MH 0 * ‖y - z‖ := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((show ‖H (uExt z)‖ ≤ MH by
          simpa using hMH z (ball_subset_closedBall (hδ_sub hz).2)).trans (le_max_left _ _))
          (norm_nonneg _)
      rw [show (((C.toNNReal * K) * R.toNNReal + (max MH 0).toNNReal : ℝ≥0) : ℝ) =
        ((C.toNNReal * K : ℝ≥0) : ℝ) * R + max MH 0 by
        simp [Real.coe_toNNReal R hR.le, Real.coe_toNNReal (max MH 0) (le_max_right _ _)]]
      linarith [norm_add_le ((H (uExt y) - H (uExt z)) • (y - a)) (H (uExt z) • (y - z))]
    have hV₂_weak :
        TauCeti.HasWeakFDerivOn volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ V₂ DV₂ := by
      refine hV₂_llip.hasWeakFDerivOn ?_
      have hae := ae_hasFDerivAt_comp_primitive_of_contDiff hM₀_nn hG_meas hG_nn
        hG_C huExt_c1 huExt_rng
      rw [ae_restrict_iff' measurableSet_ball] at hae
      filter_upwards [hae] with x hx hxb
      exact ((hx hxb).smul ((hasFDerivAt_id x).sub_const a)).congr_fderiv (add_comm _ _)
    have hDV₂_int : IntegrableOn DV₂ (Metric.ball a R) volume := by
      obtain ⟨Mfd, hMfd⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
        (huExt_c1.continuous_fderiv one_ne_zero).continuousOn
      refine (integrableOn_const (C := C * max Mfd 0 * R + max MH 0)
        (hs := measure_ball_lt_top.ne)).mono'
        hV₂_weak.locallyIntegrableOn_deriv.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_)
      have hxb := ball_subset_closedBall hx
      have h1 : ‖(G (uExt x) • fderiv ℝ uExt x).smulRight (x - a)‖ ≤ C * max Mfd 0 * R := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, smul_apply, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn _)]
        have hfx : |fderiv ℝ uExt x v| ≤ max Mfd 0 * ‖v‖ := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ uExt x).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right ((hMfd x hxb).trans (le_max_left _ _)) (norm_nonneg _))
        linarith [mul_le_mul (mul_le_mul (hG_C _ (huExt_cball_rng x hxb)) hfx (abs_nonneg _) hC_nn)
          (mem_ball_iff_norm.1 hx).le (norm_nonneg _)
          (mul_nonneg hC_nn (mul_nonneg (le_max_right _ _) (norm_nonneg _)))]
      have h2 : ‖H (uExt x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ max MH 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul ((show |H (uExt x)| ≤ MH by
            simpa [Real.norm_eq_abs] using hMH x hxb).trans (le_max_left _ _))
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
          (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hgg := setIntegral_ball_trace_weakFDeriv_eq_sphere
      (E := EuclideanSpace ℝ (Fin 2)) (by simp) a hR hV₂_cont hV₂_weak hDV₂_int
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at hgg
    have hsphere0 : ∫ y in Metric.sphere a R, ⟪V₂ y, R⁻¹ • (y - a)⟫_ℝ ∂μHE[1] = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        simp [V₂, H, huExt_eq y (sphere_subset_closedBall hy), hu_zero y hy]
    rw [hsphere0] at hgg
    rw [← hgg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [DV₂, ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, inner_add_right, inner_smul_right,
      Finset.sum_add_distrib]
    simp_rw [show ∀ v, fderiv ℝ uExt x v = ⟪gradient uExt x, v⟫_ℝ from fun v ↦ by
      rw [← toDual_apply_apply, toDual_gradient], mul_assoc, ← Finset.mul_sum]
    have hsum1 : (∑ i : Fin 2, ⟪gradient uExt x, b i⟫_ℝ * ⟪b i, x - a⟫_ℝ) =
        ⟪x - a, gradient uExt x⟫_ℝ := by
      rw [real_inner_comm]
      simpa [real_inner_comm] using b.sum_inner_mul_inner (gradient uExt x) (x - a)
    have hsum2 : (∑ i : Fin 2, ⟪b i, b i⟫_ℝ) = 2 := by simp [b.orthonormal.1]
    rw [hsum1, hsum2, huExt_eq x (ball_subset_closedBall hx)]; ring
  -- Part B: Mollification on `ball a r` (`r < R`), then `r → R⁻`.
  have hPartB : -∫ x in Metric.ball a R, G (u x) * ⟪x - a, gradient uExt x⟫_ℝ =
      (R / 2) * ∫ y in Metric.sphere a R, ‖gradient uExt y‖ ^ 2 ∂μHE[1] := by
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    obtain ⟨uExt', huExt'_eq, -, D2u, hD2u, hD2u_Lp, hD2u_tr⟩ :=
      exists_kelvinExtension_of_isWeakPoissonDisk h
    have hD2u' : TauCeti.HasWeakFDerivOn volume B (gradient uExt) D2u :=
      hD2u.congr_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
          rw [huExt'_eq y (ball_subset_closedBall hy),
            huExt_eq y (ball_subset_closedBall hy)]).gradient_eq)
    have hnegG_bd : ∀ x ∈ Metric.ball a R, ‖-G (u x)‖ ≤ C := fun x hx ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]
      exact hG_C _ (by rw [← huExt_eq x (ball_subset_closedBall hx)]
                       exact huExt_cball_rng x (ball_subset_closedBall hx))
    have hnegG_int : IntegrableOn (fun x ↦ -G (u x)) (Metric.ball a R) volume :=
      (integrableOn_const (C := C) (hs := measure_ball_lt_top.ne)).mono'
        ((hG_meas.comp huExt_c1.continuous.measurable).neg.aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
            simp only [Pi.neg_apply, Function.comp_apply, huExt_eq x (ball_subset_closedBall hx)]))
        ((ae_restrict_mem measurableSet_ball).mono hnegG_bd)
    let V₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      ⟪y - a, gradient uExt y⟫_ℝ • gradient uExt y - (1 / 2 : ℝ) • (‖gradient uExt y‖ ^ 2 • (y - a))
    let r : ℕ → ℝ := fun n ↦ R * (1 - ((n : ℝ) + 2)⁻¹)
    have hr_pos : ∀ n, 0 < r n := fun n ↦
      mul_pos hR (sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith)))
    have hr_lt : ∀ n, r n < R := fun n ↦ by nlinarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
    have hr_lim : Tendsto r atTop (𝓝 R) := by
      simpa [r] using (tendsto_const_nhds (x := R)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    have hV₁_cont : ContinuousOn V₁ (Metric.closedBall a R) := by
      have hcg := huExt_c1.continuous_gradient one_ne_zero
      have hV₁_c : Continuous V₁ := by dsimp only [V₁]; fun_prop
      exact hV₁_c.continuousOn
    have hint_B : IntegrableOn (fun x ↦ ⟪x - a, gradient uExt x⟫_ℝ * (-G (u x)))
        (Metric.ball a R) volume :=
      (hnegG_int.norm.const_mul (R * Mg')).mono'
        ((((continuous_id.sub continuous_const).inner
          (huExt_c1.continuous_gradient one_ne_zero)).aestronglyMeasurable).mul
          hnegG_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (mem_ball_iff_norm.1 hx).le
              ((hMg x (ball_subset_closedBall hx)).trans (le_max_left _ _))
              (norm_nonneg _) hR.le)) (norm_nonneg _))
    have hlim_eq := tendsto_nhds_unique
      ((tendsto_setIntegral_ball_of_integrableOn a hint_B hr_lt hr_lim).congr fun n ↦
        pohozaev_mollified_ball_identity hR (hr_pos n) (hr_lt n) huExt_c1 hD2u'
          (hD2u_Lp.integrable one_le_two) hD2u_tr hnegG_int hnegG_bd hMg)
      (by simpa only [finrank_euclideanSpace_fin, Nat.reduceSub] using
        tendsto_setIntegral_sphere_flux_of_continuousOn a hR hV₁_cont hr_pos hr_lt hr_lim)
    rw [show (-∫ x in Metric.ball a R, G (u x) * ⟪x - a, gradient uExt x⟫_ℝ) =
        ∫ x in Metric.ball a R, ⟪x - a, gradient uExt x⟫_ℝ * (-G (u x)) from by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring,
      hlim_eq, ← integral_const_mul]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    have hrad := inner_gradient_unitNormal_eq_neg_norm_on_sphere hR huExt_c1
      (fun x hx ↦ by rw [huExt_eq x (ball_subset_closedBall hx)]; exact hu_nn x hx)
      (fun z hz ↦ by rw [huExt_eq z (sphere_subset_closedBall hz)]; exact hu_zero z hz) hy
    have hyn : ‖y - a‖ = R := mem_sphere_iff_norm.1 hy
    have hy_eq : y - a = R • (R⁻¹ • (y - a)) := by simp [smul_smul, mul_inv_cancel₀ hR.ne']
    have hnorm_u : ‖R⁻¹ • (y - a)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hyn, inv_mul_cancel₀ hR.ne']
    dsimp only [V₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪y - a, gradient uExt y⟫_ℝ = -R * ‖gradient uExt y‖ by
        rw [hy_eq, real_inner_smul_left, real_inner_comm, hrad]; ring,
      show ⟪y - a, R⁻¹ • (y - a)⟫_ℝ = R by
        rw [hy_eq, real_inner_smul_left, show R⁻¹ • (R • (R⁻¹ • (y - a))) = R⁻¹ • (y - a) by
          rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul], real_inner_self_eq_norm_sq, hnorm_u]
        ring,
      hrad]; ring
  have hint_g : IntegrableOn (fun x ↦ G (u x) * ⟪x - a, gradient uExt x⟫_ℝ) (Metric.ball a R)
      volume :=
    (integrableOn_const (C := C * (R * Mg')) (hs := measure_ball_lt_top.ne)).mono'
      (((hG_meas.comp huExt_c1.continuous.measurable).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          simp only [Function.comp_apply, huExt_eq x (ball_subset_closedBall hx)])).mul
        ((continuous_id.sub continuous_const).inner
          (huExt_c1.continuous_gradient one_ne_zero)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn _)]
        refine mul_le_mul (hG_C _ (by rw [← huExt_eq x (ball_subset_closedBall hx)]
                                      exact huExt_cball_rng x (ball_subset_closedBall hx)))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul (mem_ball_iff_norm.1 hx).le
            ((hMg x (ball_subset_closedBall hx)).trans (le_max_left _ _)) (norm_nonneg _) hR.le))
          (abs_nonneg _) hC_nn)
  have hint_H : IntegrableOn (fun x ↦ 2 * H (u x)) (Metric.ball a R) volume :=
    (((continuousOn_const.mul hHu_cont).integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall).congr_fun
      (fun x hx ↦ by
        change 2 * H (uExt x) = 2 * H (u x)
        rw [huExt_eq x (ball_subset_closedBall hx)])
      measurableSet_ball
  rw [integral_add hint_g hint_H, integral_const_mul] at hPartA
  linarith [hPartA, hPartB]

/-- Polar form of `disk_pohozaev_identity_weak`. -/
theorem disk_pohozaev_identity_weak_polar
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    2 * ∫ x in Metric.ball a R, (∫ t in (0 : ℝ)..(u x), G t) =
      (R ^ 2 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖gradient uExt (a + R • InnerProductSpace.polarUnitVec θ)‖ ^ 2 := by
  rw [disk_pohozaev_identity_weak hG_meas hG_nn hG_bdd hu_nn h huExt_eq huExt_c1,
    setIntegral_sphere_eq_mul_intervalIntegral_polarUnitVec a h.1]
  ring

end FluxAndWeakPohozaev

/-! ### 5. Harmonic Cauchy-Data Unique Continuation Across a Circle -/

section HarmonicCauchyContinuation

/-- Divergence of the Green flux vector field `φ • ∇f - f • ∇φ` equals `φ * Δf - f * Δφ`. -/
private lemma trace_fderiv_greenFlux
    {f φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          φ y • gradient f y - f y • gradient φ y) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      φ x * Δ f x - f x * Δ φ x := by
  have hsg : ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffAt ℝ 2 g₁ x → ContDiffAt ℝ 2 g₂ x →
      HasFDerivAt (fun y ↦ g₁ y • gradient g₂ y)
        ((innerSL ℝ (gradient g₁ x)).smulRight (gradient g₂ x) +
          g₁ x • fderiv ℝ (gradient g₂) x) x := fun {g₁ g₂} h₁ h₂ ↦
    (((h₁.differentiableAt two_ne_zero).hasFDerivAt.congr_fderiv (by
        ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])).smul
      ((h₂.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv
      (add_comm _ _)
  have hd : HasFDerivAt (fun y ↦ φ y • gradient f y - f y • gradient φ y) _ x :=
    (hsg hφ hf).sub (hsg hf hφ)
  rw [hd.fderiv]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have htr_smul : ∀ (u v : EuclideanSpace ℝ (Fin 2)),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (((innerSL ℝ u).smulRight v : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = ⟪u, v⟫_ℝ := fun u v ↦ by
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_right]
    simpa [real_inner_comm] using b.sum_inner_mul_inner u v
  have htr_lap : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (gradient g) x : _ →ₗ[ℝ] _) =
        Δ g x := fun g ↦ by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
    ((((innerSL ℝ (gradient φ x)).smulRight (gradient f x) : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
      φ x • (fderiv ℝ (gradient f) x : _ →ₗ[ℝ] _) -
      ((((innerSL ℝ (gradient f x)).smulRight (gradient φ x) : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
      f x • (fderiv ℝ (gradient φ) x : _ →ₗ[ℝ] _))) = _
  rw [map_sub, map_add, map_add, map_smul, map_smul, htr_smul, htr_smul, htr_lap, htr_lap,
    smul_eq_mul, smul_eq_mul, real_inner_comm (gradient φ x) (gradient f x)]
  ring

/-- **Harmonic Cauchy-data unique continuation across a circle.** If `u` is `C¹` on an open
neighborhood `U` of `Metric.sphere a R`, harmonic on the open annulus
`Metric.ball a R \ Metric.closedBall a r` (`0 ≤ r < R`), and has constant Dirichlet and normal
Neumann traces `u = c₀` and `⟪∇u, R⁻¹ • (y - a)⟫ = c₁` on `Metric.sphere a R`, then
`u x = c₀ + c₁ * R * log (‖x - a‖ / R)` throughout `Metric.ball a R \ Metric.closedBall a r`. -/
theorem harmonic_eq_log_of_constant_cauchy_data_on_sphere
    {a : EuclideanSpace ℝ (Fin 2)} {r R c₀ c₁ : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hS_sub : Metric.sphere a R ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 u U)
    (hu_harm : HarmonicOnNhd u (Metric.ball a R \ Metric.closedBall a r))
    (hu_val : ∀ y ∈ Metric.sphere a R, u y = c₀)
    (hu_grad : ∀ y ∈ Metric.sphere a R, ⟪gradient u y, R⁻¹ • (y - a)⟫_ℝ = c₁) :
    ∀ x ∈ Metric.ball a R \ Metric.closedBall a r,
      u x = c₀ + c₁ * R * Real.log (‖x - a‖ / R) := by
  have hR : 0 < R := hr.trans_lt hrR
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c₀ + c₁ * R * Real.log (‖x - a‖ / R)
  let Ωset : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball a (R + 1) \ Metric.closedBall a r
  have hΩ_open : IsOpen Ωset := isOpen_ball.sdiff isClosed_closedBall
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Ωset, hΩ_open⟩
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if ‖x - a‖ < R then u x else v x
  have hΩ_sub_compl : Ωset ⊆ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx hxa ↦
    hx.2 (by rw [hxa]; exact mem_closedBall_self hr)
  have hv_harm : HarmonicOnNhd v ({a}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    have hlog := TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
      (finrank_euclideanSpace_fin (n := 2)) a x hx
    refine (harmonicAt_congr_nhds ?_).1
      ((harmonicAt_const (c₀ - c₁ * R * Real.log R)).add (hlog.const_smul (c := c₁ * R)))
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    change (c₀ - c₁ * R * Real.log R) + c₁ * R * Real.log ‖y - a‖ = v y
    simp only [v, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hy)) hR.ne']; ring
  have hv_val : ∀ y ∈ Metric.sphere a R, v y = c₀ := fun y hy ↦ by
    simp [v, mem_sphere_iff_norm.1 hy, div_self hR.ne']
  have hv_grad : ∀ y ∈ Metric.sphere a R, ⟪gradient v y, R⁻¹ • (y - a)⟫_ℝ = c₁ := fun y hy ↦ by
    have hyn : ‖y - a‖ = R := mem_sphere_iff_norm.1 hy
    have hya : y ≠ a := fun h ↦ hR.ne' (by simpa [h] using hyn.symm)
    let f : ℝ → ℝ := fun s ↦ c₀ + c₁ * R * ((1 / 2 : ℝ) * Real.log s - Real.log R)
    have hfd : HasDerivAt f (c₁ * R * ((1 / 2 : ℝ) * (‖y - a‖ ^ 2)⁻¹)) (‖y - a‖ ^ 2) :=
      ((((Real.hasDerivAt_log (by rw [hyn]; positivity)).const_mul (1 / 2 : ℝ)).sub_const _)
        |>.const_mul (c₁ * R)).const_add c₀
    have hg := HasDerivAt.comp_hasGradientAt (g := fun z ↦ ‖z - a‖ ^ 2) hfd
      (TauCeti.hasGradientAt_norm_sq_sub a y)
    have heq : v =ᶠ[𝓝 y] f ∘ fun z ↦ ‖z - a‖ ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hya] with z hz
      simp only [v, f, Function.comp_apply,
        Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)) hR.ne', Real.log_pow]; ring
    rw [heq.gradient_eq, hg.gradient, smul_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hyn]; field_simp [hR.ne']
  have hw_cont : ContinuousOn w Ω := fun x hx ↦ ContinuousAt.continuousWithinAt <| by
    rcases lt_trichotomy ‖x - a‖ R with hlt | heq | hgt
    · have hmem : x ∈ Metric.ball a R \ Metric.closedBall a r := ⟨mem_ball_iff_norm.2 hlt, hx.2⟩
      exact (hu_harm x hmem).1.continuousAt.congr (eventuallyEq_of_mem
        ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hmem) fun y hy ↦ by
          simp [w, mem_ball_iff_norm.1 hy.1])
    · have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2 heq
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.1
          (hu_c1.contDiffAt (hU_open.mem_nhds (hS_sub hxs))).continuousAt.tendsto ε hε,
        Metric.tendsto_nhds.1 (hv_harm x (hΩ_sub_compl hx)).1.continuousAt.tendsto ε hε]
        with y hyu hyv
      rw [hu_val x hxs] at hyu; rw [hv_val x hxs] at hyv
      rw [show w x = c₀ by simp [w, heq, hv_val x hxs]]; dsimp only [w]; split_ifs <;> assumption
    · exact (hv_harm x (hΩ_sub_compl hx)).1.continuousAt.congr (eventuallyEq_of_mem
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
        fun y (hy : R < ‖y - a‖) ↦ by dsimp only [w]; split_ifs with h <;> [linarith; rfl])
  have hw_weak : TauCeti.WeaklyHarmonicOn volume Ω w := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hw_cont.locallyIntegrableOn hΩ_open.measurableSet, fun φ ↦ ?_⟩
    let φf : EuclideanSpace ℝ (Fin 2) → ℝ := φ
    let W (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      φf x • gradient f x - f x • gradient φf x
    have hW_zero : ∀ f x, x ∉ tsupport φf → W f =ᶠ[𝓝 x] 0 := fun f x hx ↦ by
      filter_upwards [(isOpen_compl_iff.2 (isClosed_tsupport _)).mem_nhds hx] with y hy
      have h0 : φf =ᶠ[𝓝 y] 0 := eventuallyEq_of_mem
        ((isOpen_compl_iff.2 (isClosed_tsupport _)).mem_nhds hy)
        fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      simp [W, image_eq_zero_of_notMem_tsupport hy, h0.gradient_eq]
    have hW_c1_at : ∀ f x, ContDiffAt ℝ 2 f x → ContDiffAt ℝ 1 (W f) x := fun f x hf2 ↦
      ((φ.contDiff.of_le (by simp)).contDiffAt.smul (hf2.gradient_right (m := 1) le_rfl)).sub
        ((hf2.of_le one_le_two).smul (φ.contDiff.gradient_right (m := 1) (by simp)).contDiffAt)
    have hW_div_zero : ∀ f x, x ∉ tsupport φf →
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (W f) x : _ →ₗ[ℝ] _) =
          -(Δ φf x * f x) := fun f x hnt ↦ by
      have hfd0 : fderiv ℝ (W f) x = 0 :=
        (hW_zero f x hnt).fderiv_eq.trans (fderiv_const_apply (0 : EuclideanSpace ℝ (Fin 2)))
      rw [hfd0, image_eq_zero_of_notMem_tsupport
        fun h ↦ hnt (TauCeti.tsupport_laplacian_subset _ h)]; simp
    have hW_div_harm : ∀ f x, HarmonicAt f x →
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (W f) x : _ →ₗ[ℝ] _) =
          -(Δ φf x * f x) := fun f x hh ↦ by
      rw [trace_fderiv_greenFlux hh.1 (φ.contDiff.of_le (by simp)).contDiffAt,
        hh.2.eq_of_nhds, Pi.zero_apply, mul_zero, zero_sub, mul_comm]
    have hΔφ_cont : Continuous (Δ φf) := by
      have heq : Δ φf = fun x ↦ TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))
          (fderiv ℝ (gradient φf) x) := funext fun x ↦ by
        rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
          TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero,
          ← TauCeti.traceCLM_apply]
      rw [heq]; exact (TauCeti.traceCLM ℝ _).continuous.comp
        ((φ.contDiff.gradient_right (m := 1) (by simp)).continuous_fderiv one_ne_zero)
    have hInt_neg_mul : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ρ : ℝ),
        (∀ x ∈ Metric.closedBall a ρ, x ∉ tsupport φf ∨ ContinuousAt f x) →
        IntegrableOn (fun x ↦ -(Δ φf x * f x)) (Metric.ball a ρ) volume := fun f ρ hf ↦ by
      have hc : ContinuousOn (fun x ↦ -(Δ φf x * f x)) (Metric.closedBall a ρ) := fun x hx ↦
        ContinuousAt.continuousWithinAt <| by
          rcases hf x hx with hnt | hcf
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [(isOpen_compl_iff.2 (isClosed_tsupport _)).mem_nhds hnt] with y hy
            rw [image_eq_zero_of_notMem_tsupport
                fun h ↦ hy (TauCeti.tsupport_laplacian_subset _ h), zero_mul, neg_zero]
          · exact (hΔφ_cont.continuousAt.mul hcf).neg
      exact (hc.integrableOn_compact (isCompact_closedBall a ρ)).mono_set ball_subset_closedBall
    have hWu_c1 : ContDiffOn ℝ 1 (W u) (Metric.ball a R) := fun x hx ↦
      ContDiffAt.contDiffWithinAt <| by
        by_cases hxr : x ∈ Metric.closedBall a r
        · exact contDiffAt_const.congr_of_eventuallyEq
            (hW_zero u x fun h ↦ (φ.tsupport_subset h).2 hxr)
        · exact hW_c1_at u x (hu_harm x ⟨hx, hxr⟩).1
    have hWu_cont : ContinuousOn (W u) (Metric.closedBall a R) := fun x hx ↦
      ContinuousAt.continuousWithinAt <| by
      by_cases hxb : x ∈ Metric.ball a R
      · exact (hWu_c1.contDiffAt (isOpen_ball.mem_nhds hxb)).continuousAt
      · have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
          (le_antisymm (mem_closedBall_iff_norm.1 hx) (not_lt.1 (mem_ball_iff_norm.not.1 hxb)))
        have hu1 := hu_c1.contDiffAt (hU_open.mem_nhds (hS_sub hxs))
        exact (φ.contDiff.continuous.continuousAt.smul
          (hu1.gradient_right (m := 0) (by simp)).continuousAt).sub
          (hu1.continuousAt.smul (φ.contDiff.continuous_gradient (by simp)).continuousAt)
    have hWu_div : ∀ x ∈ Metric.ball a R,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (W u) x : _ →ₗ[ℝ] _) =
          -(Δ φf x * u x) := fun x hx ↦ by
      by_cases hxr : x ∈ Metric.closedBall a r
      · exact hW_div_zero u x fun h ↦ (φ.tsupport_subset h).2 hxr
      · exact hW_div_harm u x (hu_harm x ⟨hx, hxr⟩)
    have hΔφu_int : IntegrableOn (fun x ↦ -(Δ φf x * u x)) (Metric.ball a R) volume :=
      hInt_neg_mul u R fun x hx ↦ by
        by_cases hxr : x ∈ Metric.closedBall a r
        · exact Or.inl fun h ↦ (φ.tsupport_subset h).2 hxr
        · by_cases hxb : x ∈ Metric.ball a R
          · exact Or.inr (hu_harm x ⟨hxb, hxr⟩).1.continuousAt
          · exact Or.inr (hu_c1.contDiffAt (hU_open.mem_nhds (hS_sub (mem_sphere_iff_norm.2
              (le_antisymm (mem_closedBall_iff_norm.1 hx)
                (not_lt.1 (mem_ball_iff_norm.not.1 hxb))))))).continuousAt
    have hIu : ∫ x in Metric.ball a R, -(Δ φf x * u x) =
        ∫ y in Metric.sphere a R, ⟪W u y, R⁻¹ • (y - a)⟫_ℝ ∂μHE[1] := by
      let rn : ℕ → ℝ := fun n ↦ R * (1 - ((n : ℝ) + 2)⁻¹)
      have hrn_pos : ∀ n, 0 < rn n := fun n ↦
        mul_pos hR (sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith)))
      have hrn_lt : ∀ n, rn n < R := fun n ↦ by
        nlinarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
      have hrn_lim : Tendsto rn atTop (𝓝 R) := by
        simpa [rn] using (tendsto_const_nhds (x := R)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      refine tendsto_nhds_unique ((tendsto_setIntegral_ball_of_integrableOn a hΔφu_int hrn_lt
        hrn_lim).congr fun n ↦ ?_) (by simpa only [finrank_euclideanSpace_fin, Nat.reduceSub] using
          tendsto_setIntegral_sphere_flux_of_continuousOn a hR hWu_cont hrn_pos hrn_lt hrn_lim)
      obtain ⟨χ, hχ_sm, -, hχ_one, -, hχ_supp⟩ :=
        (isCompact_closedBall a (rn n)).exists_contDiff_cutoff isOpen_ball
          (closedBall_subset_ball (hrn_lt n))
      have hχW_c1 : ContDiff ℝ 1 (fun x ↦ χ x • W u x) :=
        hWu_c1.contDiff_smul_of_tsupport_subset isOpen_ball
          (hχ_sm.of_le (by simp)).contDiffOn hχ_supp
      have hχW_eq : ∀ x ∈ Metric.closedBall a (rn n), (fun y ↦ χ y • W u y) =ᶠ[𝓝 x] W u :=
        fun x hx ↦ eventuallyEq_of_mem (isOpen_interior.mem_nhds (hχ_one hx)) fun y hy ↦ by
          simp [Set.mem_singleton_iff.1 (Set.mem_preimage.1 (interior_subset hy))]
      have hgg := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere
        (E := EuclideanSpace ℝ (Fin 2)) (by simp) a (hrn_pos n) hχW_c1
      simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at hgg
      calc ∫ x in Metric.ball a (rn n), -(Δ φf x * u x)
          = ∫ x in Metric.ball a (rn n), LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
              (fderiv ℝ (fun y ↦ χ y • W u y) x : _ →ₗ[ℝ] _) :=
            setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
              rw [(hχW_eq x (ball_subset_closedBall hx)).fderiv_eq,
                hWu_div x (ball_subset_ball (hrn_lt n).le hx)]
        _ = ∫ y in Metric.sphere a (rn n), ⟪χ y • W u y, (rn n)⁻¹ • (y - a)⟫_ℝ ∂μHE[1] := hgg
        _ = ∫ y in Metric.sphere a (rn n), ⟪W u y, (rn n)⁻¹ • (y - a)⟫_ℝ ∂μHE[1] :=
            setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
              rw [(hχW_eq y (sphere_subset_closedBall hy)).eq_of_nhds]
    have hWv_c1 : ContDiff ℝ 1 (W v) := contDiff_iff_contDiffAt.2 fun x ↦ by
      by_cases hxa : x = a
      · exact contDiffAt_const.congr_of_eventuallyEq (hW_zero v x fun h ↦
          (φ.tsupport_subset h).2 (by rw [hxa]; exact mem_closedBall_self hr))
      · exact hW_c1_at v x (hv_harm x hxa).1
    have hIv : ∀ ρ > 0, ∫ x in Metric.ball a ρ, -(Δ φf x * v x) =
        ∫ y in Metric.sphere a ρ, ⟪W v y, ρ⁻¹ • (y - a)⟫_ℝ ∂μHE[1] := fun ρ hρ ↦ by
      have hgg := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere
        (E := EuclideanSpace ℝ (Fin 2)) (by simp) a hρ hWv_c1
      simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at hgg
      rw [← hgg]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ (?_ : _ = _).symm
      by_cases hxa : x = a
      · exact hW_div_zero v x fun h ↦
          (φ.tsupport_subset h).2 (by rw [hxa]; exact mem_closedBall_self hr)
      · exact hW_div_harm v x (hv_harm x hxa)
    have hIuv_R : ∫ x in Metric.ball a R, -(Δ φf x * u x) =
        ∫ x in Metric.ball a R, -(Δ φf x * v x) := by
      rw [hIu, hIv R hR]
      exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
        simp only [W, inner_sub_left, real_inner_smul_left, hu_val y hy, hv_val y hy,
          hu_grad y hy, hv_grad y hy]
    have hIv_R1 : ∫ x in Metric.ball a (R + 1), -(Δ φf x * v x) = 0 := by
      rw [hIv (R + 1) (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [(hW_zero v y fun h ↦ by
        linarith [mem_ball_iff_norm.1 (φ.tsupport_subset h).1,
          mem_sphere_iff_norm.1 hy]).eq_of_nhds]; simp
    have hΔφw_int := hInt_neg_mul w (R + 1) fun x _ ↦ by
      classical
      exact if hxΩ : x ∈ Ωset then Or.inr (hw_cont.continuousAt (hΩ_open.mem_nhds hxΩ))
        else Or.inl fun h ↦ hxΩ (φ.tsupport_subset h)
    have hΔφv_int := hInt_neg_mul v (R + 1) fun x _ ↦
      if hxa : x = a then Or.inl fun h ↦
        (φ.tsupport_subset h).2 (by rw [hxa]; exact mem_closedBall_self hr)
      else Or.inr (hv_harm x hxa).1.continuousAt
    have hsplit : Metric.ball a (R + 1) =
        Metric.ball a R ∪ (Metric.ball a (R + 1) \ Metric.ball a R) :=
      (union_sdiff_cancel (ball_subset_ball (by linarith))).symm
    have hneg_zero : ∫ x, -(Δ φf x * w x) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball a (R + 1))
          (fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦
                hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h)).1,
              zero_mul, neg_zero]),
        hsplit, setIntegral_union disjoint_sdiff_self_right
          (measurableSet_ball.diff measurableSet_ball)
          (hΔφw_int.mono_set (ball_subset_ball (by linarith))) (hΔφw_int.mono_set sdiff_subset)]
      have h1 : ∫ x in Metric.ball a R, -(Δ φf x * w x) =
          ∫ x in Metric.ball a R, -(Δ φf x * v x) :=
        (setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          simp [w, mem_ball_iff_norm.1 hx]).trans hIuv_R
      have h2 : ∫ x in Metric.ball a (R + 1) \ Metric.ball a R, -(Δ φf x * w x) =
          ∫ x in Metric.ball a (R + 1) \ Metric.ball a R, -(Δ φf x * v x) :=
        setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ by
          simp [w, mem_ball_iff_norm.not.1 hx.2]
      rw [h1, h2, ← setIntegral_union disjoint_sdiff_self_right
        (measurableSet_ball.diff measurableSet_ball)
        (hΔφv_int.mono_set (ball_subset_ball (by linarith))) (hΔφv_int.mono_set sdiff_subset),
        ← hsplit, hIv_R1]
    simp only [smul_eq_mul]; rw [integral_neg] at hneg_zero; linarith
  have hw_harm : HarmonicOnNhd w Ω := (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn hw_cont).2 hw_weak
  have hΩ_preconn : IsPreconnected Ωset := by
    let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ a + p.1 • InnerProductSpace.polarUnitVec p.2
    have hP_img : P '' (Ioo r (R + 1) ×ˢ univ) = Ωset := by
      ext x; constructor
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, -⟩, rfl⟩
        have hnorm : ‖P (ρ, θ) - a‖ = ρ := by
          simp [P, norm_smul, Real.norm_of_nonneg (hr.trans_lt hρ1).le,
            InnerProductSpace.norm_polarUnitVec]
        exact ⟨mem_ball_iff_norm.2 (hnorm.trans_lt hρ2),
          fun h ↦ by linarith [hnorm, hρ1, mem_closedBall_iff_norm.1 h]⟩
      · intro hx
        let z : ℂ := ⟨(x - a) 0, (x - a) 1⟩
        have hz_norm : ‖z‖ = ‖x - a‖ := by
          have hsq : ‖z‖ ^ 2 = ‖x - a‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
            simp [z, Fin.sum_univ_two, sq]
          nlinarith [norm_nonneg z, norm_nonneg (x - a)]
        refine ⟨(‖x - a‖, Complex.arg z),
          ⟨⟨not_le.1 (mt mem_closedBall_iff_norm.2 hx.2), mem_ball_iff_norm.1 hx.1⟩, trivial⟩, ?_⟩
        ext i; fin_cases i
        · have h := Complex.norm_mul_cos_arg z; rw [hz_norm] at h
          change a 0 + ‖x - a‖ * Real.cos (Complex.arg z) = x 0
          have : (x - a) 0 = x 0 - a 0 := rfl; linarith
        · have h := Complex.norm_mul_sin_arg z; rw [hz_norm] at h
          change a 1 + ‖x - a‖ * Real.sin (Complex.arg z) = x 1
          have : (x - a) 1 = x 1 - a 1 := rfl; linarith
    rw [← hP_img]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image P
      (continuous_const.add (continuous_fst.smul
        ((InnerProductSpace.contDiff_polarUnitVec (n := 0)).continuous.comp
          continuous_snd))).continuousOn
  let z₀ : EuclideanSpace ℝ (Fin 2) := a + (R + 1 / 2) • InnerProductSpace.polarUnitVec 0
  have hz₀_norm : ‖z₀ - a‖ = R + 1 / 2 := by
    simp [z₀, norm_smul, InnerProductSpace.norm_polarUnitVec]; linarith
  have heq_Ω : EqOn w v Ωset :=
    hw_harm.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hv_harm.mono hΩ_sub_compl).analyticOnNhd hΩ_preconn
      ⟨mem_ball_iff_norm.2 (by linarith), fun h ↦ by linarith [mem_closedBall_iff_norm.1 h]⟩
      (eventuallyEq_of_mem
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (by change R < ‖z₀ - a‖; linarith))
        fun y (hy : R < ‖y - a‖) ↦ by dsimp only [w]; split_ifs with h <;> [linarith; rfl])
  intro x hx
  simpa [w, mem_ball_iff_norm.1 hx.1] using heq_Ω ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩

end HarmonicCauchyContinuation

end PlanarPDE
