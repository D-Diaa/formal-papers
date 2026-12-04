module

public import PaperLib.Geometry.IsotropicConvex.HessianBrascampLieb
public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moment Measure Maps, Radial Cutoffs, and the Moment Stein Kernel

Coordinate-free, 100% theory (under standard Lean axioms) of smooth radial cutoffs
`momentMeasureCutoff`, multivariate
divergence integration by parts on $E$ and under Boltzmann–Gibbs potential measures
$\mathrm{d}\nu_\psi(y) = \mathrm{e}^{-\psi(y)}\,\mathrm{d}y$, the pointwise Monge–Ampère identity
$\mathrm{e}^{-\psi} = (\mathrm{e}^{-V} \circ \nabla\psi)\det\nabla^2\psi$, linear ball-growth of
$\int_{B(0, R)} \mathrm{tr}((\nabla^2\psi)^{-1})\,\mathrm{d}\nu_\psi$ via the globally injective
mixed coordinate map `momentMapCoordMap`, vanishing of cutoff inverse-Hessian carré du champ error
terms, centeredness, the Stein kernel `momentSteinKernel`, and the covariance identity
$\int_E \nabla^2\psi\,\mathrm{d}\nu_\psi = \Sigma_\mu$.

## Main declarations

- `MeasureTheory.momentMeasureCutoff`, `MeasureTheory.momentMeasureCutoff_def`,
  `MeasureTheory.momentMeasureCutoff_zero_apply`, `MeasureTheory.momentMeasureCutoff_nonneg`,
  `MeasureTheory.momentMeasureCutoff_le_one`,
  `MeasureTheory.momentMeasureCutoff_one_of_norm_le`,
  `MeasureTheory.momentMeasureCutoff_zero_of_norm_ge`,
  `MeasureTheory.contDiff_momentMeasureCutoff`,
  `MeasureTheory.tsupport_momentMeasureCutoff_subset`,
  `MeasureTheory.hasCompactSupport_momentMeasureCutoff`,
  `MeasureTheory.tendsto_momentMeasureCutoff`,
  `MeasureTheory.gradient_momentMeasureCutoff_eq_zero_of_notMem_closedBall`,
  `MeasureTheory.exists_bound_gradient_momentMeasureCutoff`.
- `MeasureTheory.integral_trace_fderiv_eq_zero`,
  `MeasureTheory.integral_inner_gradient_eq_trace_fderiv_of_compact`,
  `MeasureTheory.integral_inner_gradient_eq_trace_potentialMeasure_of_compact`,
  `MeasureTheory.integral_inner_gradient_eq_trace_potentialMeasure_of_bdd`.
- `MeasureTheory.potentialHessian_det_pos`,
  `MeasureTheory.continuous_potentialHessian_det`,
  `MeasureTheory.continuous_inner_potentialHessianInv`,
  `MeasureTheory.inner_le_trace_mul_norm_sq_of_isSymmetric_nonneg`,
  `MeasureTheory.potentialCarreDuChamp_le_trace_potentialHessianInv_mul_sq_norm_gradient`,
  `MeasureTheory.strictMono_gradient_of_pos_hessian`,
  `MeasureTheory.injective_gradient_of_pos_hessian`.
- `MeasureTheory.momentMapCoordMap`, `MeasureTheory.momentMapCoordMap_apply`,
  `MeasureTheory.injective_momentMapCoordMap`,
  `MeasureTheory.det_fderiv_momentMapCoordMap`.
- `MeasureTheory.mongeAmpere_eq_of_momentMap`,
  `MeasureTheory.exists_bound_setIntegral_trace_potentialHessianInv_closedBall`,
  `MeasureTheory.tendsto_integral_mul_sq_potentialCarreDuChamp_momentMeasureCutoff`,
  `MeasureTheory.isCenteredMeasure_of_momentMap`.
- `MeasureTheory.momentSteinKernel`, `MeasureTheory.momentSteinKernel_gradient`,
  `MeasureTheory.isSteinKernel_momentSteinKernel`,
  `MeasureTheory.integral_hsNormSq_momentSteinKernel`,
  `MeasureTheory.integral_potentialHessian_eq_measureCovarianceOp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma contDiff_gradient_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (gradient ψ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hψ.fderiv_right (by norm_num))

private lemma norm_gradient_le_of_mapsTo_bounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} {ψ : E → ℝ}
    (hK_bdd : Bornology.IsBounded K) (hmaps : MapsTo (gradient ψ) univ K) :
    ∃ R_K : ℝ, 0 ≤ R_K ∧ ∀ y : E, ‖gradient ψ y‖ ≤ R_K := by
  obtain ⟨R_K0, hRK0⟩ := hK_bdd.subset_closedBall (0 : E)
  refine ⟨max R_K0 0, le_max_right _ _, fun y ↦ ?_⟩
  have hmem : gradient ψ y ∈ Metric.closedBall (0 : E) R_K0 := hRK0 (hmaps (mem_univ y))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left _ _)

private lemma linearMap_trace_eq_sum_inner {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E A = ∑ i : ι, ⟪b i, A (b i)⟫ := by
  simpa using LinearMap.trace_adjoint_comp_eq_sum_inner LinearMap.id A b

private lemma trace_potentialHessianInv_eq_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (ψ : E → ℝ) (b : OrthonormalBasis ι ℝ E) (y : E) :
    LinearMap.trace ℝ E (potentialHessianInv ψ y) =
      ∑ i : ι, ⟪potentialHessianInv ψ y (b i), b i⟫ := by
  rw [linearMap_trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

private lemma clm_trace_eq_sum_inner {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E A.toLinearMap = ∑ i : ι, ⟪b i, A (b i)⟫ :=
  linearMap_trace_eq_sum_inner A.toLinearMap b

private lemma linearMap_trace_inner_smulRight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u w : E) :
    LinearMap.trace ℝ E ((InnerProductSpace.toDual ℝ E u).smulRight w).toLinearMap = ⟪w, u⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [clm_trace_eq_sum_inner _ b]
  simp_rw [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_right, mul_comm ⟪u, _⟫]
  simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner w u

private lemma continuous_trace_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F) :
    Continuous (fun y : E ↦ LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap) := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [clm_trace_eq_sum_inner _ b]
  have hDF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  fun_prop

private lemma fderiv_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} {F : E → E} (hψ : ContDiff ℝ 1 ψ)
    (hF : ContDiff ℝ 1 F) (y : E) :
    fderiv ℝ (fun z : E ↦ Real.exp (-ψ z) • F z) y =
      Real.exp (-ψ y) • fderiv ℝ F y -
        (Real.exp (-ψ y) • (InnerProductSpace.toDual ℝ E (gradient ψ y)).smulRight (F y)) := by
  have hψy := (hψ.differentiable one_ne_zero y).hasFDerivAt
  have hexp : HasFDerivAt (fun z : E ↦ Real.exp (-ψ z))
      ((-Real.exp (-ψ y)) • InnerProductSpace.toDual ℝ E (gradient ψ y)) y := by
    convert hψy.neg.exp using 1; ext v; simp [gradient]
  change fderiv ℝ ((fun z : E ↦ Real.exp (-ψ z)) • F) y = _
  rw [(hexp.smul (hF.differentiable one_ne_zero y).hasFDerivAt).fderiv]
  ext v; simp [smul_smul, sub_eq_add_neg]

private lemma trace_fderiv_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} {F : E → E} (hψ : ContDiff ℝ 1 ψ)
    (hF : ContDiff ℝ 1 F) (y : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z : E ↦ Real.exp (-ψ z) • F z) y).toLinearMap =
      Real.exp (-ψ y) * (LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap - ⟪F y, gradient ψ y⟫) := by
  rw [fderiv_exp_neg_smul hψ hF y, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul, map_sub,
    map_smul, map_smul, linearMap_trace_inner_smulRight, smul_eq_mul, smul_eq_mul, mul_sub]

/-! ### 1. Smooth Radial Cutoffs -/

section Cutoffs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard smooth radial cutoff $\chi_k(y) = \varphi(y / (k + 1))$ built from the canonical
unit-scale bump function `default : ContDiffBump (0 : E)` (`rIn = 1`, `rOut = 2`). -/
def momentMeasureCutoff (k : ℕ) (y : E) : ℝ :=
  ((default : ContDiffBump (0 : E)) : E → ℝ) (((k : ℝ) + 1)⁻¹ • y)

/-- Definitional unfolding of `MeasureTheory.momentMeasureCutoff`. -/
theorem momentMeasureCutoff_def (k : ℕ) (y : E) :
    momentMeasureCutoff k y =
      ((default : ContDiffBump (0 : E)) : E → ℝ) (((k : ℝ) + 1)⁻¹ • y) := rfl

@[simp, grind =]
theorem momentMeasureCutoff_zero_apply (k : ℕ) : momentMeasureCutoff k (0 : E) = 1 := by
  rw [momentMeasureCutoff_def, smul_zero]
  exact (default : ContDiffBump (0 : E)).one_of_mem_closedBall
    (Metric.mem_closedBall_self (default : ContDiffBump (0 : E)).rIn_pos.le)

/-- Nonnegativity of `momentMeasureCutoff`. -/
theorem momentMeasureCutoff_nonneg (k : ℕ) (y : E) : 0 ≤ momentMeasureCutoff k y :=
  (default : ContDiffBump (0 : E)).nonneg

/-- Upper bound `momentMeasureCutoff k y ≤ 1`. -/
theorem momentMeasureCutoff_le_one (k : ℕ) (y : E) : momentMeasureCutoff k y ≤ 1 :=
  (default : ContDiffBump (0 : E)).le_one

/-- `momentMeasureCutoff k y = 1` whenever `‖y‖ ≤ k + 1`. -/
theorem momentMeasureCutoff_one_of_norm_le (k : ℕ) {y : E} (hy : ‖y‖ ≤ (k : ℝ) + 1) :
    momentMeasureCutoff k y = 1 := by
  apply (default : ContDiffBump (0 : E)).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  change ((k : ℝ) + 1)⁻¹ * ‖y‖ ≤ (1 : ℝ)
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

/-- `momentMeasureCutoff k y = 0` whenever `2 * (k + 1) ≤ ‖y‖`. -/
theorem momentMeasureCutoff_zero_of_norm_ge (k : ℕ) {y : E} (hy : 2 * ((k : ℝ) + 1) ≤ ‖y‖) :
    momentMeasureCutoff k y = 0 := by
  apply (default : ContDiffBump (0 : E)).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  change (2 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ * ‖y‖
  have h1 : ((k : ℝ) + 1)⁻¹ * (2 * ((k : ℝ) + 1)) = 2 := by field_simp
  exact h1 ▸ mul_le_mul_of_nonneg_left hy (by positivity)

/-- Smoothness of `momentMeasureCutoff k` at every regularity order `n : ℕ∞`. -/
theorem contDiff_momentMeasureCutoff {n : ℕ∞} (k : ℕ) :
    ContDiff ℝ n (momentMeasureCutoff k : E → ℝ) :=
  (default : ContDiffBump (0 : E)).contDiff.comp (contDiff_const.smul contDiff_id)

/-- Support containment `tsupport (momentMeasureCutoff k) ⊆ closedBall 0 (2 * (k + 1))`. -/
theorem tsupport_momentMeasureCutoff_subset (k : ℕ) :
    tsupport (momentMeasureCutoff k : E → ℝ) ⊆
      Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1)) := by
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlt
  exact hy (momentMeasureCutoff_zero_of_norm_ge k hlt.le)

/-- Compact support of `momentMeasureCutoff k` in finite dimensions. -/
theorem hasCompactSupport_momentMeasureCutoff [FiniteDimensional ℝ E] (k : ℕ) :
    HasCompactSupport (momentMeasureCutoff k : E → ℝ) :=
  (isCompact_closedBall (0 : E) (2 * ((k : ℝ) + 1))).of_isClosed_subset isClosed_closure
    (tsupport_momentMeasureCutoff_subset k)

/-- Pointwise convergence `momentMeasureCutoff k y → 1` as `k → ∞`. -/
theorem tendsto_momentMeasureCutoff (y : E) :
    Tendsto (fun k : ℕ ↦ momentMeasureCutoff k y) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨K, hK⟩ := exists_nat_gt ‖y‖
  filter_upwards [eventually_ge_atTop K] with k hk
  exact (momentMeasureCutoff_one_of_norm_le k
    (hK.le.trans (le_trans (Nat.cast_le.mpr hk) (by linarith)))).symm

/-- Outside `closedBall 0 (2 * (k + 1))`, `gradient (momentMeasureCutoff k)` vanishes. -/
theorem gradient_momentMeasureCutoff_eq_zero_of_notMem_closedBall [CompleteSpace E] (k : ℕ)
    {y : E} (hy : y ∉ Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1))) :
    gradient (momentMeasureCutoff k) y = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hy (tsupport_momentMeasureCutoff_subset k h),
    map_zero]

/-- Uniform gradient bound `‖gradient (momentMeasureCutoff k) y‖ ≤ C / (k + 1)` with vanishing
outside `closedBall 0 (2 * (k + 1))`. -/
theorem exists_bound_gradient_momentMeasureCutoff [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ y : E,
      ‖gradient (momentMeasureCutoff k : E → ℝ) y‖ ≤ C / ((k : ℝ) + 1) ∧
        (y ∉ Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1)) →
          gradient (momentMeasureCutoff k : E → ℝ) y = 0) := by
  let φ : E → ℝ := (default : ContDiffBump (0 : E))
  have hφ_diff : ContDiff ℝ 1 φ := (default : ContDiffBump (0 : E)).contDiff (n := 1)
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ_diff.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (gradient φ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (default : ContDiffBump (0 : E)).hasCompactSupport.isCompact fun x hx ↦ ?_
    by_contra hx'
    have hfd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx'
    exact hx (by simp [gradient, hfd])
  obtain ⟨C₀, hC₀⟩ := hgrad_supp.exists_bound_of_continuous hgrad_cont
  refine ⟨max C₀ 0, le_max_right _ _, fun k y ↦ ⟨?_,
    gradient_momentMeasureCutoff_eq_zero_of_notMem_closedBall k⟩⟩
  let c : ℝ := ((k : ℝ) + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hcomp : HasFDerivAt (fun z : E ↦ φ (c • z)) (c • fderiv ℝ φ (c • y)) y := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using
      ((hφ_diff.differentiable one_ne_zero (c • y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_smul c)
  have hgrad_k : gradient (momentMeasureCutoff k : E → ℝ) y = c • gradient φ (c • y) := by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left]
    change fderiv ℝ (fun z : E ↦ φ (c • z)) y v = ⟪c • gradient φ (c • y), v⟫
    rw [hcomp.fderiv, smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
      inner_gradient_left]
  rw [hgrad_k, norm_smul, Real.norm_of_nonneg hc_pos.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC₀ (c • y)).trans (le_max_left _ _)) hc_pos.le

end Cutoffs

/-! ### 2. Multivariate Divergence Integration by Parts -/

section DivergenceIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_potentialMeasure_eq {ψ : E → ℝ} (hψ : Continuous ψ) (h : E → ℝ) :
    ∫ y, h y ∂(potentialMeasure ψ) = ∫ y, Real.exp (-ψ y) * h y := by
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (-ψ y))) := by fun_prop
  rw [potentialMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with y; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

/-- **Multivariate divergence theorem on $E$**: if $G \colon E \to E$ is $C^1$ with both
`G` and `fderiv ℝ G` integrable on Lebesgue volume, then
$\int_E \mathrm{tr}(DG(y))\,\mathrm{d}y = 0$. -/
theorem integral_trace_fderiv_eq_zero {G : E → E} (hG_diff : ContDiff ℝ 1 G)
    (hG_int : Integrable G volume) (hDG_int : Integrable (fderiv ℝ G) volume) :
    ∫ y : E, LinearMap.trace ℝ E (fderiv ℝ G y).toLinearMap = 0 := by
  cases hd : Module.finrank ℝ E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have htr : ∀ y : E, LinearMap.trace ℝ E (fderiv ℝ G y).toLinearMap = 0 := fun y ↦ by
      rw [clm_trace_eq_sum_inner _ ((stdOrthonormalBasis ℝ E).reindex (finCongr hd))]; simp
    simp [htr]
  | succ m =>
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
    let φ_equiv : (Fin (m + 1) → ℝ) ≃ᵐ E :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).trans b.repr.symm.toMeasurableEquiv
    let φ : (Fin (m + 1) → ℝ) → E := φ_equiv
    have hφ_eq (u : Fin (m + 1) → ℝ) : φ u = ∑ j, u j • b j := by
      apply b.repr.injective; ext j; simp [φ, φ_equiv, Pi.single_apply]
    have hmp : MeasurePreserving φ volume volume :=
      b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (m + 1)))
    have hint_i (i : Fin (m + 1)) : Integrable (fun y : E ↦ ⟪b i, fderiv ℝ G y (b i)⟫) volume := by
      refine hDG_int.norm.mono' ((continuous_const.inner
        ((hG_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul (b.orthonormal.1 i).le
        (by simpa [b.orthonormal.1 i] using (fderiv ℝ G y).le_opNorm (b i))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hint_Gi (i : Fin (m + 1)) : Integrable (fun y : E ↦ ⟪b i, G y⟫) volume :=
      hG_int.norm.mono' (continuous_const.inner hG_diff.continuous).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]))
    simp_rw [clm_trace_eq_sum_inner _ b]
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let inv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    have hmp_pi : MeasurePreserving inv (volume.prod volume) volume :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i).symm
    have hint_p0 :
        Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ⟪b i, G (φ (inv p))⟫) (volume.prod volume) :=
      (hmp_pi.integrable_comp_emb inv.measurableEmbedding).mpr
        ((hmp.integrable_comp_emb φ_equiv.measurableEmbedding).mpr (hint_Gi i))
    have hint_p1 :
        Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ⟪b i, fderiv ℝ G (φ (inv p)) (b i)⟫)
          (volume.prod volume) :=
      (hmp_pi.integrable_comp_emb inv.measurableEmbedding).mpr
        ((hmp.integrable_comp_emb φ_equiv.measurableEmbedding).mpr (hint_i i))
    have hlin (z : Fin m → ℝ) (t s : ℝ) :
        φ (i.insertNth s z) = φ (i.insertNth t z) + (s - t) • b i := by
      refine eq_add_of_sub_eq' ?_
      rw [hφ_eq, hφ_eq, ← Finset.sum_sub_distrib]; simp_rw [← sub_smul]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [Fin.insertNth_apply_succAbove])
        fun hi ↦ absurd (Finset.mem_univ i) hi]; simp
    have hderiv (z : Fin m → ℝ) (t : ℝ) :
        HasDerivAt (fun s : ℝ ↦ ⟪b i, G (φ (i.insertNth s z))⟫)
          ⟪b i, fderiv ℝ G (φ (i.insertNth t z)) (b i)⟫ t := by
      have hupd : HasDerivAt (fun s : ℝ ↦ φ (i.insertNth s z)) (b i) t := by
        rw [funext (hlin z t)]
        simpa using ((hasDerivAt_id t).sub_const t |>.smul_const (b i)).const_add
          (φ (i.insertNth t z))
      exact ((hasDerivAt_const t (b i)).inner ℝ
        (((hG_diff.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hupd)).congr_deriv
        (by simp)
    have hslice_zero :
        ∀ᵐ z : Fin m → ℝ, ∫ t : ℝ, ⟪b i, fderiv ℝ G (φ (i.insertNth t z)) (b i)⟫ = 0 := by
      filter_upwards [hint_p0.prod_left_ae, hint_p1.prod_left_ae] with z hz0 hz1
      exact integral_eq_zero_of_hasDerivAt_of_integrable (hderiv z) hz1 hz0
    rw [← hmp.integral_comp' (g := fun y ↦ ⟪b i, fderiv ℝ G y (b i)⟫),
      ← hmp_pi.integral_comp' (g := fun u ↦ ⟪b i, fderiv ℝ G (φ u) (b i)⟫),
      integral_prod_symm _ hint_p1]
    change (∫ z : Fin m → ℝ, ∫ t : ℝ, ⟪b i, fderiv ℝ G (φ (i.insertNth t z)) (b i)⟫) = 0
    rw [integral_congr_ae hslice_zero, integral_zero]

/-- **Weighted Boltzmann–Gibbs integration by parts for compactly supported $C^1$ vector
fields**: for any $C^1$ potential $\psi$ and compactly supported $C^1$ vector field
$F \colon E \to E$,
$$\int_E \mathrm{e}^{-\psi(y)} \langle F(y), \nabla\psi(y)\rangle\,\mathrm{d}y
  = \int_E \mathrm{e}^{-\psi(y)} \mathrm{tr}(DF(y))\,\mathrm{d}y.$$ -/
theorem integral_inner_gradient_eq_trace_fderiv_of_compact
    {ψ : E → ℝ} {F : E → E} (hψ : ContDiff ℝ 1 ψ) (hF : ContDiff ℝ 1 F)
    (hsupp : HasCompactSupport F) :
    ∫ y : E, Real.exp (-ψ y) * ⟪F y, gradient ψ y⟫ =
      ∫ y : E, Real.exp (-ψ y) * LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap := by
  let G : E → E := fun y ↦ Real.exp (-ψ y) • F y
  have hG_diff : ContDiff ℝ 1 G := hψ.neg.exp.smul hF
  have hG_supp : HasCompactSupport G := hsupp.smul_left
  have hzero := integral_trace_fderiv_eq_zero hG_diff
    (hG_diff.continuous.integrable_of_hasCompactSupport hG_supp)
    ((hG_diff.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hG_supp.fderiv ℝ))
  have hint_tr : Integrable
      (fun y ↦ Real.exp (-ψ y) * LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap) volume :=
    ((Real.continuous_exp.comp hψ.continuous.neg).mul (continuous_trace_fderiv hF))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        hsupp.isCompact fun y hy ↦ by
          by_contra hyc; simp [fderiv_of_notMem_tsupport ℝ hyc] at hy)
  have hint_inn : Integrable (fun y ↦ Real.exp (-ψ y) * ⟪F y, gradient ψ y⟫) volume := by
    have hgrad_cont : Continuous (gradient ψ) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
    exact ((Real.continuous_exp.comp hψ.continuous.neg).mul (hF.continuous.inner hgrad_cont))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        hsupp.isCompact fun y hy ↦ by
          by_contra hyc; simp [image_eq_zero_of_notMem_tsupport hyc] at hy)
  have hdiff_zero :
      (∫ y : E, Real.exp (-ψ y) * LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap) -
        ∫ y : E, Real.exp (-ψ y) * ⟪F y, gradient ψ y⟫ = 0 := by
    rw [← integral_sub hint_tr hint_inn]
    refine hzero.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) |>.symm
    dsimp only [G]; rw [trace_fderiv_exp_neg_smul hψ hF y, mul_sub]
  linarith

/-- Formulation of compact-support integration by parts in `potentialMeasure ψ`. -/
theorem integral_inner_gradient_eq_trace_potentialMeasure_of_compact
    {ψ : E → ℝ} {F : E → E} (hψ : ContDiff ℝ 1 ψ) (hF : ContDiff ℝ 1 F)
    (hsupp : HasCompactSupport F) :
    ∫ y, ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ) =
      ∫ y, LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap ∂(potentialMeasure ψ) := by
  rw [integral_potentialMeasure_eq hψ.continuous, integral_potentialMeasure_eq hψ.continuous]
  exact integral_inner_gradient_eq_trace_fderiv_of_compact hψ hF hsupp

/-- **Bounded $C^1$ integration by parts under `potentialMeasure ψ`**: if $\nu_\psi$ is finite,
$\nabla\psi$ is bounded on $E$, and $F \in C^1(E; E)$ has bounded values and derivative, then
$\int_E \langle F, \nabla\psi\rangle\,\mathrm{d}\nu_\psi =
\int_E \mathrm{tr}(DF)\,\mathrm{d}\nu_\psi$. -/
theorem integral_inner_gradient_eq_trace_potentialMeasure_of_bdd
    {ψ : E → ℝ} {F : E → E} {R_K B₀ B₁ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) [IsFiniteMeasure (potentialMeasure ψ)]
    (hgrad_bdd : ∀ y : E, ‖gradient ψ y‖ ≤ R_K) (hF : ContDiff ℝ 1 F)
    (hF_bdd : ∀ y : E, ‖F y‖ ≤ B₀) (hDF_bdd : ∀ y : E, ‖fderiv ℝ F y‖ ≤ B₁) :
    ∫ y, ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ) =
      ∫ y, LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap ∂(potentialMeasure ψ) := by
  have hgrad_cont : Continuous (gradient ψ) := (contDiff_gradient_two hψ).continuous
  obtain ⟨C_g, hCg_nn, hg_le⟩ := exists_bound_gradient_momentMeasureCutoff (E := E)
  let R₀ := max R_K 0; let b₀ := max B₀ 0; let b₁ := max B₁ 0
  have htr_le (y : E) :
      |LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap| ≤ (Module.finrank ℝ E : ℝ) * b₁ := by
    let b := stdOrthonormalBasis ℝ E
    rw [clm_trace_eq_sum_inner _ b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin (Module.finrank ℝ E), |⟪b i, fderiv ℝ F y (b i)⟫|
        ≤ ∑ _i : Fin (Module.finrank ℝ E), b₁ := Finset.sum_le_sum fun i _ ↦
          (abs_real_inner_le_norm _ _).trans <| (mul_le_mul (b.orthonormal.1 i).le
            (((fderiv ℝ F y).le_opNorm (b i)).trans (by
              rw [b.orthonormal.1 i, mul_one]; exact (hDF_bdd y).trans (le_max_left _ _)))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul b₁)
      _ = (Module.finrank ℝ E : ℝ) * b₁ := by simp
  have htr_cont : Continuous (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap) :=
    continuous_trace_fderiv hF
  have hgrad_cut_cont (k : ℕ) : Continuous (gradient (momentMeasureCutoff k : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_momentMeasureCutoff k (n := 1)).continuous_fderiv one_ne_zero)
  have hcut_inner_bound (k : ℕ) (y : E) :
      |⟪gradient (momentMeasureCutoff k : E → ℝ) y, F y⟫| ≤ (C_g * b₀) / ((k : ℝ) + 1) :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (hg_le k y).1 ((hF_bdd y).trans (le_max_left _ _)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
  have hLHS_tend : Tendsto (fun k : ℕ ↦
      ∫ y, momentMeasureCutoff k y * ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ))
      atTop (𝓝 (∫ y, ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ b₀ * R₀)
      (fun k ↦ ((contDiff_momentMeasureCutoff k (n := 1)).continuous.mul
        (hF.continuous.inner hgrad_cont)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (momentMeasureCutoff_nonneg k y)]
      exact (mul_le_mul (momentMeasureCutoff_le_one k y) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((hF_bdd y).trans (le_max_left _ _)) ((hgrad_bdd y).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa using (tendsto_momentMeasureCutoff y).mul_const _
  have hRHS_eq (k : ℕ) :
      ∫ y, momentMeasureCutoff k y * ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ) =
        ∫ y, momentMeasureCutoff k y *
            LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap ∂(potentialMeasure ψ) +
          ∫ y, ⟪gradient (momentMeasureCutoff k : E → ℝ) y, F y⟫ ∂(potentialMeasure ψ) := by
    let G : E → E := fun z ↦ momentMeasureCutoff k z • F z
    have hibp := integral_inner_gradient_eq_trace_potentialMeasure_of_compact
      (ψ := ψ) (F := G) (hψ.of_le one_le_two)
      ((contDiff_momentMeasureCutoff k (n := 1)).smul hF)
      ((hasCompactSupport_momentMeasureCutoff k).smul_right)
    have htr (y : E) : LinearMap.trace ℝ E (fderiv ℝ G y).toLinearMap =
        momentMeasureCutoff k y * LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap +
          ⟪gradient (momentMeasureCutoff k : E → ℝ) y, F y⟫ := by
      have hG_fd : fderiv ℝ G y = momentMeasureCutoff k y • fderiv ℝ F y +
          (InnerProductSpace.toDual ℝ E
            (gradient (momentMeasureCutoff k) y)).smulRight (F y) := by
        have h1 :=
          ((contDiff_momentMeasureCutoff k (n := 1)).differentiable one_ne_zero y).hasFDerivAt
        change fderiv ℝ ((momentMeasureCutoff k : E → ℝ) • F) y = _
        rw [(h1.smul (hF.differentiable one_ne_zero y).hasFDerivAt).fderiv]
        ext w; simp [gradient, add_comm]
      rw [hG_fd, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
        map_smul, smul_eq_mul, linearMap_trace_inner_smulRight, real_inner_comm]
    have hint1 : Integrable (fun y ↦ momentMeasureCutoff k y *
        LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap) (potentialMeasure ψ) :=
      Integrable.of_bound
        ((contDiff_momentMeasureCutoff k (n := 1)).continuous.mul htr_cont).aestronglyMeasurable
        ((Module.finrank ℝ E : ℝ) * b₁) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (momentMeasureCutoff_nonneg k y)]
          exact (mul_le_mul (momentMeasureCutoff_le_one k y) (htr_le y) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _))
    have hint2 : Integrable (fun y ↦ ⟪gradient (momentMeasureCutoff k : E → ℝ) y, F y⟫)
          (potentialMeasure ψ) :=
      Integrable.of_bound ((hgrad_cut_cont k).inner hF.continuous).aestronglyMeasurable
        ((C_g * b₀) / ((k : ℝ) + 1)) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hcut_inner_bound k y)
    rw [show (∫ y, momentMeasureCutoff k y * ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ)) =
        ∫ y, ⟪G y, gradient ψ y⟫ ∂(potentialMeasure ψ) from
      integral_congr_ae (ae_of_all _ fun y ↦ by simp [G]), hibp]
    simp_rw [htr]; exact integral_add hint1 hint2
  have hRHS_t1 : Tendsto (fun k : ℕ ↦
      ∫ y, momentMeasureCutoff k y *
        LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap ∂(potentialMeasure ψ))
      atTop (𝓝 (∫ y, LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap ∂(potentialMeasure ψ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Module.finrank ℝ E : ℝ) * b₁)
      (fun k ↦ ((contDiff_momentMeasureCutoff k (n := 1)).continuous.mul
        htr_cont).aestronglyMeasurable) (integrable_const _) (fun k ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (momentMeasureCutoff_nonneg k y)]
      exact (mul_le_mul (momentMeasureCutoff_le_one k y) (htr_le y) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · simpa using (tendsto_momentMeasureCutoff y).mul_const _
  have hRHS_t2 : Tendsto (fun k : ℕ ↦
      ∫ y, ⟪gradient (momentMeasureCutoff k : E → ℝ) y, F y⟫ ∂(potentialMeasure ψ))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ ((potentialMeasure ψ).real univ * (C_g * b₀)) /
        ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hbound (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [Real.norm_eq_abs]
    have hint_abs : Integrable (fun y ↦ |⟪gradient (momentMeasureCutoff k : E → ℝ) y, F y⟫|)
        (potentialMeasure ψ) :=
      Integrable.of_bound ((hgrad_cut_cont k).inner hF.continuous).abs.aestronglyMeasurable
        ((C_g * b₀) / ((k : ℝ) + 1)) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact hcut_inner_bound k y)
    refine abs_integral_le_integral_abs.trans
      ((integral_mono hint_abs (integrable_const _) (hcut_inner_bound k)).trans_eq ?_)
    rw [integral_const, smul_eq_mul]; ring
  simp_rw [hRHS_eq] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend (by simpa using hRHS_t1.add hRHS_t2)

end DivergenceIBP

/-! ### 3. Hessian Determinant, Injectivity of $\nabla\psi$, and Mixed Coordinate Map -/

section HessianGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positivity of $\det(\nabla^2\psi(y))$ for a $C^2$ potential with $\nabla^2\psi(y) \succ 0$. -/
theorem potentialHessian_det_pos {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    0 < (potentialHessian ψ y).det := by
  have hsym := potentialHessian_isSymmetric hψ y
  rw [hsym.det_eq_prod_eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)]
  refine Finset.prod_pos fun i _ ↦ ?_
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hbi_ne : b i ≠ 0 := fun h0 ↦ by
    have hnorm := b.orthonormal.1 i; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hpos := hpd (b i) hbi_ne
  rwa [hsym.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hpos

/-- Continuity of `y ↦ (potentialHessian ψ y).det` for $C^2$ potentials. -/
theorem continuous_potentialHessian_det {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun y : E ↦ (potentialHessian ψ y).det) := by
  let b := stdOrthonormalBasis ℝ E
  have hfd_cont : Continuous (fderiv ℝ (gradient ψ)) :=
    (contDiff_gradient_two hψ).continuous_fderiv one_ne_zero
  let M : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y i j ↦ ⟪b i, potentialHessian ψ y (b j)⟫
  have hM_cont : Continuous M := continuous_matrix fun i j ↦
    continuous_const.inner (hfd_cont.clm_apply continuous_const)
  have hdet (y : E) : (potentialHessian ψ y).det = (M y).det := by
    rw [← LinearMap.det_toMatrix b.toBasis (potentialHessian ψ y)]
    congr 1; ext i j
    simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  simp_rw [hdet]
  exact hM_cont.matrix_det

/-- Continuity of `y ↦ ⟪potentialHessianInv ψ y (u y), v y⟫` for $C^2$ potentials with
$\nabla^2\psi \succ 0$ everywhere and continuous vector fields `u, v : E → E`. -/
theorem continuous_inner_potentialHessianInv {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    {u v : E → E} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun y : E ↦ ⟪potentialHessianInv ψ y (u y), v y⟫) := by
  cases hd : Module.finrank ℝ E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    rw [show (fun y : E ↦ ⟪potentialHessianInv ψ y (u y), v y⟫) = 0 from by
      ext y; simp [Subsingleton.elim (u y) 0]]
    exact continuous_const
  | succ m =>
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
    have hfd_cont : Continuous (fderiv ℝ (gradient ψ)) :=
      (contDiff_gradient_two hψ).continuous_fderiv one_ne_zero
    let M : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun y j k ↦ ⟪b j, potentialHessian ψ y (b k)⟫
    have hM_cont : Continuous M := continuous_matrix fun j k ↦
      continuous_const.inner (hfd_cont.clm_apply continuous_const)
    have hHmat (y : E) : LinearMap.toMatrix b.toBasis b.toBasis (potentialHessian ψ y) = M y := by
      ext j k
      simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    have hdet_ne (y : E) : (M y).det ≠ 0 := by
      rw [← hHmat y, LinearMap.det_toMatrix b.toBasis]
      exact (potentialHessian_det_pos hψ (hpd y)).ne'
    have hinv_mat (y : E) : LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) =
        ((M y).det)⁻¹ • (M y).adjugate := by
      have hmul : LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) * M y = 1 := by
        rw [← hHmat y, ← LinearMap.toMatrix_comp,
          potentialHessianInv_comp_potentialHessian (injective_potentialHessian_of_pos (hpd y)),
          LinearMap.toMatrix_id]
      calc LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y)
          = LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) *
              (((M y).det)⁻¹ • ((M y).det • (1 : Matrix _ _ ℝ))) := by
              rw [smul_smul, inv_mul_cancel₀ (hdet_ne y), one_smul, Matrix.mul_one]
        _ = ((M y).det)⁻¹ • (LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) *
              (M y * (M y).adjugate)) := by rw [Matrix.mul_adjugate, Matrix.mul_smul]
        _ = ((M y).det)⁻¹ • (M y).adjugate := by rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
    have heq (y : E) : ⟪potentialHessianInv ψ y (u y), v y⟫ =
        ((M y).det)⁻¹ * ∑ k, ∑ j, (M y).adjugate j k * ⟪b k, u y⟫ * ⟪b j, v y⟫ := by
      have hbil : ⟪potentialHessianInv ψ y (u y), v y⟫ =
          ∑ k, ∑ j, ⟪b k, u y⟫ * ⟪b j, v y⟫ * ⟪b j, potentialHessianInv ψ y (b k)⟫ := by
        conv_lhs => rw [← b.sum_repr' (u y), map_sum, sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, inner_smul_left, RCLike.conj_to_real]
        have hv_inner : ⟪potentialHessianInv ψ y (b k), v y⟫ =
            ∑ j, ⟪b j, v y⟫ * ⟪b j, potentialHessianInv ψ y (b k)⟫ := by
          conv_lhs => rw [← b.sum_repr' (v y), inner_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [inner_smul_right, real_inner_comm (potentialHessianInv ψ y (b k)) (b j)]
        rw [hv_inner, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hbil, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget := congrArg (fun N : Matrix _ _ ℝ ↦ N j k) (hinv_mat y)
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
        Matrix.smul_apply, smul_eq_mul] at hget
      rw [hget]; ring
    simp_rw [heq]
    refine (hM_cont.matrix_det.inv₀ hdet_ne).mul (continuous_finsetSum _ fun k _ ↦
      continuous_finsetSum _ fun j _ ↦ ?_)
    have hadj : Continuous (fun y : E ↦ (M y).adjugate j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp hM_cont.matrix_adjugate)
    exact (hadj.mul (continuous_const.inner hu)).mul (continuous_const.inner hv)

/-- For any self-adjoint positive-semidefinite operator $A$ on $E$,
$\langle A u, u\rangle \le \mathrm{tr}(A)\,\|u\|^2$. -/
theorem inner_le_trace_mul_norm_sq_of_isSymmetric_nonneg {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hpos : ∀ v : E, 0 ≤ ⟪A v, v⟫) (u : E) :
    ⟪A u, u⟫ ≤ LinearMap.trace ℝ E A * ‖u‖ ^ 2 := by
  let b := hA.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hev_nn (i : Fin (Module.finrank ℝ E)) :
      0 ≤ (hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i : ℝ) := by
    have h := hpos (b i)
    rwa [hA.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at h
  have htr : LinearMap.trace ℝ E A =
      ∑ i, (hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i : ℝ) := by
    rw [linearMap_trace_eq_sum_inner A b]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hA.apply_eigenvectorBasis rfl i, inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]; simp
  have hAu : ⟪A u, u⟫ =
      ∑ i, (hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i : ℝ) *
        ⟪b i, u⟫ ^ 2 := by
    calc ⟪A u, u⟫ = ∑ i, ⟪A u, b i⟫ * ⟪b i, u⟫ := (b.sum_inner_mul_inner (A u) u).symm
      _ = ∑ i, (hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i : ℝ) *
            ⟪b i, u⟫ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [hA u (b i), hA.apply_eigenvectorBasis rfl i, inner_smul_right,
            real_inner_comm u (b i), sq]; simp [b]; ring
  have hnorm : ‖u‖ ^ 2 = ∑ i, ⟪b i, u⟫ ^ 2 := by simpa only [sq] using (b.sum_sq_inner_right u).symm
  rw [htr, hAu, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hev_nn j) (Finset.mem_univ i)) (sq_nonneg _)

/-- Pointwise bound on `potentialCarreDuChamp`:
$\Gamma_\psi(f, f)(y) \le \mathrm{tr}(H(y)^{-1})\,\|\nabla f(y)\|^2$. -/
theorem potentialCarreDuChamp_le_trace_potentialHessianInv_mul_sq_norm_gradient
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (f : E → ℝ) :
    potentialCarreDuChamp ψ f f y ≤
      LinearMap.trace ℝ E (potentialHessianInv ψ y) * ‖gradient f y‖ ^ 2 := by
  rw [potentialCarreDuChamp_def]
  exact inner_le_trace_mul_norm_sq_of_isSymmetric_nonneg (potentialHessianInv_isSymmetric hψ y)
    (inner_potentialHessianInv_nonneg_of_pos hψ hpd) (gradient f y)

/-- Strict monotonicity of $\nabla\psi$ on $E$: for $y_1 \ne y_2$,
$\langle \nabla\psi(y_1) - \nabla\psi(y_2), y_1 - y_2\rangle > 0$. -/
theorem strictMono_gradient_of_pos_hessian {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    {y₁ y₂ : E} (hne : y₁ ≠ y₂) :
    0 < ⟪gradient ψ y₁ - gradient ψ y₂, y₁ - y₂⟫ := by
  let g : ℝ → ℝ := fun t ↦ ⟪gradient ψ (y₂ + t • (y₁ - y₂)), y₁ - y₂⟫
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ⟪potentialHessian ψ (y₂ + t • (y₁ - y₂)) (y₁ - y₂), y₁ - y₂⟫ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y₂ + s • (y₁ - y₂)) (y₁ - y₂) t := by
      simpa using (hasDerivAt_const t y₂).fun_add ((hasDerivAt_id t).smul_const (y₁ - y₂))
    have hgrad_diff :=
      ((contDiff_gradient_two hψ).differentiable one_ne_zero (y₂ + t • (y₁ - y₂))).hasFDerivAt
    exact ((hgrad_diff.comp_hasDerivAt t hline).inner ℝ
      (hasDerivAt_const t (y₁ - y₂))).congr_deriv (by simp [potentialHessian_apply])
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hg_deriv t).deriv]; exact hpd _ _ (sub_ne_zero.mpr hne)
  have h01 := hg_mono zero_lt_one
  dsimp only [g] at h01
  rw [zero_smul, add_zero, one_smul, add_sub_cancel] at h01
  rwa [inner_sub_left, sub_pos]

/-- Global injectivity of $\nabla\psi$ when $\psi$ is $C^2$ with strictly positive-definite
Hessian everywhere on $E$. -/
theorem injective_gradient_of_pos_hessian {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    Function.Injective (gradient ψ) := fun y₁ y₂ heq ↦ by
  by_contra hne
  have hpos := strictMono_gradient_of_pos_hessian hψ hpd hne
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- The mixed coordinate map $\Phi_i(y) = \langle y, b_i\rangle b_i + \sum_{j \ne i}
\langle \nabla\psi(y), b_j\rangle b_j$ associated to an orthonormal basis $b$ and index $i$. -/
def momentMapCoordMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : E → ℝ) (b : OrthonormalBasis ι ℝ E) (i : ι) (y : E) : E :=
  ⟪y, b i⟫ • b i + ∑ j ∈ Finset.univ.erase i, ⟪gradient ψ y, b j⟫ • b j

@[simp, grind =]
theorem momentMapCoordMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : E → ℝ) (b : OrthonormalBasis ι ℝ E) (i : ι) (y : E) :
    momentMapCoordMap ψ b i y =
      ⟪y, b i⟫ • b i + ∑ j ∈ Finset.univ.erase i, ⟪gradient ψ y, b j⟫ • b j := rfl

private lemma momentMapCoordMap_eq_proj_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : E → ℝ) (b : OrthonormalBasis ι ℝ E) (i : ι) (y : E) :
    momentMapCoordMap ψ b i y =
      ⟪y, b i⟫ • b i + (gradient ψ y - ⟪gradient ψ y, b i⟫ • b i) := by
  rw [momentMapCoordMap_apply]
  congr 1
  have hsum : gradient ψ y = ∑ j : ι, ⟪gradient ψ y, b j⟫ • b j := by
    simpa only [real_inner_comm] using (b.sum_repr' (gradient ψ y)).symm
  conv_rhs =>
    lhs
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [add_sub_cancel_left]

private lemma inner_momentMapCoordMap_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : E → ℝ) (b : OrthonormalBasis ι ℝ E) (i : ι) (y : E) :
    ⟪momentMapCoordMap ψ b i y, b i⟫ = ⟪y, b i⟫ := by
  rw [momentMapCoordMap_eq_proj_add, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    b.orthonormal.1 i, one_pow, mul_one, sub_self, add_zero]

private lemma inner_momentMapCoordMap_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : E → ℝ) (b : OrthonormalBasis ι ℝ E) {i j : ι} (hji : j ≠ i) (y : E) :
    ⟪momentMapCoordMap ψ b i y, b j⟫ = ⟪gradient ψ y, b j⟫ := by
  rw [momentMapCoordMap_eq_proj_add, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    b.orthonormal.2 hji.symm, mul_zero, zero_add, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, b.orthonormal.2 hji.symm, mul_zero, sub_zero]

/-- Global injectivity of `momentMapCoordMap ψ b i` when $\nabla^2\psi \succ 0$ everywhere. -/
theorem injective_momentMapCoordMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (b : OrthonormalBasis ι ℝ E) (i : ι) :
    Function.Injective (momentMapCoordMap ψ b i) := by
  intro y₁ y₂ hxy
  by_contra hne
  have h1 : ⟪y₁ - y₂, b i⟫ = 0 := by
    rw [inner_sub_left, ← inner_momentMapCoordMap_self ψ b i y₁,
      ← inner_momentMapCoordMap_self ψ b i y₂, hxy, sub_self]
  have h1' : ⟪b i, y₁ - y₂⟫ = 0 := by rwa [real_inner_comm]
  have h2 (j : ι) (hji : j ≠ i) : ⟪gradient ψ y₁ - gradient ψ y₂, b j⟫ = 0 := by
    rw [inner_sub_left, ← inner_momentMapCoordMap_ne ψ b hji y₁,
      ← inner_momentMapCoordMap_ne ψ b hji y₂, hxy, sub_self]
  have hzero : ⟪gradient ψ y₁ - gradient ψ y₂, y₁ - y₂⟫ = 0 := by
    rw [← b.sum_inner_mul_inner (gradient ψ y₁ - gradient ψ y₂) (y₁ - y₂)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; rw [h1', mul_zero]
    · rw [h2 j hji, zero_mul]
  exact (strictMono_gradient_of_pos_hessian hψ hpd hne).ne' hzero

private lemma hasFDerivAt_momentMapCoordMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (b : OrthonormalBasis ι ℝ E) (i : ι) (y : E) :
    HasFDerivAt (momentMapCoordMap ψ b i)
      ((InnerProductSpace.toDual ℝ E (b i)).smulRight (b i) +
        (ContinuousLinearMap.id ℝ E - (InnerProductSpace.toDual ℝ E (b i)).smulRight (b i)).comp
          (fderiv ℝ (gradient ψ) y)) y := by
  let L₀ : E →L[ℝ] E := (InnerProductSpace.toDual ℝ E (b i)).smulRight (b i)
  have heq : momentMapCoordMap ψ b i =
      fun z ↦ ⟪z, b i⟫ • b i + (ContinuousLinearMap.id ℝ E - L₀) (gradient ψ z) := by
    ext z; rw [momentMapCoordMap_eq_proj_add]; simp [L₀]
  rw [heq]
  have hL₀ : (fun z : E ↦ ⟪z, b i⟫ • b i) = L₀ := by ext z; simp [L₀, real_inner_comm]
  exact (hL₀ ▸ L₀.hasFDerivAt).add
    (((ContinuousLinearMap.id ℝ E - L₀).hasFDerivAt).comp y
      ((contDiff_gradient_two hψ).differentiable one_ne_zero y).hasFDerivAt)

private lemma det_updateRow_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (r : ι → ℝ) :
    (Matrix.updateRow (1 : Matrix ι ι ℝ) i r).det = r i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by rw [Matrix.updateRow_ne hji, Matrix.one_apply_eq])
      fun hi ↦ absurd (Finset.mem_univ i) hi, Matrix.updateRow_self]
  · intro σ _ hσ
    obtain ⟨a, ha⟩ : ∃ a : ι, σ a ≠ a := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    obtain ⟨j, hj_ne, hj_i⟩ : ∃ j : ι, σ j ≠ j ∧ σ j ≠ i := by
      by_cases h1 : σ a = i
      · exact ⟨σ a, fun h ↦ ha (σ.injective h), fun h2 ↦ ha.symm (σ.injective (h1.trans h2.symm))⟩
      · exact ⟨a, ha, h1⟩
    rw [Finset.prod_eq_zero (f := fun x ↦ Matrix.updateRow (1 : Matrix ι ι ℝ) i r (σ x) x)
      (Finset.mem_univ j) (by rw [Matrix.updateRow_ne hj_i, Matrix.one_apply_ne hj_ne]), smul_zero]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- **Jacobian identity for `momentMapCoordMap`**:
$$\det D\Phi_i(y) = \det(\nabla^2\psi(y)) \cdot \langle (\nabla^2\psi(y))^{-1} b_i, b_i\rangle.$$ -/
theorem det_fderiv_momentMapCoordMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (b : OrthonormalBasis ι ℝ E) (i : ι) (y : E) :
    (fderiv ℝ (momentMapCoordMap ψ b i) y).det =
      (potentialHessian ψ y).det * ⟪potentialHessianInv ψ y (b i), b i⟫ := by
  have hdf := hasFDerivAt_momentMapCoordMap hψ b i y
  set L : E →ₗ[ℝ] E := (fderiv ℝ (momentMapCoordMap ψ b i) y).toLinearMap
  have hL_eq : L = ((InnerProductSpace.toDual ℝ E (b i)).smulRight (b i) +
      (ContinuousLinearMap.id ℝ E - (InnerProductSpace.toDual ℝ E (b i)).smulRight (b i)).comp
        (fderiv ℝ (gradient ψ) y)).toLinearMap := congrArg (·.toLinearMap) hdf.fderiv
  have hinj := injective_potentialHessian_of_pos (hpd y)
  set H : E →ₗ[ℝ] E := potentialHessian ψ y
  set Hinv : E →ₗ[ℝ] E := potentialHessianInv ψ y
  have hHHinv : H ∘ₗ Hinv = LinearMap.id := potentialHessian_comp_potentialHessianInv hinj
  have hL_mat_eq : LinearMap.toMatrix b.toBasis b.toBasis (L ∘ₗ Hinv) =
      Matrix.updateRow (1 : Matrix ι ι ℝ) i (fun k ↦ ⟪b i, Hinv (b k)⟫) := by
    ext j k
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
    have hL_inner (w : E) : ⟪b j, L w⟫ = if j = i then ⟪b i, w⟫ else ⟪b j, H w⟫ := by
      rw [hL_eq]
      change ⟪b j, ⟪b i, w⟫ • b i +
        (fderiv ℝ (gradient ψ) y w - ⟪b i, fderiv ℝ (gradient ψ) y w⟫ • b i)⟫ = _
      rw [inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right]
      split_ifs with hji
      · subst hji; simp [b.orthonormal.1 j]
      · simp [b.orthonormal.2 hji, H, potentialHessian_apply]
    rw [hL_inner (Hinv (b k))]
    split_ifs with hji
    · subst hji; rw [Matrix.updateRow_self]
    · have hHk : H (Hinv (b k)) = b k := LinearMap.congr_fun hHHinv (b k)
      rw [hHk, Matrix.updateRow_ne hji]
      by_cases hjk : j = k
      · subst hjk; simp [Matrix.one_apply_eq, b.orthonormal.1 j]
      · simp [Matrix.one_apply_ne hjk, b.orthonormal.2 hjk]
  have hdet_comp : LinearMap.det (L ∘ₗ Hinv) = ⟪Hinv (b i), b i⟫ := by
    rw [← LinearMap.det_toMatrix b.toBasis, hL_mat_eq, det_updateRow_one, real_inner_comm]
  have hdet_H : LinearMap.det H * LinearMap.det Hinv = 1 := by
    rw [← LinearMap.det_comp, hHHinv, LinearMap.det_id]
  have hmul : LinearMap.det L * (LinearMap.det H * LinearMap.det Hinv) =
      LinearMap.det H * LinearMap.det (L ∘ₗ Hinv) := by
    rw [LinearMap.det_comp]; ring
  rw [hdet_H, mul_one] at hmul; exact hmul.trans (by rw [hdet_comp])

end HessianGeometry

/-! ### 4. Monge–Ampère Density, $H^{-1}$ Trace Bound, Cutoff Error, Stein Kernel, and Covariance -/

section MomentMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setIntegral_potentialMeasure_closedBall {ψ : E → ℝ} (hψ : Continuous ψ)
    (f : E → ℝ) (R : ℝ) :
    ∫ y in Metric.closedBall (0 : E) R, f y ∂(potentialMeasure ψ) =
      ∫ y in Metric.closedBall (0 : E) R, Real.exp (-ψ y) * f y := by
  have hmeas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-ψ y))) := by fun_prop
  rw [potentialMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f Metric.isClosed_closedBall.measurableSet]
  congr 1 with y; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

private lemma integrableOn_inner_potentialHessianInv_closedBall {ψ : E → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (v : E) (R : ℝ) :
    IntegrableOn (fun y : E ↦ ⟪potentialHessianInv ψ y v, v⟫)
      (Metric.closedBall (0 : E) R) (potentialMeasure ψ) := by
  have hν_cont : Continuous (fun y : E ↦ Real.exp (-ψ y) * ⟪potentialHessianInv ψ y v, v⟫) :=
    (Real.continuous_exp.comp hψ.continuous.neg).mul
      (continuous_inner_potentialHessianInv hψ hpd continuous_const continuous_const)
  have hcompact_int : IntegrableOn
      (fun y : E ↦ Real.exp (-ψ y) * ⟪potentialHessianInv ψ y v, v⟫)
      (Metric.closedBall (0 : E) R) volume :=
    hν_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmeas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-ψ y))) :=
    (Real.continuous_exp.comp hψ.continuous.neg).measurable.ennreal_ofReal
  rw [IntegrableOn, potentialMeasure_def,
    restrict_withDensity Metric.isClosed_closedBall.measurableSet,
    integrable_withDensity_iff hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hcompact_int.congr_fun (fun y _ ↦ ?_) Metric.isClosed_closedBall.measurableSet
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]

private lemma measurableEmbedding_gradient_of_pos_hessian {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    MeasurableEmbedding (gradient ψ) := by
  have hemb := measurableEmbedding_of_fderivWithin MeasurableSet.univ
    (fun y _ ↦ ((contDiff_gradient_two hψ).differentiable one_ne_zero y).hasFDerivAt
      |>.hasFDerivWithinAt)
    (injective_gradient_of_pos_hessian hψ hpd).injOn
  exact hemb.comp (MeasurableEquiv.Set.univ E).symm.measurableEmbedding

private lemma isFiniteMeasure_potentialMeasure_of_momentMap {K : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K) (hV_cont : ContinuousOn V (closure K))
    (hψ : ContDiff ℝ 2 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    IsFiniteMeasure (potentialMeasure ψ) := by
  have hm_emb := measurableEmbedding_gradient_of_pos_hessian hψ hpd
  have h1 : potentialMeasure ψ univ = ((potentialMeasure ψ).map (gradient ψ)) K := by
    rw [Measure.map_apply hm_emb.measurable hK_open.measurableSet,
      show gradient ψ ⁻¹' K = univ by ext y; simp [hbij.mapsTo (mem_univ y)]]
  refine ⟨?_⟩
  rw [h1, hpush, withDensity_apply _ hK_open.measurableSet,
    Measure.restrict_restrict hK_open.measurableSet, inter_self]
  obtain ⟨C_V0, hCV0⟩ := hK_bdd.isCompact_closure.exists_bound_of_continuousOn
    (Real.continuous_exp.comp_continuousOn hV_cont.neg)
  refine lt_of_le_of_lt (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx ↦
    ENNReal.ofReal_le_ofReal (((le_abs_self _).trans (Real.norm_eq_abs _ ▸
      hCV0 x (subset_closure hx))).trans (le_max_left _ 0)))) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_bdd.measure_lt_top

/-- **Pointwise Monge–Ampère identity**: if $\nabla\psi \colon E \to K$ is bijective with
$\nabla^2\psi \succ 0$ everywhere and pushes forward $\nu_\psi$ onto
$\mathbf{1}_K(x)\,\mathrm{e}^{-V(x)}\,\mathrm{d}x$, then pointwise on $E$,
$$\mathrm{e}^{-\psi(y)} = \mathrm{e}^{-V(\nabla\psi(y))}\,\det(\nabla^2\psi(y)).$$ -/
theorem mongeAmpere_eq_of_momentMap {K : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hV_cont : ContinuousOn V K) (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (y : E) :
    Real.exp (-ψ y) = Real.exp (-V (gradient ψ y)) * (potentialHessian ψ y).det := by
  have hm_emb := measurableEmbedding_gradient_of_pos_hessian hψ hpd
  have hinj := hm_emb.injective
  let f : E → ℝ := fun z ↦ Real.exp (-ψ z)
  let g : E → ℝ := fun z ↦ Real.exp (-V (gradient ψ z)) * (potentialHessian ψ z).det
  have hf_cont : Continuous f := Real.continuous_exp.comp hψ.continuous.neg
  have hg_cont : Continuous g := by
    have hgrad_cont : Continuous (gradient ψ) := (contDiff_gradient_two hψ).continuous
    have hV_comp : Continuous (fun z : E ↦ V (gradient ψ z)) := continuous_iff_continuousAt.mpr
      fun z ↦ ((hK_open.continuousOn_iff.mp hV_cont) (hbij.mapsTo (mem_univ z))).comp
        hgrad_cont.continuousAt
    exact (Real.continuous_exp.comp hV_comp.neg).mul (continuous_potentialHessian_det hψ)
  have hf_eq_g_set (s : Set E) (hs : MeasurableSet s) :
      ∫⁻ z in s, ENNReal.ofReal (f z) = ∫⁻ z in s, ENNReal.ofReal (g z) := by
    have hLHS : ∫⁻ z in s, ENNReal.ofReal (f z) =
        ((potentialMeasure ψ).map (gradient ψ)) ((gradient ψ) '' s) := by
      rw [Measure.map_apply hm_emb.measurable (hm_emb.measurableSet_image' hs),
        hinj.preimage_image s, potentialMeasure_def, withDensity_apply _ hs]
    have hsubK : gradient ψ '' s ⊆ K := (image_mono (subset_univ s)).trans (by rw [hbij.image_eq])
    have hRHS : ((volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
        (gradient ψ '' s) = ∫⁻ z in s, ENNReal.ofReal (g z) := by
      rw [withDensity_apply _ (hm_emb.measurableSet_image' hs),
        Measure.restrict_restrict (hm_emb.measurableSet_image' hs), inter_eq_left.mpr hsubK,
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
          (fun z _ ↦ ((contDiff_gradient_two hψ).differentiable one_ne_zero z).hasFDerivAt
            |>.hasFDerivWithinAt) hinj.injOn]
      refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hdet_pos : 0 < (potentialHessian ψ z).det := potentialHessian_det_pos hψ (hpd z)
      have hdet_eq : |(fderiv ℝ (gradient ψ) z).det| = (potentialHessian ψ z).det :=
        abs_of_pos hdet_pos
      dsimp only
      rw [hdet_eq, ← ENNReal.ofReal_mul hdet_pos.le, mul_comm (potentialHessian ψ z).det]
    rw [hLHS, hpush, hRHS]
  have hae : ∀ᵐ z : E, ENNReal.ofReal (f z) = ENNReal.ofReal (g z) :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      hf_cont.measurable.ennreal_ofReal.aemeasurable
      hg_cont.measurable.ennreal_ofReal.aemeasurable (fun s hs _ ↦ hf_eq_g_set s hs)
  have hdens_eq : (fun z : E ↦ ENNReal.ofReal (f z)) = (fun z : E ↦ ENNReal.ofReal (g z)) := by
    by_contra hne
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : E, ENNReal.ofReal (f z₀) ≠ ENNReal.ofReal (g z₀) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hS_open : IsOpen {z : E | ENNReal.ofReal (f z) ≠ ENNReal.ofReal (g z)} :=
      isOpen_ne_fun (ENNReal.continuous_ofReal.comp hf_cont)
        (ENNReal.continuous_ofReal.comp hg_cont)
    exact (hS_open.measure_pos volume ⟨z₀, hz₀⟩).ne' (ae_iff.mp hae)
  exact (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (potentialHessian_det_pos hψ (hpd y)).le)).mp
    (congrFun hdens_eq y)

/-- **Linear radial growth of the inverse-Hessian trace integral**: under the moment-map
hypotheses on a bounded open domain $K$ with `V` continuous on `closure K`, there exists $C \ge 0$
such that for all $R \ge 0$,
$$\int_{\overline{B}(0, R)} \mathrm{tr}((\nabla^2\psi(y))^{-1})\,\mathrm{d}\nu_\psi(y) \le C R.$$ -/
theorem exists_bound_setIntegral_trace_potentialHessianInv_closedBall
    {K : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K) (hV_cont : ContinuousOn V (closure K))
    (hψ : ContDiff ℝ 2 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ∫ y in Metric.closedBall (0 : E) R,
        LinearMap.trace ℝ E (potentialHessianInv ψ y) ∂(potentialMeasure ψ) ≤ C * R := by
  cases hd : Module.finrank ℝ E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨0, le_rfl, fun R _ ↦ ?_⟩
    have htr : ∀ y : E, LinearMap.trace ℝ E (potentialHessianInv ψ y) = 0 := fun y ↦ by
      rw [linearMap_trace_eq_sum_inner _ ((stdOrthonormalBasis ℝ E).reindex (finCongr hd))]; simp
    simp [htr]
  | succ m =>
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
    obtain ⟨R_K0, hRK0⟩ := hK_bdd.subset_closedBall (0 : E)
    set R_K : ℝ := max R_K0 1
    have hgrad_le (y : E) (j : Fin (m + 1)) : |⟪gradient ψ y, b j⟫| ≤ R_K := by
      have hmem : gradient ψ y ∈ Metric.closedBall (0 : E) R_K0 := hRK0 (hbij.mapsTo (mem_univ y))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [b.orthonormal.1 j, mul_one]; exact hmem.trans (le_max_left _ _))
    obtain ⟨C_V0, hCV0⟩ := hK_bdd.isCompact_closure.exists_bound_of_continuousOn
      (Real.continuous_exp.comp_continuousOn hV_cont.neg)
    set C_V : ℝ := max C_V0 0
    have hCV_nn : 0 ≤ C_V := le_max_right _ _
    have hMA (y : E) : Real.exp (-ψ y) ≤ C_V * (potentialHessian ψ y).det := by
      rw [mongeAmpere_eq_of_momentMap hK_open (hV_cont.mono subset_closure) hψ hpd hbij hpush y]
      have hx : Real.exp (-V (gradient ψ y)) ≤ C_V :=
        ((le_abs_self _).trans (Real.norm_eq_abs _ ▸
          hCV0 (gradient ψ y) (subset_closure (hbij.mapsTo (mem_univ y))))).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hx (potentialHessian_det_pos hψ (hpd y)).le
    let C : ℝ := (m + 1 : ℝ) * C_V * (2 * (2 * R_K) ^ m)
    refine ⟨C, by positivity, fun R hR ↦ ?_⟩
    let ν := potentialMeasure ψ
    have hcoord_le (i : Fin (m + 1)) :
        ∫ y in Metric.closedBall (0 : E) R, ⟪potentialHessianInv ψ y (b i), b i⟫ ∂ν ≤
          C_V * (2 * (2 * R_K) ^ m * R) := by
      let Φ := momentMapCoordMap ψ b i
      have hjac := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
        (s := Metric.closedBall (0 : E) R) Metric.isClosed_closedBall.measurableSet
        (fun y _ ↦ (hasFDerivAt_momentMapCoordMap hψ b i y).hasFDerivWithinAt.congr_fderiv
          (hasFDerivAt_momentMapCoordMap hψ b i y).fderiv.symm)
        (injective_momentMapCoordMap hψ hpd b i).injOn (fun _ ↦ (1 : ℝ))
      have hinv_cont : Continuous (fun y : E ↦ ⟪potentialHessianInv ψ y (b i), b i⟫) :=
        continuous_inner_potentialHessianInv hψ hpd continuous_const continuous_const
      have hdet_abs (y : E) : |(fderiv ℝ Φ y).det| =
          (potentialHessian ψ y).det * ⟪potentialHessianInv ψ y (b i), b i⟫ := by
        rw [det_fderiv_momentMapCoordMap hψ hpd b i y]
        exact abs_of_nonneg (mul_nonneg (potentialHessian_det_pos hψ (hpd y)).le
          (inner_potentialHessianInv_nonneg_of_pos hψ (hpd y) (b i)))
      have hdet_cont : Continuous (fun y : E ↦ |(fderiv ℝ Φ y).det|) := by
        simp_rw [hdet_abs]; exact (continuous_potentialHessian_det hψ).mul hinv_cont
      have hLHS_le :
          ∫ y in Metric.closedBall (0 : E) R, ⟪potentialHessianInv ψ y (b i), b i⟫ ∂ν ≤
            C_V * ∫ y in Metric.closedBall (0 : E) R, |(fderiv ℝ Φ y).det| := by
        rw [setIntegral_potentialMeasure_closedBall hψ.continuous, ← integral_const_mul]
        refine setIntegral_mono_on
          (((Real.continuous_exp.comp
            hψ.continuous.neg).mul hinv_cont).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _))
          ((continuous_const.mul hdet_cont).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _))
          Metric.isClosed_closedBall.measurableSet fun y _ ↦ ?_
        rw [hdet_abs y, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMA y)
          (inner_potentialHessianInv_nonneg_of_pos hψ (hpd y) (b i))
      have hbox_vol :
          ∫ y in Metric.closedBall (0 : E) R, |(fderiv ℝ Φ y).det| ≤ 2 * (2 * R_K) ^ m * R := by
        let boxPi : Set (Fin (m + 1) → ℝ) :=
          Set.univ.pi fun j ↦ if j = i then Icc (-R) R else Icc (-R_K) R_K
        let toE_equiv : (Fin (m + 1) → ℝ) ≃ᵐ E :=
          (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).trans b.repr.symm.toMeasurableEquiv
        let toE : (Fin (m + 1) → ℝ) → E := toE_equiv
        let box : Set E := toE '' boxPi
        have hmp : MeasurePreserving toE volume volume :=
          b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (m + 1)))
        have hbox_sub : Φ '' Metric.closedBall (0 : E) R ⊆ box := by
          rintro _ ⟨y, hy, rfl⟩
          refine ⟨fun j ↦ ⟪Φ y, b j⟫, fun j _ ↦ ?_, ?_⟩
          · dsimp only [Φ]; split_ifs with hji
            · subst hji; rw [inner_momentMapCoordMap_self]
              rw [Metric.mem_closedBall, dist_zero_right] at hy
              exact abs_le.mp ((abs_real_inner_le_norm y (b j)).trans
                (by simpa [b.orthonormal.1 j] using hy))
            · rw [inner_momentMapCoordMap_ne ψ b hji]; exact abs_le.mp (hgrad_le y j)
          · apply b.repr.injective; ext j
            simp [toE, toE_equiv, OrthonormalBasis.repr_apply_apply, real_inner_comm]
        have hbox_meas : MeasurableSet box := toE_equiv.measurableEmbedding.measurableSet_image'
          (MeasurableSet.univ_pi fun j ↦ by split_ifs <;> exact measurableSet_Icc)
        have hvol_boxPi : volume boxPi = ENNReal.ofReal (2 * (2 * R_K) ^ m * R) := by
          rw [volume_pi_pi]
          have hprod_fin :
              ∏ j : Fin (m + 1), volume (if j = i then Icc (-R) R else Icc (-R_K) R_K) =
                volume (Icc (-R) R) * ∏ _j ∈ Finset.univ.erase i, volume (Icc (-R_K) R_K) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]; congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            split_ifs with heq
            · exact absurd heq (Finset.mem_erase.mp hj).1
            · rfl
          rw [hprod_fin, Real.volume_Icc, Real.volume_Icc, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel,
            show R - -R = 2 * R by ring, show R_K - -R_K = 2 * R_K by ring,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hvol_box : volume box = ENNReal.ofReal (2 * (2 * R_K) ^ m * R) := by
          rw [← hmp.measure_preimage hbox_meas.nullMeasurableSet,
            toE_equiv.injective.preimage_image boxPi, hvol_boxPi]
        have hjac_real : ∫ y in Metric.closedBall (0 : E) R, |(fderiv ℝ Φ y).det| =
            volume.real (Φ '' Metric.closedBall (0 : E) R) := by
          simpa [smul_eq_mul, mul_one, setIntegral_const, Measure.real] using hjac.symm
        rw [hjac_real, Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity)
          ((measure_mono hbox_sub).trans_eq hvol_box)
      exact hLHS_le.trans (mul_le_mul_of_nonneg_left hbox_vol hCV_nn)
    simp_rw [trace_potentialHessianInv_eq_sum ψ b]
    rw [integral_finsetSum _ fun i _ ↦
      integrableOn_inner_potentialHessianInv_closedBall hψ hpd (b i) R]
    calc ∑ i : Fin (m + 1), ∫ y in Metric.closedBall (0 : E) R,
          ⟪potentialHessianInv ψ y (b i), b i⟫ ∂ν
        ≤ ∑ _ : Fin (m + 1), C_V * (2 * (2 * R_K) ^ m * R) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = C * R := by simp [C]; ring

/-- **Vanishing of cutoff carré du champ errors**: for any bounded measurable function `h : E → ℝ`
(`∀ y, |h y| ≤ M_h`), under the moment-map hypotheses,
$$\int_E h(y)^2\,\Gamma_\psi(\chi_k, \chi_k)(y)\,\mathrm{d}\nu_\psi(y) \to 0 \quad (k \to \infty).$$
-/
theorem tendsto_integral_mul_sq_potentialCarreDuChamp_momentMeasureCutoff
    {K : Set E} {V ψ h : E → ℝ} {M_h : ℝ}
    (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K) (hV_cont : ContinuousOn V (closure K))
    (hψ : ContDiff ℝ 2 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (hh_meas : AEStronglyMeasurable h (potentialMeasure ψ)) (hh_bdd : ∀ y, |h y| ≤ M_h) :
    Tendsto (fun k : ℕ ↦
      ∫ y, (h y) ^ 2 *
        potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k) y
          ∂(potentialMeasure ψ)) atTop (𝓝 0) := by
  have _ : IsFiniteMeasure (potentialMeasure ψ) :=
    isFiniteMeasure_potentialMeasure_of_momentMap hK_open hK_bdd hV_cont hψ hpd hbij hpush
  obtain ⟨C_tr, hCtr_nn, htr_le⟩ :=
    exists_bound_setIntegral_trace_potentialHessianInv_closedBall hK_open hK_bdd hV_cont hψ hpd
      hbij hpush
  obtain ⟨C_g, hCg_nn, hg_le⟩ := exists_bound_gradient_momentMeasureCutoff (E := E)
  set M₀ : ℝ := max M_h 0
  have hh2_le (y : E) : (h y) ^ 2 ≤ M₀ ^ 2 := by
    rw [← sq_abs (h y)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hh_bdd y).trans (le_max_left _ _)) 2
  let bound : ℕ → ℝ := fun k ↦ M₀ ^ 2 * (2 * C_tr * C_g ^ 2) / ((k : ℝ) + 1)
  have hbound_tend : Tendsto bound atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
    (fun k ↦ integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _)
      (potentialCarreDuChamp_self_nonneg hψ (hpd y) (momentMeasureCutoff k)))
    (fun k ↦ ?_)
  set R_k : ℝ := 2 * ((k : ℝ) + 1)
  have hRk_nn : 0 ≤ R_k := by positivity
  set ν := potentialMeasure ψ
  have hpw (y : E) :
      (h y) ^ 2 * potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k) y ≤
        (M₀ ^ 2 * (C_g / ((k : ℝ) + 1)) ^ 2) *
          (Metric.closedBall (0 : E) R_k).indicator
            (fun z ↦ LinearMap.trace ℝ E (potentialHessianInv ψ z)) y := by
    by_cases hy : y ∈ Metric.closedBall (0 : E) R_k
    · rw [Set.indicator_of_mem hy]
      have htr_nn : 0 ≤ LinearMap.trace ℝ E (potentialHessianInv ψ y) := by
        rw [trace_potentialHessianInv_eq_sum ψ (stdOrthonormalBasis ℝ E)]
        exact Finset.sum_nonneg fun i _ ↦ inner_potentialHessianInv_nonneg_of_pos hψ (hpd y) _
      calc (h y) ^ 2 * potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k) y
          ≤ M₀ ^ 2 * (LinearMap.trace ℝ E (potentialHessianInv ψ y) *
              ‖gradient (momentMeasureCutoff k : E → ℝ) y‖ ^ 2) :=
            mul_le_mul (hh2_le y)
              (potentialCarreDuChamp_le_trace_potentialHessianInv_mul_sq_norm_gradient
                hψ (hpd y) (momentMeasureCutoff k))
              (potentialCarreDuChamp_self_nonneg hψ (hpd y) _) (sq_nonneg M₀)
        _ ≤ M₀ ^ 2 * (LinearMap.trace ℝ E (potentialHessianInv ψ y) * (C_g / ((k : ℝ) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hg_le k y).1 2) htr_nn) (sq_nonneg M₀)
        _ = (M₀ ^ 2 * (C_g / ((k : ℝ) + 1)) ^ 2) *
              LinearMap.trace ℝ E (potentialHessianInv ψ y) := by ring
    · rw [Set.indicator_of_notMem hy, mul_zero, potentialCarreDuChamp_def, (hg_le k y).2 hy,
        map_zero, inner_zero_left, mul_zero]
  have hint_lhs : Integrable (fun y ↦ (h y) ^ 2 *
      potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k) y) ν := by
    have hgrad_c : Continuous (gradient (momentMeasureCutoff k : E → ℝ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_momentMeasureCutoff k (n := 1)).continuous_fderiv one_ne_zero)
    have hΓ_cont : Continuous
        (potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k)) :=
      continuous_inner_potentialHessianInv hψ hpd hgrad_c hgrad_c
    have hΓ_supp : HasCompactSupport
        (potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R_k) fun y hy ↦ by
        by_contra hny; simp [potentialCarreDuChamp_def, (hg_le k y).2 hny] at hy
    obtain ⟨B_k, hBk⟩ := hΓ_supp.exists_bound_of_continuous hΓ_cont
    refine Integrable.of_bound (hh_meas.pow 2 |>.mul hΓ_cont.aestronglyMeasurable)
      (M₀ ^ 2 * max B_k 0) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg
      (potentialCarreDuChamp_self_nonneg hψ (hpd y) _)]
    exact mul_le_mul (hh2_le y) ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBk y) |>.trans
      (le_max_left _ _)) (potentialCarreDuChamp_self_nonneg hψ (hpd y) _) (sq_nonneg _)
  have hint_tr_ind : Integrable (fun z : E ↦ (Metric.closedBall (0 : E) R_k).indicator
      (fun w ↦ LinearMap.trace ℝ E (potentialHessianInv ψ w)) z) ν := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    let b := stdOrthonormalBasis ℝ E
    simp_rw [trace_potentialHessianInv_eq_sum ψ b]
    exact integrable_finsetSum _ fun i _ ↦
      integrableOn_inner_potentialHessianInv_closedBall hψ hpd (b i) R_k
  have hint_mono := integral_mono hint_lhs (hint_tr_ind.const_mul _) hpw
  rw [integral_const_mul, integral_indicator Metric.isClosed_closedBall.measurableSet] at hint_mono
  refine hint_mono.trans ?_
  calc (M₀ ^ 2 * (C_g / ((k : ℝ) + 1)) ^ 2) *
        ∫ y in Metric.closedBall (0 : E) R_k, LinearMap.trace ℝ E (potentialHessianInv ψ y) ∂ν
      ≤ (M₀ ^ 2 * (C_g / ((k : ℝ) + 1)) ^ 2) * (C_tr * R_k) :=
        mul_le_mul_of_nonneg_left (htr_le R_k hRk_nn) (by positivity)
    _ = bound k := by
        dsimp only [bound, R_k]
        have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp

/-- **Centeredness of the pushforward measure**: if $\nu_\psi$ is a probability measure and
$\nabla\psi$ maps $E$ into a bounded set $K$ with $(\nabla\psi)_* \nu_\psi = \mu$, then
$\mu$ is centered (`IsCenteredMeasure μ`). -/
theorem isCenteredMeasure_of_momentMap {K : Set E} {ψ : E → ℝ} {μ : Measure E}
    (hK_bdd : Bornology.IsBounded K) (hψ : ContDiff ℝ 2 ψ)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hmaps : MapsTo (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ) :
    IsCenteredMeasure μ := by
  have hm_grad : AEMeasurable (gradient ψ) (potentialMeasure ψ) :=
    (contDiff_gradient_two hψ).continuous.measurable.aemeasurable
  have hμ_prob : IsProbabilityMeasure μ := by rw [← hpush]; infer_instance
  obtain ⟨R_K, _, hgrad_bdd⟩ := norm_gradient_le_of_mapsTo_bounded hK_bdd hmaps
  have hgrad_int : Integrable (gradient ψ) (potentialMeasure ψ) :=
    Integrable.of_bound (contDiff_gradient_two hψ).continuous.aestronglyMeasurable
      R_K (ae_of_all _ hgrad_bdd)
  refine ⟨hμ_prob, ?_, ?_⟩
  · rw [← hpush, integrable_map_measure aestronglyMeasurable_id hm_grad]; exact hgrad_int
  apply ext_inner_right ℝ; intro v
  rw [inner_zero_left, ← hpush,
    show (∫ x, x ∂((potentialMeasure ψ).map (gradient ψ))) =
      ∫ x, id x ∂((potentialMeasure ψ).map (gradient ψ)) from rfl,
    integral_map hm_grad aestronglyMeasurable_id, real_inner_comm]
  have hcomm := (innerSL ℝ v).integral_comp_comm hgrad_int
  simp only [innerSL_apply_apply] at hcomm
  rw [show (∫ x, id (gradient ψ x) ∂(potentialMeasure ψ)) =
      ∫ x, gradient ψ x ∂(potentialMeasure ψ) from rfl, ← hcomm]
  have hibp := integral_inner_gradient_eq_trace_potentialMeasure_of_bdd
    (ψ := ψ) (F := fun _ : E ↦ v) (B₀ := ‖v‖) (B₁ := 0) hψ hgrad_bdd contDiff_const
    (fun _ ↦ le_rfl) (fun _ ↦ by simp)
  simpa [real_inner_comm v] using hibp

/-- The **moment-measure Stein kernel**
$\tau_M(x) = \nabla^2\psi((\nabla\psi)^{-1}(x))$ for $x \in \mathrm{range}(\nabla\psi)$, extended by
$0$ elsewhere. -/
def momentSteinKernel (ψ : E → ℝ) (x : E) : E →ₗ[ℝ] E := by
  classical
  exact if h : ∃ y : E, gradient ψ y = x then potentialHessian ψ (Classical.choose h) else 0

omit [MeasurableSpace E] [BorelSpace E] in
/-- When $\nabla\psi$ is injective, `momentSteinKernel ψ (gradient ψ y) = potentialHessian ψ y`. -/
@[simp, grind =]
theorem momentSteinKernel_gradient {ψ : E → ℝ} (hinj : Function.Injective (gradient ψ)) (y : E) :
    momentSteinKernel ψ (gradient ψ y) = potentialHessian ψ y := by
  classical
  rw [momentSteinKernel]
  split_ifs with h
  · exact congrArg (potentialHessian ψ) (hinj (Classical.choose_spec h))
  · exact absurd ⟨y, rfl⟩ h

private lemma measurable_momentSteinKernel_apply {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (v : E) :
    Measurable (fun x : E ↦ momentSteinKernel ψ x v) := by
  classical
  have hm_emb := measurableEmbedding_gradient_of_pos_hessian hψ hpd
  refine measurable_of_restrict_of_restrict_compl hm_emb.measurableSet_range ?_ ?_
  · have hg0 : Measurable (fun y : E ↦ potentialHessian ψ y v) :=
      ((contDiff_gradient_two hψ).continuous_fderiv one_ne_zero |>.clm_apply
        continuous_const).measurable
    intro s hs
    have heq : (range (gradient ψ)).domRestrict (fun x ↦ momentSteinKernel ψ x v) ⁻¹' s =
        Subtype.val ⁻¹' (gradient ψ '' ((fun y ↦ potentialHessian ψ y v) ⁻¹' s)) := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, Set.domRestrict_apply, mem_image]
      have hx' : ∃ y : E, gradient ψ y = x := hx
      have hmk : momentSteinKernel ψ x v = potentialHessian ψ (Classical.choose hx') v := by
        simp [momentSteinKernel, hx']
      exact ⟨fun hmem ↦ ⟨Classical.choose hx', hmk ▸ hmem, Classical.choose_spec hx'⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rwa [hmk, hm_emb.injective ((Classical.choose_spec hx').trans hyx.symm)]⟩
    rw [heq]; exact measurable_subtype_coe (hm_emb.measurableSet_image' (hg0 hs))
  · have hzero : (range (gradient ψ))ᶜ.domRestrict (fun x ↦ momentSteinKernel ψ x v) = 0 := by
      ext ⟨x, hx⟩; simp only [Set.domRestrict_apply, Pi.zero_apply, momentSteinKernel]
      split_ifs with h <;> [exact absurd h hx; rfl]
    rw [hzero]; exact measurable_const

/-- **Moment-measure Stein kernel theorem**: if $K$ is bounded, $\psi \in C^2(E)$ has
$\nabla^2\psi \succ 0$ everywhere with bounded operator norm $\sup_y \|\nabla^2\psi(y)\| \le M_H$,
$\nabla\psi \colon E \to K$ is bijective, and $\nu_\psi$ pushes forward to $\mu$, then
`momentSteinKernel ψ` is a Stein kernel for $\mu$. -/
theorem isSteinKernel_momentSteinKernel {K : Set E} {ψ : E → ℝ} {μ : Measure E} {M_H : ℝ}
    (hK_bdd : Bornology.IsBounded K) (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hH_bdd : ∀ y : E, ‖fderiv ℝ (gradient ψ) y‖ ≤ M_H)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ) :
    IsSteinKernel μ (momentSteinKernel ψ) := by
  have hm_emb := measurableEmbedding_gradient_of_pos_hessian hψ hpd
  have hinj := hm_emb.injective
  have hm_grad : AEMeasurable (gradient ψ) (potentialMeasure ψ) :=
    (contDiff_gradient_two hψ).continuous.measurable.aemeasurable
  have hμ_prob : IsProbabilityMeasure μ := by rw [← hpush]; infer_instance
  have hmeas_v (v : E) : Measurable (fun x : E ↦ momentSteinKernel ψ x v) :=
    measurable_momentSteinKernel_apply hψ hpd v
  have hhs_le (y : E) :
      (potentialHessian ψ y).hsNormSq ≤ (Module.finrank ℝ E : ℝ) * max M_H 0 ^ 2 := by
    let b := stdOrthonormalBasis ℝ E
    rw [(potentialHessian ψ y).hsNormSq_eq_sum_sq_basis b]
    calc ∑ i, ‖potentialHessian ψ y (b i)‖ ^ 2
        ≤ ∑ _i : Fin (Module.finrank ℝ E), max M_H 0 ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (gradient ψ) y).le_opNorm (b i)).trans
            (by rw [b.orthonormal.1 i, mul_one]; exact (hH_bdd y).trans (le_max_left _ _))) 2
      _ = (Module.finrank ℝ E : ℝ) * max M_H 0 ^ 2 := by simp
  have hhs_meas : Measurable (fun x : E ↦ (momentSteinKernel ψ x).hsNormSq) := by
    let b := stdOrthonormalBasis ℝ E
    rw [show (fun x : E ↦ (momentSteinKernel ψ x).hsNormSq) =
        fun x ↦ ∑ i, ‖momentSteinKernel ψ x (b i)‖ ^ 2 from funext fun x ↦
      (momentSteinKernel ψ x).hsNormSq_eq_sum_sq_basis b]
    exact Finset.measurable_sum _ fun i _ ↦ (hmeas_v (b i)).norm.pow_const 2
  have hhs_int : Integrable (fun x : E ↦ (momentSteinKernel ψ x).hsNormSq) μ := by
    refine Integrable.of_bound hhs_meas.aestronglyMeasurable
      ((Module.finrank ℝ E : ℝ) * max M_H 0 ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (LinearMap.hsNormSq_nonneg _)]
    by_cases hx : ∃ y : E, gradient ψ y = x
    · obtain ⟨y, rfl⟩ := hx; rw [momentSteinKernel_gradient hinj y]; exact hhs_le y
    · simp only [momentSteinKernel]; split_ifs with h'
      · exact absurd h' hx
      · simp only [LinearMap.hsNormSq_zero]; positivity
  refine ⟨hμ_prob, fun v ↦ (hmeas_v v).aestronglyMeasurable, hhs_int, fun F hF hsupp ↦ ?_⟩
  have hF_diff : ContDiff ℝ 1 F := hF.of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hDF_cont : Continuous (fderiv ℝ F) := hF_diff.continuous_fderiv one_ne_zero
  obtain ⟨M_F0, hMF0⟩ := hsupp.exists_bound_of_continuous hF.continuous
  obtain ⟨M_DF0, hMDF0⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous hDF_cont
  obtain ⟨R_K, _, hgrad_bdd⟩ := norm_gradient_le_of_mapsTo_bounded hK_bdd hbij.mapsTo
  subst hpush
  rw [integral_map hm_grad (continuous_id.inner hF.continuous).aestronglyMeasurable,
    integral_map hm_grad ?_]
  swap
  · let b := stdOrthonormalBasis ℝ E
    have heq (x : E) : LinearMap.trace ℝ E
        (LinearMap.adjoint (momentSteinKernel ψ x) ∘ₗ (fderiv ℝ F x).toLinearMap) =
        ∑ i, ⟪momentSteinKernel ψ x (b i), fderiv ℝ F x (b i)⟫ :=
      LinearMap.trace_adjoint_comp_eq_sum_inner (momentSteinKernel ψ x) _ b
    simp_rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hmeas_v (b i)).aestronglyMeasurable.inner (𝕜 := ℝ)
        (hDF_cont.clm_apply continuous_const).aestronglyMeasurable
  simp_rw [momentSteinKernel_gradient hinj]
  have hcomp_fd (y : E) : fderiv ℝ (fun z : E ↦ F (gradient ψ z)) y =
      (fderiv ℝ F (gradient ψ y)).comp (fderiv ℝ (gradient ψ) y) :=
    ((hF_diff.differentiable one_ne_zero _).hasFDerivAt.comp y
      ((contDiff_gradient_two hψ).differentiable one_ne_zero y).hasFDerivAt).fderiv
  have htr_pt (y : E) : LinearMap.trace ℝ E
        (LinearMap.adjoint (potentialHessian ψ y) ∘ₗ (fderiv ℝ F (gradient ψ y)).toLinearMap) =
      LinearMap.trace ℝ E (fderiv ℝ (fun z : E ↦ F (gradient ψ z)) y).toLinearMap := by
    rw [(potentialHessian_isSymmetric hψ y).adjoint_eq, hcomp_fd y,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm', potentialHessian_def]
  simp_rw [htr_pt]
  have hF_comp : ContDiff ℝ 1 (fun z : E ↦ F (gradient ψ z)) :=
    hF_diff.comp (contDiff_gradient_two hψ)
  have hDF_comp_le (y : E) :
      ‖fderiv ℝ (fun z : E ↦ F (gradient ψ z)) y‖ ≤ max M_DF0 0 * max M_H 0 := by
    rw [hcomp_fd y]
    exact ((fderiv ℝ F (gradient ψ y)).opNorm_comp_le (fderiv ℝ (gradient ψ) y)).trans
      (mul_le_mul ((hMDF0 _).trans (le_max_left _ _)) ((hH_bdd y).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  have hibp := integral_inner_gradient_eq_trace_potentialMeasure_of_bdd
    (ψ := ψ) (F := fun z : E ↦ F (gradient ψ z)) (B₀ := M_F0) hψ hgrad_bdd hF_comp
    (fun y ↦ hMF0 _) hDF_comp_le
  rw [← hibp]; exact integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)

/-- **Hilbert–Schmidt energy transfer**:
$\int_E \|\tau_M(x)\|_{\mathrm{HS}}^2\,\mathrm{d}\mu(x) =
\int_E \|\nabla^2\psi(y)\|_{\mathrm{HS}}^2\,\mathrm{d}\nu_\psi(y)$. -/
theorem integral_hsNormSq_momentSteinKernel {ψ : E → ℝ} {μ : Measure E}
    (hψ : ContDiff ℝ 2 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ) :
    ∫ x, (momentSteinKernel ψ x).hsNormSq ∂μ =
      ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) := by
  have hinj := injective_gradient_of_pos_hessian hψ hpd
  have hm_grad : AEMeasurable (gradient ψ) (potentialMeasure ψ) :=
    (contDiff_gradient_two hψ).continuous.measurable.aemeasurable
  let b := stdOrthonormalBasis ℝ E
  have hhs_meas : AEStronglyMeasurable (fun x : E ↦ (momentSteinKernel ψ x).hsNormSq) μ := by
    rw [show (fun x : E ↦ (momentSteinKernel ψ x).hsNormSq) =
        fun x ↦ ∑ i, ‖momentSteinKernel ψ x (b i)‖ ^ 2 from funext fun x ↦
      (momentSteinKernel ψ x).hsNormSq_eq_sum_sq_basis b]
    exact (Finset.measurable_sum _ fun i _ ↦
      (measurable_momentSteinKernel_apply hψ hpd (b i)).norm.pow_const 2).aestronglyMeasurable
  subst hpush
  rw [integral_map hm_grad hhs_meas]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [momentSteinKernel_gradient hinj])

/-- **Mean-Hessian covariance identity**: under the moment-map hypotheses with bounded operator
norm $\sup_y \|\nabla^2\psi(y)\| \le M_H$,
$$\int_E \nabla^2\psi(y) u\,\mathrm{d}\nu_\psi(y) = \Sigma_\mu u \qquad \forall u \in E.$$ -/
theorem integral_potentialHessian_eq_measureCovarianceOp
    {K : Set E} {ψ : E → ℝ} {μ : Measure E} {M_H : ℝ}
    (hK_bdd : Bornology.IsBounded K) (hψ : ContDiff ℝ 2 ψ)
    (hH_bdd : ∀ y : E, ‖fderiv ℝ (gradient ψ) y‖ ≤ M_H)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hmaps : MapsTo (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ) (u : E) :
    ∫ y, potentialHessian ψ y u ∂(potentialMeasure ψ) = measureCovarianceOp μ u := by
  have hm_grad : AEMeasurable (gradient ψ) (potentialMeasure ψ) :=
    (contDiff_gradient_two hψ).continuous.measurable.aemeasurable
  obtain ⟨R_K, _, hgrad_le⟩ := norm_gradient_le_of_mapsTo_bounded hK_bdd hmaps
  have hμ_mem2 : MemLp (id : E → E) 2 μ := by
    rw [← hpush, memLp_map_measure_iff aestronglyMeasurable_id hm_grad]
    exact MemLp.of_bound (contDiff_gradient_two hψ).continuous.aestronglyMeasurable
      R_K (ae_of_all _ hgrad_le)
  have hHu_cont : Continuous (fun y : E ↦ potentialHessian ψ y u) :=
    (contDiff_gradient_two hψ).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
  have hHu_int : Integrable (fun y : E ↦ potentialHessian ψ y u) (potentialMeasure ψ) :=
    Integrable.of_bound hHu_cont.aestronglyMeasurable (max M_H 0 * ‖u‖) (ae_of_all _ fun y ↦ by
      rw [potentialHessian_apply]
      exact ((fderiv ℝ (gradient ψ) y).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((hH_bdd y).trans (le_max_left _ _)) (norm_nonneg u)))
  apply ext_inner_right ℝ; intro v
  rw [inner_measureCovarianceOp hμ_mem2 u v, ← hpush, integral_map hm_grad (by fun_prop),
    real_inner_comm]
  have hcomm := (innerSL ℝ v).integral_comp_comm hHu_int
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  let F₀ : E → E := fun z ↦ ⟪gradient ψ z, u⟫ • v
  have hF₀_df (y : E) : fderiv ℝ F₀ y =
      ((InnerProductSpace.toDual ℝ E u).comp (fderiv ℝ (gradient ψ) y)).smulRight v := by
    have hfun : (fun z : E ↦ (InnerProductSpace.toDual ℝ E u) (gradient ψ z)) =
        fun z ↦ ⟪gradient ψ z, u⟫ := by ext z; simp
    have hinn : HasFDerivAt (fun z : E ↦ ⟪gradient ψ z, u⟫)
        ((InnerProductSpace.toDual ℝ E u).comp (fderiv ℝ (gradient ψ) y)) y :=
      hfun ▸ ((InnerProductSpace.toDual ℝ E u).hasFDerivAt).comp y
        ((contDiff_gradient_two hψ).differentiable one_ne_zero y).hasFDerivAt
    exact (hinn.smul_const v).fderiv
  have hF₀_bdd (y : E) : ‖F₀ y‖ ≤ R_K * ‖u‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad_le y) (norm_nonneg u))) (norm_nonneg v)).trans_eq
      (by ring)
  have hDF₀_bdd (y : E) : ‖fderiv ℝ F₀ y‖ ≤ ‖u‖ * max M_H 0 * ‖v‖ := by
    rw [hF₀_df y]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
    have hw : |⟪u, fderiv ℝ (gradient ψ) y w⟫| * ‖v‖ ≤ (‖u‖ * (max M_H 0 * ‖w‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((fderiv ℝ (gradient ψ) y).le_opNorm w).trans (mul_le_mul_of_nonneg_right
          ((hH_bdd y).trans (le_max_left _ _)) (norm_nonneg w))) (norm_nonneg u))) (norm_nonneg v)
    linarith
  have hF₀_tr (y : E) :
      LinearMap.trace ℝ E (fderiv ℝ F₀ y).toLinearMap = ⟪v, potentialHessian ψ y u⟫ := by
    rw [hF₀_df y]; let b := stdOrthonormalBasis ℝ E; rw [clm_trace_eq_sum_inner _ b]
    have hsym := potentialHessian_isSymmetric hψ y
    calc ∑ i, ⟪b i, (((InnerProductSpace.toDual ℝ E u).comp (fderiv ℝ (gradient ψ) y)).smulRight v)
            (b i)⟫
        = ∑ i, ⟪potentialHessian ψ y u, b i⟫ * ⟪b i, v⟫ := Finset.sum_congr rfl fun i _ ↦ by
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            InnerProductSpace.toDual_apply_apply, inner_smul_right, ← potentialHessian_apply,
            (hsym u (b i)).symm]
      _ = ⟪v, potentialHessian ψ y u⟫ :=
          (b.sum_inner_mul_inner (potentialHessian ψ y u) v).trans (real_inner_comm _ _)
  have hibp := integral_inner_gradient_eq_trace_potentialMeasure_of_bdd
    (ψ := ψ) (F := F₀) hψ hgrad_le (((contDiff_gradient_two hψ).inner ℝ contDiff_const).smul
      contDiff_const) hF₀_bdd hDF₀_bdd
  have hlhs : (∫ y, ⟪F₀ y, gradient ψ y⟫ ∂(potentialMeasure ψ)) =
      ∫ x, ⟪gradient ψ x, u⟫ * ⟪gradient ψ x, v⟫ ∂(potentialMeasure ψ) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [F₀, inner_smul_left, RCLike.conj_to_real, real_inner_comm v])
  have hrhs : (∫ y, LinearMap.trace ℝ E (fderiv ℝ F₀ y).toLinearMap ∂(potentialMeasure ψ)) =
      ∫ y, ⟪v, potentialHessian ψ y u⟫ ∂(potentialMeasure ψ) :=
    integral_congr_ae (ae_of_all _ hF₀_tr)
  rw [hlhs, hrhs] at hibp; exact hibp.symm

end MomentMap

end MeasureTheory
