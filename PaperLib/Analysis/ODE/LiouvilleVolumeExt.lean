/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Dynamics.Flow.Variational

/-!
# Liouville's Volume Evolution Formula and Dissipativity Criteria for Flows

Jacobi–Liouville determinant formula, Lagrangian and Eulerian Liouville phase-space volume
evolution formulas, exponential and strict dissipativity criteria, local-flow extension to
arbitrary $C^1$ vector fields on $\mathbb{R}^n$ (`Fin n → ℝ`), and planar witnesses.

## Main declarations

* **Matrix & trace–divergence bridges**: `ODE.toMatrix'_fderiv_eq_coordJacobianMatrix`,
  `ODE.det_fderiv_eq_det_coordJacobianMatrix`, `ODE.trace_coordJacobianMatrix_eq_divergence`,
  `ODE.trace_fderiv_eq_divergence`.
* **Jacobi–Liouville determinant**: `ODE.det_fderiv_flowOfLipschitz_eq_exp_integral_divergence`,
  `ODE.det_fderiv_flowOfLipschitz_pos`.
* **Liouville volume evolution**: `ODE.volume_real_image_flowOfLipschitz_eq_integral`,
  `ODE.hasDerivAt_volume_real_image_flowOfLipschitz`,
  `ODE.hasDerivAt_volume_real_image_flowOfLipschitz_eulerian`,
  `ODE.hasDerivAt_volume_real_image_flowOfLipschitz_zero`.
* **Dissipativity & local $C^1$ extension**: `ODE.volume_real_image_flowOfLipschitz_le_exp_mul`,
  `ODE.strictAntiOn_volume_real_image_flowOfLipschitz_of_div_neg`,
  `ODE.exists_localFlow_hasDerivAt_volume_real_zero`.
* **Witnesses**: `ODE.linearContractionFinTwo`, `ODE.linearContractionFinTwo_volume_real_unitCube`,
  `ODE.linearContractionFinTwo_hasDerivAt_volume_real_zero`,
  `ODE.linearContractionFinTwo_strictAntiOn_volume_real`, `ODE.planarRotationFinTwo`,
  `ODE.planarRotationFinTwo_divergence`, `ODE.planarRotationFinTwo_volume_real_invariant`,
  `ODE.planarRotationFinTwo_not_strictAntiOn_volume_real`.
-/

public section

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

open PaperLib

namespace ODE

/-! ### 1. Matrix, Determinant, and Trace–Divergence Bridges on `Fin n → ℝ` -/

section MatrixBridge

variable {n : ℕ}

/-- The standard-basis matrix of `fderiv ℝ φ x` coincides with `Dynamics.coordJacobianMatrix φ x`
whenever `φ : (Fin n → ℝ) → Fin n → ℝ` is differentiable at `x`. -/
theorem toMatrix'_fderiv_eq_coordJacobianMatrix {φ : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} (hφ : DifferentiableAt ℝ φ x) :
    LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap = Dynamics.coordJacobianMatrix φ x := by
  ext i j
  rw [LinearMap.toMatrix'_apply, Dynamics.coordJacobianMatrix_apply, Dynamics.partialDeriv_apply]
  have heval := congrArg (fun L ↦ L (Pi.single j (1 : ℝ)))
    ((hasFDerivAt_apply (𝕜 := ℝ) i (φ x)).comp x hφ.hasFDerivAt).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_coe] using heval.symm

/-- The determinant of `fderiv ℝ φ x` equals `(Dynamics.coordJacobianMatrix φ x).det` whenever
`φ : (Fin n → ℝ) → Fin n → ℝ` is differentiable at `x`. -/
theorem det_fderiv_eq_det_coordJacobianMatrix {φ : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} (hφ : DifferentiableAt ℝ φ x) :
    (fderiv ℝ φ x).det = (Dynamics.coordJacobianMatrix φ x).det := by
  rw [← toMatrix'_fderiv_eq_coordJacobianMatrix hφ, LinearMap.det_toMatrix']

/-- Unconditionally, the matrix trace of `Dynamics.coordJacobianMatrix v x` equals
`Dynamics.divergence v x`. -/
theorem trace_coordJacobianMatrix_eq_divergence (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    (Dynamics.coordJacobianMatrix v x).trace = Dynamics.divergence v x := by
  simp only [Matrix.trace, Matrix.diag, Dynamics.coordJacobianMatrix_apply,
    Dynamics.divergence_def]

/-- The linear-operator trace of `fderiv ℝ v x` equals `Dynamics.divergence v x` whenever `v` is
differentiable at `x`. -/
theorem trace_fderiv_eq_divergence {v : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hv : DifferentiableAt ℝ v x) :
    LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ v x).toLinearMap = Dynamics.divergence v x := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))]
  change (LinearMap.toMatrix' (fderiv ℝ v x).toLinearMap).trace = Dynamics.divergence v x
  rw [toMatrix'_fderiv_eq_coordJacobianMatrix hv, trace_coordJacobianMatrix_eq_divergence]

end MatrixBridge

/-! ### 2. Jacobi–Liouville Determinant Formula along Global Flows -/

section JacobiLiouvilleDet

variable {n : ℕ} {K : ℝ≥0} {v : (Fin n → ℝ) → Fin n → ℝ}

private noncomputable def clmToMatrix'CLM (n : ℕ) :
    ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ LinearMap.toMatrix' L.toLinearMap
      map_add' := fun _ _ ↦ by ext i j; simp [LinearMap.toMatrix'_apply]
      map_smul' := fun _ _ ↦ by ext i j; simp [LinearMap.toMatrix'_apply] }

private lemma continuous_divergence_of_contDiff (hv_cd : ContDiff ℝ 1 v) :
    Continuous (Dynamics.divergence v) := by
  refine (continuous_id.matrix_trace.comp ((clmToMatrix'CLM n).continuous.comp
    (hv_cd.continuous_fderiv one_ne_zero))).congr fun x ↦ ?_
  change (LinearMap.toMatrix' (fderiv ℝ v x).toLinearMap).trace = Dynamics.divergence v x
  rw [toMatrix'_fderiv_eq_coordJacobianMatrix (hv_cd.differentiable one_ne_zero x),
    trace_coordJacobianMatrix_eq_divergence]

/-- **Jacobi–Liouville determinant formula.** For a globally Lipschitz `C¹` vector field `v` on
`Fin n → ℝ`, the Jacobian determinant of its time-`t` flow map at `x` equals the exponential of
the divergence integrated along the orbit from `0` to `t`. -/
theorem det_fderiv_flowOfLipschitz_eq_exp_integral_divergence
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v) (t : ℝ) (x : Fin n → ℝ) :
    (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det =
      Real.exp (∫ s in (0 : ℝ)..t,
        Dynamics.divergence v (TauCeti.flowOfLipschitz v hv s x)) := by
  let φ := TauCeti.flowOfLipschitz v hv
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ clmToMatrix'CLM n (fderiv ℝ v (φ τ x))
  let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ clmToMatrix'CLM n (fderiv ℝ (φ τ) x)
  have hA_cont : Continuous A := (clmToMatrix'CLM n).continuous.comp
    ((hv_cd.continuous_fderiv one_ne_zero).comp (φ.continuous continuous_id continuous_const))
  have hX_deriv : ∀ τ : ℝ, HasDerivAt X (A τ * X τ) τ := fun τ ↦
    ((clmToMatrix'CLM n).hasFDerivAt.comp_hasDerivAt τ
      (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv hv_cd x τ)).congr_deriv
      (LinearMap.toMatrix'_comp _ _)
  have hliouv := Matrix.det_eq_exp_integral_trace_mul ordConnected_univ hA_cont.continuousOn
    (fun τ _ ↦ (hX_deriv τ).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
  have hX0 : (X 0).det = 1 := by
    have hφ0 : φ 0 = id := funext fun y ↦ Flow.map_zero_apply φ y
    change (LinearMap.toMatrix' (fderiv ℝ (φ 0) x).toLinearMap).det = 1
    rw [hφ0, fderiv_id]
    change (LinearMap.toMatrix' (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).det = 1
    rw [LinearMap.toMatrix'_id, Matrix.det_one]
  have htr : ∀ s : ℝ, (A s).trace = Dynamics.divergence v (φ s x) := fun s ↦ by
    change (LinearMap.toMatrix' (fderiv ℝ v (φ s x)).toLinearMap).trace = _
    rw [toMatrix'_fderiv_eq_coordJacobianMatrix ((hv_cd.differentiable one_ne_zero) _),
      trace_coordJacobianMatrix_eq_divergence]
  have hXt : (X t).det = (fderiv ℝ (φ t) x).det := by
    change (LinearMap.toMatrix' (fderiv ℝ (φ t) x).toLinearMap).det = _
    rw [LinearMap.det_toMatrix']
  rw [← hXt, hliouv, hX0, mul_one]
  exact congrArg Real.exp (intervalIntegral.integral_congr fun s _ ↦ htr s)

/-- The Jacobian determinant of `TauCeti.flowOfLipschitz v hv t` at every point `x` is strictly
positive for a globally Lipschitz `C¹` vector field `v`. -/
theorem det_fderiv_flowOfLipschitz_pos
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v) (t : ℝ) (x : Fin n → ℝ) :
    0 < (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det := by
  rw [det_fderiv_flowOfLipschitz_eq_exp_integral_divergence hv hv_cd t x]
  exact Real.exp_pos _

end JacobiLiouvilleDet

/-! ### 3. Liouville Phase-Space Volume Evolution Formula -/

section LiouvilleVolumeEvolution

variable {n : ℕ} {K : ℝ≥0} {v : (Fin n → ℝ) → Fin n → ℝ}

private lemma flowOfLipschitz_injective (hv : LipschitzWith K v) (t : ℝ) :
    Function.Injective (TauCeti.flowOfLipschitz v hv t) := fun _ _ hxy ↦ by
  simpa only [Flow.map_neg_apply_map] using congrArg (TauCeti.flowOfLipschitz v hv (-t)) hxy

private lemma continuous_exp_integral_divergence
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v) (t : ℝ) :
    Continuous fun x : Fin n → ℝ ↦
      Real.exp (∫ s in (0 : ℝ)..t, Dynamics.divergence v (TauCeti.flowOfLipschitz v hv s x)) := by
  have hcd := TauCeti.contDiff_flowOfLipschitz_apply 0 v hv (by simpa using hv_cd) t
  have hcont_det : Continuous fun x : Fin n → ℝ ↦
      (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det := by
    refine (Matrix.differentiable_det.continuous.comp
      ((clmToMatrix'CLM n).continuous.comp (hcd.continuous_fderiv one_ne_zero))).congr fun x ↦ ?_
    change (LinearMap.toMatrix' (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).toLinearMap).det = _
    rw [LinearMap.det_toMatrix']
  exact hcont_det.congr fun x ↦
    det_fderiv_flowOfLipschitz_eq_exp_integral_divergence hv hv_cd t x

private lemma integrableOn_of_continuous_isBounded {f : (Fin n → ℝ) → ℝ}
    {D₀ : Set (Fin n → ℝ)} (hf : Continuous f) (hD₀_bdd : Bornology.IsBounded D₀) :
    IntegrableOn f D₀ volume :=
  (hf.continuousOn.integrableOn_compact hD₀_bdd.isCompact_closure).mono_set subset_closure

private lemma measure_lt_top_of_isBounded {D₀ : Set (Fin n → ℝ)}
    (hD₀_bdd : Bornology.IsBounded D₀) : volume D₀ < ⊤ :=
  lt_of_le_of_lt (measure_mono subset_closure) hD₀_bdd.isCompact_closure.measure_lt_top

/-- **Liouville integral volume formula.** For a globally Lipschitz `C¹` vector field `v` and any
bounded measurable set `D₀ ⊆ Fin n → ℝ`, the Lebesgue volume of `φ_t '' D₀` equals the integral
over `D₀` of the exponential integrated divergence along orbits. -/
theorem volume_real_image_flowOfLipschitz_eq_integral
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) (t : ℝ) :
    volume.real (TauCeti.flowOfLipschitz v hv t '' D₀) =
      ∫ x in D₀, Real.exp (∫ s in (0 : ℝ)..t,
        Dynamics.divergence v (TauCeti.flowOfLipschitz v hv s x)) := by
  let φ := TauCeti.flowOfLipschitz v hv
  have hcov := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hD₀_meas
    (fun x _ ↦ (TauCeti.differentiable_flowOfLipschitz_apply hv hv_cd t x).hasFDerivAt
      |>.hasFDerivWithinAt)
    (flowOfLipschitz_injective hv t).injOn
  have hl_eq :
      (∫⁻ x in D₀, ENNReal.ofReal |(fderiv ℝ (φ t) x).det|) =
        ∫⁻ x in D₀, ENNReal.ofReal (Real.exp (∫ s in (0 : ℝ)..t,
          Dynamics.divergence v (φ s x))) :=
    lintegral_congr fun x ↦ by
      rw [det_fderiv_flowOfLipschitz_eq_exp_integral_divergence hv hv_cd t x,
        abs_of_pos (Real.exp_pos _)]
  rw [Measure.real, ← hcov, hl_eq, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_of_continuous_isBounded (continuous_exp_integral_divergence hv hv_cd t) hD₀_bdd)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg hD₀_meas fun _ _ ↦ (Real.exp_pos _).le)

/-- **Liouville's phase-space volume derivative formula (Lagrangian form).** For a globally
Lipschitz `C¹` vector field `v` and any bounded measurable set `D₀ ⊆ Fin n → ℝ`, the volume
`τ ↦ volume.real (φ_τ '' D₀)` is differentiable at every `t : ℝ` with derivative equal to the
integral over `D₀` of `div v (φ_t x) * exp (∫₀ᵗ div v (φ_s x) ds)`. -/
theorem hasDerivAt_volume_real_image_flowOfLipschitz
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) (t : ℝ) :
    HasDerivAt (fun τ ↦ volume.real (TauCeti.flowOfLipschitz v hv τ '' D₀))
      (∫ x in D₀, Dynamics.divergence v (TauCeti.flowOfLipschitz v hv t x) *
        Real.exp (∫ s in (0 : ℝ)..t,
          Dynamics.divergence v (TauCeti.flowOfLipschitz v hv s x))) t := by
  let φ := TauCeti.flowOfLipschitz v hv
  let F : ℝ → (Fin n → ℝ) → ℝ := fun τ x ↦
    Real.exp (∫ s in (0 : ℝ)..τ, Dynamics.divergence v (φ s x))
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun τ x ↦ Dynamics.divergence v (φ τ x) * F τ x
  rw [show (fun τ ↦ volume.real (φ τ '' D₀)) = fun τ ↦ ∫ x in D₀, F τ x from
    funext fun τ ↦ volume_real_image_flowOfLipschitz_eq_integral hv hv_cd hD₀_meas hD₀_bdd τ]
  have hdiv_cont : Continuous (Dynamics.divergence v) := continuous_divergence_of_contDiff hv_cd
  let a : ℝ := min 0 (t - 1)
  let b : ℝ := max 0 (t + 1)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hD₀_bdd.isCompact_closure).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ closure D₀)
    (hdiv_cont.comp (φ.continuous continuous_fst continuous_snd)).continuousOn
  set C : ℝ := max M 0
  have hdiv_le : ∀ s ∈ Icc a b, ∀ x ∈ D₀, |Dynamics.divergence v (φ s x)| ≤ C := fun s hs x hx ↦ by
    have h1 := hM (s, x) ⟨hs, subset_closure hx⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left M 0)
  have h_bound : ∀ᵐ x ∂volume.restrict D₀, ∀ τ ∈ Metric.ball t 1,
      ‖F' τ x‖ ≤ C * Real.exp (C * (|t| + 1)) := by
    refine (ae_restrict_mem hD₀_meas).mono fun x hx τ hτ ↦ ?_
    have hτ_dist : |τ - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
    have hτ_mem : τ ∈ Icc a b :=
      ⟨le_trans (min_le_right 0 (t - 1)) (by linarith [(abs_lt.mp hτ_dist).1]),
       le_trans (by linarith [(abs_lt.mp hτ_dist).2]) (le_max_right 0 (t + 1))⟩
    have hτ_abs : |τ| ≤ |t| + 1 := by have := abs_sub_abs_le_abs_sub τ t; linarith
    have hint_le : ∫ s in (0 : ℝ)..τ, Dynamics.divergence v (φ s x) ≤ C * (|t| + 1) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        (C := C) fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact hdiv_le s
            ((ordConnected_Icc.uIcc_subset ⟨min_le_left _ _, le_max_left _ _⟩ hτ_mem)
              (uIoc_subset_uIcc hs)) x hx
      rw [Real.norm_eq_abs, sub_zero] at hnorm
      exact (le_abs_self _).trans
        (hnorm.trans (mul_le_mul_of_nonneg_left hτ_abs (le_max_right M 0)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hdiv_le τ hτ_mem x hx) (Real.exp_le_exp.mpr hint_le)
      (Real.exp_pos _).le (le_max_right M 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun τ ↦
      (continuous_exp_integral_divergence hv hv_cd τ).aestronglyMeasurable)
    (integrableOn_of_continuous_isBounded (continuous_exp_integral_divergence hv hv_cd t) hD₀_bdd)
    (((hdiv_cont.comp (φ.continuous continuous_const continuous_id)).mul
      (continuous_exp_integral_divergence hv hv_cd t)).aestronglyMeasurable)
    h_bound (integrableOn_const (measure_lt_top_of_isBounded hD₀_bdd).ne)
    (Eventually.of_forall fun x τ _ ↦ ?_)).2
  have hcont_s : Continuous fun s ↦ Dynamics.divergence v (φ s x) :=
    hdiv_cont.comp (φ.continuous continuous_id continuous_const)
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hcont_s.intervalIntegrable 0 τ)
    (hcont_s.stronglyMeasurableAtFilter volume (𝓝 τ))
    hcont_s.continuousAt).hasDerivAt.exp.congr_deriv (mul_comm _ _)

/-- **Liouville's phase-space volume derivative formula (Eulerian form).** For a globally
Lipschitz `C¹` vector field `v` and any bounded measurable set `D₀ ⊆ Fin n → ℝ`, the derivative
of `τ ↦ volume.real (φ_τ '' D₀)` at `t` equals `∫ y in φ_t '' D₀, div v y`. -/
theorem hasDerivAt_volume_real_image_flowOfLipschitz_eulerian
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) (t : ℝ) :
    HasDerivAt (fun τ ↦ volume.real (TauCeti.flowOfLipschitz v hv τ '' D₀))
      (∫ y in TauCeti.flowOfLipschitz v hv t '' D₀, Dynamics.divergence v y) t := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hD₀_meas
    (fun x _ ↦ (TauCeti.differentiable_flowOfLipschitz_apply hv hv_cd t x).hasFDerivAt
      |>.hasFDerivWithinAt)
    (flowOfLipschitz_injective hv t).injOn (Dynamics.divergence v)
  refine (hasDerivAt_volume_real_image_flowOfLipschitz hv hv_cd hD₀_meas hD₀_bdd t).congr_deriv
    (hcov.trans (setIntegral_congr_fun hD₀_meas fun x _ ↦ ?_)).symm
  rw [smul_eq_mul, det_fderiv_flowOfLipschitz_eq_exp_integral_divergence hv hv_cd t x,
    abs_of_pos (Real.exp_pos _), mul_comm]

/-- **Instantaneous Liouville volume derivative at `t = 0`.** For a globally Lipschitz `C¹` vector
field `v` and any bounded measurable set `D₀ ⊆ Fin n → ℝ`, the time derivative of
`τ ↦ volume.real (φ_τ '' D₀)` at `τ = 0` equals `∫ x in D₀, div v x`. -/
theorem hasDerivAt_volume_real_image_flowOfLipschitz_zero
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) :
    HasDerivAt (fun τ ↦ volume.real (TauCeti.flowOfLipschitz v hv τ '' D₀))
      (∫ x in D₀, Dynamics.divergence v x) 0 := by
  have h := hasDerivAt_volume_real_image_flowOfLipschitz_eulerian hv hv_cd hD₀_meas hD₀_bdd 0
  have himg : TauCeti.flowOfLipschitz v hv 0 '' D₀ = D₀ := by
    ext y; simp only [mem_image, Flow.map_zero_apply, exists_eq_right]
  rwa [himg] at h

end LiouvilleVolumeEvolution

/-! ### 4. Dissipativity Criteria -/

section Dissipativity

variable {n : ℕ} {K : ℝ≥0} {v : (Fin n → ℝ) → Fin n → ℝ}

/-- **Exponential volume contraction bound.** If a globally Lipschitz `C¹` vector field `v` has
divergence at most `-c` along forward orbits starting in a bounded measurable set `D₀`, then
`volume.real (φ_t '' D₀) ≤ exp (-c * t) * volume.real D₀` for all `t ≥ 0`. -/
theorem volume_real_image_flowOfLipschitz_le_exp_mul
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) {c : ℝ}
    (hdiv : ∀ t ≥ 0, ∀ x ∈ D₀, Dynamics.divergence v (TauCeti.flowOfLipschitz v hv t x) ≤ -c)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (TauCeti.flowOfLipschitz v hv t '' D₀) ≤ Real.exp (-c * t) * volume.real D₀ := by
  let φ := TauCeti.flowOfLipschitz v hv
  rw [volume_real_image_flowOfLipschitz_eq_integral hv hv_cd hD₀_meas hD₀_bdd t]
  have hle : ∀ x ∈ D₀, Real.exp (∫ s in (0 : ℝ)..t, Dynamics.divergence v (φ s x)) ≤
      Real.exp (-c * t) := fun x hx ↦ by
    apply Real.exp_le_exp.mpr
    have hcont_s : Continuous fun s ↦ Dynamics.divergence v (φ s x) :=
      (continuous_divergence_of_contDiff hv_cd).comp (φ.continuous continuous_id continuous_const)
    have hmono := intervalIntegral.integral_mono_on ht (hcont_s.intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume)) (fun s hs ↦ hdiv s hs.1 x hx)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  calc ∫ x in D₀, Real.exp (∫ s in (0 : ℝ)..t, Dynamics.divergence v (φ s x))
      ≤ ∫ _ in D₀, Real.exp (-c * t) := setIntegral_mono_on
        (integrableOn_of_continuous_isBounded
          (continuous_exp_integral_divergence hv hv_cd t) hD₀_bdd)
        (integrableOn_const (measure_lt_top_of_isBounded hD₀_bdd).ne) hD₀_meas hle
    _ = Real.exp (-c * t) * volume.real D₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Strict phase-space volume contraction.** If `D₀` is a bounded measurable set of strictly
positive Lebesgue volume and `div v (φ_t x) < 0` for every `t ≥ 0` and `x ∈ D₀`, then
`t ↦ volume.real (φ_t '' D₀)` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_volume_real_image_flowOfLipschitz_of_div_neg
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) (hD₀_pos : 0 < volume.real D₀)
    (hdiv : ∀ t ≥ 0, ∀ x ∈ D₀, Dynamics.divergence v (TauCeti.flowOfLipschitz v hv t x) < 0) :
    StrictAntiOn (fun t ↦ volume.real (TauCeti.flowOfLipschitz v hv t '' D₀)) (Set.Ici 0) := by
  let φ := TauCeti.flowOfLipschitz v hv
  have hderiv := hasDerivAt_volume_real_image_flowOfLipschitz hv hv_cd hD₀_meas hD₀_bdd
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hderiv t).deriv]
  let g : (Fin n → ℝ) → ℝ := fun x ↦ Dynamics.divergence v (φ t x) *
    Real.exp (∫ s in (0 : ℝ)..t, Dynamics.divergence v (φ s x))
  have hg_cont : Continuous fun x ↦ -g x :=
    (((continuous_divergence_of_contDiff hv_cd).comp
      (φ.continuous continuous_const continuous_id)).mul
      (continuous_exp_integral_divergence hv hv_cd t)).neg
  have hvol_ne : volume D₀ ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hD₀_pos; exact lt_irrefl 0 hD₀_pos
  have hpos_on : ∀ x ∈ D₀, 0 < -g x := fun x hx ↦
    neg_pos.mpr (mul_neg_of_neg_of_pos (hdiv t ht.le x hx) (Real.exp_pos _))
  have hpos_neg : 0 < ∫ x in D₀, -g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hD₀_meas).mono fun x hx ↦ (hpos_on x hx).le)
      (integrableOn_of_continuous_isBounded hg_cont hD₀_bdd)]
    calc (0 : ℝ≥0∞) < volume D₀ := pos_iff_ne_zero.mpr hvol_ne
      _ = volume (D₀ ∩ D₀) := by rw [inter_self]
      _ ≤ volume (Function.support (fun x ↦ -g x) ∩ D₀) :=
          measure_mono (inter_subset_inter_left D₀ fun x hx ↦ (hpos_on x hx).ne')
  rw [MeasureTheory.integral_neg] at hpos_neg
  linarith

end Dissipativity

/-! ### 5. Local-Flow Liouville Formula for Arbitrary `C¹` Vector Fields -/

section LocalFlow

variable {n : ℕ}

/-- **Local-flow Liouville formula for arbitrary `C¹` vector fields.** Given any `ContDiff ℝ 1`
vector field `v : (Fin n → ℝ) → Fin n → ℝ` (without any global Lipschitz hypothesis) and any
bounded measurable set `D₀`, there exist a globally Lipschitz `C¹` cutoff vector field `w` and a
time horizon `ε > 0` such that on `(-ε, ε)`, every orbit of `w` starting in `D₀` solves
`γ' = v ∘ γ`, and `τ ↦ volume.real (φ_τ^w '' D₀)` has derivative `∫ x in D₀, div v x` at `τ = 0`. -/
theorem exists_localFlow_hasDerivAt_volume_real_zero
    {v : (Fin n → ℝ) → Fin n → ℝ} (hv_cd : ContDiff ℝ 1 v)
    {D₀ : Set (Fin n → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) :
    ∃ (K : ℝ≥0) (w : (Fin n → ℝ) → Fin n → ℝ) (hw : LipschitzWith K w),
      ContDiff ℝ 1 w ∧
      ∃ ε > 0,
        (∀ x ∈ D₀, ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz w hw s x)
            (v (TauCeti.flowOfLipschitz w hw t x)) t) ∧
        HasDerivAt (fun t ↦ volume.real (TauCeti.flowOfLipschitz w hw t '' D₀))
          (∫ x in D₀, Dynamics.divergence v x) 0 := by
  obtain ⟨R, hR⟩ := hD₀_bdd.subset_closedBall (0 : Fin n → ℝ)
  set r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  let χ : ContDiffBump (0 : Fin n → ℝ) :=
    { rIn := r + 1, rOut := r + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let w : (Fin n → ℝ) → Fin n → ℝ := fun x ↦ χ x • v x
  have hw_cd : ContDiff ℝ 1 w := (χ.contDiff (n := 1)).smul hv_cd
  have hw_supp : HasCompactSupport w := χ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := ((hw_cd.continuous_fderiv one_ne_zero).norm).bddAbove_range_of_hasCompactSupport
    ((hw_supp.fderiv ℝ).comp_left norm_zero)
  have hw_lip : LipschitzWith (Real.toNNReal (max C 0)) w :=
    lipschitzWith_of_nnNorm_fderiv_le (hw_cd.differentiable one_ne_zero) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
      exact (hC (mem_range_self x)).trans (le_max_left C 0)
  have hw_eq_v : ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), w y = v y := fun y hy ↦ by
    simp only [w, χ.one_of_mem_closedBall hy, one_smul]
  have hD₀_norm : ∀ x ∈ D₀, ‖x‖ ≤ r := fun x hx ↦ by
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    exact hxR.trans (le_trans (le_max_left R 0) (by linarith))
  obtain ⟨M, hM⟩ := hw_cd.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hw_supp.comp_left norm_zero)
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨_, w, hw_lip, hw_cd, B⁻¹, inv_pos.mpr hB_pos, fun x hx t ht ↦ ?_, ?_⟩
  · let ψ := TauCeti.flowOfLipschitz w hw_lip
    have hflow_mem : ψ t x ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist : ‖ψ t x - x‖ ≤ B * |t| := by
        rw [TauCeti.flowOfLipschitz_eq_add_integral hw_lip x t, add_sub_cancel_left]
        simpa only [sub_zero] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := B)
            fun s _ ↦ (hM (mem_range_self _)).trans (le_trans (le_max_left M 0) (by linarith))
      calc ‖ψ t x‖ = ‖(ψ t x - x) + x‖ := by abel_nf
        _ ≤ ‖ψ t x - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ B * |t| + r := add_le_add hdist (hD₀_norm x hx)
        _ ≤ B * B⁻¹ + r := by gcongr; exact (abs_lt.mpr ht).le
        _ = r + 1 := by rw [mul_inv_cancel₀ hB_pos.ne', add_comm]
    have hderiv := TauCeti.hasDerivAt_flowOfLipschitz hw_lip x t
    rwa [hw_eq_v _ hflow_mem] at hderiv
  · refine (hasDerivAt_volume_real_image_flowOfLipschitz_zero hw_lip hw_cd
      hD₀_meas hD₀_bdd).congr_deriv (setIntegral_congr_fun hD₀_meas fun x hx ↦ ?_)
    have hball : Metric.ball (0 : Fin n → ℝ) (r + 1) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds <| by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hD₀_norm x hx]
    exact Dynamics.divergence_congr_eventuallyEq
      (Filter.mem_of_superset hball fun y hy ↦ hw_eq_v y (Metric.ball_subset_closedBall hy))

end LocalFlow

/-! ### 6. Positive and Negative Sharpness Witnesses -/

section Witnesses

private lemma volume_real_unitSquare : volume.real (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
  rw [Measure.real, Real.volume_Icc_pi_toReal (a := (0 : Fin 2 → ℝ)) (b := 1) (fun _ ↦ zero_le_one)]
  simp

/-- Planar linear contraction vector field `v(x) = -x` on `Fin 2 → ℝ`. -/
def linearContractionFinTwo (x : Fin 2 → ℝ) : Fin 2 → ℝ := -x

/-- Unfolded functional form of `ODE.linearContractionFinTwo`. -/
theorem linearContractionFinTwo_def : linearContractionFinTwo = fun x ↦ -x := by rfl

@[simp, grind =] theorem linearContractionFinTwo_apply (x : Fin 2 → ℝ) :
    linearContractionFinTwo x = -x := by rfl

/-- The planar contraction vector field is `1`-Lipschitz. -/
theorem lipschitzWith_linearContractionFinTwo : LipschitzWith 1 linearContractionFinTwo :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    simp only [linearContractionFinTwo_apply, NNReal.coe_one, one_mul, dist_neg_neg, le_rfl]

/-- The planar contraction vector field is `C¹`. -/
theorem contDiff_linearContractionFinTwo : ContDiff ℝ 1 linearContractionFinTwo := contDiff_id.neg

/-- The divergence of `linearContractionFinTwo` equals `-2` everywhere on `Fin 2 → ℝ`. -/
theorem linearContractionFinTwo_divergence (x : Fin 2 → ℝ) :
    Dynamics.divergence linearContractionFinTwo x = -2 := by
  rw [linearContractionFinTwo_def, Dynamics.divergence_neg, Dynamics.divergence_def,
    Fin.sum_univ_two]
  simp only [Dynamics.partialDeriv_coord_self]; norm_num

/-- Positive witness: under `linearContractionFinTwo`, the unit square `[0, 1]^2` evolves with
exact volume `exp (-2 * t)`. -/
theorem linearContractionFinTwo_volume_real_unitCube (t : ℝ) :
    volume.real (TauCeti.flowOfLipschitz linearContractionFinTwo
      lipschitzWith_linearContractionFinTwo t '' Set.Icc (0 : Fin 2 → ℝ) 1) =
      Real.exp (-2 * t) := by
  rw [volume_real_image_flowOfLipschitz_eq_integral lipschitzWith_linearContractionFinTwo
    contDiff_linearContractionFinTwo measurableSet_Icc isCompact_Icc.isBounded t]
  simp only [linearContractionFinTwo_divergence, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, setIntegral_const, volume_real_unitSquare, one_mul, mul_comm t (-2)]

/-- Positive witness: at `t = 0`, the time derivative of the unit square volume under
`linearContractionFinTwo` equals `-2`. -/
theorem linearContractionFinTwo_hasDerivAt_volume_real_zero :
    HasDerivAt (fun t ↦ volume.real (TauCeti.flowOfLipschitz linearContractionFinTwo
      lipschitzWith_linearContractionFinTwo t '' Set.Icc (0 : Fin 2 → ℝ) 1)) (-2) 0 := by
  refine (hasDerivAt_volume_real_image_flowOfLipschitz_zero lipschitzWith_linearContractionFinTwo
    contDiff_linearContractionFinTwo measurableSet_Icc isCompact_Icc.isBounded).congr_deriv ?_
  simp only [linearContractionFinTwo_divergence, setIntegral_const, smul_eq_mul,
    volume_real_unitSquare, one_mul]

/-- Positive witness: the volume of the unit square under `linearContractionFinTwo` is strictly
decreasing on `[0, ∞)`. -/
theorem linearContractionFinTwo_strictAntiOn_volume_real :
    StrictAntiOn (fun t ↦ volume.real (TauCeti.flowOfLipschitz linearContractionFinTwo
      lipschitzWith_linearContractionFinTwo t '' Set.Icc (0 : Fin 2 → ℝ) 1)) (Set.Ici 0) :=
  strictAntiOn_volume_real_image_flowOfLipschitz_of_div_neg
    lipschitzWith_linearContractionFinTwo contDiff_linearContractionFinTwo
    measurableSet_Icc isCompact_Icc.isBounded
    (by rw [volume_real_unitSquare]; exact zero_lt_one)
    (fun _ _ _ _ ↦ by rw [linearContractionFinTwo_divergence]; norm_num)

/-- Planar rotation (harmonic oscillator) vector field `v(x) = ![-x 1, x 0]` on `Fin 2 → ℝ`. -/
def planarRotationFinTwo (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

/-- Unfolded functional form of `ODE.planarRotationFinTwo`. -/
theorem planarRotationFinTwo_def : planarRotationFinTwo = fun x ↦ ![-x 1, x 0] := by rfl

@[simp, grind =] theorem planarRotationFinTwo_apply (x : Fin 2 → ℝ) :
    planarRotationFinTwo x = ![-x 1, x 0] := by rfl

/-- The planar rotation vector field is `1`-Lipschitz. -/
theorem lipschitzWith_planarRotationFinTwo : LipschitzWith 1 planarRotationFinTwo :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; fin_cases i
    · change ‖-x 1 - -y 1‖ ≤ ‖x - y‖
      rw [show -x 1 - -y 1 = -(x - y) 1 by simp; ring, norm_neg]
      exact norm_le_pi_norm (x - y) 1
    · exact norm_le_pi_norm (x - y) 0

/-- The planar rotation vector field is `C¹`. -/
theorem contDiff_planarRotationFinTwo : ContDiff ℝ 1 planarRotationFinTwo :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).neg
    · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)

/-- Negative/sharpness witness: `planarRotationFinTwo` is everywhere divergence-free. -/
theorem planarRotationFinTwo_divergence (x : Fin 2 → ℝ) :
    Dynamics.divergence planarRotationFinTwo x = 0 := by
  rw [Dynamics.divergence_def, Fin.sum_univ_two]
  have h0 : (fun y : Fin 2 → ℝ ↦ planarRotationFinTwo y 0) = fun y ↦ -y 1 := rfl
  have h1 : (fun y : Fin 2 → ℝ ↦ planarRotationFinTwo y 1) = fun y ↦ y 0 := rfl
  rw [h0, h1, Dynamics.partialDeriv_neg,
    Dynamics.partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Dynamics.partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Negative/sharpness witness: `planarRotationFinTwo` preserves Lebesgue volume for every bounded
measurable set `D₀ ⊆ Fin 2 → ℝ` and every `t : ℝ`. -/
theorem planarRotationFinTwo_volume_real_invariant
    {D₀ : Set (Fin 2 → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) (t : ℝ) :
    volume.real (TauCeti.flowOfLipschitz planarRotationFinTwo
      lipschitzWith_planarRotationFinTwo t '' D₀) = volume.real D₀ := by
  rw [volume_real_image_flowOfLipschitz_eq_integral lipschitzWith_planarRotationFinTwo
    contDiff_planarRotationFinTwo hD₀_meas hD₀_bdd t]
  simp only [planarRotationFinTwo_divergence, intervalIntegral.integral_zero, Real.exp_zero,
    setIntegral_const, smul_eq_mul, mul_one]

/-- Negative/sharpness witness: the flow of `planarRotationFinTwo` has zero volume derivative and
fails strict volume contraction on any bounded measurable set `D₀`. -/
theorem planarRotationFinTwo_not_strictAntiOn_volume_real
    {D₀ : Set (Fin 2 → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) :
    HasDerivAt (fun t ↦ volume.real (TauCeti.flowOfLipschitz planarRotationFinTwo
      lipschitzWith_planarRotationFinTwo t '' D₀)) 0 0 ∧
    ¬ StrictAntiOn (fun t ↦ volume.real (TauCeti.flowOfLipschitz planarRotationFinTwo
      lipschitzWith_planarRotationFinTwo t '' D₀)) (Set.Ici 0) := by
  refine ⟨?_, fun hanti ↦ ?_⟩
  · simpa only [planarRotationFinTwo_divergence, integral_zero] using
      hasDerivAt_volume_real_image_flowOfLipschitz_zero
        lipschitzWith_planarRotationFinTwo contDiff_planarRotationFinTwo hD₀_meas hD₀_bdd
  · have hlt := hanti Set.self_mem_Ici (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) zero_lt_one
    dsimp only at hlt
    rw [planarRotationFinTwo_volume_real_invariant hD₀_meas hD₀_bdd 1,
      planarRotationFinTwo_volume_real_invariant hD₀_meas hD₀_bdd 0] at hlt
    exact lt_irrefl _ hlt

end Witnesses

end ODE
