/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DiPernaLions
public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Analysis.StokesOseenExterior.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Whole-Space Divergence Vanishing, Weak-Divergence Extensions, and Orthonormal Slice Splitting

This module develops foundational divergence calculus, bounded smooth test-function extensions for
`MeasureTheory.HasWeakDivergence`, and orthonormal slice decompositions on finite-dimensional real
inner product spaces:

- **Integrable Divergence Vanishing & Weak-Divergence Extensions** (`MeasureTheory`, `ContDiff`):
  - `MeasureTheory.pointwiseDiv_smul_const`: `div (f • v) = ∂_v f`.
  - `MeasureTheory.integral_pointwiseDiv_eq_zero_of_integrable`: vanishing of `∫ div Z dμ` for an
    integrable `C¹` vector field with integrable pointwise divergence via radial smooth cutoffs.
  - `MeasureTheory.HasWeakDivergence.locallyIntegrable_field`,
    `MeasureTheory.HasWeakDivergence.locallyIntegrable_div`,
    `MeasureTheory.HasWeakDivergence.integral_gradient_inner_eq`,
    `MeasureTheory.HasWeakDivergence.integral_gradient_inner_eq_of_bounded`,
    `ContDiff.hasWeakDivergence`: classical `C¹` weak-divergence bridge and bounded `C^∞`
    integration-by-parts extensions for `MeasureTheory.HasWeakDivergence`.
- **Orthonormal Slice Splitting** (`MeasureTheory`):
  - `MeasureTheory.orthogonalSliceBasis` (`_inl`, `_inr`, `_mem_orthogonalHyperplane`):
    orthonormal basis splitting `EuclideanSpace ℝ (Fin n)` into `e ⊕ orthogonalHyperplane e`.
  - `MeasureTheory.pointwiseDiv_eq_orthogonalSliceBasis_sum`: trace decomposition of
    `pointwiseDiv` into longitudinal and transverse hyperplane derivatives.
-/

public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace TauCeti.PDE
open scoped ContDiff Distributions Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Integrable Divergence Vanishing and Weak Divergence -/

namespace MeasureTheory

section CutoffHelpers

private noncomputable def radialCutoff {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)

private lemma contDiff_radialCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) : ContDiff ℝ ∞ (radialCutoff (E := E) n) := by
  have hnorm : ContDiff ℝ ∞ (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (hnorm.div_const _))

private lemma radialCutoff_nonneg {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (x : E) : 0 ≤ radialCutoff n x :=
  Real.smoothTransition.nonneg _

private lemma radialCutoff_le_one {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (x : E) : radialCutoff n x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma hasCompactSupport_radialCutoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    HasCompactSupport (radialCutoff (E := E) n) := by
  set R : ℝ := Real.sqrt 2 * ((n : ℝ) + 1)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlt
  have hR : 0 ≤ (n : ℝ) + 1 := by positivity
  have hR0 : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg 2) hR
  have hsq : 2 * ((n : ℝ) + 1) ^ 2 < ‖x‖ ^ 2 := by
    have hlt2 := sq_lt_sq' (by linarith [norm_nonneg x, hR0]) hlt
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hlt2
    exact hlt2
  have hle : 2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    exact hsq.le
  exact hx (Real.smoothTransition.zero_of_nonpos hle)

private lemma gradient_radialCutoff_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (n : ℕ) (x : E) :
    ∇ (radialCutoff (E := E) n) x =
      (deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) *
        (-2 / ((n : ℝ) + 1) ^ 2)) • x := by
  have heq : (fun y : E ↦ 2 - ‖y‖ ^ 2 / ((n : ℝ) + 1) ^ 2) =
      fun y : E ↦ (-2 / ((n : ℝ) + 1) ^ 2) / 2 * ‖y‖ ^ 2 + 2 := by
    ext y; ring
  have hlin : HasGradientAt (fun y : E ↦ 2 - ‖y‖ ^ 2 / ((n : ℝ) + 1) ^ 2)
      ((-2 / ((n : ℝ) + 1) ^ 2) • x) x :=
    heq ▸ TauCeti.hasGradientAt_mul_norm_sq_add (-2 / ((n : ℝ) + 1) ^ 2) 2 x
  have hder : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2))
      (2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
  have hcomp :=
    (hder.comp_hasGradientAt (g := fun y : E ↦ 2 - ‖y‖ ^ 2 / ((n : ℝ) + 1) ^ 2) hlin).gradient
  have hdef : radialCutoff (E := E) n =
      Real.smoothTransition ∘ fun y : E ↦ 2 - ‖y‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := rfl
  rw [hdef, hcomp, smul_smul]

private lemma exists_bound_norm_gradient_radialCutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (x : E), ‖∇ (radialCutoff (E := E) n) x‖ ≤ C / ((n : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * Real.sqrt 2 * M, by positivity, fun n x ↦ ?_⟩
  set R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by positivity
  rw [gradient_radialCutoff_eq, norm_smul, Real.norm_eq_abs]
  set u : ℝ := 2 - ‖x‖ ^ 2 / R ^ 2
  by_cases hu0 : u < 0
  · rw [Real.smoothTransition.deriv_of_neg hu0, zero_mul, abs_zero, zero_mul]
    positivity
  · by_cases hu1 : 1 < u
    · rw [Real.smoothTransition.deriv_of_one_lt hu1, zero_mul, abs_zero, zero_mul]
      positivity
    · have hu_nn : 0 ≤ u := not_lt.mp hu0
      have hx2 : ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
        have hdiv : ‖x‖ ^ 2 / R ^ 2 ≤ 2 := by dsimp only [u] at hu_nn; linarith
        rwa [div_le_iff₀ (by positivity)] at hdiv
      have hx_le : ‖x‖ ≤ Real.sqrt 2 * R := by
        rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hR.le, ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt hx2
      have hd_le : |deriv Real.smoothTransition u| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM u
      have habs_coef : |(-2 : ℝ) / R ^ 2| = 2 / R ^ 2 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (sq_pos_of_pos hR)]
      calc |deriv Real.smoothTransition u * (-2 / R ^ 2)| * ‖x‖
          = |deriv Real.smoothTransition u| * (2 / R ^ 2) * ‖x‖ := by
            rw [abs_mul, habs_coef]
        _ ≤ M * (2 / R ^ 2) * (Real.sqrt 2 * R) := by gcongr
        _ = (2 * Real.sqrt 2 * M) / R := by field_simp [hR.ne']

private lemma tendsto_radialCutoff_one {E : Type*} [NormedAddCommGroup E] (x : E) :
    Tendsto (fun n : ℕ ↦ radialCutoff n x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 2) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hinv : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := ‖x‖ ^ 2)).mul (tendsto_inv_atTop_zero.comp hnat)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 :=
    ((tendsto_order.1 hlim).1 1 (by norm_num)).mono fun _ h ↦ h.le
  exact tendsto_const_nhds.congr'
    (hev.mono fun _ hn ↦ (Real.smoothTransition.one_of_one_le hn).symm)

private lemma tendsto_gradient_radialCutoff_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    Tendsto (fun n : ℕ ↦ ∇ (radialCutoff (E := E) n) x) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_norm_gradient_radialCutoff (E := E)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hC n x) ?_
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
    (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hadd)

end CutoffHelpers

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise divergence of a scalar multiple of a constant vector equals the directional
derivative along that vector: `div (f • v) x = fderiv ℝ f x v`. -/
theorem pointwiseDiv_smul_const [FiniteDimensional ℝ E] {f : E → ℝ} {v x : E}
    (hf : DifferentiableAt ℝ f x) :
    pointwiseDiv (fun y ↦ f y • v) x = fderiv ℝ f x v := by
  rw [pointwiseDiv_smul hf (differentiableAt_const v), pointwiseDiv_const, mul_zero, add_zero,
    inner_gradient_left]

/-- **Whole-space divergence theorem for integrable `C¹` vector fields**: if `Z : E → E` is `C¹`,
integrable, and has integrable pointwise divergence against an additive Haar measure `μ`, then
`∫ x, pointwiseDiv Z x ∂μ = 0`. -/
theorem integral_pointwiseDiv_eq_zero_of_integrable [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hZ_int : Integrable Z μ)
    (hdiv_int : Integrable (pointwiseDiv Z) μ) :
    ∫ x, pointwiseDiv Z x ∂μ = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_norm_gradient_radialCutoff (E := E)
  have hvan (n : ℕ) : ∫ x, pointwiseDiv (fun y ↦ radialCutoff n y • Z y) x ∂μ = 0 :=
    integral_pointwiseDiv_eq_zero_of_hasCompactSupport
      (((contDiff_radialCutoff n).of_le (by simp)).smul hZ)
      (hasCompactSupport_radialCutoff n).smul_right
  have hsplit (n : ℕ) (x : E) :
      pointwiseDiv (fun y ↦ radialCutoff n y • Z y) x =
        ⟪∇ (radialCutoff (E := E) n) x, Z x⟫_ℝ + radialCutoff n x * pointwiseDiv Z x :=
    pointwiseDiv_smul ((contDiff_radialCutoff n).differentiable (by simp) _)
      (hZ.differentiable one_ne_zero _)
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ x, pointwiseDiv (fun y ↦ radialCutoff n y • Z y) x ∂μ)
      atTop (𝓝 (∫ x, pointwiseDiv Z x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (μ := μ)
      (fun x ↦ C * ‖Z x‖ + ‖pointwiseDiv Z x‖) (fun n ↦ ?_)
      ((hZ_int.norm.const_mul C).add hdiv_int.norm) (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [funext (hsplit n)]
      have hgrad_cont : Continuous (∇ (radialCutoff (E := E) n)) :=
        (contDiff_radialCutoff n).continuous_gradient (by simp)
      have h1 : AEStronglyMeasurable (fun x ↦ ⟪∇ (radialCutoff (E := E) n) x, Z x⟫_ℝ) μ :=
        (hgrad_cont.inner hZ.continuous).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x ↦ radialCutoff n x * pointwiseDiv Z x) μ :=
        (contDiff_radialCutoff n).continuous.aestronglyMeasurable.mul hdiv_int.aestronglyMeasurable
      exact h1.add h2
    · rw [hsplit n x]
      calc ‖⟪∇ (radialCutoff (E := E) n) x, Z x⟫_ℝ + radialCutoff n x * pointwiseDiv Z x‖
          ≤ ‖⟪∇ (radialCutoff (E := E) n) x, Z x⟫_ℝ‖ + ‖radialCutoff n x * pointwiseDiv Z x‖ :=
            norm_add_le _ _
        _ ≤ ‖∇ (radialCutoff (E := E) n) x‖ * ‖Z x‖ +
              |radialCutoff n x| * ‖pointwiseDiv Z x‖ := by
            gcongr
            · exact abs_real_inner_le_norm _ _
            · rw [norm_mul, Real.norm_eq_abs]
        _ ≤ C * ‖Z x‖ + 1 * ‖pointwiseDiv Z x‖ := by
            gcongr
            · exact (hC n x).trans (div_le_self hC0 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            · rw [abs_of_nonneg (radialCutoff_nonneg n x)]; exact radialCutoff_le_one n x
        _ = C * ‖Z x‖ + ‖pointwiseDiv Z x‖ := by rw [one_mul]
    · simp_rw [hsplit]
      have h1 : Tendsto (fun m : ℕ ↦ ⟪∇ (radialCutoff (E := E) m) x, Z x⟫_ℝ) atTop (𝓝 0) := by
        simpa only [inner_zero_left] using (tendsto_gradient_radialCutoff_zero x).inner
          (tendsto_const_nhds (x := Z x))
      have h2 : Tendsto (fun m : ℕ ↦ radialCutoff m x * pointwiseDiv Z x) atTop
          (𝓝 (1 * pointwiseDiv Z x)) :=
        (tendsto_radialCutoff_one x).mul tendsto_const_nhds
      simpa only [zero_add, one_mul] using h1.add h2
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hvan n).symm)

/-- Local integrability of a vector field admitting a weak divergence. -/
theorem HasWeakDivergence.locallyIntegrable_field [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} {V : E → E} {D : E → ℝ} (h : HasWeakDivergence μ V D) :
    LocallyIntegrable V μ := h.1

/-- Local integrability of the weak divergence scalar density. -/
theorem HasWeakDivergence.locallyIntegrable_div [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} {V : E → E} {D : E → ℝ} (h : HasWeakDivergence μ V D) :
    LocallyIntegrable D μ := h.2.1

/-- Integration-by-parts pairing `∫ ⟪∇ φ, V⟫ dμ = -∫ φ D dμ` against a compactly supported `C^∞`
test function `φ : E → ℝ`. -/
theorem HasWeakDivergence.integral_gradient_inner_eq [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} {V : E → E} {D : E → ℝ} (h : HasWeakDivergence μ V D)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x, ⟪∇ φ x, V x⟫_ℝ ∂μ = -∫ x, φ x * D x ∂μ := by
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hφ_cs, Set.subset_univ _⟩
  exact h.2.2 ψ

/-- Extension of the weak-divergence integration-by-parts pairing to globally integrable `(V, D)`
against bounded `C^∞` test functions `φ` with bounded gradient. -/
theorem HasWeakDivergence.integral_gradient_inner_eq_of_bounded [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {V : E → E} {D : E → ℝ}
    (h : HasWeakDivergence μ V D) (hV_int : Integrable V μ) (hD_int : Integrable D μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {A B : ℝ} (hA : ∀ x, |φ x| ≤ A)
    (hB : ∀ x, ‖∇ φ x‖ ≤ B) :
    ∫ x, ⟪∇ φ x, V x⟫_ℝ ∂μ = -∫ x, φ x * D x ∂μ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_norm_gradient_radialCutoff (E := E)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hstep (n : ℕ) :
      ∫ x, ⟪∇ (fun y ↦ radialCutoff n y * φ y) x, V x⟫_ℝ ∂μ =
        -∫ x, radialCutoff n x * φ x * D x ∂μ :=
    h.integral_gradient_inner_eq ((contDiff_radialCutoff n).mul hφ)
      ((hasCompactSupport_radialCutoff n).mul_right)
  have hgrad (n : ℕ) (x : E) :
      ∇ (fun y ↦ radialCutoff n y * φ y) x =
        radialCutoff n x • ∇ φ x + φ x • ∇ (radialCutoff (E := E) n) x := by
    have hdc := ((contDiff_radialCutoff n).differentiable (by simp) x).hasFDerivAt
    have hdφ := (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
    apply (InnerProductSpace.toDual ℝ E).injective
    simp only [toDual_gradient, map_add, map_smul]
    rw [fderiv_fun_mul hdc.differentiableAt hdφ.differentiableAt, add_comm]
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∫ x, ⟪∇ (fun y ↦ radialCutoff n y * φ y) x, V x⟫_ℝ ∂μ)
      atTop (𝓝 (∫ x, ⟪∇ φ x, V x⟫_ℝ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (μ := μ)
      (fun x ↦ (B + A * C) * ‖V x‖) (fun n ↦ ?_) (hV_int.norm.const_mul _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have hc : Continuous (fun y ↦ ∇ (fun z ↦ radialCutoff n z * φ z) y) :=
        (((contDiff_radialCutoff n).of_le (by simp)).mul hφ_c1).continuous_gradient one_ne_zero
      exact AEStronglyMeasurable.inner (𝕜 := ℝ) hc.aestronglyMeasurable
        hV_int.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hgrad n x]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖radialCutoff n x • ∇ φ x + φ x • ∇ (radialCutoff (E := E) n) x‖
          ≤ ‖radialCutoff n x • ∇ φ x‖ + ‖φ x • ∇ (radialCutoff (E := E) n) x‖ :=
            norm_add_le _ _
        _ ≤ 1 * B + A * C := by
            rw [norm_smul, norm_smul,
              Real.norm_of_nonneg (radialCutoff_nonneg n x), Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul (radialCutoff_le_one n x) (hB x) (norm_nonneg _) zero_le_one)
              (mul_le_mul (hA x)
                ((hC n x).trans (div_le_self hC0 (by linarith [Nat.cast_nonneg (α := ℝ) n])))
                (norm_nonneg _) hA0)
        _ = B + A * C := by rw [one_mul]
    · simp_rw [hgrad]
      have h1 : Tendsto (fun m : ℕ ↦ radialCutoff m x • ∇ φ x) atTop (𝓝 (∇ φ x)) := by
        simpa only [one_smul] using
          (tendsto_radialCutoff_one x).smul (tendsto_const_nhds (x := ∇ φ x))
      have h2 : Tendsto (fun m : ℕ ↦ φ x • ∇ (radialCutoff (E := E) m) x) atTop (𝓝 0) := by
        simpa only [smul_zero] using
          (tendsto_const_nhds (x := φ x)).smul (tendsto_gradient_radialCutoff_zero x)
      have hsum : Tendsto (fun m : ℕ ↦
          radialCutoff m x • ∇ φ x + φ x • ∇ (radialCutoff (E := E) m) x) atTop (𝓝 (∇ φ x)) := by
        simpa only [add_zero] using h1.add h2
      exact hsum.inner (tendsto_const_nhds (x := V x))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ -∫ x, radialCutoff n x * φ x * D x ∂μ)
      atTop (𝓝 (-∫ x, φ x * D x ∂μ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence (μ := μ)
      (fun x ↦ A * ‖D x‖) (fun n ↦ ?_) (hD_int.norm.const_mul A)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_))
    · exact ((contDiff_radialCutoff n).continuous.mul hφ.continuous).aestronglyMeasurable.mul
        hD_int.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (radialCutoff_nonneg n x)]
      calc radialCutoff n x * |φ x| * |D x|
          ≤ 1 * A * ‖D x‖ := by
            gcongr
            · exact radialCutoff_le_one n x
            · exact hA x
            · exact (Real.norm_eq_abs (D x)).symm.le
        _ = A * ‖D x‖ := by rw [one_mul]
    · simpa only [one_mul] using
        ((tendsto_radialCutoff_one x).mul tendsto_const_nhds).mul tendsto_const_nhds
  exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hstep n) hlim_rhs

end Divergence

end MeasureTheory

namespace ContDiff

/-- Every `C¹` vector field admits its pointwise divergence `pointwiseDiv V` as a weak divergence
against any additive Haar measure. -/
theorem hasWeakDivergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → E} (hV : ContDiff ℝ 1 V) :
    MeasureTheory.HasWeakDivergence μ V (pointwiseDiv V) := by
  have hdiv_cont : Continuous (pointwiseDiv V) :=
    continuousOn_univ.mp (continuousOn_pointwiseDiv isOpen_univ hV.contDiffOn)
  refine ⟨hV.continuous.locallyIntegrable, hdiv_cont.locallyIntegrable, fun ψ ↦ ?_⟩
  let φ : E → ℝ := ψ
  have hφ : ContDiff ℝ 1 φ := ψ.contDiff.of_le (by simp)
  have hφ_cs : HasCompactSupport φ := ψ.hasCompactSupport
  have hZ : ContDiff ℝ 1 (fun x ↦ φ x • V x) := hφ.smul hV
  have hZ_cs : HasCompactSupport (fun x ↦ φ x • V x) := hφ_cs.smul_right
  have hvan := integral_pointwiseDiv_eq_zero_of_hasCompactSupport (μ := μ) hZ hZ_cs
  have h1 : Integrable (fun x ↦ ⟪∇ φ x, V x⟫_ℝ) μ :=
    ((hφ.continuous_gradient one_ne_zero).inner hV.continuous).integrable_of_hasCompactSupport
      (hφ_cs.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have h2 : Integrable (fun x ↦ φ x * pointwiseDiv V x) μ :=
    (hφ.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hφ_cs.mul_right
  have hsplit : (fun x ↦ pointwiseDiv (fun y ↦ φ y • V y) x) =
      fun x ↦ ⟪∇ φ x, V x⟫_ℝ + φ x * pointwiseDiv V x :=
    funext fun x ↦ pointwiseDiv_smul (hφ.differentiable one_ne_zero x)
      (hV.differentiable one_ne_zero x)
  rw [hsplit, integral_add h1 h2] at hvan
  linarith

end ContDiff

/-! ### Orthonormal Hyperplane Basis Splitting -/

namespace MeasureTheory

section SliceBasis

open InnerProductSpace

private noncomputable def orthogonalSliceVectors {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    Unit ⊕ Fin (Module.finrank ℝ ↥(orthogonalHyperplane e)) → EuclideanSpace ℝ (Fin n)
  | Sum.inl () => e
  | Sum.inr i => (stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e) i).1

private lemma orthonormal_orthogonalSliceVectors {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ = 1) : Orthonormal ℝ (orthogonalSliceVectors e) := by
  set bH := stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e)
  rw [orthonormal_iff_ite]
  rintro (u | i) (v | j)
  · simp only [orthogonalSliceVectors, real_inner_self_eq_norm_sq, he, one_pow, ↓reduceIte]
  · simp only [orthogonalSliceVectors, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]
    exact (mem_orthogonalHyperplane_iff e _).mp (bH j).2
  · simp only [orthogonalSliceVectors, reduceCtorEq, ↓reduceIte]
    exact (mem_orthogonalHyperplane_iff e _).mp (bH i).2
  · simp only [orthogonalSliceVectors, Sum.inr.injEq]
    simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp bH.orthonormal i j

private lemma span_orthogonalSliceVectors {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ⊤ ≤ Submodule.span ℝ (Set.range (orthogonalSliceVectors e)) := by
  intro x _
  set bH := stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e)
  let y : ↥(orthogonalHyperplane e) :=
    ⟨x - ⟪x, e⟫_ℝ • e, sub_inner_smul_mem_orthogonalHyperplane e he x⟩
  have hy_sum : ∑ i, bH.repr y i • bH i = y := bH.sum_repr y
  have hy_val : ∑ i, bH.repr y i • (bH i).1 = y.1 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hy_sum
  have hx_eq : x = ⟪x, e⟫_ℝ • e + ∑ i, bH.repr y i • (bH i).1 := by
    rw [hy_val]; dsimp only [y]; abel
  rw [hx_eq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (), rfl⟩)) ?_
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)

/-- Canonical orthonormal basis of `EuclideanSpace ℝ (Fin n)` extending a unit vector `e` by the
standard orthonormal basis of its orthogonal hyperplane `orthogonalHyperplane e`. -/
noncomputable def orthogonalSliceBasis {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    OrthonormalBasis (Unit ⊕ Fin (Module.finrank ℝ ↥(orthogonalHyperplane e))) ℝ
      (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_orthogonalSliceVectors e he) (span_orthogonalSliceVectors e he)

/-- The longitudinal basis element `Sum.inl ()` of `orthogonalSliceBasis e he` is `e`. -/
@[simp, grind =]
theorem orthogonalSliceBasis_inl {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    orthogonalSliceBasis e he (Sum.inl ()) = e := by
  rw [orthogonalSliceBasis, OrthonormalBasis.coe_mk]; rfl

/-- The transverse basis elements `Sum.inr i` of `orthogonalSliceBasis e he` are the ambient
vectors of `stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e)`. -/
@[simp, grind =]
theorem orthogonalSliceBasis_inr {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (i : Fin (Module.finrank ℝ ↥(orthogonalHyperplane e))) :
    orthogonalSliceBasis e he (Sum.inr i) =
      (stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e) i).1 := by
  rw [orthogonalSliceBasis, OrthonormalBasis.coe_mk]; rfl

/-- Every transverse vector `orthogonalSliceBasis e he (Sum.inr i)` belongs to
`orthogonalHyperplane e`. -/
theorem orthogonalSliceBasis_mem_orthogonalHyperplane {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ = 1) (i : Fin (Module.finrank ℝ ↥(orthogonalHyperplane e))) :
    orthogonalSliceBasis e he (Sum.inr i) ∈ orthogonalHyperplane e := by
  rw [orthogonalSliceBasis_inr]; exact (stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e) i).2

/-- Splitting of `TauCeti.PDE.pointwiseDiv` into longitudinal and transverse hyperplane trace terms
along `orthogonalSliceBasis e he`. -/
theorem pointwiseDiv_eq_orthogonalSliceBasis_sum {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ = 1) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.pointwiseDiv F x =
      ⟪fderiv ℝ F x e, e⟫_ℝ +
        ∑ i : Fin (Module.finrank ℝ ↥(orthogonalHyperplane e)),
          ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e) i).1,
            (stdOrthonormalBasis ℝ ↥(orthogonalHyperplane e) i).1⟫_ℝ := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
      (orthogonalSliceBasis e he),
    Fintype.sum_sum_type, Fintype.sum_unique, ContinuousLinearMap.coe_coe]
  congr 1
  · rw [real_inner_comm, orthogonalSliceBasis_inl]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, orthogonalSliceBasis_inr]

end SliceBasis

end MeasureTheory
