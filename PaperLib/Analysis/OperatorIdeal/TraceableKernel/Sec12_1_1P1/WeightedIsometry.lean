/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Linear Isometry Conjugation and Weighted $L^2$ Transfer for Density Measures

This module develops two reusable operator-theoretic and measure-theoretic building blocks for
trace-class and Hilbert–Schmidt integral operators on weighted $L^2$ spaces:

1. **Isometry-conjugation invariance of nuclear norm and operator trace**: for any linear isometry
   `V : H₁ →ₗᵢ[𝕜] H₂` between complete Hilbert spaces over `[RCLike 𝕜]`, we prove
   `V† ∘L V = id`, `(V ∘L T ∘L V†).nuclearENorm = T.nuclearENorm` for every bounded endomorphism
   `T : H₁ →L[𝕜] H₁`, and `(V ∘L T ∘L V†).operatorTrace = T.operatorTrace` whenever
   `T.nuclearENorm < ∞`.
2. **Weighted $L^2$ isometry for density measures `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`**:
   for an a.e. measurable nonnegative density `f : α → ℝ`, multiplication by
   `x ↦ (Real.sqrt (f x) : ℂ)` yields a `ℂ`-linear isometry `MeasureTheory.withDensityL2Isometry`
   from `L²(μ.withDensity (ofReal ∘ f))` into `L²(μ)` with adjoint multiplying by
   `x ↦ ((Real.sqrt (f x))⁻¹ : ℂ)`. We also construct the contractive $L^\infty$ lift
   `MeasureTheory.withDensityMulOpLift` intertwining `Lp.mulOp`, and the isometric product-kernel
   transfer `MeasureTheory.withDensityKernelL2` intertwining `hilbertSchmidtIntegralCLM` with
   conjugation by `withDensityL2Isometry`.

## Main declarations

- `ContinuousLinearMap.adjoint_comp_linearIsometry`,
  `ContinuousLinearMap.nuclearENorm_conj_linearIsometry`,
  `ContinuousLinearMap.operatorTrace_conj_linearIsometry`.
- `MeasureTheory.eLpNorm_sqrt_mul_withDensity`,
  `MeasureTheory.memLp_sqrt_mul_of_memLp_withDensity`,
  `MeasureTheory.withDensityL2Isometry`,
  `MeasureTheory.coeFn_withDensityL2Isometry`,
  `MeasureTheory.coeFn_adjoint_withDensityL2Isometry`.
- `MeasureTheory.withDensityMulOpLift`,
  `MeasureTheory.coeFn_withDensityMulOpLift`,
  `MeasureTheory.coeFn_withDensityMulOpLift_withDensity`,
  `MeasureTheory.coeFn_withDensityMulOpLift_mul_sqrt`,
  `MeasureTheory.norm_withDensityMulOpLift_le`,
  `MeasureTheory.withDensityL2Isometry_mulOp`,
  `MeasureTheory.conj_withDensityL2Isometry_mulOp_comp`.
- `MeasureTheory.withDensityKernelL2`,
  `MeasureTheory.coeFn_withDensityKernelL2`,
  `MeasureTheory.norm_withDensityKernelL2`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_withDensityKernelL2`.
-/

public section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### Isometry-conjugation invariance of nuclear norm and operator trace -/

namespace ContinuousLinearMap

section LinearIsometryConjugation

variable {𝕜 : Type*} [RCLike 𝕜]
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The Hilbert-space adjoint of a linear isometry `V : H₁ →ₗᵢ[𝕜] H₂` is a left inverse to
`V.toContinuousLinearMap`. -/
theorem adjoint_comp_linearIsometry (V : H₁ →ₗᵢ[𝕜] H₂) :
    adjoint V.toContinuousLinearMap ∘L V.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 H₁ :=
  V.adjoint_comp_self

/-- Conjugation by a linear isometry `V : H₁ →ₗᵢ[𝕜] H₂` preserves the nuclear extended norm of
every bounded endomorphism `T : H₁ →L[𝕜] H₁`. -/
theorem nuclearENorm_conj_linearIsometry (V : H₁ →ₗᵢ[𝕜] H₂) (T : H₁ →L[𝕜] H₁) :
    (V.toContinuousLinearMap ∘L T ∘L adjoint V.toContinuousLinearMap).nuclearENorm =
      T.nuclearENorm := by
  let Vc := V.toContinuousLinearMap
  have hV : ‖Vc‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 V.norm_toContinuousLinearMap_le
  have hVadj : ‖adjoint Vc‖ₑ ≤ 1 := by
    rw [← ofReal_norm, LinearIsometryEquiv.norm_map]
    exact ENNReal.ofReal_le_one.2 V.norm_toContinuousLinearMap_le
  refine le_antisymm ?_ ?_
  · calc (Vc ∘L T ∘L adjoint Vc).nuclearENorm
        ≤ ‖Vc‖ₑ * T.nuclearENorm * ‖adjoint Vc‖ₑ := nuclearENorm_comp_comp_le Vc T (adjoint Vc)
      _ ≤ 1 * T.nuclearENorm * 1 := by gcongr
      _ = T.nuclearENorm := by rw [one_mul, mul_one]
  · have hback : adjoint Vc ∘L (Vc ∘L T ∘L adjoint Vc) ∘L Vc = T := by
      simp only [Vc, comp_assoc, adjoint_comp_linearIsometry, comp_id]
      rw [← comp_assoc, adjoint_comp_linearIsometry, id_comp]
    calc T.nuclearENorm
        = (adjoint Vc ∘L (Vc ∘L T ∘L adjoint Vc) ∘L Vc).nuclearENorm := by rw [hback]
      _ ≤ ‖adjoint Vc‖ₑ * (Vc ∘L T ∘L adjoint Vc).nuclearENorm * ‖Vc‖ₑ :=
          nuclearENorm_comp_comp_le _ _ _
      _ ≤ 1 * (Vc ∘L T ∘L adjoint Vc).nuclearENorm * 1 := by gcongr
      _ = (Vc ∘L T ∘L adjoint Vc).nuclearENorm := by rw [one_mul, mul_one]

/-- Conjugation by a linear isometry `V : H₁ →ₗᵢ[𝕜] H₂` preserves the canonical operator trace of
every trace-class endomorphism `T : H₁ →L[𝕜] H₁`. -/
theorem operatorTrace_conj_linearIsometry (V : H₁ →ₗᵢ[𝕜] H₂) {T : H₁ →L[𝕜] H₁}
    (hT : T.nuclearENorm < ∞) :
    (V.toContinuousLinearMap ∘L T ∘L adjoint V.toContinuousLinearMap).operatorTrace =
      T.operatorTrace := by
  have hTV : (T ∘L adjoint V.toContinuousLinearMap).nuclearENorm < ∞ := by
    simpa using (nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 H₁) T
      (adjoint V.toContinuousLinearMap)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
  rw [operatorTrace_comp_comm hTV V.toContinuousLinearMap, comp_assoc,
    adjoint_comp_linearIsometry, comp_id]

end LinearIsometryConjugation

end ContinuousLinearMap

/-! ### Weighted $L^2$ isometry, $L^\infty$ multiplier lift, and $L^2$ kernel transfer -/

namespace MeasureTheory

section WeightedL2

variable {α : Type*} [MeasurableSpace α]

private theorem enorm_ofReal_sqrt_rpow_two {r : ℝ} (hr : 0 ≤ r) :
    ‖(Real.sqrt r : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r),
    ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr]

private theorem ofReal_mul_inv_sqrt_eq_sqrt {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) * ((Real.sqrt r)⁻¹ : ℂ) = (Real.sqrt r : ℂ) := by
  by_cases hpos : 0 < r
  · have hsqrt_ne : (Real.sqrt r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
    have hsq : (r : ℂ) = (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hr).symm
    rw [hsq, mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
  · simp [le_antisymm (not_lt.1 hpos) hr]

private theorem aestronglyMeasurable_ofReal_sqrt {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) :
    AEStronglyMeasurable (fun x ↦ (Real.sqrt (f x) : ℂ)) μ :=
  ((Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).comp_aemeasurable
    hf_meas).aestronglyMeasurable

private theorem ae_sqrt_mul_congr {μ : Measure α} {f : α → ℝ} (hf_meas : AEMeasurable f μ)
    {g₁ g₂ : α → ℂ} (h : g₁ =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))] g₂) :
    (fun x ↦ (Real.sqrt (f x) : ℂ) * g₁ x) =ᵐ[μ] fun x ↦ (Real.sqrt (f x) : ℂ) * g₂ x := by
  filter_upwards [(ae_withDensity_iff' hf_meas.ennreal_ofReal).1 h] with x hx
  by_cases hpos : 0 < f x
  · rw [hx (ENNReal.ofReal_pos.2 hpos).ne']
  · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hpos)]

private theorem aestronglyMeasurable_sqrt_mul {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) {g : α → ℂ}
    (hg : AEStronglyMeasurable g (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    AEStronglyMeasurable (fun x ↦ (Real.sqrt (f x) : ℂ) * g x) μ :=
  ((aestronglyMeasurable_ofReal_sqrt hf_meas).mul
    hg.stronglyMeasurable_mk.aestronglyMeasurable).congr
    (ae_sqrt_mul_congr hf_meas hg.ae_eq_mk).symm

/-- Multiplying an element `u` of `L²(μ.withDensity (ofReal ∘ f))` by `x ↦ (Real.sqrt (f x) : ℂ)`
preserves the `L²` seminorm into `μ`. -/
theorem eLpNorm_sqrt_mul_withDensity {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (u : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    eLpNorm (fun x ↦ (Real.sqrt (f x) : ℂ) * u x) 2 μ =
      eLpNorm u 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (aestronglyMeasurable_sqrt_mul hf_meas (Lp.aestronglyMeasurable u)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul₀' hf_meas.ennreal_ofReal
    ((Lp.aestronglyMeasurable u).eNorm.pow_const (2 : ℝ))]
  refine lintegral_congr_ae ?_
  filter_upwards [hf_nn] with x hx
  simp only [Pi.mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    enorm_ofReal_sqrt_rpow_two hx]

/-- For every `u : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))`, the weighted function
`x ↦ (Real.sqrt (f x) : ℂ) * u x` belongs to `L²(μ)`. -/
theorem memLp_sqrt_mul_of_memLp_withDensity {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (u : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    MemLp (fun x ↦ (Real.sqrt (f x) : ℂ) * u x) 2 μ :=
  (eLpNorm_sqrt_mul_withDensity hf_meas hf_nn u).trans_lt (Lp.eLpNorm_lt_top u)

/-- **Weighted $L^2$ linear isometry** from `L²(μ.withDensity (ofReal ∘ f))` into `L²(μ)` sending
`u` to the equivalence class of `x ↦ (Real.sqrt (f x) : ℂ) * u x`. -/
noncomputable def withDensityL2Isometry (μ : Measure α) {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun u := (memLp_sqrt_mul_of_memLp_withDensity hf_meas hf_nn u).toLp
    (fun x ↦ (Real.sqrt (f x) : ℂ) * u x)
  map_add' u v := by
    have hm := memLp_sqrt_mul_of_memLp_withDensity hf_meas hf_nn
    apply Lp.ext
    filter_upwards [(hm (u + v)).coeFn_toLp, Lp.coeFn_add ((hm u).toLp _) ((hm v).toLp _),
      (hm u).coeFn_toLp, (hm v).coeFn_toLp, ae_sqrt_mul_congr hf_meas (Lp.coeFn_add u v)]
      with x huv hadd hu hv hmul
    rw [huv, hadd, Pi.add_apply, hu, hv, hmul, Pi.add_apply, mul_add]
  map_smul' c u := by
    have hm := memLp_sqrt_mul_of_memLp_withDensity hf_meas hf_nn
    apply Lp.ext
    filter_upwards [(hm (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hm u).toLp _), (hm u).coeFn_toLp,
      ae_sqrt_mul_congr hf_meas (Lp.coeFn_smul c u)] with x hcu hsmul hu hmul
    rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hu, hmul, Pi.smul_apply,
      smul_eq_mul, mul_left_comm]
  norm_map' u := by
    change ‖(memLp_sqrt_mul_of_memLp_withDensity hf_meas hf_nn u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_sqrt_mul_withDensity hf_meas hf_nn u]

/-- Almost-everywhere evaluation formula for `MeasureTheory.withDensityL2Isometry`. -/
theorem coeFn_withDensityL2Isometry {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (u : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (withDensityL2Isometry μ hf_meas hf_nn u : α → ℂ) =ᵐ[μ]
      fun x ↦ (Real.sqrt (f x) : ℂ) * u x :=
  (memLp_sqrt_mul_of_memLp_withDensity hf_meas hf_nn u).coeFn_toLp

private theorem memLp_inv_sqrt_mul_withDensity {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (w : Lp ℂ 2 μ) :
    MemLp (fun x ↦ ((Real.sqrt (f x))⁻¹ : ℂ) * w x) 2
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hinv_meas : AEStronglyMeasurable (fun x ↦ ((Real.sqrt (f x))⁻¹ : ℂ)) μ :=
    ((measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      Real.continuous_sqrt.measurable)).comp_aemeasurable hf_meas).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun x ↦ ((Real.sqrt (f x))⁻¹ : ℂ) * w x)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    (hinv_meas.mul (Lp.aestronglyMeasurable w)).mono_ac (withDensity_absolutelyContinuous μ _)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_meas]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_withDensity_eq_lintegral_mul₀' hf_meas.ennreal_ofReal
    (hg_meas.eNorm.pow_const (2 : ℝ))]
  have hle : ∫⁻ x, (fun x ↦ ENNReal.ofReal (f x)) x *
        ‖((Real.sqrt (f x))⁻¹ : ℂ) * w x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hf_nn] with x hx
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    by_cases hpos : 0 < f x
    · have hinv : ‖((Real.sqrt (f x))⁻¹ : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f x)⁻¹ := by
        rw [← Complex.ofReal_inv, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hx]
      rw [hinv, ← ENNReal.ofReal_mul hx, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
    · simp [le_antisymm (not_lt.1 hpos) hx]
  have hw_lt : (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) < ∞ := by
    simpa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.aestronglyMeasurable w)] using Lp.eLpNorm_lt_top w
  exact (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_lt hw_lt

/-- Almost-everywhere evaluation formula for the Hilbert-space adjoint of
`MeasureTheory.withDensityL2Isometry`: it multiplies by `x ↦ ((Real.sqrt (f x))⁻¹ : ℂ)`
almost everywhere with respect to `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem coeFn_adjoint_withDensityL2Isometry {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (w : Lp ℂ 2 μ) :
    (ContinuousLinearMap.adjoint
        (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap w : α → ℂ) =ᵐ[
          μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      fun x ↦ ((Real.sqrt (f x))⁻¹ : ℂ) * w x := by
  have hg_mem := memLp_inv_sqrt_mul_withDensity hf_meas hf_nn w
  set v : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    hg_mem.toLp (fun x ↦ ((Real.sqrt (f x))⁻¹ : ℂ) * w x)
  have h_eq : ContinuousLinearMap.adjoint
      (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap w = v := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      L2.inner_def, L2.inner_def, integral_congr_ae (hg_mem.coeFn_toLp.mono fun x hx ↦ by rw [hx]),
      integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_withDensityL2Isometry hf_meas hf_nn u, hf_nn] with x hVu hx
    rw [hVu, ENNReal.toReal_ofReal hx, Complex.real_smul, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]
    calc w x * ((Real.sqrt (f x) : ℂ) * starRingEnd ℂ (u x))
        = (Real.sqrt (f x) : ℂ) * (w x * starRingEnd ℂ (u x)) := by ring
      _ = ((f x : ℂ) * ((Real.sqrt (f x))⁻¹ : ℂ)) * (w x * starRingEnd ℂ (u x)) := by
          rw [ofReal_mul_inv_sqrt_eq_sqrt hx]
      _ = (f x : ℂ) * (((Real.sqrt (f x))⁻¹ : ℂ) * w x * starRingEnd ℂ (u x)) := by ring
  rw [h_eq]
  exact hg_mem.coeFn_toLp

/-! #### Contractive $L^\infty$ lift and multiplication-operator intertwining -/

private theorem eLpNorm_withDensityMulOpLift_le {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    eLpNorm (fun x ↦ if 0 < f x then ρ x else 0) ∞ μ ≤
      eLpNorm ρ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  let f₀ := hf_meas.mk f
  let ρ₀ := (Lp.aestronglyMeasurable ρ).mk ρ
  have hs_meas : MeasurableSet {x : α | 0 < f₀ x} :=
    measurableSet_lt measurable_const hf_meas.measurable_mk
  have hae_eq : ({x : α | 0 < f₀ x}.indicator ρ₀) =ᵐ[μ] fun x ↦ if 0 < f x then ρ x else 0 := by
    filter_upwards [hf_meas.ae_eq_mk,
      (ae_withDensity_iff' hf_meas.ennreal_ofReal).1 (Lp.aestronglyMeasurable ρ).ae_eq_mk]
      with x hfx hρx
    by_cases hpos : 0 < f x
    · have hpos' : x ∈ {x : α | 0 < f₀ x} := by simpa [f₀, ← hfx] using hpos
      rw [Set.indicator_of_mem hpos', ite_eq_left hpos]
      exact (hρx (ENNReal.ofReal_pos.2 hpos).ne').symm
    · have hpos' : x ∉ {x : α | 0 < f₀ x} := by simpa [f₀, ← hfx] using hpos
      rw [Set.indicator_of_notMem hpos', ite_eq_right hpos]
  have hmeas : AEStronglyMeasurable (fun x ↦ if 0 < f x then ρ x else 0) μ :=
    ((Lp.aestronglyMeasurable ρ).stronglyMeasurable_mk.indicator
      hs_meas).aestronglyMeasurable.congr hae_eq
  rw [eLpNorm_exponent_top hmeas, eLpNorm_exponent_top (Lp.aestronglyMeasurable ρ)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hρ_le : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≠ 0 →
      ‖ρ x‖ₑ ≤ eLpNormEssSup ρ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    (ae_withDensity_iff' hf_meas.ennreal_ofReal).1 ae_le_eLpNormEssSup
  filter_upwards [hρ_le] with x hx
  by_cases hpos : 0 < f x
  · rw [ite_eq_left hpos]; exact hx (ENNReal.ofReal_pos.2 hpos).ne'
  · simp [ite_eq_right hpos]

private theorem memLp_withDensityMulOpLift {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    MemLp (fun x ↦ if 0 < f x then ρ x else 0) ∞ μ :=
  (eLpNorm_withDensityMulOpLift_le hf_meas ρ).trans_lt (Lp.eLpNorm_lt_top ρ)

/-- Contractive $L^\infty$ lift of a symbol `ρ : Lp ℂ ∞ (μ.withDensity (ofReal ∘ f))` to
`Lp ℂ ∞ μ` obtained by extending `ρ` by `0` outside `{x | 0 < f x}`. -/
noncomputable def withDensityMulOpLift (μ : Measure α) {f : α → ℝ}
    (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) : Lp ℂ ∞ μ :=
  (memLp_withDensityMulOpLift hf_meas ρ).toLp (fun x ↦ if 0 < f x then ρ x else 0)

/-- Almost-everywhere characterization of `MeasureTheory.withDensityMulOpLift` with respect to `μ`.
-/
theorem coeFn_withDensityMulOpLift {μ : Measure α} {f : α → ℝ} (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (withDensityMulOpLift μ hf_meas ρ : α → ℂ) =ᵐ[μ] fun x ↦ if 0 < f x then ρ x else 0 :=
  (memLp_withDensityMulOpLift hf_meas ρ).coeFn_toLp

/-- With respect to the weighted measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`,
`withDensityMulOpLift μ hf_meas ρ` agrees almost everywhere with `ρ`. -/
theorem coeFn_withDensityMulOpLift_withDensity {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (withDensityMulOpLift μ hf_meas ρ : α → ℂ) =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      ρ := by
  have hpos_ae : ∀ᵐ x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (f x)), 0 < f x :=
    (ae_withDensity_iff' hf_meas.ennreal_ofReal).2
      (ae_of_all _ fun _ h ↦ ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h))
  have hae := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_eq
    (coeFn_withDensityMulOpLift hf_meas ρ)
  filter_upwards [hae, hpos_ae] with x hx hpos
  rw [hx, ite_eq_left hpos]

/-- Multiplying `withDensityMulOpLift μ hf_meas ρ` by `(Real.sqrt (f x) : ℂ)` agrees `μ`-almost
everywhere with `x ↦ ρ x * (Real.sqrt (f x) : ℂ)`. -/
theorem coeFn_withDensityMulOpLift_mul_sqrt {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (fun x ↦ withDensityMulOpLift μ hf_meas ρ x * (Real.sqrt (f x) : ℂ)) =ᵐ[μ]
      fun x ↦ ρ x * (Real.sqrt (f x) : ℂ) := by
  filter_upwards [ae_sqrt_mul_congr hf_meas (coeFn_withDensityMulOpLift_withDensity hf_meas ρ)]
    with x hx
  simpa only [mul_comm] using hx

/-- Lifting an $L^\infty$ symbol via `MeasureTheory.withDensityMulOpLift` is contractive. -/
theorem norm_withDensityMulOpLift_le {μ : Measure α} {f : α → ℝ} (hf_meas : AEMeasurable f μ)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    ‖withDensityMulOpLift μ hf_meas ρ‖ ≤ ‖ρ‖ := by
  rw [withDensityMulOpLift, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ρ) (eLpNorm_withDensityMulOpLift_le hf_meas ρ)

/-- `withDensityL2Isometry` intertwines `Lp.mulOp ρ` on the weighted $L^2$ space with
`Lp.mulOp (withDensityMulOpLift μ hf_meas ρ)` on `L²(μ)`. -/
theorem withDensityL2Isometry_mulOp {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (u : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    withDensityL2Isometry μ hf_meas hf_nn (Lp.mulOp ρ u) =
      Lp.mulOp (withDensityMulOpLift μ hf_meas ρ) (withDensityL2Isometry μ hf_meas hf_nn u) := by
  apply Lp.ext
  filter_upwards [coeFn_withDensityL2Isometry hf_meas hf_nn (Lp.mulOp ρ u),
    ae_sqrt_mul_congr hf_meas (Lp.coeFn_mulOp ρ u),
    Lp.coeFn_mulOp (withDensityMulOpLift μ hf_meas ρ) (withDensityL2Isometry μ hf_meas hf_nn u),
    coeFn_withDensityL2Isometry hf_meas hf_nn u,
    coeFn_withDensityMulOpLift_mul_sqrt hf_meas ρ] with x hVρu hmul hOp hVu hlift
  rw [hVρu, hmul, hOp, hVu, smul_eq_mul, smul_eq_mul]
  calc (Real.sqrt (f x) : ℂ) * (ρ x * u x)
      = (ρ x * (Real.sqrt (f x) : ℂ)) * u x := by ring
    _ = (withDensityMulOpLift μ hf_meas ρ x * (Real.sqrt (f x) : ℂ)) * u x := by rw [hlift]
    _ = withDensityMulOpLift μ hf_meas ρ x * ((Real.sqrt (f x) : ℂ) * u x) := by ring

/-- Conjugating a left-multiplied operator `Lp.mulOp ρ ∘L T` by `withDensityL2Isometry` pulls out
left multiplication by the lifted symbol `withDensityMulOpLift μ hf_meas ρ`. -/
theorem conj_withDensityL2Isometry_mulOp_comp {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap ∘L
        (Lp.mulOp ρ ∘L T) ∘L
        ContinuousLinearMap.adjoint
          (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap =
      Lp.mulOp (withDensityMulOpLift μ hf_meas ρ) ∘L
        ((withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap ∘L
          T ∘L
          ContinuousLinearMap.adjoint
            (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap) :=
  ContinuousLinearMap.ext fun _ ↦ withDensityL2Isometry_mulOp hf_meas hf_nn ρ _

/-! #### Isometric product-kernel transfer and Hilbert–Schmidt operator conjugation -/

private theorem aemeasurable_prod_density {μ : Measure α} {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) :
    AEMeasurable (fun p : α × α ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2))
      (μ.prod μ) :=
  (hf_meas.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hf_meas.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

private theorem prod_withDensity_ofReal {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      (μ.prod μ).withDensity
        (fun p : α × α ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)) :=
  prod_withDensity₀ hf_meas.ennreal_ofReal hf_meas.ennreal_ofReal

private theorem aestronglyMeasurable_withDensityKernelL2 {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    AEStronglyMeasurable
      (fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ)) (μ.prod μ) := by
  let K₀ := (Lp.aestronglyMeasurable K).mk K
  have hK_eq : (K : α × α → ℂ) =ᵐ[(μ.prod μ).withDensity
      (fun p : α × α ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2))] K₀ :=
    prod_withDensity_ofReal hf_meas ▸ (Lp.aestronglyMeasurable K).ae_eq_mk
  have hae : (fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K₀ p * (Real.sqrt (f p.2) : ℂ)) =ᵐ[
      μ.prod μ] fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ) := by
    filter_upwards [(ae_withDensity_iff' (aemeasurable_prod_density hf_meas)).1 hK_eq] with p hp
    by_cases h1 : 0 < f p.1
    · by_cases h2 : 0 < f p.2
      · rw [hp (mul_ne_zero (ENNReal.ofReal_pos.2 h1).ne' (ENNReal.ofReal_pos.2 h2).ne')]
      · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h2)]
    · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h1)]
  exact ((((aestronglyMeasurable_ofReal_sqrt hf_meas).comp_fst).mul
    (Lp.aestronglyMeasurable K).stronglyMeasurable_mk.aestronglyMeasurable).mul
    ((aestronglyMeasurable_ofReal_sqrt hf_meas).comp_snd)).congr hae

private theorem eLpNorm_withDensityKernelL2 {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    eLpNorm (fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ)) 2
        (μ.prod μ) =
      eLpNorm K 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (aestronglyMeasurable_withDensityKernelL2 hf_meas K),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable K)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  let g : α × α → ℝ≥0∞ := fun p ↦ ‖K p‖ₑ ^ (2 : ℝ)
  have hK_aem : AEMeasurable g ((μ.prod μ).withDensity
      (fun p : α × α ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2))) :=
    prod_withDensity_ofReal hf_meas ▸ (Lp.aestronglyMeasurable K).eNorm.pow_const (2 : ℝ)
  have hrhs : ∫⁻ p, g p ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) =
      ∫⁻ p, (ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)) * g p ∂(μ.prod μ) := by
    rw [congrArg (lintegral · g) (prod_withDensity_ofReal hf_meas),
      lintegral_withDensity_eq_lintegral_mul₀' (aemeasurable_prod_density hf_meas) hK_aem]
    rfl
  change _ = ∫⁻ p, g p ∂_
  rw [hrhs]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_nn,
    Measure.quasiMeasurePreserving_snd.ae hf_nn] with p hp1 hp2
  simp only [g, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    enorm_ofReal_sqrt_rpow_two hp1, enorm_ofReal_sqrt_rpow_two hp2]
  ring

private theorem memLp_withDensityKernelL2 {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    MemLp (fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ)) 2
      (μ.prod μ) :=
  (eLpNorm_withDensityKernelL2 hf_meas hf_nn K).trans_lt (Lp.eLpNorm_lt_top K)

/-- Isometric transfer of an $L^2$ kernel `K` on the product of weighted measures
`μ.withDensity (ofReal ∘ f)` to `L²(μ.prod μ)` sending
`p ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ)`. -/
noncomputable def withDensityKernelL2 (μ : Measure α) [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    Lp ℂ 2 (μ.prod μ) :=
  (memLp_withDensityKernelL2 hf_meas hf_nn K).toLp
    (fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ))

/-- Almost-everywhere evaluation formula for `MeasureTheory.withDensityKernelL2`. -/
theorem coeFn_withDensityKernelL2 {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    (withDensityKernelL2 μ hf_meas hf_nn K : α × α → ℂ) =ᵐ[μ.prod μ]
      fun p : α × α ↦ (Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ) :=
  (memLp_withDensityKernelL2 hf_meas hf_nn K).coeFn_toLp

/-- `MeasureTheory.withDensityKernelL2` preserves the $L^2$ norm of the kernel. -/
@[simp]
theorem norm_withDensityKernelL2 {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    ‖withDensityKernelL2 μ hf_meas hf_nn K‖ = ‖K‖ := by
  rw [withDensityKernelL2, Lp.norm_toLp, Lp.norm_def, eLpNorm_withDensityKernelL2 hf_meas hf_nn K]

/-- The Hilbert–Schmidt integral operator associated to `withDensityKernelL2 μ hf_meas hf_nn K`
equals the conjugation of `hilbertSchmidtIntegralCLM K` by `withDensityL2Isometry μ hf_meas hf_nn`.
-/
theorem hilbertSchmidtIntegralCLM_withDensityKernelL2 {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    hilbertSchmidtIntegralCLM (withDensityKernelL2 μ hf_meas hf_nn K) =
      (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap ∘L
        hilbertSchmidtIntegralCLM K ∘L
        ContinuousLinearMap.adjoint
          (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap := by
  let V := (withDensityL2Isometry μ hf_meas hf_nn).toContinuousLinearMap
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left V,
    inner_hilbertSchmidtIntegralCLM_right, inner_hilbertSchmidtIntegralCLM_right]
  let G : α × α → ℂ := fun p ↦
    starRingEnd ℂ (((Real.sqrt (f p.1))⁻¹ : ℂ) * v p.1) * K p *
      (((Real.sqrt (f p.2))⁻¹ : ℂ) * w p.2)
  have h_adj_rhs :
      ∫ p : α × α, starRingEnd ℂ (ContinuousLinearMap.adjoint V v p.1) * K p *
          (ContinuousLinearMap.adjoint V w p.2)
          ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
            (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) =
        ∫ p : α × α, G p
          ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
            (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (coeFn_adjoint_withDensityL2Isometry hf_meas hf_nn v),
      Measure.quasiMeasurePreserving_snd.ae
        (coeFn_adjoint_withDensityL2Isometry hf_meas hf_nn w)] with p hp1 hp2
    simp only [G, V, hp1, hp2]
  rw [h_adj_rhs, congrArg (integral · G) (prod_withDensity_ofReal hf_meas),
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_prod_density hf_meas)
      (ae_of_all _ fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_withDensityKernelL2 hf_meas hf_nn K,
    Measure.quasiMeasurePreserving_fst.ae hf_nn,
    Measure.quasiMeasurePreserving_snd.ae hf_nn] with p hK hp1 hp2
  rw [hK, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp1, ENNReal.toReal_ofReal hp2,
    Complex.real_smul, Complex.ofReal_mul, map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.ofReal_inv]
  calc starRingEnd ℂ (v p.1) *
        ((Real.sqrt (f p.1) : ℂ) * K p * (Real.sqrt (f p.2) : ℂ)) * w p.2
      = (Real.sqrt (f p.1) : ℂ) * (Real.sqrt (f p.2) : ℂ) *
          (starRingEnd ℂ (v p.1) * K p * w p.2) := by ring
    _ = ((f p.1 : ℂ) * ((Real.sqrt (f p.1))⁻¹ : ℂ)) *
          ((f p.2 : ℂ) * ((Real.sqrt (f p.2))⁻¹ : ℂ)) *
          (starRingEnd ℂ (v p.1) * K p * w p.2) := by
        rw [ofReal_mul_inv_sqrt_eq_sqrt hp1, ofReal_mul_inv_sqrt_eq_sqrt hp2]
    _ = (f p.1 : ℂ) * (f p.2 : ℂ) *
          (((Real.sqrt (f p.1))⁻¹ : ℂ) * starRingEnd ℂ (v p.1) * K p *
            (((Real.sqrt (f p.2))⁻¹ : ℂ) * w p.2)) := by ring

end WeightedL2

end MeasureTheory
