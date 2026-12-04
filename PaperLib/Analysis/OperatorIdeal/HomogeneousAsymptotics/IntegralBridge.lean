/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.PeriodicModel
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Asymptotics
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Constants
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.GradientAsymptotics
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.PrincipalSymbol
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Homogeneous Integral Operators and Fourier-Multiplier Factorization

Develops the cutoff-free integral-operator interface and Fourier-multiplier reduction on
$L^2(\mathbb{R}^d; H)$ ($d \ge 1$, $\alpha > -d$, $p = d / (d + \alpha) > 0$):

1. **Integrable operator convolution vs. Fourier multipliers**:
   constructs `MeasureTheory.Lp.integrableKernelConvCLM` via Schur's test and proves in
   `integrableKernelConvCLM_eq_operatorFourierMultiplierCLM` that it equals the operator Fourier
   multiplier with symbol $X_K(2\pi \cdot)$.
2. **Cutoff-free homogeneous integral operators and $\mathcal{S}_{p,\infty}^0$ reduction**:
   constructs `MeasureTheory.Lp.homogKernelIntegralCLM` directly on
   $L^2(\mathbb{R}^d; H_1) \to L^2(\mathbb{R}^d; H_2)$, proves its cutoff-free integral action
   `coeFn_homogKernelIntegralCLM`, identifies it with $M_B \circ T_{X_\zeta(2\pi \cdot)} \circ M_A$,
   and proves in `homogKernelIntegralCLM_sub_cutoffHomogFreq_memWeakSchattenZero` its
   $\mathcal{S}_{p,\infty}^0$ equivalence to the cut-off homogeneous multiplier for
   `homogPrincipalSymbol Φ`.

## Main declarations

- `MeasureTheory.Lp.integrableKernelConvCLM`,
  `MeasureTheory.Lp.coeFn_integrableKernelConvCLM`,
  `MeasureTheory.Lp.memLp_fourier_integrableKernel_two_pi`,
  `MeasureTheory.Lp.integrableKernelConvCLM_eq_operatorFourierMultiplierCLM`
- `MeasureTheory.Lp.homogKernelIntegralCLM`,
  `MeasureTheory.Lp.coeFn_homogKernelIntegralCLM`,
  `MeasureTheory.Lp.homogKernelIntegralCLM_eq_mulLp_operatorFourierMultiplierCLM`,
  `MeasureTheory.Lp.homogKernelIntegralCLM_sub_cutoffHomogFreq_memWeakSchattenZero`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction ComplexConjugate ComplexInnerProductSpace
  ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise RealInnerProductSpace
  SchwartzMap

namespace MeasureTheory

namespace Lp

section HomogIntegralBridge

private def compactSuppBCF {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hc : Continuous f) (hs : HasCompactSupport f) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hc
    (Classical.choose (hc.bounded_above_of_compact_support hs))
    (Classical.choose_spec (hc.bounded_above_of_compact_support hs))

@[simp]
private theorem compactSuppBCF_apply {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hc : Continuous f) (hs : HasCompactSupport f) (x : E) :
    compactSuppBCF hc hs x = f x := by
  rw [compactSuppBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private lemma conv_schur_bounds {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    {K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let c : ℝ≥0 := Real.toNNReal (∫ z, ‖K z‖)
    AEStronglyMeasurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ K (x - y))
      (volume.prod volume) ∧
    (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      ∫⁻ y, ‖K (x - y)‖ₑ ∂volume ≤ (c : ℝ≥0∞)) ∧
    (∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      ∫⁻ x, ‖K (x - y)‖ₑ ∂volume ≤ (c : ℝ≥0∞)) := by
  intro c
  have hc_le : ENNReal.ofReal (∫ z, ‖K z‖) ≤ (c : ℝ≥0∞) :=
    ENNReal.ofReal_le_coe.mpr (Real.le_coe_toNNReal _)
  refine ⟨(hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).comp_measurePreserving
        (measurePreserving_sub_prod volume volume),
    .of_forall fun x ↦ ?_, .of_forall fun y ↦ ?_⟩
  · rw [lintegral_sub_left_eq_self (fun z ↦ ‖K z‖ₑ) x,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK]; exact hc_le
  · rw [lintegral_sub_right_eq_self (fun z ↦ ‖K z‖ₑ) y,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK]; exact hc_le

/-- Translation-invariant $L^2$ convolution operator associated with $K \in L^1$. -/
def integrableKernelConvCLM {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    (K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp M₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp M₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.integralOperatorLp (fun x y ↦ K (x - y)) 2 (conv_schur_bounds hK).1
    (conv_schur_bounds hK).2.1 (conv_schur_bounds hK).2.2

/-- Almost-everywhere convolution action of `integrableKernelConvCLM`. -/
theorem coeFn_integrableKernelConvCLM {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    (K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp M₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    integrableKernelConvCLM K hK u =ᵐ[volume] fun x ↦ ∫ y, K (x - y) (u y) := by
  rw [integrableKernelConvCLM]; exact TauCeti.coeFn_integralOperatorLp u

private theorem ae_integrable_conv_apply {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    {K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp M₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ K (x - y) (u y)) volume :=
  TauCeti.ae_integrable_apply_of_memLp (conv_schur_bounds hK).1 (Lp.memLp u) one_le_two
    (conv_schur_bounds hK).2.1 (conv_schur_bounds hK).2.2

private lemma norm_exp_neg_I_inner_smul {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z ξ : EuclideanSpace ℝ (Fin d)) (v : V) :
    ‖Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • v‖ = ‖v‖ := by
  rw [norm_smul, show -Complex.I * (inner ℝ z ξ : ℂ) =
      ((-inner ℝ z ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_and_bound_fourier_integrableKernel {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    {K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∫ z : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • K z) ∧
    ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∫ z : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • K z‖ ≤ ∫ z, ‖K z‖ :=
  ⟨continuous_of_dominated (bound := fun z ↦ ‖K z‖)
    (fun _ ↦ (((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (inner ℝ z _ : ℂ)))).aestronglyMeasurable).smul
        hK.aestronglyMeasurable)
    (fun ξ ↦ .of_forall fun z ↦ (norm_exp_neg_I_inner_smul z ξ (K z)).le) hK.norm
    (.of_forall fun _ ↦ by fun_prop),
    fun ξ ↦ (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun z ↦ norm_exp_neg_I_inner_smul z ξ (K z)))⟩

/-- Unnormalized Fourier transform of an integrable operator kernel $K$, packaged in $L^\infty$. -/
theorem memLp_fourier_integrableKernel_two_pi {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    {K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦
      ∫ z : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ z ((2 * Real.pi) • η) : ℂ)) • K z)
      ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hcont, hbd⟩ := continuous_and_bound_fourier_integrableKernel hK
  exact memLp_top_of_bound
    ((hcont.comp (continuous_id.const_smul (2 * Real.pi))).aestronglyMeasurable)
    (∫ z, ‖K z‖) (.of_forall fun η ↦ hbd ((2 * Real.pi) • η))

/-- Convolution with $K \in L^1(\mathbb{R}^d; \mathcal{L}(M_1, M_2))$ coincides on $L^2$ with the
operator Fourier multiplier of $X_K(2\pi \cdot)$. -/
theorem integrableKernelConvCLM_eq_operatorFourierMultiplierCLM {d : ℕ} {M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [FiniteDimensional ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [FiniteDimensional ℂ M₂]
    {K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hK : Integrable K (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    integrableKernelConvCLM K hK =
      operatorFourierMultiplierCLM ((memLp_fourier_integrableKernel_two_pi hK).toLp _) := by
  set hX_lp := memLp_fourier_integrableKernel_two_pi hK
  set X_K : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂ := fun ξ ↦
    ∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • K z
  obtain ⟨hXK_cont, hXK_bd⟩ := continuous_and_bound_fourier_integrableKernel hK
  ext1 u
  refine (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).induction_on u
    (isClosed_eq (integrableKernelConvCLM K hK).continuous
      (operatorFourierMultiplierCLM (hX_lp.toLp _)).continuous) fun φ ↦ ?_
  change integrableKernelConvCLM K hK (φ.toLp 2 volume) =
    operatorFourierMultiplierCLM (hX_lp.toLp _) (φ.toLp 2 volume)
  let A₁ : EuclideanSpace ℝ (Fin d) →ᵇ (M₁ →L[ℂ] M₁) :=
    BoundedContinuousFunction.const _ 1
  let B₁ : EuclideanSpace ℝ (Fin d) →ᵇ (M₂ →L[ℂ] M₂) :=
    BoundedContinuousFunction.const _ 1
  have hmulA_id :
      A₁.mulLp volume 2 ENNReal.ofNat_ne_top (φ.toLp 2 volume) = φ.toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [A₁.coeFn_mulLp ENNReal.ofNat_ne_top (φ.toLp 2 volume)] with y hy
    simpa [A₁] using hy
  have hmulB_id : ∀ w : Lp M₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      B₁.mulLp volume 2 ENNReal.ofNat_ne_top w = w := fun w ↦ by
    refine Lp.ext ?_
    filter_upwards [B₁.coeFn_mulLp ENNReal.ofNat_ne_top w] with x hx; simpa [B₁] using hx
  have hAu_ae : ((A₁.mulLp volume 2 ENNReal.ofNat_ne_top (φ.toLp 2 volume) :
      Lp M₁ 2 volume) : EuclideanSpace ℝ (Fin d) → M₁) =ᵐ[volume] φ := by
    rw [hmulA_id]; exact φ.coeFn_toLp 2 volume
  have hFAu_eq : ∀ η : EuclideanSpace ℝ (Fin d),
      𝓕 (A₁.mulLp volume 2 ENNReal.ofNat_ne_top (φ.toLp 2 volume) :
        EuclideanSpace ℝ (Fin d) → M₁) η = (𝓕 φ) η := fun η ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    exact integral_congr_ae (hAu_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hXFAu_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      X_K ((2 * Real.pi) • η)
        (𝓕 (A₁.mulLp volume 2 ENNReal.ofNat_ne_top (φ.toLp 2 volume) :
          EuclideanSpace ℝ (Fin d) → M₁) η)) volume := by
    refine ((𝓕 φ).integrable.norm.const_mul (∫ z, ‖K z‖)).mono' ?_
      (.of_forall fun η ↦ ?_)
    · exact ((hXK_cont.comp (continuous_id.const_smul (2 * Real.pi))).clm_apply
        (𝓕 φ).continuous).aestronglyMeasurable.congr (.of_forall fun η ↦ by
          dsimp only [Function.comp_apply, Pi.smul_apply, id_eq]; rw [hFAu_eq η])
    · rw [hFAu_eq η]
      exact ((X_K ((2 * Real.pi) • η)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hXK_bd _) (norm_nonneg _))
  have h_osc := coeFn_mulLp_operatorFourierMultiplierCLM_mulLp_of_integrable
    A₁ B₁ hX_lp (φ.toLp 2 volume) (φ.integrable.congr hAu_ae.symm) hXFAu_int
  simp only [ContinuousLinearMap.comp_apply, hmulA_id, hmulB_id] at h_osc
  refine Lp.ext ?_
  filter_upwards [coeFn_integrableKernelConvCLM K hK (φ.toLp 2 volume), h_osc] with x hconv hx_osc
  rw [hconv, hx_osc, finrank_euclideanSpace_fin]
  have hinner_φ : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) •
          (A₁ y ((φ.toLp 2 volume : EuclideanSpace ℝ (Fin d) → M₁) y))) =
      (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ) := fun ξ ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun y hy ↦ ?_)
    dsimp only [A₁]
    rw [BoundedContinuousFunction.const_apply, one_apply_eq_self, hy,
      Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
    congr 2; push_cast; field_simp [Real.two_pi_pos.ne']
  have hFφ_scaled : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)) volume :=
    (𝓕 φ).integrable.comp_smul (inv_ne_zero Real.two_pi_pos.ne')
  have h_prod_int : Integrable (Function.uncurry fun ξ z : EuclideanSpace ℝ (Fin d) ↦
      (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))) •
        (K z ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)))) (volume.prod volume) := by
    refine (hFφ_scaled.norm.mul_prod hK.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (((by fun_prop :
          Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (Complex.I * (inner ℝ x p.1 : ℂ)) *
              Complex.exp (-Complex.I * (inner ℝ p.2 p.1 : ℂ)))).aestronglyMeasurable).smul
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
          hK.aestronglyMeasurable.comp_snd
          (((𝓕 φ).continuous.comp (continuous_id.const_smul (2 * Real.pi)⁻¹)).comp
            continuous_fst).aestronglyMeasurable)
    · dsimp only [Function.uncurry]
      rw [norm_smul, norm_mul, show Complex.I * (inner ℝ x p.1 : ℂ) =
          ((inner ℝ x p.1 : ℝ) : ℂ) * Complex.I from mul_comm _ _,
        show -Complex.I * (inner ℝ p.2 p.1 : ℂ) =
          ((-inner ℝ p.2 p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
      exact mul_comm ‖K p.2‖ ‖(𝓕 φ) ((2 * Real.pi)⁻¹ • p.1)‖ ▸
        (K p.2).le_opNorm _
  have h_iter : (∫ ξ : EuclideanSpace ℝ (Fin d),
      B₁ x (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) •
        X_K ξ (∫ y, Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) •
          (A₁ y ((φ.toLp 2 volume : EuclideanSpace ℝ (Fin d) → M₁) y))))) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), ∫ z : EuclideanSpace ℝ (Fin d),
        (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))) •
          (K z ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ))) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [B₁]
    rw [BoundedContinuousFunction.const_apply, one_apply_eq_self, hinner_φ ξ]
    have hK_exp_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • K z) volume :=
      hK.norm.mono' (((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)))).aestronglyMeasurable.smul
          hK.aestronglyMeasurable) (.of_forall fun z ↦ (norm_exp_neg_I_inner_smul z ξ (K z)).le)
    let evalCLM : (M₁ →L[ℂ] M₂) →L[ℂ] M₂ :=
      ContinuousLinearMap.apply ℂ M₂ ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ))
    have heval : X_K ξ ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)) =
        ∫ z, Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) •
          (K z ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ))) := by
      change evalCLM (∫ z, Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • K z) = _
      rw [← evalCLM.integral_comp_comm hK_exp_int]; rfl
    rw [heval, ← integral_smul]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [smul_smul])
  rw [h_iter, integral_integral_swap h_prod_int, ← integral_smul]
  have hz_eval : ∀ z : EuclideanSpace ℝ (Fin d),
      ((2 * Real.pi) ^ d)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
            Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))) •
            (K z ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ))) = K z (φ (x - z)) := fun z ↦ by
    have hint_ξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (inner ℝ (x - z) ξ : ℂ)) •
          (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)) volume :=
      hFφ_scaled.norm.mono' (((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (inner ℝ (x - z) ξ : ℂ)))).aestronglyMeasurable.smul
          hFφ_scaled.aestronglyMeasurable) (.of_forall fun ξ ↦ by
            rw [norm_smul, show Complex.I * (inner ℝ (x - z) ξ : ℂ) =
                ((inner ℝ (x - z) ξ : ℝ) : ℂ) * Complex.I from mul_comm _ _,
              Complex.norm_exp_ofReal_mul_I, one_mul])
    have hpull : (∫ ξ : EuclideanSpace ℝ (Fin d),
        (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))) •
          (K z ((𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)))) =
        K z (∫ ξ : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (inner ℝ (x - z) ξ : ℂ)) •
            (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)) := by
      rw [← (K z).integral_comp_comm hint_ξ]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [(K z).map_smul, ← Complex.exp_add, inner_sub_left]; congr 2; push_cast; ring
    rw [hpull, ← Complex.coe_smul, ← (K z).map_smul, Complex.coe_smul]; congr 1
    have hscale := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ (x - z) ξ : ℂ)) •
        (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)) (2 * Real.pi) (hR := Real.two_pi_pos.le)
    rw [finrank_euclideanSpace_fin] at hscale
    rw [← congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable
        (𝓕 φ).integrable) (x - z),
      Real.fourierInv_eq, show (∫ η : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (inner ℝ η (x - z)) •
          𝓕 (φ : EuclideanSpace ℝ (Fin d) → M₁) η) =
        ∫ η : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (inner ℝ (x - z) ((2 * Real.pi) • η) : ℂ)) •
            (𝓕 φ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)) from
      integral_congr_ae (.of_forall fun η ↦ by
        dsimp only
        rw [SchwartzMap.fourier_coe, inv_smul_smul₀ Real.two_pi_pos.ne', Circle.smul_def,
          Real.fourierChar_apply, inner_smul_right, real_inner_comm]
        congr 2; push_cast; ring), hscale]
  simp_rw [hz_eval]
  calc (∫ y : EuclideanSpace ℝ (Fin d), K (x - y) ((φ.toLp 2 volume : _ → M₁) y))
      = ∫ y : EuclideanSpace ℝ (Fin d), K (x - y) (φ y) :=
        integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun y hy ↦ by dsimp only; rw [hy])
    _ = ∫ z : EuclideanSpace ℝ (Fin d), K z (φ (x - z)) := by
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self
            (fun z : EuclideanSpace ℝ (Fin d) ↦ K z (φ (x - z))) volume x

/-- Cutoff-free integral operator with $\alpha$-homogeneous kernel on $L^2$. -/
def homogKernelIntegralCLM {d : ℕ} [NeZero d] {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    {α : ℝ} (hα : -(d : ℝ) < α)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {Φ : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hΦ_cont : ContinuousOn Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, Φ (t • z) = (t ^ α) • Φ z) :
    Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let rIn : ℝ := max (Classical.choose (hB_supp.isBounded.subset_closedBall 0)) 0 +
    max (Classical.choose (hA_supp.isBounded.subset_closedBall 0)) 0 + 1
  let ζ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨rIn, rIn + 1, by positivity, lt_add_one rIn⟩
  exact (compactSuppBCF hB_cont hB_supp).mulLp volume 2 ENNReal.ofNat_ne_top ∘L
    integrableKernelConvCLM (fun z ↦ ζ z • Φ z)
      (integrable_cutoff_smul_homog hα hΦ_cont hΦ_hom ζ.hasCompactSupport ζ.continuous) ∘L
    (compactSuppBCF hA_cont hA_supp).mulLp volume 2 ENNReal.ofNat_ne_top

/-- Almost-everywhere integral kernel action of `homogKernelIntegralCLM` without any cutoff. -/
theorem coeFn_homogKernelIntegralCLM {d : ℕ} [NeZero d] {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂] [CompleteSpace M₂]
    {α : ℝ} (hα : -(d : ℝ) < α)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {Φ : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hΦ_cont : ContinuousOn Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, Φ (t • z) = (t ^ α) • Φ z)
    (u : Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    homogKernelIntegralCLM hα hA_cont hA_supp hB_cont hB_supp hΦ_cont hΦ_hom u =ᵐ[volume]
      fun x ↦ ∫ y, B x (Φ (x - y) (A y (u y))) := by
  let Ra : ℝ := max (Classical.choose (hA_supp.isBounded.subset_closedBall 0)) 0
  let Rb : ℝ := max (Classical.choose (hB_supp.isBounded.subset_closedBall 0)) 0
  let rIn : ℝ := Rb + Ra + 1
  let ζ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨rIn, rIn + 1, by positivity, lt_add_one rIn⟩
  have hK_int :=
    integrable_cutoff_smul_homog hα hΦ_cont hΦ_hom ζ.hasCompactSupport ζ.continuous
  let A_bcf := compactSuppBCF hA_cont hA_supp
  let B_bcf := compactSuppBCF hB_cont hB_supp
  set Au := A_bcf.mulLp volume 2 ENNReal.ofNat_ne_top u
  filter_upwards [B_bcf.coeFn_mulLp ENNReal.ofNat_ne_top
      (integrableKernelConvCLM (fun z ↦ ζ z • Φ z) hK_int Au),
    coeFn_integrableKernelConvCLM (fun z ↦ ζ z • Φ z) hK_int Au,
    ae_integrable_conv_apply hK_int Au] with x hBx hconvx hint_x
  change ((B_bcf.mulLp volume 2 ENNReal.ofNat_ne_top
    (integrableKernelConvCLM (fun z ↦ ζ z • Φ z) hK_int Au) : Lp H₂ 2 volume) :
      EuclideanSpace ℝ (Fin d) → H₂) x = _
  rw [hBx, compactSuppBCF_apply, hconvx, ← (B x).integral_comp_comm hint_x]
  refine integral_congr_ae ((A_bcf.coeFn_mulLp ENNReal.ofNat_ne_top u).mono fun y hAy ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show (Au : EuclideanSpace ℝ (Fin d) → M₁) y = A y (u y) by simpa [A_bcf] using hAy]
  by_cases hBx0 : B x = 0
  · simp [hBx0]
  · by_cases hAy0 : A y = 0
    · simp [hAy0]
    · have hx_le : ‖x‖ ≤ Rb :=
        (mem_closedBall_zero_iff.mp (Classical.choose_spec
          (hB_supp.isBounded.subset_closedBall 0)
            (subset_tsupport _ hBx0))).trans (le_max_left _ _)
      have hy_le : ‖y‖ ≤ Ra :=
        (mem_closedBall_zero_iff.mp (Classical.choose_spec
          (hA_supp.isBounded.subset_closedBall 0)
            (subset_tsupport _ hAy0))).trans (le_max_left _ _)
      have hζ1 : ζ (x - y) = 1 := ζ.one_of_mem_closedBall <| by
        rw [mem_closedBall_zero_iff]
        exact (norm_sub_le x y).trans (by change _ ≤ Rb + Ra + 1; linarith)
      simp [hζ1]

/-- Cutoff-independence and Fourier-multiplier factorization of `homogKernelIntegralCLM`. -/
theorem homogKernelIntegralCLM_eq_mulLp_operatorFourierMultiplierCLM {d : ℕ} [NeZero d]
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [FiniteDimensional ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [FiniteDimensional ℂ M₂]
    {α : ℝ} (hα : -(d : ℝ) < α)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {Φ : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hΦ_cont : ContinuousOn Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, Φ (t • z) = (t ^ α) • Φ z)
    {bA : EuclideanSpace ℝ (Fin d) →ᵇ (H₁ →L[ℂ] M₁)} (hbA : ∀ y, bA y = A y)
    {bB : EuclideanSpace ℝ (Fin d) →ᵇ (M₂ →L[ℂ] H₂)} (hbB : ∀ x, bB x = B x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_cont : Continuous ζ)
    (hζ_cover :
      ∀ x y : EuclideanSpace ℝ (Fin d), B x ≠ 0 → A y ≠ 0 → ζ (x - y) = 1) :
    let hK_int := integrable_cutoff_smul_homog hα hΦ_cont hΦ_hom hζ_supp hζ_cont
    let hX_lp := memLp_fourier_integrableKernel_two_pi hK_int
    homogKernelIntegralCLM hα hA_cont hA_supp hB_cont hB_supp hΦ_cont hΦ_hom =
      bB.mulLp volume 2 ENNReal.ofNat_ne_top ∘L
        operatorFourierMultiplierCLM (hX_lp.toLp _) ∘L
        bA.mulLp volume 2 ENNReal.ofNat_ne_top := by
  intro hK_int hX_lp
  rw [← integrableKernelConvCLM_eq_operatorFourierMultiplierCLM hK_int]
  ext1 u; refine Lp.ext ?_
  set Au := bA.mulLp volume 2 ENNReal.ofNat_ne_top u
  filter_upwards [
    coeFn_homogKernelIntegralCLM hα hA_cont hA_supp hB_cont hB_supp hΦ_cont hΦ_hom u,
    bB.coeFn_mulLp ENNReal.ofNat_ne_top
      (integrableKernelConvCLM (fun z ↦ ζ z • Φ z) hK_int Au),
    coeFn_integrableKernelConvCLM (fun z ↦ ζ z • Φ z) hK_int Au,
    ae_integrable_conv_apply hK_int Au] with x hlhs hBx hconvx hint_x
  simp only [ContinuousLinearMap.comp_apply]
  rw [hlhs, hBx, hbB x, hconvx, ← (B x).integral_comp_comm hint_x]
  refine integral_congr_ae ((bA.coeFn_mulLp ENNReal.ofNat_ne_top u).mono fun y hAy ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show (Au : EuclideanSpace ℝ (Fin d) → M₁) y = A y (u y) by simpa [hbA y] using hAy]
  by_cases hBx0 : B x = 0
  · simp [hBx0]
  · by_cases hAy0 : A y = 0
    · simp [hAy0]
    · simp [hζ_cover x y hBx0 hAy0]

/-- Little-$o$ weak-Schatten reduction of `homogKernelIntegralCLM` to `cutoffHomogFreq`. -/
theorem homogKernelIntegralCLM_sub_cutoffHomogFreq_memWeakSchattenZero {d : ℕ} [NeZero d]
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [FiniteDimensional ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [FiniteDimensional ℂ M₂]
    {α : ℝ} (hα : -(d : ℝ) < α)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {bA : EuclideanSpace ℝ (Fin d) →ᵇ (H₁ →L[ℂ] M₁)} (hbA : ∀ y, bA y = A y)
    {bB : EuclideanSpace ℝ (Fin d) →ᵇ (M₂ →L[ℂ] H₂)} (hbB : ∀ x, bB x = B x)
    {Φ : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, Φ (t • z) = (t ^ α) • Φ z) :
    let hτ : 0 < (d : ℝ) + α := by linarith
    let hX_cd := contDiffOn_homogPrincipalSymbol hα hΦ_cd hΦ_hom
    let hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0,
        homogPrincipalSymbol Φ (t • ξ) =
          t ^ (-((d : ℝ) + α)) • homogPrincipalSymbol Φ ξ :=
      fun _ ht _ hξ ↦ by
        simpa [show -((d : ℝ) + α) = -(d : ℝ) - α by ring] using
          homogPrincipalSymbol_smul hα hΦ_cd hΦ_hom ht hξ
    let hb_lp := memLp_cutoffHomogFreq_two_pi hτ (homogPrincipalSymbol Φ) hX_cd hX_hom
    let T_hom := bB.mulLp volume 2 ENNReal.ofNat_ne_top ∘L
      operatorFourierMultiplierCLM (hb_lp.toLp _) ∘L
      bA.mulLp volume 2 ENNReal.ofNat_ne_top
    (homogKernelIntegralCLM hα hA_cont hA_supp hB_cont hB_supp hΦ_cd.continuousOn hΦ_hom -
      T_hom).MemWeakSchattenZero ((d : ℝ) / ((d : ℝ) + α)) := by
  intro hτ hX_cd hX_hom hb_lp T_hom
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  obtain ⟨Ra₀, hRa₀⟩ := hA_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨Rb₀, hRb₀⟩ := hB_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let Ra : ℝ := max Ra₀ 0
  let Rb : ℝ := max Rb₀ 0
  let rIn : ℝ := Rb + Ra + 1
  let ζ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨rIn, rIn + 1, by positivity, lt_add_one rIn⟩
  have hζ_cover :
      ∀ x y : EuclideanSpace ℝ (Fin d), B x ≠ 0 → A y ≠ 0 → ζ (x - y) = 1 :=
    fun x y hBx hAy ↦ ζ.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff]
      have hx : ‖x‖ ≤ Rb :=
        (mem_closedBall_zero_iff.mp (hRb₀ (subset_tsupport _ hBx))).trans (le_max_left _ _)
      have hy : ‖y‖ ≤ Ra :=
        (mem_closedBall_zero_iff.mp (hRa₀ (subset_tsupport _ hAy))).trans (le_max_left _ _)
      exact (norm_sub_le x y).trans (by change _ ≤ Rb + Ra + 1; linarith)
  have hK_int := integrable_cutoff_smul_homog hα hΦ_cd.continuousOn hΦ_hom
    ζ.hasCompactSupport ζ.continuous
  have hX_lp := memLp_fourier_integrableKernel_two_pi hK_int
  have hfac := homogKernelIntegralCLM_eq_mulLp_operatorFourierMultiplierCLM hα hA_cont hA_supp
    hB_cont hB_supp hΦ_cd.continuousOn hΦ_hom hbA hbB ζ.hasCompactSupport ζ.continuous hζ_cover
  let mulA := bA.mulLp volume 2 ENNReal.ofNat_ne_top
  let mulB := bB.mulLp volume 2 ENNReal.ofNat_ne_top
  let indRb := indicatorMulCLM (μ := volume) (F := M₂)
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) Rb) measurableSet_closedBall
  have hB_ind : ∀ w, mulB (indRb w) = mulB w := fun w ↦ by
    refine Lp.ext ?_
    filter_upwards [bB.coeFn_mulLp ENNReal.ofNat_ne_top (indRb w),
      bB.coeFn_mulLp ENNReal.ofNat_ne_top w,
      coeFn_indicatorMulCLM (F := M₂) measurableSet_closedBall w] with x h1 h2 h3
    rw [h1, h2, h3]
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) Rb
    · rw [Set.indicator_of_mem hx]
    · have hB0 : B x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (closedBall_subset_closedBall (le_max_left _ _) (hRb₀ hm))
      simp [hbB x, hB0]
  have hsub_eq : mulB ∘L operatorFourierMultiplierCLM (hX_lp.toLp _) ∘L mulA - T_hom =
      mulB ∘L (indRb ∘L (operatorFourierMultiplierCLM (hX_lp.toLp _) -
        operatorFourierMultiplierCLM (hb_lp.toLp _))) ∘L mulA := by
    ext1 u; simp only [T_hom, mulB, mulA, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [hB_ind, hB_ind]
  dsimp only at hfac; rw [hfac, hsub_eq]
  let X_ζ : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂ := fun ξ ↦
    ∫ z : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) • (ζ z • Φ z)
  let M : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
  obtain ⟨C, _, hbd⟩ :=
    exists_bound_norm_fourier_cutoff_sub_homogPrincipalSymbol hα hΦ_cd hΦ_hom
      ζ.hasCompactSupport ζ.contDiff ζ.eventuallyEq_one M
  have hX_asymp : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖X_ζ ξ - homogPrincipalSymbol Φ ξ‖ * ‖ξ‖ ^ ((d : ℝ) + α))
      (Bornology.cobounded _) (𝓝 0) := by
    have hexp_neg : ((d : ℝ) + α) - (M : ℝ) < 0 := by
      have := Nat.le_ceil ((d : ℝ) + α); dsimp [M]; push_cast; linarith
    refine squeeze_zero' (.of_forall fun ξ ↦ mul_nonneg (norm_nonneg _) (by positivity)) ?_
      (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp
        (tendsto_norm_cobounded_atTop (E := EuclideanSpace ℝ (Fin d)))).const_mul C)
    filter_upwards [Filter.hasBasis_cobounded_norm.eventually_iff.mpr
      ⟨1, trivial, fun ξ (hξ : 1 ≤ ‖ξ‖) ↦ hξ⟩] with ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ
    exact (mul_le_mul_of_nonneg_right (hbd ξ hξ) (Real.rpow_nonneg hξ_pos.le _)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hξ_pos]; congr 2; ring)
  exact (memWeakSchattenZero_indicator_sub_cutoffHomogFreq hd hτ measurableSet_closedBall
    isBounded_closedBall hX_lp hX_cd hX_hom hX_asymp).comp_comp mulB mulA

end HomogIntegralBridge

end Lp

end MeasureTheory

end
