/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Analysis.BoundedVariation.Ball
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
public import PaperLib.Analysis.BoundedVariation.BVCaccioppoliPerimeter

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Divergence, Anzellotti Normal Traces, and $\theta$-Calibrability

This module develops distributional divergence, Anzellotti-type unit outer normal trace pairings
on sets of finite perimeter, and $\theta$-calibrability with its associated calibration constant
on finite-dimensional real inner product spaces:

1. **Distributional divergence on open sets**: `MeasureTheory.HasDistDivOn D q f` and
   `MeasureTheory.IsDivFreeOn D q`, together with linearity, domain monotonicity, almost-everywhere
   congruence, and compatibility with weak Fréchet derivatives (`TauCeti.HasWeakFDerivOn`) and
   `C¹` vector fields.
2. **Anzellotti normal trace pairing $q \cdot \nu_\Omega = 1$ on $\partial^* \Omega$**:
   `MeasureTheory.HasUnitOuterNormalTrace Ω q f`, the Gauss–Green calibration identity
   `∫ x in Ω, f x = (TauCeti.perimeter volume ⊤ Ω).toReal` on bounded finite-perimeter sets, the
   smooth vector field criterion `MeasureTheory.hasUnitOuterNormalTrace_of_contDiff`, and interior
   compatibility `MeasureTheory.HasUnitOuterNormalTrace.hasDistDivOn_of_subset`.
3. **$\theta$-calibrability and calibration constant**: `MeasureTheory.IsThetaCalibrable θ Ω`,
   `MeasureTheory.calibrationConstant Ω`, monotonicity in `θ`, lower bound
   `1 ≤ calibrationConstant Ω`, and the extremal $1$-calibrability identity
   `f =ᵐ[volume.restrict Ω] (P(Ω) / |Ω|).toReal`.
4. **Concrete Euclidean ball witnesses**: positive $1$-calibrability and `calibrationConstant = 1`
   on open balls `Metric.ball c r` (including the planar unit disk), and negative sharpness for
   `θ < 1`.

All results are proved under standard Lean axioms without additional axioms.
-/

open Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

open PaperLib.MeasureTheory

public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Distributional Divergence on Open Sets -/

/-- Distributional divergence on an open set `D : Opens E`: a vector field `q : E → E` has
distributional divergence `f : E → ℝ` on `D` if both `q` and `f` are locally integrable on `D`
and `∫ ⟪∇φ, q⟫ = -∫ φ * f` for every smooth compactly supported test function `φ : 𝓓(D, ℝ)`. -/
def HasDistDivOn [MeasureSpace E] (D : Opens E) (q : E → E) (f : E → ℝ) : Prop :=
  LocallyIntegrableOn q D volume ∧ LocallyIntegrableOn f D volume ∧
    ∀ φ : 𝓓(D, ℝ),
      ∫ x, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ = -∫ x, (φ : E → ℝ) x * f x

/-- Definitional unfolding of `HasDistDivOn`. -/
theorem hasDistDivOn_def [MeasureSpace E] (D : Opens E) (q : E → E) (f : E → ℝ) :
    HasDistDivOn D q f =
      (LocallyIntegrableOn q D volume ∧ LocallyIntegrableOn f D volume ∧
        ∀ φ : 𝓓(D, ℝ),
          ∫ x, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ = -∫ x, (φ : E → ℝ) x * f x) := by
  rw [HasDistDivOn]

/-- Characterization of `HasDistDivOn`. -/
@[simp]
theorem hasDistDivOn_iff [MeasureSpace E] {D : Opens E} {q : E → E} {f : E → ℝ} :
    HasDistDivOn D q f ↔
      LocallyIntegrableOn q D volume ∧ LocallyIntegrableOn f D volume ∧
        ∀ φ : 𝓓(D, ℝ),
          ∫ x, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ = -∫ x, (φ : E → ℝ) x * f x :=
  Iff.rfl

/-- Accessor for local integrability of the vector field in `HasDistDivOn`. -/
theorem HasDistDivOn.locallyIntegrableOn_field [MeasureSpace E] {D : Opens E}
    {q : E → E} {f : E → ℝ} (h : HasDistDivOn D q f) : LocallyIntegrableOn q D volume :=
  h.1

/-- Accessor for local integrability of the divergence in `HasDistDivOn`. -/
theorem HasDistDivOn.locallyIntegrableOn_div [MeasureSpace E] {D : Opens E}
    {q : E → E} {f : E → ℝ} (h : HasDistDivOn D q f) : LocallyIntegrableOn f D volume :=
  h.2.1

/-- Integration-by-parts pairing against test functions for `HasDistDivOn`. -/
theorem HasDistDivOn.integral_inner_gradient [MeasureSpace E] {D : Opens E}
    {q : E → E} {f : E → ℝ} (h : HasDistDivOn D q f) (φ : 𝓓(D, ℝ)) :
    ∫ x, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ = -∫ x, (φ : E → ℝ) x * f x :=
  h.2.2 φ

/-- A vector field `q : E → E` is **distributionally divergence-free** on an open set `D` if
`HasDistDivOn D q 0`. -/
def IsDivFreeOn [MeasureSpace E] (D : Opens E) (q : E → E) : Prop :=
  HasDistDivOn D q 0

/-- Definitional unfolding of `IsDivFreeOn`. -/
theorem isDivFreeOn_def [MeasureSpace E] (D : Opens E) (q : E → E) :
    IsDivFreeOn D q = HasDistDivOn D q 0 := by
  rw [IsDivFreeOn]

/-- Characterization of `IsDivFreeOn`. -/
@[simp]
theorem isDivFreeOn_iff [MeasureSpace E] {D : Opens E} {q : E → E} :
    IsDivFreeOn D q ↔ HasDistDivOn D q 0 :=
  Iff.rfl

private theorem gradient_testFunction_eq_zero_of_notMem {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {D : Opens F} (φ : 𝓓(D, ℝ)) {x : F}
    (hx : x ∉ (D : Set F)) : _root_.gradient (φ : F → ℝ) x = 0 := by
  have h0 : (φ : F → ℝ) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (φ.tsupport_subset h)
  rw [_root_.gradient, h0.fderiv_eq]
  simp

private theorem testFunction_eq_zero_of_notMem {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : Opens F} (φ : 𝓓(D, ℝ)) {x : F} (hx : x ∉ (D : Set F)) :
    (φ : F → ℝ) x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)

private theorem integrable_inner_gradient_testFunction [MeasureSpace E]
    [OpensMeasurableSpace E] {D : Opens E}
    {q : E → E} (hq : LocallyIntegrableOn q D volume) (φ : 𝓓(D, ℝ)) :
    Integrable (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) := by
  set K : Set E := tsupport (φ : E → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  have hqK : IntegrableOn q K volume := hq.integrableOn_compact_subset φ.tsupport_subset hK
  have hg_cont : Continuous (fun x ↦ _root_.gradient (φ : E → ℝ) x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  have hintK : IntegrableOn (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) K volume := by
    refine hqK.norm.const_mul C |>.mono' ?_ ?_
    · exact hg_cont.aestronglyMeasurable.inner hqK.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx ↦ ?_).mp hintK
  by_contra hxK
  have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
  have hg0 : _root_.gradient (φ : E → ℝ) x = 0 := by
    rw [_root_.gradient, h0.fderiv_eq]
    simp
  exact hx (by simp [hg0])

omit [FiniteDimensional ℝ E] in
private theorem integrable_testFunction_mul [MeasureSpace E] [OpensMeasurableSpace E]
    {D : Opens E} {f : E → ℝ}
    (hf : LocallyIntegrableOn f D volume) (φ : 𝓓(D, ℝ)) :
    Integrable (fun x ↦ (φ : E → ℝ) x * f x) := by
  have hi := hf.integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    φ.tsupport_subset
  refine hi.congr (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The zero vector field has zero distributional divergence on any open set. -/
theorem HasDistDivOn.zero [MeasureSpace E] (D : Opens E) :
    HasDistDivOn D 0 0 :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ ↦ by simp⟩

/-- The zero vector field is distributionally divergence-free on any open set. -/
theorem IsDivFreeOn.zero [MeasureSpace E] (D : Opens E) :
    IsDivFreeOn D 0 :=
  HasDistDivOn.zero D

/-- Sum rule for distributional divergence on an open set. -/
theorem HasDistDivOn.add [MeasureSpace E] [OpensMeasurableSpace E] {D : Opens E}
    {q₁ q₂ : E → E} {f₁ f₂ : E → ℝ}
    (h₁ : HasDistDivOn D q₁ f₁) (h₂ : HasDistDivOn D q₂ f₂) :
    HasDistDivOn D (q₁ + q₂) (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  have hL : (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, (q₁ + q₂) x⟫_ℝ) =
      fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q₁ x⟫_ℝ +
        ⟪_root_.gradient (φ : E → ℝ) x, q₂ x⟫_ℝ := by
    ext x; simp [inner_add_right]
  have hR : (fun x ↦ (φ : E → ℝ) x * (f₁ + f₂) x) =
      fun x ↦ (φ : E → ℝ) x * f₁ x + (φ : E → ℝ) x * f₂ x := by
    ext x; simp [mul_add]
  rw [hL, hR, integral_add (integrable_inner_gradient_testFunction h₁.1 φ)
    (integrable_inner_gradient_testFunction h₂.1 φ),
    integral_add (integrable_testFunction_mul h₁.2.1 φ) (integrable_testFunction_mul h₂.2.1 φ),
    h₁.2.2 φ, h₂.2.2 φ, neg_add]

/-- Negation rule for distributional divergence on an open set. -/
theorem HasDistDivOn.neg [MeasureSpace E] {D : Opens E}
    {q : E → E} {f : E → ℝ} (h : HasDistDivOn D q f) : HasDistDivOn D (-q) (-f) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ ↦ ?_⟩
  have hL : (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, (-q) x⟫_ℝ) =
      fun x ↦ -⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ := by
    ext x; simp [inner_neg_right]
  have hR : (fun x ↦ (φ : E → ℝ) x * (-f) x) = fun x ↦ -((φ : E → ℝ) x * f x) := by
    ext x; simp [mul_neg]
  rw [hL, hR, integral_neg, integral_neg, h.2.2 φ]

/-- Difference rule for distributional divergence on an open set. -/
theorem HasDistDivOn.sub [MeasureSpace E] [OpensMeasurableSpace E] {D : Opens E}
    {q₁ q₂ : E → E} {f₁ f₂ : E → ℝ}
    (h₁ : HasDistDivOn D q₁ f₁) (h₂ : HasDistDivOn D q₂ f₂) :
    HasDistDivOn D (q₁ - q₂) (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiplication rule for distributional divergence on an open set. -/
theorem HasDistDivOn.smul [MeasureSpace E] {D : Opens E} (c : ℝ)
    {q : E → E} {f : E → ℝ} (h : HasDistDivOn D q f) : HasDistDivOn D (c • q) (c • f) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ ↦ ?_⟩
  have hL : (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, (c • q) x⟫_ℝ) =
      fun x ↦ c * ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ := by
    ext x; simp [inner_smul_right]
  have hR : (fun x ↦ (φ : E → ℝ) x * (c • f) x) =
      fun x ↦ c * ((φ : E → ℝ) x * f x) := by
    ext x; simp [smul_eq_mul]; ring
  rw [hL, hR, integral_const_mul, integral_const_mul, h.2.2 φ, mul_neg]

/-- Sum rule for distributionally divergence-free vector fields. -/
theorem IsDivFreeOn.add [MeasureSpace E] [OpensMeasurableSpace E] {D : Opens E}
    {q₁ q₂ : E → E} (h₁ : IsDivFreeOn D q₁) (h₂ : IsDivFreeOn D q₂) :
    IsDivFreeOn D (q₁ + q₂) := by
  simpa only [IsDivFreeOn, add_zero] using HasDistDivOn.add h₁ h₂

/-- Negation rule for distributionally divergence-free vector fields. -/
theorem IsDivFreeOn.neg [MeasureSpace E] {D : Opens E}
    {q : E → E} (h : IsDivFreeOn D q) : IsDivFreeOn D (-q) := by
  simpa only [IsDivFreeOn, neg_zero] using HasDistDivOn.neg h

/-- Difference rule for distributionally divergence-free vector fields. -/
theorem IsDivFreeOn.sub [MeasureSpace E] [OpensMeasurableSpace E] {D : Opens E}
    {q₁ q₂ : E → E} (h₁ : IsDivFreeOn D q₁) (h₂ : IsDivFreeOn D q₂) :
    IsDivFreeOn D (q₁ - q₂) := by
  simpa only [IsDivFreeOn, sub_zero] using HasDistDivOn.sub h₁ h₂

/-- Scalar multiplication rule for distributionally divergence-free vector fields. -/
theorem IsDivFreeOn.smul [MeasureSpace E] {D : Opens E} (c : ℝ)
    {q : E → E} (h : IsDivFreeOn D q) : IsDivFreeOn D (c • q) := by
  simpa only [IsDivFreeOn, smul_zero] using HasDistDivOn.smul c h

/-- Domain monotonicity for distributional divergence: restricting to a smaller open set `D' ≤ D`
preserves `HasDistDivOn`. -/
theorem HasDistDivOn.mono [MeasureSpace E] {D' D : Opens E} (h : D' ≤ D)
    {q : E → E} {f : E → ℝ} (hq : HasDistDivOn D q f) : HasDistDivOn D' q f := by
  refine ⟨hq.1.mono_set h, hq.2.1.mono_set h, fun φ ↦ ?_⟩
  let ψ : 𝓓(D, ℝ) := (ContinuousLinearEquiv.refl ℝ E).transportTestFunction h φ
  have hψ : (ψ : E → ℝ) = (φ : E → ℝ) := by
    ext x
    exact (ContinuousLinearEquiv.refl ℝ E).transportTestFunction_apply h φ x
  simpa only [hψ] using hq.2.2 ψ

/-- Domain monotonicity for distributionally divergence-free vector fields. -/
theorem IsDivFreeOn.mono [MeasureSpace E] {D' D : Opens E} (h : D' ≤ D)
    {q : E → E} (hq : IsDivFreeOn D q) : IsDivFreeOn D' q :=
  HasDistDivOn.mono h hq

/-- Almost-everywhere congruence on `D` for distributional divergence. -/
theorem HasDistDivOn.congr_ae [MeasureSpace E] {D : Opens E}
    {q₁ q₂ : E → E} {f₁ f₂ : E → ℝ} (h : HasDistDivOn D q₁ f₁)
    (hq : q₁ =ᵐ[volume.restrict D] q₂) (hf : f₁ =ᵐ[volume.restrict D] f₂) :
    HasDistDivOn D q₂ f₂ := by
  refine ⟨h.1.congr hq, h.2.1.congr hf, fun φ ↦ ?_⟩
  have hL : (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q₁ x⟫_ℝ) =ᵐ[volume]
      (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q₂ x⟫_ℝ) := by
    filter_upwards [ae_imp_of_ae_restrict hq] with x hx
    by_cases hxD : x ∈ (D : Set E)
    · rw [hx hxD]
    · simp [gradient_testFunction_eq_zero_of_notMem φ hxD]
  have hR : (fun x ↦ (φ : E → ℝ) x * f₁ x) =ᵐ[volume] (fun x ↦ (φ : E → ℝ) x * f₂ x) := by
    filter_upwards [ae_imp_of_ae_restrict hf] with x hx
    by_cases hxD : x ∈ (D : Set E)
    · rw [hx hxD]
    · simp [testFunction_eq_zero_of_notMem φ hxD]
  rw [← integral_congr_ae hL, ← integral_congr_ae hR]
  exact h.2.2 φ

/-- Almost-everywhere congruence on `D` for distributionally divergence-free vector fields. -/
theorem IsDivFreeOn.congr_ae [MeasureSpace E] {D : Opens E}
    {q₁ q₂ : E → E} (h : IsDivFreeOn D q₁) (hq : q₁ =ᵐ[volume.restrict D] q₂) :
    IsDivFreeOn D q₂ :=
  HasDistDivOn.congr_ae h hq EventuallyEq.rfl

/-- A vector field with weak Fréchet derivative `G` on `D` has distributional divergence
`x ↦ LinearMap.trace ℝ E (G x)` on `D`. -/
theorem HasDistDivOn.of_hasWeakFDerivOn [MeasureSpace E] [OpensMeasurableSpace E]
    {D : Opens E} {q : E → E} {G : E → E →L[ℝ] E} (hq : TauCeti.HasWeakFDerivOn volume D q G) :
    HasDistDivOn D q (fun x ↦ LinearMap.trace ℝ E (G x)) := by
  refine ⟨hq.locallyIntegrableOn, ?_, fun φ ↦ ?_⟩
  · let trLM : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
      { toFun := fun L ↦ LinearMap.trace ℝ E (L : E →ₗ[ℝ] E)
        map_add' := fun L₁ L₂ ↦ map_add (LinearMap.trace ℝ E) _ _
        map_smul' := fun c L ↦ map_smul (LinearMap.trace ℝ E) c _ }
    let trCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
      { toLinearMap := trLM
        cont := LinearMap.continuous_of_finiteDimensional trLM }
    exact hq.locallyIntegrableOn_deriv.continuousOn_clm_apply D.isOpen.isLocallyClosed
      (continuousOn_const (c := trCLM))
  · simpa only [smul_eq_mul] using hq.integral_inner_gradient_eq_neg_integral_smul_trace φ

/-- Every `C¹` vector field `q : E → E` has distributional divergence
`x ↦ LinearMap.trace ℝ E (fderiv ℝ q x)` on any open set `D`. -/
theorem HasDistDivOn.of_contDiff [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {D : Opens E} {q : E → E}
    (hq : ContDiff ℝ 1 q) :
    HasDistDivOn D q (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ q x)) := by
  have hloc : LocallyIntegrableOn (fderiv ℝ q) D volume :=
    (hq.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn D
  have hdiff : ∀ x ∈ (D : Set E), DifferentiableAt ℝ q x :=
    fun x _ ↦ ContDiff.differentiable hq one_ne_zero x
  exact HasDistDivOn.of_hasWeakFDerivOn (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc hdiff)

/-! ### Anzellotti Unit Outer Normal Trace Pairing on Sets of Finite Perimeter -/

section

variable [MeasureSpace E]

/-- Weak Anzellotti normal trace pairing $q \cdot \nu_\Omega = 1$ on $\partial^* \Omega$:
`q` and `f` are integrable on `Ω`, and for every global test function `φ : 𝓓(⊤, ℝ)`,
`∫ x in Ω, φ x * f x + ∫ x in Ω, ⟪∇φ x, q x⟫ = ∫ x : ⊤, φ x ∂|Dχ_Ω|`. -/
def HasUnitOuterNormalTrace [BorelSpace E] (Ω : Set E) (q : E → E) (f : E → ℝ) : Prop :=
  IntegrableOn q Ω volume ∧ IntegrableOn f Ω volume ∧
    ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      (∫ x in Ω, (φ : E → ℝ) x * f x) + (∫ x in Ω, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) =
        ∫ x : (⊤ : Opens E), (φ : E → ℝ) x ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1))

/-- Definitional unfolding of `HasUnitOuterNormalTrace`. -/
theorem hasUnitOuterNormalTrace_def [BorelSpace E] (Ω : Set E) (q : E → E) (f : E → ℝ) :
    HasUnitOuterNormalTrace Ω q f =
      (IntegrableOn q Ω volume ∧ IntegrableOn f Ω volume ∧
        ∀ φ : 𝓓((⊤ : Opens E), ℝ),
          (∫ x in Ω, (φ : E → ℝ) x * f x) +
            (∫ x in Ω, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) =
            ∫ x : (⊤ : Opens E), (φ : E → ℝ) x
              ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1))) := by
  rw [HasUnitOuterNormalTrace]

/-- Characterization of `HasUnitOuterNormalTrace`. -/
@[simp]
theorem hasUnitOuterNormalTrace_iff [BorelSpace E] {Ω : Set E} {q : E → E} {f : E → ℝ} :
    HasUnitOuterNormalTrace Ω q f ↔
      IntegrableOn q Ω volume ∧ IntegrableOn f Ω volume ∧
        ∀ φ : 𝓓((⊤ : Opens E), ℝ),
          (∫ x in Ω, (φ : E → ℝ) x * f x) +
            (∫ x in Ω, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) =
            ∫ x : (⊤ : Opens E), (φ : E → ℝ) x
              ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)) :=
  Iff.rfl

/-- Accessor for integrability of the vector field `q` on `Ω` in `HasUnitOuterNormalTrace`. -/
theorem HasUnitOuterNormalTrace.integrableOn_field [BorelSpace E] {Ω : Set E} {q : E → E}
    {f : E → ℝ} (h : HasUnitOuterNormalTrace Ω q f) : IntegrableOn q Ω volume :=
  h.1

/-- Accessor for integrability of the divergence `f` on `Ω` in `HasUnitOuterNormalTrace`. -/
theorem HasUnitOuterNormalTrace.integrableOn_div [BorelSpace E] {Ω : Set E} {q : E → E} {f : E → ℝ}
    (h : HasUnitOuterNormalTrace Ω q f) : IntegrableOn f Ω volume :=
  h.2.1

/-- Accessor for the global integration-by-parts identity in `HasUnitOuterNormalTrace`. -/
theorem HasUnitOuterNormalTrace.integral_eq [BorelSpace E] {Ω : Set E} {q : E → E} {f : E → ℝ}
    (h : HasUnitOuterNormalTrace Ω q f) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (∫ x in Ω, (φ : E → ℝ) x * f x) + (∫ x in Ω, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) =
      ∫ x : (⊤ : Opens E), (φ : E → ℝ) x ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)) :=
  h.2.2 φ

/-- Almost-everywhere congruence on `Ω` for `HasUnitOuterNormalTrace`. -/
theorem HasUnitOuterNormalTrace.congr_ae [BorelSpace E] {Ω : Set E} {q₁ q₂ : E → E} {f₁ f₂ : E → ℝ}
    (h : HasUnitOuterNormalTrace Ω q₁ f₁) (hq : q₁ =ᵐ[volume.restrict Ω] q₂)
    (hf : f₁ =ᵐ[volume.restrict Ω] f₂) : HasUnitOuterNormalTrace Ω q₂ f₂ := by
  refine ⟨h.1.congr hq, h.2.1.congr hf, fun φ ↦ ?_⟩
  have h1 : (fun x ↦ (φ : E → ℝ) x * f₁ x) =ᵐ[volume.restrict Ω]
      (fun x ↦ (φ : E → ℝ) x * f₂ x) := hf.mono fun x hx ↦ by dsimp only; rw [hx]
  have h2 : (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q₁ x⟫_ℝ) =ᵐ[volume.restrict Ω]
      (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q₂ x⟫_ℝ) := hq.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [← integral_congr_ae h1, ← integral_congr_ae h2]
  exact h.2.2 φ

private theorem ae_restrict_of_forall_mem_nullMeasurable {X : Type*} [MeasureSpace X]
    {Ω : Set X} (hΩ : NullMeasurableSet Ω volume) {P : X → Prop} (hP : ∀ x ∈ Ω, P x) :
    ∀ᵐ x ∂volume.restrict Ω, P x := by
  rw [ae_iff]
  have hsub : {x | ¬ P x} ⊆ Ωᶜ := fun x hx hxΩ ↦ hx (hP x hxΩ)
  have h0 : (volume.restrict Ω) Ωᶜ = 0 := by
    rw [Measure.restrict_apply₀ (hΩ.compl.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    simp
  exact measure_mono_null hsub h0

/-- **Gauss–Green calibration identity**: on any bounded set `Ω` of finite perimeter, if
`HasUnitOuterNormalTrace Ω q f`, then `∫ x in Ω, f x = (TauCeti.perimeter volume ⊤ Ω).toReal`. -/
theorem HasUnitOuterNormalTrace.integral_eq_perimeter_toReal [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E} {q : E → E} {f : E → ℝ}
    (hΩb : Bornology.IsBounded Ω) (hΩp : HasFinitePerimeterOn volume ⊤ Ω)
    (hq : HasUnitOuterNormalTrace Ω q f) :
    ∫ x in Ω, f x = (TauCeti.perimeter volume ⊤ Ω).toReal := by
  have hΩm : NullMeasurableSet Ω volume := by simpa using hΩp.nullMeasurableSet_restrict
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := (⊤ : Opens E)) hΩb.isCompact_closure (subset_univ _)
  obtain ⟨U, hUopen, hKU, hχU⟩ := mem_nhdsSet_iff_exists.mp hχ1
  have hL1 : ∫ x in Ω, (χ : E → ℝ) x * f x = ∫ x in Ω, f x := by
    refine integral_congr_ae (ae_restrict_of_forall_mem_nullMeasurable hΩm fun x hx ↦ ?_)
    have hxU : (χ : E → ℝ) x = 1 := hχU (hKU (subset_closure hx))
    dsimp only
    rw [hxU, one_mul]
  have hL2 : ∫ x in Ω, ⟪_root_.gradient (χ : E → ℝ) x, q x⟫_ℝ = 0 := by
    have hzero : (fun x ↦ ⟪_root_.gradient (χ : E → ℝ) x, q x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 := by
      refine ae_restrict_of_forall_mem_nullMeasurable hΩm fun x hx ↦ ?_
      have hev : (χ : E → ℝ) =ᶠ[𝓝 x] Function.const E (1 : ℝ) :=
        eventually_of_mem (hUopen.mem_nhds (hKU (subset_closure hx))) hχU
      simp [_root_.gradient, hev.fderiv_eq]
    rw [integral_congr_ae hzero]
    simp
  set μV : Measure (⊤ : Opens E) := TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)
  have hR : ∫ x : (⊤ : Opens E), (χ : E → ℝ) x ∂μV = (TauCeti.perimeter volume ⊤ Ω).toReal := by
    have hae : (fun x : (⊤ : Opens E) ↦ (χ : E → ℝ) x) =ᵐ[μV] fun _ ↦ (1 : ℝ) := by
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      exact hχU (hKU (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hx)))
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def]
    congr 1
    have hloc := hΩp.hasLocallyFinitePerimeterOn
    rw [TauCeti.variationMeasure_univ hloc.locallyIntegrableOn
      (fun _ ↦ hloc.exists_opens_totalVariationOn_ne_top), ← TauCeti.perimeter_def]
  have hid := hq.integral_eq χ
  rw [hL1, hL2, add_zero, hR] at hid
  exact hid

/-- **Smooth vector field criterion**: if `q` is `C¹`, `Ω` is a bounded set of finite perimeter,
and `⟪q x, TauCeti.outerNormal volume ⊤ Ω x⟫ = 1` a.e. with respect to the variation measure of
`Ω.indicator 1`, then `HasUnitOuterNormalTrace Ω q (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ q x))`.
-/
theorem hasUnitOuterNormalTrace_of_contDiff [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] {Ω : Set E} {q : E → E}
    (hq : ContDiff ℝ 1 q) (hΩp : HasFinitePerimeterOn volume ⊤ Ω)
    (hΩb : Bornology.IsBounded Ω)
    (htrace : ∀ᵐ x : (⊤ : Opens E) ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)),
      ⟪q x, TauCeti.outerNormal volume ⊤ Ω x⟫_ℝ = 1) :
    HasUnitOuterNormalTrace Ω q (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ q x)) := by
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hΩm : NullMeasurableSet Ω volume := by simpa using hΩp.nullMeasurableSet_restrict
  have hq_int : IntegrableOn q Ω volume :=
    (hq.continuous.locallyIntegrable.integrableOn_isCompact hK).mono_set subset_closure
  let trLM : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun L ↦ LinearMap.trace ℝ E (L : E →ₗ[ℝ] E)
      map_add' := fun L₁ L₂ ↦ map_add (LinearMap.trace ℝ E) _ _
      map_smul' := fun c L ↦ map_smul (LinearMap.trace ℝ E) c _ }
  let trCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
    { toLinearMap := trLM
      cont := LinearMap.continuous_of_finiteDimensional trLM }
  have hdiv_cont : Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ q x)) :=
    trCLM.continuous.comp (hq.continuous_fderiv one_ne_zero)
  have hdiv_int : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ q x)) Ω volume :=
    (hdiv_cont.locallyIntegrable.integrableOn_isCompact hK).mono_set subset_closure
  refine ⟨hq_int, hdiv_int, fun φ ↦ ?_⟩
  let ψ : E → E := fun x ↦ (φ : E → ℝ) x • q x
  have hψ_cont : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).smul hq
  have hψ_supp : HasCompactSupport ψ := φ.hasCompactSupport.smul_right
  have hloc := hΩp.hasLocallyFinitePerimeterOn
  have hGG := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hloc.locallyIntegrableOn (fun _ ↦ hloc.exists_opens_totalVariationOn_ne_top) hψ_cont
    hψ_supp (subset_univ _)
  have hR : ∫ y : (⊤ : Opens E), ⟪ψ y, TauCeti.outerNormal volume ⊤ Ω y⟫_ℝ
      ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)) =
      ∫ y : (⊤ : Opens E), (φ : E → ℝ) y
        ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [htrace] with y hy
    simp only [ψ, inner_smul_left, RCLike.conj_to_real, hy, mul_one]
  have hpt : ∀ x : E, LinearMap.trace ℝ E (fderiv ℝ ψ x) =
      (φ : E → ℝ) x * LinearMap.trace ℝ E (fderiv ℝ q x) +
        ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ := by
    intro x
    have h1 : DifferentiableAt ℝ (φ : E → ℝ) x :=
      ContDiff.differentiable (φ.contDiff.of_le (by simp)) one_ne_zero x
    have h2 : DifferentiableAt ℝ q x := ContDiff.differentiable hq one_ne_zero x
    dsimp only [ψ]
    rw [fderiv_fun_smul h1 h2]
    have htr : LinearMap.trace ℝ E ((fderiv ℝ (φ : E → ℝ) x).toLinearMap.smulRight (q x)) =
        ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ := by
      rw [LinearMap.trace_smulRight]
      simp [_root_.gradient]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_smulRight, map_add, map_smul, smul_eq_mul, htr, add_comm]
  have hL_eq : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ ψ x) * Ω.indicator 1 x) =
      Ω.indicator (fun x ↦ (φ : E → ℝ) x * LinearMap.trace ℝ E (fderiv ℝ q x) +
        ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx, hpt x]
    · simp [hx]
  have hi1 : IntegrableOn (fun x ↦ (φ : E → ℝ) x * LinearMap.trace ℝ E (fderiv ℝ q x)) Ω volume :=
    (integrable_testFunction_mul (hdiv_cont.locallyIntegrable.locallyIntegrableOn _) φ).integrableOn
  have hi2 : IntegrableOn (fun x ↦ ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ) Ω volume :=
    (integrable_inner_gradient_testFunction
      (hq.continuous.locallyIntegrable.locallyIntegrableOn _) φ).integrableOn
  rw [hL_eq, integral_indicator₀ hΩm, integral_add hi1 hi2] at hGG
  exact hGG.trans hR

/-- **Interior distributional divergence compatibility**: if `HasUnitOuterNormalTrace Ω q f`,
then for every open set `D ⊆ Ω`, `HasDistDivOn D q f` holds (since test functions supported in
`D` vanish on a neighborhood of `frontier Ω`). -/
theorem HasUnitOuterNormalTrace.hasDistDivOn_of_subset [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E} {D : Opens E} (hD : (D : Set E) ⊆ Ω)
    {q : E → E} {f : E → ℝ} (hq : HasUnitOuterNormalTrace Ω q f) : HasDistDivOn D q f := by
  refine ⟨(hq.1.mono_set hD).locallyIntegrableOn, (hq.2.1.mono_set hD).locallyIntegrableOn,
    fun φ ↦ ?_⟩
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    (ContinuousLinearEquiv.refl ℝ E).transportTestFunction (le_top : D ≤ ⊤) φ
  have hψ : (ψ : E → ℝ) = (φ : E → ℝ) := by
    ext x
    exact (ContinuousLinearEquiv.refl ℝ E).transportTestFunction_apply (le_top : D ≤ ⊤) φ x
  have h1 : ∫ x in Ω, (ψ : E → ℝ) x * f x = ∫ x, (φ : E → ℝ) x * f x := by
    rw [hψ]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [testFunction_eq_zero_of_notMem φ fun h ↦ hx (hD h)]
  have h2 : ∫ x in Ω, ⟪_root_.gradient (ψ : E → ℝ) x, q x⟫_ℝ =
      ∫ x, ⟪_root_.gradient (φ : E → ℝ) x, q x⟫_ℝ := by
    rw [hψ]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [gradient_testFunction_eq_zero_of_notMem φ fun h ↦ hx (hD h)]
  have h3 : ∫ x : (⊤ : Opens E), (ψ : E → ℝ) x
      ∂(TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)) = 0 := by
    have hzero : (fun x : (⊤ : Opens E) ↦ (ψ : E → ℝ) x) =ᵐ[
        TauCeti.variationMeasure volume ⊤ (Ω.indicator 1)] 0 := by
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      have hxfr : (x : E) ∈ frontier Ω := TauCeti.reducedBoundary_subset_frontier hx
      have hxD : (x : E) ∉ (D : Set E) := fun h ↦ hxfr.2 (interior_maximal hD D.isOpen h)
      rw [hψ]
      exact testFunction_eq_zero_of_notMem φ hxD
    simp [integral_congr_ae hzero]
  have hid := hq.integral_eq ψ
  rw [h1, h2, h3] at hid
  linarith

/-! ### $\theta$-Calibrability and Calibration Constant -/

/-- A bounded positive-volume set `Ω` of finite perimeter is **$\theta$-calibrable** (`1 ≤ θ`) if
there exist `q : E → E` and `f : E → ℝ` with `‖q x‖ ≤ 1` a.e. on `Ω`,
`0 ≤ f x ≤ θ * (P(Ω) / |Ω|).toReal` a.e. on `Ω`, and `HasUnitOuterNormalTrace Ω q f`. -/
def IsThetaCalibrable [BorelSpace E] (θ : ℝ) (Ω : Set E) : Prop :=
  1 ≤ θ ∧ 0 < volume Ω ∧ Bornology.IsBounded Ω ∧ HasFinitePerimeterOn volume ⊤ Ω ∧
    ∃ (q : E → E) (f : E → ℝ),
      (∀ᵐ x ∂volume.restrict Ω, ‖q x‖ ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict Ω,
        0 ≤ f x ∧ f x ≤ θ * (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal) ∧
      HasUnitOuterNormalTrace Ω q f

/-- Definitional unfolding of `IsThetaCalibrable`. -/
theorem isThetaCalibrable_def [BorelSpace E] (θ : ℝ) (Ω : Set E) :
    IsThetaCalibrable θ Ω =
      (1 ≤ θ ∧ 0 < volume Ω ∧ Bornology.IsBounded Ω ∧ HasFinitePerimeterOn volume ⊤ Ω ∧
        ∃ (q : E → E) (f : E → ℝ),
          (∀ᵐ x ∂volume.restrict Ω, ‖q x‖ ≤ 1) ∧
          (∀ᵐ x ∂volume.restrict Ω,
            0 ≤ f x ∧ f x ≤ θ * (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal) ∧
          HasUnitOuterNormalTrace Ω q f) := by
  rw [IsThetaCalibrable]

/-- Characterization of `IsThetaCalibrable`. -/
@[simp]
theorem isThetaCalibrable_iff [BorelSpace E] {θ : ℝ} {Ω : Set E} :
    IsThetaCalibrable θ Ω ↔
      1 ≤ θ ∧ 0 < volume Ω ∧ Bornology.IsBounded Ω ∧ HasFinitePerimeterOn volume ⊤ Ω ∧
        ∃ (q : E → E) (f : E → ℝ),
          (∀ᵐ x ∂volume.restrict Ω, ‖q x‖ ≤ 1) ∧
          (∀ᵐ x ∂volume.restrict Ω,
            0 ≤ f x ∧ f x ≤ θ * (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal) ∧
          HasUnitOuterNormalTrace Ω q f :=
  Iff.rfl

/-- Any $\theta$-calibrable parameter satisfies `1 ≤ θ`. -/
theorem IsThetaCalibrable.one_le [BorelSpace E] {θ : ℝ} {Ω : Set E}
    (hc : IsThetaCalibrable θ Ω) : 1 ≤ θ :=
  hc.1

/-- Any $\theta$-calibrable set has strictly positive volume. -/
theorem IsThetaCalibrable.volume_pos [BorelSpace E] {θ : ℝ} {Ω : Set E}
    (hc : IsThetaCalibrable θ Ω) : 0 < volume Ω :=
  hc.2.1

/-- Any $\theta$-calibrable set is bounded. -/
theorem IsThetaCalibrable.isBounded [BorelSpace E] {θ : ℝ} {Ω : Set E}
    (hc : IsThetaCalibrable θ Ω) : Bornology.IsBounded Ω :=
  hc.2.2.1

/-- Any $\theta$-calibrable set has finite perimeter. -/
theorem IsThetaCalibrable.hasFinitePerimeterOn [BorelSpace E] {θ : ℝ} {Ω : Set E}
    (hc : IsThetaCalibrable θ Ω) : HasFinitePerimeterOn volume ⊤ Ω :=
  hc.2.2.2.1

/-- Monotonicity of $\theta$-calibrability: if `θ₁ ≤ θ₂` and `Ω` is `θ₁`-calibrable, then `Ω` is
`θ₂`-calibrable. -/
theorem IsThetaCalibrable.mono [BorelSpace E] {θ₁ θ₂ : ℝ} {Ω : Set E} (h : θ₁ ≤ θ₂)
    (hc : IsThetaCalibrable θ₁ Ω) : IsThetaCalibrable θ₂ Ω := by
  refine ⟨hc.1.trans h, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
  obtain ⟨q, f, hq, hf, htrace⟩ := hc.2.2.2.2
  refine ⟨q, f, hq, ?_, htrace⟩
  filter_upwards [hf] with x ⟨h0, hle⟩
  exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg)⟩

/-- The **calibration constant** `θ_Ω` of `Ω : Set E`, defined as the infimum of `ENNReal.ofReal θ`
over all `θ ≥ 1` such that `Ω` is `θ`-calibrable (taking `⊤` if no such `θ` exists). -/
def calibrationConstant [BorelSpace E] (Ω : Set E) : ℝ≥0∞ :=
  ⨅ (θ : ℝ) (_ : 1 ≤ θ) (_ : IsThetaCalibrable θ Ω), ENNReal.ofReal θ

/-- Definitional unfolding of `calibrationConstant`. -/
theorem calibrationConstant_def [BorelSpace E] (Ω : Set E) :
    calibrationConstant Ω =
      ⨅ (θ : ℝ) (_ : 1 ≤ θ) (_ : IsThetaCalibrable θ Ω), ENNReal.ofReal θ := by
  rw [calibrationConstant]

/-- The calibration constant of any set satisfies `1 ≤ calibrationConstant Ω`. -/
theorem one_le_calibrationConstant [BorelSpace E] (Ω : Set E) : 1 ≤ calibrationConstant Ω := by
  rw [calibrationConstant_def]
  exact le_iInf fun θ ↦ le_iInf fun h1 ↦ le_iInf fun _ ↦ ENNReal.one_le_ofReal.mpr h1

/-- If `Ω` is `θ`-calibrable, then `calibrationConstant Ω ≤ ENNReal.ofReal θ`. -/
theorem calibrationConstant_le_of_isThetaCalibrable [BorelSpace E] {θ : ℝ} {Ω : Set E}
    (hc : IsThetaCalibrable θ Ω) : calibrationConstant Ω ≤ ENNReal.ofReal θ := by
  rw [calibrationConstant_def]
  exact iInf_le_of_le θ (iInf_le_of_le hc.1 (iInf_le_of_le hc le_rfl))

/-- Any $1$-calibrable set has `calibrationConstant Ω = 1`. -/
theorem calibrationConstant_eq_one_of_isThetaCalibrable [BorelSpace E] {Ω : Set E}
    (hc : IsThetaCalibrable 1 Ω) : calibrationConstant Ω = 1 :=
  le_antisymm (by simpa using calibrationConstant_le_of_isThetaCalibrable hc)
    (one_le_calibrationConstant Ω)

/-- **Extremal $1$-calibrability identity** (Remark `1calib`): on a $1$-calibrable set `Ω` with
`volume Ω < ⊤`, any witnessing pair `(q, f)` satisfies
`f =ᵐ[volume.restrict Ω] fun _ ↦ (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal`. -/
theorem IsThetaCalibrable.ae_eq_cheegerRatio_of_one [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E}
    (hc : IsThetaCalibrable 1 Ω) (hfin : volume Ω < ⊤)
    {q : E → E} {f : E → ℝ}
    (hf : ∀ᵐ x ∂volume.restrict Ω, f x ≤ (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal)
    (htrace : HasUnitOuterNormalTrace Ω q f) :
    f =ᵐ[volume.restrict Ω] fun _ ↦ (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal := by
  set lam : ℝ := (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hsub_int : IntegrableOn (fun x ↦ lam - f x) Ω volume :=
    (integrableOn_const (C := lam)).sub htrace.2.1
  have hnonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ lam - f x :=
    hf.mono fun x hx ↦ sub_nonneg.mpr hx
  have hint_zero : ∫ x in Ω, (lam - f x) = 0 := by
    rw [integral_sub (integrableOn_const (C := lam)) htrace.2.1,
      setIntegral_const, smul_eq_mul, Measure.real_def,
      htrace.integral_eq_perimeter_toReal hc.isBounded hc.hasFinitePerimeterOn]
    have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hc.volume_pos.ne' hfin.ne
    have hlam_mul : lam * (volume Ω).toReal = (TauCeti.perimeter volume ⊤ Ω).toReal := by
      simp only [lam, ENNReal.toReal_div]
      exact div_mul_cancel₀ _ hvol_pos.ne'
    rw [mul_comm (volume Ω).toReal lam, hlam_mul, sub_self]
  have hae0 : (fun x ↦ lam - f x) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hsub_int).mp hint_zero
  filter_upwards [hae0] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- Existential form of the $1$-calibrability identity: any $1$-calibrable set `Ω` with
`volume Ω < ⊤` admits a calibration field `q` with `‖q‖ ≤ 1` a.e. on `Ω` whose divergence
equals `(TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal` a.e. on `Ω`. -/
theorem IsThetaCalibrable.exists_ae_eq_cheegerRatio_of_one [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E}
    (hc : IsThetaCalibrable 1 Ω) (hfin : volume Ω < ⊤) :
    ∃ (q : E → E) (f : E → ℝ),
      (∀ᵐ x ∂volume.restrict Ω, ‖q x‖ ≤ 1) ∧
      (f =ᵐ[volume.restrict Ω] fun _ ↦ (TauCeti.perimeter volume ⊤ Ω / volume Ω).toReal) ∧
      HasUnitOuterNormalTrace Ω q f := by
  obtain ⟨q, f, hq, hf, htrace⟩ := hc.2.2.2.2
  refine ⟨q, f, hq, hc.ae_eq_cheegerRatio_of_one hfin ?_ htrace, htrace⟩
  filter_upwards [hf] with x ⟨_, hle⟩
  simpa using hle

/-! ### Concrete Positive and Negative Sharpness Witnesses -/

/-- **Positive witness on Euclidean balls**: in any finite-dimensional inner product
space with additive Haar measure, every open ball `Metric.ball c r` (`r > 0`) is $1$-calibrable,
witnessed by the radial vector field `q x = r⁻¹ • (x - c)`. -/
theorem isThetaCalibrable_one_ball [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (c : E) {r : ℝ} (hr : 0 < r) :
    IsThetaCalibrable 1 (Metric.ball c r) := by
  set B : Set E := Metric.ball c r
  have hBp : HasFinitePerimeterOn volume ⊤ B := hasFinitePerimeterOn_ball volume c hr
  have hBm : NullMeasurableSet B volume := by simpa using hBp.nullMeasurableSet_restrict
  have hBb : Bornology.IsBounded B := Metric.isBounded_ball
  let q : E → E := fun x ↦ r⁻¹ • (x - c)
  have hq_cont : ContDiff ℝ 1 q :=
    (contDiff_const.smul (contDiff_id.sub contDiff_const)).of_le le_top
  have hq_fderiv : ∀ x : E, fderiv ℝ q x = r⁻¹ • ContinuousLinearMap.id ℝ E := fun x ↦
    ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹ |>.fderiv
  have hq_trace : ∀ x : E,
      LinearMap.trace ℝ E (fderiv ℝ q x) = (Module.finrank ℝ E : ℝ) / r := by
    intro x
    rw [hq_fderiv x]
    change LinearMap.trace ℝ E (r⁻¹ • (LinearMap.id : E →ₗ[ℝ] E)) = (Module.finrank ℝ E : ℝ) / r
    rw [map_smul, LinearMap.trace_id, smul_eq_mul, div_eq_inv_mul]
  have hq_norm_ball : ∀ x ∈ B, ‖q x‖ ≤ 1 := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left hx.le (inv_nonneg.mpr hr.le)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  have hq_norm_frontier : ∀ x ∈ frontier B, ‖q x‖ = 1 := by
    intro x hx
    have hcl : x ∈ Metric.closedBall c r := Metric.closure_ball_subset_closedBall hx.1
    have hnball : x ∉ Metric.ball c r := by
      have hint := hx.2
      rwa [Metric.isOpen_ball.interior_eq] at hint
    have hnorm : ‖x - c‖ = r :=
      le_antisymm (mem_closedBall_iff_norm.mp hcl) (not_lt.mp (mt mem_ball_iff_norm.mpr hnball))
    simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hnorm,
      inv_mul_cancel₀ hr.ne']
  set μV : Measure (⊤ : Opens E) := TauCeti.variationMeasure volume ⊤ (B.indicator 1)
  have hloc := hBp.hasLocallyFinitePerimeterOn
  have hμV_univ : μV Set.univ = TauCeti.perimeter volume ⊤ B := by
    rw [TauCeti.variationMeasure_univ hloc.locallyIntegrableOn
      (fun _ ↦ hloc.exists_opens_totalVariationOn_ne_top), ← TauCeti.perimeter_def]
  have hμV_fin : IsFiniteMeasure μV := ⟨hμV_univ ▸ hBp.perimeter_lt_top⟩
  have htrace : ∀ᵐ x : (⊤ : Opens E) ∂μV,
      ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ = 1 := by
    have hnonneg : ∀ᵐ x : (⊤ : Opens E) ∂μV,
        0 ≤ 1 - ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ := by
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      have hqn : ‖q (x : E)‖ = 1 :=
        hq_norm_frontier (x : E) (TauCeti.reducedBoundary_subset_frontier hx)
      have hνn : ‖TauCeti.outerNormal volume ⊤ B x‖ = 1 := TauCeti.norm_outerNormal hx
      have hle : ⟪q (x : E), TauCeti.outerNormal volume ⊤ B x⟫_ℝ ≤ 1 := by
        calc ⟪q (x : E), TauCeti.outerNormal volume ⊤ B x⟫_ℝ
            ≤ ‖q (x : E)‖ * ‖TauCeti.outerNormal volume ⊤ B x‖ := real_inner_le_norm _ _
          _ = 1 := by rw [hqn, hνn, mul_one]
      exact sub_nonneg.mpr hle
    obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
      (Ω := (⊤ : Opens E)) hBb.isCompact_closure (subset_univ _)
    obtain ⟨U, hUopen, hKU, hχU⟩ := mem_nhdsSet_iff_exists.mp hχ1
    let ψ : E → E := fun x ↦ (χ : E → ℝ) x • q x
    have hψ_cont : ContDiff ℝ 1 ψ := (χ.contDiff.of_le (by simp)).smul hq_cont
    have hψ_supp : HasCompactSupport ψ := χ.hasCompactSupport.smul_right
    have hGG := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
      hloc.locallyIntegrableOn (fun _ ↦ hloc.exists_opens_totalVariationOn_ne_top) hψ_cont
      hψ_supp (subset_univ _)
    have hL : ∫ x, LinearMap.trace ℝ E (fderiv ℝ ψ x) * B.indicator 1 x =
        ((Module.finrank ℝ E : ℝ) / r) * (volume B).toReal := by
      have hpt : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ ψ x) * B.indicator 1 x) =
          B.indicator (fun _ ↦ (Module.finrank ℝ E : ℝ) / r) := by
        ext x
        by_cases hx : x ∈ B
        · have hev : ψ =ᶠ[𝓝 x] q := by
            filter_upwards [hUopen.mem_nhds (hKU (subset_closure hx))] with y hy
            have hyU : (χ : E → ℝ) y = 1 := hχU hy
            simp [ψ, hyU]
          simp [hx, hev.fderiv_eq, hq_trace x]
        · simp [hx]
      rw [hpt, integral_indicator₀ hBm, setIntegral_const, smul_eq_mul,
        Measure.real_def, mul_comm]
    have hψν_eq : (fun x : (⊤ : Opens E) ↦ ⟪ψ x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ) =ᵐ[μV]
        (fun x : (⊤ : Opens E) ↦ ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ) := by
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      have hxcl : (x : E) ∈ closure B :=
        frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hx)
      have hxU : (χ : E → ℝ) (x : E) = 1 := hχU (hKU hxcl)
      simp [ψ, hxU]
    have hψν_int : Integrable
        (fun x : (⊤ : Opens E) ↦ ⟪ψ x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ) μV := by
      have hi := TauCeti.integrable_inner_polarDensity (μ := volume) (Ω := (⊤ : Opens E))
        (u := B.indicator 1) hψ_cont.continuous hψ_supp (subset_univ _)
      refine hi.neg.congr ?_
      filter_upwards [TauCeti.ae_outerNormal_eq] with x hx
      simp [hx, inner_neg_right]
    have hqν_int : Integrable
        (fun x : (⊤ : Opens E) ↦ ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ) μV :=
      hψν_int.congr hψν_eq
    have hR : ∫ x : (⊤ : Opens E), ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ ∂μV =
        ((Module.finrank ℝ E : ℝ) / r) * (volume B).toReal := by
      rw [← integral_congr_ae hψν_eq, ← hGG, hL]
    have h1_int : ∫ _ : (⊤ : Opens E), (1 : ℝ) ∂μV =
        ((Module.finrank ℝ E : ℝ) / r) * (volume B).toReal := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, hμV_univ,
        TauCeti.perimeter_ball_eq_ofReal_div_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hr.le)]
    have hdiff_int : Integrable
        (fun x : (⊤ : Opens E) ↦ 1 - ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ) μV :=
      (integrable_const (1 : ℝ)).sub hqν_int
    have hdiff_zero : ∫ x : (⊤ : Opens E),
        (1 - ⟪q x, TauCeti.outerNormal volume ⊤ B x⟫_ℝ) ∂μV = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hqν_int, h1_int, hR, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hdiff_int).mp hdiff_zero
    filter_upwards [hae0] with x hx
    exact (sub_eq_zero.mp hx).symm
  have hunit := hasUnitOuterNormalTrace_of_contDiff hq_cont hBp hBb htrace
  have hunit' : HasUnitOuterNormalTrace B q (fun _ ↦ (Module.finrank ℝ E : ℝ) / r) := by
    have hfun : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ q x)) =
        (fun _ ↦ (Module.finrank ℝ E : ℝ) / r) := funext hq_trace
    rwa [hfun] at hunit
  refine ⟨le_rfl, Metric.measure_ball_pos volume c hr, hBb, hBp,
    q, fun _ ↦ (Module.finrank ℝ E : ℝ) / r, ?_, ?_, hunit'⟩
  · exact ae_restrict_of_forall_mem_nullMeasurable hBm hq_norm_ball
  · refine Eventually.of_forall fun _ ↦ ⟨div_nonneg (Nat.cast_nonneg _) hr.le, ?_⟩
    rw [one_mul, TauCeti.perimeter_ball_eq_ofReal_div_mul]
    have hpos : volume B ≠ 0 := (Metric.measure_ball_pos volume c hr).ne'
    have hlt : volume B ≠ ⊤ := (measure_ball_lt_top (μ := (volume : Measure E))).ne
    rw [ENNReal.mul_div_cancel_right hpos hlt,
      ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hr.le)]

/-- Every open ball `Metric.ball c r` (`r > 0`) in a finite-dimensional inner product
space has calibration constant `1`. -/
theorem calibrationConstant_ball [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (c : E) {r : ℝ} (hr : 0 < r) :
    calibrationConstant (Metric.ball c r) = 1 :=
  calibrationConstant_eq_one_of_isThetaCalibrable (isThetaCalibrable_one_ball c hr)

/-- Positive witness on the planar unit disk: `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` is
$1$-calibrable. -/
theorem isThetaCalibrable_one_unitBall_fin2 :
    IsThetaCalibrable 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :=
  isThetaCalibrable_one_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one

/-- The planar unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` has calibration constant
`1`. -/
theorem calibrationConstant_unitBall_fin2 :
    calibrationConstant (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) = 1 :=
  calibrationConstant_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one

/-- Negative sharpness witness: no set is `θ`-calibrable when `θ < 1`. -/
theorem not_isThetaCalibrable_of_lt_one [BorelSpace E] {θ : ℝ} (hθ : θ < 1) (Ω : Set E) :
    ¬ IsThetaCalibrable θ Ω :=
  fun h ↦ not_le_of_gt hθ h.one_le

/-- Negative witness: the empty set is not `θ`-calibrable for any `θ : ℝ`. -/
theorem not_isThetaCalibrable_empty [BorelSpace E] (θ : ℝ) :
    ¬ IsThetaCalibrable θ (∅ : Set E) := by
  intro h
  simpa using h.volume_pos

/-- The calibration constant of the empty set is `⊤`. -/
theorem calibrationConstant_empty [BorelSpace E] :
    calibrationConstant (∅ : Set E) = ⊤ := by
  rw [calibrationConstant_def]
  exact iInf_eq_top.mpr fun θ ↦ iInf_eq_top.mpr fun _ ↦
    iInf_eq_top.mpr fun h ↦ absurd h (not_isThetaCalibrable_empty θ)

/-- Concrete negative witness on the planar unit disk:
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` is not `(1 / 2)`-calibrable. -/
theorem not_isThetaCalibrable_half_unitBall_fin2 :
    ¬ IsThetaCalibrable (1 / 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :=
  not_isThetaCalibrable_of_lt_one (by norm_num) _

end

end

end

end MeasureTheory
