/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.WeightedBesov.Basic
public import Mathlib.Analysis.Distribution.Sobolev

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Scaled Bessel Potentials and Dyadic Multiplier Kernel Bounds

This module develops scaled Bessel potential operators $(1 - c \Delta)^{s/2}$ on Schwartz spaces
and tempered distributions (Stein 1970, Chapter V; Rychkov 2001), constructs the real-valued
Schwartz multiplier kernels associated with test functions, and proves uniform polynomial-weighted
$L^1$ bounds across dyadic Rychkov blocks of sufficiently high vanishing-moment order.

## Main declarations

* `SchwartzMap.besselSymbolScaled`, `SchwartzMap.besselPotentialScaled`,
  `TemperedDistribution.besselPotentialScaled`:
  scaled Bessel symbol $\xi \mapsto (1 + \max(c, 0) (2\pi)^2 \|\xi\|^2)^{s/2}$ and Fourier
  multiplier operators on $\mathcal{S}(E, F)$ and $\mathcal{S}'(E, F)$, with identity-at-zero and
  semigroup composition laws.
* `TemperedDistribution.toRealDistribution`, `MeasureTheory.MemLp.rychkovPolyToTempered`:
  canonical restriction of tempered distributions to real distributions in $\mathcal{D}'(\top,
  \mathbb{R})$ and canonical tempered-distribution embedding of $L^p(P)$ functions.
* `TestFunction.besselRychkovSchwartz`, `TestFunction.besselRychkovKernel`,
  `TestFunction.integral_besselRychkovKernel_mul_exp_eq`,
  `TestFunction.exists_integral_one_add_norm_pow_besselRychkovKernel_rychkovBlock_le`:
  real-valued Bessel--Rychkov multiplier kernels, exact plane-wave eigenvalue cancellation, and
  uniform $(1 + \|x\|^{d+1})$-weighted $L^1$ dyadic kernel decay of order $2^{-sj}$.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate Convolution Distributions ENNReal FourierTransform NNReal Real
  SchwartzMap Topology

/-! ### Scaled Bessel symbols and operators on Schwartz space and tempered distributions -/

namespace SchwartzMap

section BesselSymbol

variable {E : Type*} [NormedAddCommGroup E]

/-- Scaled Bessel potential Fourier symbol
`ξ ↦ (1 + max c 0 * (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2)` on a normed group `E`.
Using `max c 0` ensures global positivity and smoothness for all `c : ℝ` while coinciding with
`(1 + c * (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2)` whenever `0 ≤ c`. -/
def besselSymbolScaled (c s : ℝ) (ξ : E) : ℝ :=
  (1 + max c 0 * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2)

theorem besselSymbolScaled_def (c s : ℝ) :
    besselSymbolScaled (E := E) c s =
      fun ξ ↦ (1 + max c 0 * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) := by rfl

@[simp, grind =]
theorem besselSymbolScaled_apply (c s : ℝ) (ξ : E) :
    besselSymbolScaled c s ξ = (1 + max c 0 * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) := by rfl

/-- For `0 ≤ c`, `besselSymbolScaled c s ξ` simplifies to
`(1 + c * (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2)`. -/
theorem besselSymbolScaled_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s : ℝ) (ξ : E) :
    besselSymbolScaled c s ξ = (1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) := by
  rw [besselSymbolScaled_apply, max_eq_left hc]

/-- At smoothness order `s = 0`, `besselSymbolScaled c 0 ξ` is identically `1`. -/
@[grind =]
theorem besselSymbolScaled_zero_right (c : ℝ) (ξ : E) : besselSymbolScaled c 0 ξ = 1 := by
  simp [besselSymbolScaled_apply]

/-- `besselSymbolScaled c s` is radial (even under negation). -/
@[grind =]
theorem besselSymbolScaled_neg_arg (c s : ℝ) (ξ : E) :
    besselSymbolScaled c s (-ξ) = besselSymbolScaled c s ξ := by
  simp [besselSymbolScaled_apply]

/-- The scaled Bessel symbol is strictly positive everywhere. -/
theorem besselSymbolScaled_pos (c s : ℝ) (ξ : E) : 0 < besselSymbolScaled c s ξ := by
  rw [besselSymbolScaled_apply]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Pointwise exponent addition law for `besselSymbolScaled`. -/
theorem besselSymbolScaled_add (c s₁ s₂ : ℝ) (ξ : E) :
    besselSymbolScaled c (s₁ + s₂) ξ = besselSymbolScaled c s₁ ξ * besselSymbolScaled c s₂ ξ := by
  rw [besselSymbolScaled_apply, besselSymbolScaled_apply, besselSymbolScaled_apply, add_div,
    Real.rpow_add (by positivity)]

section InnerProduct

variable [InnerProductSpace ℝ E]

private theorem besselSymbolScaled_eq_smul_norm (c s : ℝ) :
    besselSymbolScaled (E := E) c s =
      fun ξ ↦ (1 + ‖(Real.sqrt (max c 0) * (2 * Real.pi)) • ξ‖ ^ 2) ^ (s / 2) := by
  funext ξ
  rw [besselSymbolScaled_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  congr 1
  calc 1 + max c 0 * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2
      = 1 + (Real.sqrt (max c 0)) ^ 2 * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
        rw [Real.sq_sqrt (le_max_right c 0)]
    _ = 1 + (Real.sqrt (max c 0) * (2 * Real.pi) * ‖ξ‖) ^ 2 := by ring

/-- `besselSymbolScaled c s` has temperate growth on any real inner product space `E`. -/
@[fun_prop]
theorem hasTemperateGrowth_besselSymbolScaled (c s : ℝ) :
    (besselSymbolScaled (E := E) c s).HasTemperateGrowth := by
  rw [besselSymbolScaled_eq_smul_norm]
  exact Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow _ (s / 2)

@[fun_prop]
private theorem hasTemperateGrowth_ofReal_besselSymbolScaled (c s : ℝ) :
    (fun ξ : E ↦ (besselSymbolScaled c s ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_besselSymbolScaled c s)

end InnerProduct

end BesselSymbol

section BesselOperator

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Scaled Bessel potential operator `J^s_c = (1 - max(c, 0) Δ)^{s/2}` on Schwartz space
`𝓢(E, F)`, defined as the Fourier multiplier with symbol `besselSymbolScaled c s`. -/
def besselPotentialScaled (c s : ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  fourierMultiplierCLM F (fun ξ : E ↦ (besselSymbolScaled c s ξ : ℂ))

theorem besselPotentialScaled_def (c s : ℝ) :
    besselPotentialScaled E F c s =
      fourierMultiplierCLM F (fun ξ : E ↦ (besselSymbolScaled c s ξ : ℂ)) := by rfl

variable [CompleteSpace F]

@[simp]
theorem besselPotentialScaled_zero (c : ℝ) :
    besselPotentialScaled E F c 0 = ContinuousLinearMap.id ℂ 𝓢(E, F) := by
  rw [besselPotentialScaled_def, show (fun ξ : E ↦ (besselSymbolScaled c 0 ξ : ℂ)) = fun _ ↦ 1 by
    funext ξ; simp, fourierMultiplierCLM_const 1, one_smul]

variable {E F}

/-- Semigroup composition law for `SchwartzMap.besselPotentialScaled` applied to a Schwartz
function. -/
@[simp]
theorem besselPotentialScaled_besselPotentialScaled_apply (c s₁ s₂ : ℝ) (u : 𝓢(E, F)) :
    besselPotentialScaled E F c s₁ (besselPotentialScaled E F c s₂ u) =
      besselPotentialScaled E F c (s₁ + s₂) u := by
  rw [besselPotentialScaled_def, besselPotentialScaled_def, besselPotentialScaled_def,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_ofReal_besselSymbolScaled c s₁)
      (hasTemperateGrowth_ofReal_besselSymbolScaled c s₂)]
  congr 2; funext ξ
  rw [Pi.mul_apply, ← Complex.ofReal_mul, ← besselSymbolScaled_add]

/-- Operator-level semigroup law for `SchwartzMap.besselPotentialScaled`. -/
theorem besselPotentialScaled_compL_besselPotentialScaled (c s₁ s₂ : ℝ) :
    besselPotentialScaled E F c s₁ ∘L besselPotentialScaled E F c s₂ =
      besselPotentialScaled E F c (s₁ + s₂) := by
  ext1 u
  exact besselPotentialScaled_besselPotentialScaled_apply c s₁ s₂ u

/-- On the Fourier side, `SchwartzMap.besselPotentialScaled` multiplies `𝓕 u` pointwise by
`besselSymbolScaled c s`. -/
theorem fourier_besselPotentialScaled_apply (c s : ℝ) (u : 𝓢(E, F)) (ξ : E) :
    𝓕 (besselPotentialScaled E F c s u) ξ = (besselSymbolScaled c s ξ : ℂ) • 𝓕 u ξ := by
  rw [besselPotentialScaled_def, fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_besselSymbolScaled c s)]

end BesselOperator

end SchwartzMap

namespace TemperedDistribution

section BesselOperator

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Scaled Bessel potential operator `J^s_c` on tempered distributions `𝓢'(E, F)`, defined as the
distributional Fourier multiplier with symbol `SchwartzMap.besselSymbolScaled c s`. -/
def besselPotentialScaled (c s : ℝ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F (fun ξ : E ↦ (SchwartzMap.besselSymbolScaled c s ξ : ℂ))

theorem besselPotentialScaled_def (c s : ℝ) :
    besselPotentialScaled E F c s =
      fourierMultiplierCLM F (fun ξ : E ↦ (SchwartzMap.besselSymbolScaled c s ξ : ℂ)) := by rfl

@[simp]
theorem besselPotentialScaled_zero (c : ℝ) :
    besselPotentialScaled E F c 0 = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  ext f φ
  simp [besselPotentialScaled_def]

variable {E F}

/-- Semigroup composition law for `TemperedDistribution.besselPotentialScaled`:
`J^{s₁}_c (J^{s₂}_c u) = J^{s₁ + s₂}_c u`. -/
@[simp]
theorem besselPotentialScaled_besselPotentialScaled_apply (c s₁ s₂ : ℝ) (u : 𝓢'(E, F)) :
    besselPotentialScaled E F c s₁ (besselPotentialScaled E F c s₂ u) =
      besselPotentialScaled E F c (s₁ + s₂) u := by
  rw [besselPotentialScaled_def, besselPotentialScaled_def, besselPotentialScaled_def,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (SchwartzMap.hasTemperateGrowth_ofReal_besselSymbolScaled c s₂)
      (SchwartzMap.hasTemperateGrowth_ofReal_besselSymbolScaled c s₁)]
  congr 2; funext ξ
  rw [Pi.mul_apply, mul_comm, ← Complex.ofReal_mul, ← SchwartzMap.besselSymbolScaled_add]

/-- Operator-level semigroup law for `TemperedDistribution.besselPotentialScaled`. -/
theorem besselPotentialScaled_compL_besselPotentialScaled (c s₁ s₂ : ℝ) :
    besselPotentialScaled E F c s₁ ∘L besselPotentialScaled E F c s₂ =
      besselPotentialScaled E F c (s₁ + s₂) := by
  ext1 u
  exact besselPotentialScaled_besselPotentialScaled_apply c s₁ s₂ u

/-- Inversion equivalence `J^{-s}_c u = v ↔ J^s_c v = u` on `𝓢'(E, F)`. -/
theorem besselPotentialScaled_neg_apply_eq_iff (c s : ℝ) (u v : 𝓢'(E, F)) :
    besselPotentialScaled E F c (-s) u = v ↔ besselPotentialScaled E F c s v = u := by
  constructor <;> intro h <;> simp [← h]

/-- Compatibility of `besselPotentialScaled` with the canonical embedding `𝓢(E, F) → 𝓢'(E, F)`. -/
theorem besselPotentialScaled_toTemperedDistributionCLM_eq [CompleteSpace F]
    (c s : ℝ) (u : 𝓢(E, F)) :
    besselPotentialScaled E F c s (u : 𝓢'(E, F)) =
      (SchwartzMap.besselPotentialScaled E F c s u : 𝓢'(E, F)) :=
  fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (SchwartzMap.hasTemperateGrowth_ofReal_besselSymbolScaled c s) u

/-- At scale `c = ((2 * π) ^ 2)⁻¹`, `besselPotentialScaled` coincides with Mathlib's unscaled
`TemperedDistribution.besselPotential`. -/
theorem besselPotentialScaled_two_pi_inv_sq_eq (s : ℝ) :
    besselPotentialScaled E F (((2 * Real.pi) ^ 2)⁻¹) s = besselPotential E F s := by
  rw [besselPotentialScaled_def, besselPotential]
  congr 1; funext ξ
  rw [SchwartzMap.besselSymbolScaled_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), one_mul]

/-- Fourier multiplier characterization of `TemperedDistribution.besselPotentialScaled`. -/
theorem fourier_besselPotentialScaled_eq_smulLeftCLM_fourier_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c s : ℝ) (u : 𝓢'(E, H)) :
    𝓕 (besselPotentialScaled E H c s u) =
      smulLeftCLM H (fun ξ : E ↦ (SchwartzMap.besselSymbolScaled c s ξ : ℂ)) (𝓕 u) := by
  simp [besselPotentialScaled_def, fourierMultiplierCLM]

end BesselOperator

section ToRealDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def testToComplexSchwartz (ψ : 𝓓((⊤ : Opens E), ℝ)) : 𝓢(E, ℂ) :=
  (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM Complex.ofRealCLM

private theorem testToComplexSchwartz_apply (ψ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    testToComplexSchwartz ψ x = (ψ x : ℂ) := by
  simp [testToComplexSchwartz]

private theorem testToComplexSchwartz_add (ψ₁ ψ₂ : 𝓓((⊤ : Opens E), ℝ)) :
    testToComplexSchwartz (ψ₁ + ψ₂) = testToComplexSchwartz ψ₁ + testToComplexSchwartz ψ₂ := by
  ext x; simp [testToComplexSchwartz_apply]

private theorem testToComplexSchwartz_smul (c : ℝ) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    testToComplexSchwartz (c • ψ) = c • testToComplexSchwartz ψ := by
  ext x; simp [testToComplexSchwartz_apply, Complex.real_smul]

private def testToComplexSchwartzCLM : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓢(E, ℂ) :=
  TestFunction.mkCLM ℝ testToComplexSchwartz testToComplexSchwartz_add testToComplexSchwartz_smul
    fun K hK ↦ by
      obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
      set R : ℝ := max 1 R₀
      have hKR : (K : Set E) ⊆ closedBall 0 R :=
        hR₀.trans (closedBall_subset_closedBall (le_max_right 1 R₀))
      let ΦK : 𝓓^{⊤}_{K}(E, ℝ) →ₗ[ℝ] 𝓢(E, ℂ) :=
        { toFun := fun χK ↦ testToComplexSchwartz (TestFunction.ofSupportedIn hK χK)
          map_add' := fun χ₁ χ₂ ↦ by
            change testToComplexSchwartz
              (TestFunction.ofSupportedIn hK χ₁ + TestFunction.ofSupportedIn hK χ₂) = _
            rw [testToComplexSchwartz_add]
          map_smul' := fun c χK ↦ by
            change testToComplexSchwartz (c • TestFunction.ofSupportedIn hK χK) = _
            rw [testToComplexSchwartz_smul, RingHom.id_apply] }
      exact WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) (schwartz_withSeminorms ℝ E ℂ) ΦK
        (.of_real fun ⟨k, n⟩ ↦ ⟨{n}, R ^ k, fun χK ↦ by
          rw [Finset.sup_singleton]
          refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
          have hcoe : (ΦK χK : E → ℂ) = Complex.ofRealLI ∘ (χK : E → ℝ) := by
            ext y; simp [ΦK, testToComplexSchwartz_apply, TestFunction.ofSupportedIn]
          rw [hcoe, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
            χK.contDiff.contDiffAt (by exact_mod_cast le_top)]
          by_cases hxK : x ∈ (K : Set E)
          · exact mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp (hKR hxK)) k)
              (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
              (norm_nonneg _) (by positivity)
          · have hz : iteratedFDeriv ℝ n (χK : E → ℝ) x = 0 :=
              χK.iteratedFDeriv_zero_on_compl hxK
            rw [hz, norm_zero, mul_zero]
            positivity⟩)

/-- Restriction of a complex tempered distribution `T : 𝓢'(E, ℂ)` to a real distribution in
`𝓓'((⊤ : Opens E), ℝ)` by evaluating `T` on real-valued test functions and taking the real part. -/
def toRealDistribution (T : 𝓢'(E, ℂ)) : 𝓓'((⊤ : Opens E), ℝ) :=
  TestFunction.mkCLM ℝ (fun ψ ↦ (T (testToComplexSchwartzCLM ψ)).re)
    (fun ψ₁ ψ₂ ↦ by simp [map_add])
    (fun c ψ ↦ by
      rw [map_smul, show (c • testToComplexSchwartzCLM ψ : 𝓢(E, ℂ)) =
        (c : ℂ) • testToComplexSchwartzCLM ψ by ext x; simp [Complex.real_smul], map_smul]
      simp)
    (fun K hK ↦ Complex.continuous_re.comp
      ((map_continuous T).comp (testToComplexSchwartzCLM.continuous.comp
        (TestFunction.continuous_ofSupportedIn hK))))

/-- Evaluating `toRealDistribution T` on a real test function `ψ` returns the real part of `T`
evaluated on `ψ` viewed in `𝓢(E, ℂ)`. -/
theorem toRealDistribution_apply (T : 𝓢'(E, ℂ)) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    toRealDistribution T ψ =
      (T ((ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM Complex.ofRealCLM)).re := by
  rfl

end ToRealDistribution

end TemperedDistribution

/-! ### Embedding polynomial-weighted $L^p(P)$ functions into tempered distributions -/

namespace MeasureTheory

private lemma one_add_norm_pow_le_two_mul_one_add_norm_sq_rpow (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 + ‖x‖ ^ (d + 1) ≤ 2 * (1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) := by
  rcases le_total ‖x‖ 1 with hx | hx
  · have h1 : ‖x‖ ^ (d + 1) ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have h2 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    linarith
  · have h1 : 1 + ‖x‖ ^ (d + 1) ≤ 2 * ‖x‖ ^ (d + 1) := by
      have : (1 : ℝ) ≤ ‖x‖ ^ (d + 1) := one_le_pow₀ hx
      linarith
    have h2 : ‖x‖ ^ (d + 1) ≤ (1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) := by
      have h3 : (‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) = ‖x‖ ^ (d + 1) := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
          show ((2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / 2) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    linarith

/-- Any `g ∈ L^p(rychkovPolyWeight d)` (`1 ≤ p < ∞`) is a.e. strongly measurable with respect to
Lebesgue measure `volume`. -/
theorem MemLp.aestronglyMeasurable_volume_of_rychkovPolyWeight {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d))) :
    AEStronglyMeasurable g volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnorm := eLpNorm_weightedVolume_eq_mul_rpow
    (measurable_rychkovPolyWeight d).aemeasurable (rychkovPolyWeight_pos d) hp0 hp_top g
  have hg_vol : AEStronglyMeasurable (fun x ↦ rychkovPolyWeight d x ^ (1 / p.toReal) * g x)
      volume := by
    by_contra hnot
    exact hg.eLpNorm_lt_top.ne (hnorm.trans (eLpNorm_of_not_aestronglyMeasurable hnot))
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      rychkovPolyWeight d x ^ (-(1 / p.toReal)) :=
    (continuous_rychkovPolyWeight d).rpow_const fun x ↦ Or.inl (rychkovPolyWeight_pos d x).ne'
  exact (hc.aestronglyMeasurable.mul hg_vol).congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.rpow_add (rychkovPolyWeight_pos d x), neg_add_cancel, Real.rpow_zero,
      one_mul])

private lemma memLp_inv_bracket_mul_of_rychkovPolyWeight {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d))) :
    MemLp (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (2 * p.toReal)))⁻¹ * g x) p volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set r : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * p.toReal)
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ r
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (w x)⁻¹ * g x
  have hnorm := eLpNorm_weightedVolume_eq_mul_rpow
    (measurable_rychkovPolyWeight d).aemeasurable (rychkovPolyWeight_pos d) hp0 hp_top g
  have hc1 : Continuous w :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0)
  have hu_meas : AEStronglyMeasurable u volume :=
    (hc1.inv₀ fun x ↦ (Real.rpow_pos_of_pos (by positivity) r).ne').aestronglyMeasurable.mul
      (hg.aestronglyMeasurable_volume_of_rychkovPolyWeight hp hp_top)
  have hle : eLpNorm u p volume ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal)) *
      eLpNorm (fun x ↦ rychkovPolyWeight d x ^ (1 / p.toReal) * g x) p volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu_meas (Filter.Eventually.of_forall fun x ↦ ?_) p
    change ‖((1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (2 * p.toReal)))⁻¹ * g x‖ ≤
      (2 : ℝ) ^ (1 / p.toReal) * ‖rychkovPolyWeight d x ^ (1 / p.toReal) * g x‖
    have hw_pos : 0 < rychkovPolyWeight d x ^ (1 / p.toReal) :=
      Real.rpow_pos_of_pos (rychkovPolyWeight_pos d x) _
    have h1x_pos : 0 < 1 + ‖x‖ ^ (d + 1) := by positivity
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hw_pos.le,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (g x))
    rw [rychkovPolyWeight_apply, ← Real.rpow_neg (by positivity),
      show -(((d + 1 : ℕ) : ℝ) / (2 * p.toReal)) =
        -(((d + 1 : ℕ) : ℝ) / 2) * (1 / p.toReal) by ring,
      Real.rpow_mul (by positivity), ← Real.mul_rpow two_pos.le (inv_nonneg.mpr h1x_pos.le)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [Real.rpow_neg (by positivity)]
    have hB : 0 < (1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) := by positivity
    have hAB := one_add_norm_pow_le_two_mul_one_add_norm_sq_rpow d x
    rw [inv_le_iff_one_le_mul₀' hB]
    have hmul : (1 + ‖x‖ ^ (d + 1)) * (1 + ‖x‖ ^ (d + 1))⁻¹ ≤
        ((1 + ‖x‖ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)) * (1 + ‖x‖ ^ (d + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1x_pos.le)
    rw [mul_inv_cancel₀ h1x_pos.ne'] at hmul
    linarith
  refine hle.trans_lt ?_
  rw [← hnorm]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top

/-- Any `g ∈ L^p(rychkovPolyWeight d)` with `1 ≤ p < ∞` is integrable against every Schwartz
function on `EuclideanSpace ℝ (Fin d)`. -/
theorem MemLp.integrable_schwartz_mul_of_rychkovPolyWeight {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x ↦ φ x * (g x : ℂ)) volume := by
  have hconj : (1 - p⁻¹)⁻¹.HolderConjugate p :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp).symm
  set r : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * p.toReal)
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ r
  have hw_tg : (fun x : EuclideanSpace ℝ (Fin d) ↦ (w x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ r)
  set φw : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x ↦ (w x : ℂ)) φ
  have hφw_lp : MemLp (fun x ↦ φw x) (1 - p⁻¹)⁻¹ volume := φw.memLp _ volume
  have hu_lp := (memLp_inv_bracket_mul_of_rychkovPolyWeight hp hp_top hg).ofReal (K := ℂ)
  have hprod : Integrable (fun x ↦ φw x • (((w x)⁻¹ * g x : ℝ) : ℂ)) volume :=
    memLp_one_iff_integrable.mp (hφw_lp.smul hu_lp)
  refine hprod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [φw, SchwartzMap.smulLeftCLM_apply_apply hw_tg, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have hw0 : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [w]; positivity)
  calc (w x : ℂ) * φ x * ((w x : ℂ)⁻¹ * (g x : ℂ))
      = ((w x : ℂ) * (w x : ℂ)⁻¹) * (φ x * (g x : ℂ)) := by ring
    _ = φ x * (g x : ℂ) := by rw [mul_inv_cancel₀ hw0, one_mul]

/-- Canonical tempered distribution in `𝓢'(EuclideanSpace ℝ (Fin d), ℂ)` induced by a real
polynomial-weighted function `g ∈ L^p(rychkovPolyWeight d)` (`1 ≤ p < ∞`), pairing with every
Schwartz function `φ` via `∫ x, φ x * (g x : ℂ)`. -/
def MemLp.rychkovPolyToTempered {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d))) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let r : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * p.toReal)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ r
  have hu := memLp_inv_bracket_mul_of_rychkovPolyWeight hp hp_top hg
  TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (w x : ℂ))
    ((Complex.ofRealCLM.compLp (hu.toLp _) : Lp ℂ p volume) :
      𝓢'(EuclideanSpace ℝ (Fin d), ℂ))

/-- Explicit integral formula for `MemLp.rychkovPolyToTempered` on Schwartz functions. -/
theorem MemLp.rychkovPolyToTempered_apply {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hg.rychkovPolyToTempered hp hp_top φ = ∫ x, φ x * (g x : ℂ) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  set r : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * p.toReal)
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ r
  have hw_tg : (fun x : EuclideanSpace ℝ (Fin d) ↦ (w x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ r)
  unfold MemLp.rychkovPolyToTempered
  rw [TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_inv_bracket_mul_of_rychkovPolyWeight hp hp_top hg).coeFn_toLp] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply hw_tg, hx]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hw0 : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [w]; positivity)
  calc (w x : ℂ) * φ x * ((w x : ℂ)⁻¹ * (g x : ℂ))
      = ((w x : ℂ) * (w x : ℂ)⁻¹) * (φ x * (g x : ℂ)) := by ring
    _ = φ x * (g x : ℂ) := by rw [mul_inv_cancel₀ hw0, one_mul]

end MeasureTheory

/-! ### Bessel--Rychkov multiplier kernels, plane-wave cancellation, and dyadic $L^1$ bounds -/

namespace TestFunction

section BesselRychkovKernel

variable {d : ℕ}

/-- Complex Schwartz function `J^{-s}_c ψ` associated with a real test function `ψ` on
`EuclideanSpace ℝ (Fin d)`. -/
def besselRychkovSchwartz (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.besselPotentialScaled (EuclideanSpace ℝ (Fin d)) ℂ c (-s)
    ((ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM Complex.ofRealCLM)

/-- Real-valued Bessel--Rychkov multiplier kernel `x ↦ (J^{-s}_c ψ x).re` on
`EuclideanSpace ℝ (Fin d)`. Because `ψ` is real-valued and the Bessel symbol is real and radial,
the imaginary part of `besselRychkovSchwartz c s ψ` vanishes identically. -/
def besselRychkovKernel (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (besselRychkovSchwartz c s ψ x).re

theorem besselRychkovKernel_def (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    besselRychkovKernel c s ψ = fun x ↦ (besselRychkovSchwartz c s ψ x).re := by rfl

@[simp, grind =]
theorem besselRychkovKernel_apply (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    besselRychkovKernel c s ψ x = (besselRychkovSchwartz c s ψ x).re := by rfl

private theorem star_fourier_ofReal_testFunction
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    conj (𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (ψ y : ℂ)) ξ) =
      𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (ψ y : ℂ)) (-ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, inner_neg_right, mul_neg, map_mul, map_neg, map_ofNat,
    ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2; ring

/-- `besselRychkovSchwartz c s ψ` is real-valued everywhere, so casting `besselRychkovKernel c s ψ`
to `ℂ` recovers `besselRychkovSchwartz c s ψ` without loss of imaginary part. -/
theorem ofReal_besselRychkovKernel_eq (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (besselRychkovKernel c s ψ x : ℂ) = besselRychkovSchwartz c s ψ x := by
  set z := besselRychkovSchwartz c s ψ x
  suffices hconj : conj z = z by
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm
  let ψC : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM Complex.ofRealCLM
  have hψC : (ψC : EuclideanSpace ℝ (Fin d) → ℂ) = fun y ↦ (ψ y : ℂ) := by ext y; simp [ψC]
  set σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (SchwartzMap.besselSymbolScaled c (-s) ξ : ℂ)) (𝓕 ψC)
  have hz : z = 𝓕⁻ (σ : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    change SchwartzMap.besselPotentialScaled _ ℂ c (-s) ψC x = _
    rw [SchwartzMap.besselPotentialScaled_def, SchwartzMap.fourierMultiplierCLM_apply,
      SchwartzMap.fourierInv_coe]
  have hσ_conj (ξ : EuclideanSpace ℝ (Fin d)) : conj (σ ξ) = σ (-ξ) := by
    simp only [σ, SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.hasTemperateGrowth_ofReal_besselSymbolScaled c (-s)), smul_eq_mul,
      SchwartzMap.fourier_coe, hψC]
    rw [map_mul, Complex.conj_ofReal, star_fourier_ofReal_testFunction,
      SchwartzMap.besselSymbolScaled_neg_arg]
  rw [hz, Real.fourierInv_eq', ← integral_conj,
    ← integral_neg_eq_self (fun v ↦ Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • σ v)
      volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, hσ_conj v, inner_neg_left, mul_neg,
    Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul]

/-- Explicit inverse Fourier transform representation of `besselRychkovKernel c s ψ` for `0 ≤ c`. -/
theorem ofReal_besselRychkovKernel_eq_fourierInv {c : ℝ} (hc : 0 ≤ c) (s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (besselRychkovKernel c s ψ x : ℂ) =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (ψ y : ℂ)) ξ) x := by
  rw [ofReal_besselRychkovKernel_eq, besselRychkovSchwartz,
    SchwartzMap.besselPotentialScaled_def, SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.fourierInv_coe]
  refine congrFun (congrArg 𝓕⁻ ?_) x
  funext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (SchwartzMap.hasTemperateGrowth_ofReal_besselSymbolScaled c (-s)), smul_eq_mul,
    SchwartzMap.besselSymbolScaled_of_nonneg hc, neg_div, SchwartzMap.fourier_coe]
  rfl

/-- Explicit Fourier transform of `besselRychkovKernel c s ψ` for `0 ≤ c`. -/
theorem fourier_ofReal_besselRychkovKernel_eq {c : ℝ} (hc : 0 ≤ c) (s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (besselRychkovKernel c s ψ x : ℂ)) ξ =
      (((1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (ψ y : ℂ)) ξ := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (besselRychkovKernel c s ψ x : ℂ)) =
      (besselRychkovSchwartz c s ψ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    funext (ofReal_besselRychkovKernel_eq c s ψ)
  rw [hfun, ← SchwartzMap.fourier_coe, besselRychkovSchwartz,
    SchwartzMap.fourier_besselPotentialScaled_apply, smul_eq_mul,
    SchwartzMap.besselSymbolScaled_of_nonneg hc, neg_div, SchwartzMap.fourier_coe]
  rfl

/-- At smoothness order `s = 0`, `besselRychkovKernel c 0 ψ` coincides with `ψ`. -/
theorem besselRychkovKernel_zero_s (c : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    besselRychkovKernel c 0 ψ x = ψ x := by
  simp [besselRychkovKernel, besselRychkovSchwartz]

/-- `besselRychkovKernel c s ψ` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_besselRychkovKernel (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Continuous (besselRychkovKernel c s ψ) :=
  Complex.continuous_re.comp (besselRychkovSchwartz c s ψ).continuous

/-- `besselRychkovKernel c s ψ` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_besselRychkovKernel (c s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Integrable (besselRychkovKernel c s ψ) volume :=
  (besselRychkovSchwartz c s ψ).integrable.re

/-- `(1 + ‖x‖ ^ k) * |besselRychkovKernel c s ψ x|` is integrable for every `k : ℕ`. -/
theorem integrable_one_add_norm_pow_besselRychkovKernel (c s : ℝ) (k : ℕ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ k) * |besselRychkovKernel c s ψ x|) volume := by
  have h1 : Integrable (fun x ↦ ‖besselRychkovSchwartz c s ψ x‖) volume :=
    (besselRychkovSchwartz c s ψ).integrable.norm
  have h2 : Integrable (fun x ↦ ‖x‖ ^ k * ‖besselRychkovSchwartz c s ψ x‖) volume := by
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.integrable_pow_mul_norm_iteratedFDeriv (besselRychkovSchwartz c s ψ) k 0
  refine (h1.add h2).mono'
    ((continuous_const.add (continuous_norm.pow k)).mul
      (continuous_besselRychkovKernel c s ψ).abs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hnorm : |besselRychkovKernel c s ψ x| = ‖besselRychkovSchwartz c s ψ x‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_besselRychkovKernel_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul, hnorm]

/-- **Plane-wave eigenvalue cancellation for `besselRychkovKernel`.** Convolving
`besselRychkovKernel c s ψ` (`0 ≤ c`) against the plane wave
`y ↦ (1 + c * ‖β‖ ^ 2) ^ (s / 2) * exp(i ⟪β, y⟫)` reproduces the convolution of `ψ` against
`y ↦ exp(i ⟪β, y⟫)`. -/
theorem integral_besselRychkovKernel_mul_exp_eq {c : ℝ} (hc : 0 ≤ c) (s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (β x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (besselRychkovKernel c s ψ (x - y) : ℂ) *
        (((1 + c * ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (inner ℝ β y : ℂ)) =
      ∫ y, (ψ (x - y) : ℂ) * Complex.exp (Complex.I * (inner ℝ β y : ℂ)) := by
  have hshift (f : EuclideanSpace ℝ (Fin d) → ℂ) :
      ∫ y, f (x - y) * Complex.exp (Complex.I * (inner ℝ β y : ℂ)) =
        Complex.exp (Complex.I * (inner ℝ β x : ℂ)) *
          𝓕 f ((2 * Real.pi)⁻¹ • β) := by
    rw [← integral_sub_left_eq_self
      (fun y ↦ f (x - y) * Complex.exp (Complex.I * (inner ℝ β y : ℂ))) volume x]
    simp only [sub_sub_cancel]
    have hexp (z : EuclideanSpace ℝ (Fin d)) :
        f z * Complex.exp (Complex.I * (inner ℝ β (x - z) : ℂ)) =
          Complex.exp (Complex.I * (inner ℝ β x : ℂ)) *
            (Complex.exp (-(↑(inner ℝ z β) * Complex.I)) • f z) := by
      rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg, real_inner_comm z β, smul_eq_mul]
      ring_nf
    simp_rw [hexp]
    rw [integral_const_mul, TauCeti.integral_exp_smul_eq_fourier]
  have hreord :
      (fun y ↦ (besselRychkovKernel c s ψ (x - y) : ℂ) *
        (((1 + c * ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (inner ℝ β y : ℂ))) =
      fun y ↦ (((1 + c * ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((besselRychkovKernel c s ψ (x - y) : ℂ) *
          Complex.exp (Complex.I * (inner ℝ β y : ℂ))) := by
    ext y; ring
  rw [hreord, integral_const_mul, hshift (fun z ↦ (besselRychkovKernel c s ψ z : ℂ)),
    hshift (fun z ↦ (ψ z : ℂ)), fourier_ofReal_besselRychkovKernel_eq hc s ψ]
  have hnorm : (2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • β‖ ^ 2 = ‖β‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    field_simp [Real.two_pi_pos.ne']
  rw [mul_assoc c, hnorm]
  have hcancel : (((1 + c * ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (((1 + c * ‖β‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  calc (((1 + c * ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (inner ℝ β x : ℂ)) *
          ((((1 + c * ‖β‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
            𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (ψ z : ℂ)) ((2 * Real.pi)⁻¹ • β)))
      = ((((1 + c * ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (((1 + c * ‖β‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (inner ℝ β x : ℂ)) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (ψ z : ℂ)) ((2 * Real.pi)⁻¹ • β)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- The scaled Bessel--Rychkov kernel preserves total mass for `0 ≤ c`:
`∫ x, besselRychkovKernel c s ψ x = ∫ x, ψ x`. -/
theorem integral_besselRychkovKernel_eq {c : ℝ} (hc : 0 ≤ c) (s : ℝ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∫ x, besselRychkovKernel c s ψ x = ∫ x, ψ x := by
  have h := congrArg Complex.re (integral_besselRychkovKernel_mul_exp_eq hc s ψ 0 0)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, Real.one_rpow, Complex.ofReal_one, mul_one, inner_zero_left, Complex.ofReal_zero,
    Complex.exp_zero, zero_sub] at h
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re,
    integral_neg_eq_self, integral_neg_eq_self] at h
  exact h

end BesselRychkovKernel

/-! ### Uniform polynomial-weighted $L^1$ bound for dyadic Bessel--Rychkov blocks -/

section DyadicKernelBound

variable {d : ℕ}

private theorem prod_inner_eq_sum_monomial {m : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∏ k : Fin m, inner ℝ v (w k) =
      ∑ α : Fin m → Fin d,
        (∏ k : Fin m, w k (α k)) *
          monomial (fun i ↦ (Finset.univ.filter fun k : Fin m ↦ α k = i).card) v := by
  have hinner (k : Fin m) : inner ℝ v (w k) = ∑ i : Fin d, w k i * v i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ rfl
  simp_rw [hinner]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [monomial_def, ← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin d)))
    (g := α) (f := fun k ↦ v (α k)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc ∏ k ∈ Finset.univ.filter (fun k ↦ α k = i), v (α k)
      = ∏ _k ∈ Finset.univ.filter (fun k ↦ α k = i), v i :=
        Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    _ = (v i) ^ (Finset.univ.filter (fun k ↦ α k = i)).card := Finset.prod_const _

private theorem iteratedFDeriv_fourier_zero_of_hasVanishingMoments {L : ℕ}
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ : HasVanishingMoments L φ)
    {m : ℕ} (hm : m ≤ L) :
    iteratedFDeriv ℝ m (𝓕 fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) 0 = 0 := by
  set φC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ x : ℂ)
  have hφC_cont : Continuous φC := Complex.continuous_ofReal.comp φ.continuous
  have hφC_cs : HasCompactSupport φC := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hint_pow (n : ℕ) : Integrable (fun v ↦ ‖v‖ ^ n * ‖φC v‖) volume :=
    ((continuous_norm.pow n).mul hφC_cont.norm).integrable_of_hasCompactSupport hφC_cs.norm.mul_left
  have hF := congrFun (Real.iteratedFDeriv_fourier (N := (m : ℕ∞))
    (fun n _ ↦ hint_pow n) hφC_cont.aestronglyMeasurable (n := m) le_rfl) 0
  rw [hF]
  ext w
  rw [zero_apply, Real.fourier_continuousMultilinearMap_apply
    (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hint_pow m)
      hφC_cont.aestronglyMeasurable), Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    VectorFourier.fourierPowSMulRight_apply]
  have heq : (fun v ↦ (-(2 * ↑Real.pi * Complex.I)) ^ m •
        (∏ i : Fin m, (innerSL ℝ v) (w i)) • φC v) =
      fun v ↦ (-(2 * ↑Real.pi * Complex.I)) ^ m *
        ((((∏ k : Fin m, inner ℝ v (w k)) * φ v : ℝ) : ℂ)) := by
    ext v; simp [φC, smul_eq_mul, mul_assoc]
  rw [heq, integral_const_mul, integral_complex_ofReal]
  suffices h0 : ∫ v, (∏ k : Fin m, inner ℝ v (w k)) * φ v = 0 by simp [h0]
  simp_rw [prod_inner_eq_sum_monomial, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun α _ ↦
    (((continuous_monomial (fun i ↦ (Finset.univ.filter fun k : Fin m ↦ α k = i).card)).mul
      φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).const_mul (∏ k : Fin m, w k (α k))]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hcard := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin d))) (g := α)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hcard
  rw [integral_const_mul, hasVanishingMoments_iff.mp hφ _ (by omega), mul_zero]

private theorem norm_iteratedFDeriv_le_pow_of_zero {L : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h0 : ∀ m ≤ L, iteratedFDeriv ℝ m f 0 = 0) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖iteratedFDeriv ℝ (L + 1) f z‖ ≤ B) {j : ℕ} (hj : j ≤ L + 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j f z‖ ≤ B * ‖z‖ ^ (L + 1 - j) := by
  suffices hind : ∀ n ≤ L + 1, ∀ w : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ (L + 1 - n) f w‖ ≤ B * ‖w‖ ^ n by
    have h := hind (L + 1 - j) (Nat.sub_le _ _) z
    rwa [show L + 1 - (L + 1 - j) = j by omega] at h
  intro n hn
  induction n with
  | zero =>
    intro w; simpa using hB w
  | succ n ih =>
    intro w
    have hnL : n ≤ L := Nat.lt_succ_iff.mp hn
    set k := L - n
    have hk_eq : L + 1 - (n + 1) = k := by omega
    have hk_succ : L + 1 - n = 1 + k := by omega
    rw [hk_eq]
    set G := iteratedFDeriv ℝ k f
    have hG0 : G 0 = 0 := h0 k (Nat.sub_le L n)
    have hG_diff : Differentiable ℝ G :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast (WithTop.coe_lt_top k : (k : ℕ∞) < ⊤))
    have hbound : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖w‖,
        ‖fderiv ℝ G u‖ ≤ B * ‖w‖ ^ n := fun u hu ↦ by
      rw [← norm_iteratedFDeriv_one, TauCeti.norm_iteratedFDeriv_iteratedFDeriv, ← hk_succ]
      exact (ih (Nat.le_of_succ_le hn) u).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg u) (mem_closedBall_zero_iff.mp hu) n) hB0)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hG_diff.differentiableAt) hbound (convex_closedBall 0 ‖w‖)
      (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact norm_nonneg w))
      (mem_closedBall_zero_iff.mpr le_rfl)
    rw [hG0, sub_zero, sub_zero] at hmvt
    rw [pow_succ, ← mul_assoc]
    exact hmvt

private theorem exists_norm_iteratedFDeriv_delta_bessel_le {c' : ℝ} (hc' : 0 < c') (r : ℝ)
    (i : ℕ) :
    ∃ C ≥ 0, ∀ {δ : ℝ}, 0 < δ → ∀ η : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ i (fun η : EuclideanSpace ℝ (Fin d) ↦ (δ ^ 2 + c' * ‖η‖ ^ 2) ^ r) η‖ ≤
        C * (δ ^ 2 + ‖η‖ ^ 2) ^ (r - (i : ℝ) / 2) := by
  have hsc_ne : Real.sqrt c' ≠ 0 := (Real.sqrt_pos.mpr hc').ne'
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le
    (E := EuclideanSpace ℝ (Fin d)) hsc_ne r i
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  refine ⟨C, hC, fun {δ} hδ η ↦ ?_⟩
  set f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦ (1 + ‖Real.sqrt c' • ζ‖ ^ 2) ^ r
  have hf₀ : ContDiff ℝ i f₀ := by
    have : f₀ = fun ζ ↦ (1 + c' * ‖ζ‖ ^ 2) ^ r := by
      ext ζ; simp [f₀, norm_smul, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hc'.le]
    rw [this]
    exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).rpow_const_of_ne
      fun _ ↦ by positivity
  set Lδ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    δ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hLδ_norm : ‖Lδ‖ ≤ δ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    simp [Lδ, norm_smul, abs_of_pos hδ]
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (δ ^ 2 + c' * ‖z‖ ^ 2) ^ r) =
      fun z ↦ δ ^ (2 * r) * f₀ (Lδ z) := by
    ext z
    dsimp only [f₀, Lδ]
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hc'), abs_of_pos (inv_pos.mpr hδ),
      mul_pow, Real.sq_sqrt hc'.le]
    have hfactor : δ ^ 2 + c' * ‖z‖ ^ 2 = δ ^ 2 * (1 + c' * ((δ⁻¹) ^ 2 * ‖z‖ ^ 2)) := by
      field_simp [hδ.ne']
    rw [hfactor, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast δ 2,
      ← Real.rpow_mul hδ.le]
    push_cast; rfl
  have hsmul : (fun z ↦ δ ^ (2 * r) * f₀ (Lδ z)) =
      ((δ ^ (2 * r)) • ContinuousLinearMap.id ℝ ℝ) ∘ (f₀ ∘ Lδ) := rfl
  rw [hfun, hsmul]
  have hcomp_left := ((δ ^ (2 * r)) • ContinuousLinearMap.id ℝ ℝ).norm_iteratedFDeriv_comp_left
    (hf₀.comp Lδ.contDiff).contDiffAt le_rfl (x := η)
  have hclm_norm : ‖(δ ^ (2 * r)) • ContinuousLinearMap.id ℝ ℝ‖ ≤ δ ^ (2 * r) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t ↦ ?_
    simp [abs_of_pos (Real.rpow_pos_of_pos hδ _)]
  rw [Lδ.iteratedFDeriv_comp_right hf₀ η le_rfl] at hcomp_left
  calc ‖iteratedFDeriv ℝ i
          (((δ ^ (2 * r)) • ContinuousLinearMap.id ℝ ℝ) ∘ (f₀ ∘ Lδ)) η‖
      ≤ δ ^ (2 * r) * ‖(iteratedFDeriv ℝ i f₀ (Lδ η)).compContinuousLinearMap fun _ ↦ Lδ‖ :=
        hcomp_left.trans (mul_le_mul_of_nonneg_right hclm_norm (norm_nonneg _))
    _ ≤ δ ^ (2 * r) * (‖iteratedFDeriv ℝ i f₀ (Lδ η)‖ * ∏ _ : Fin i, ‖Lδ‖) :=
        mul_le_mul_of_nonneg_left
          (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)
    _ ≤ δ ^ (2 * r) * ((C * (1 + ‖Lδ η‖ ^ 2) ^ (r - (i : ℝ) / 2)) * (δ⁻¹) ^ i) := by
        gcongr
        · exact (hC₀ (Lδ η)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hLδ_norm i
    _ = C * (δ ^ 2 + ‖η‖ ^ 2) ^ (r - (i : ℝ) / 2) := by
        dsimp only [Lδ]
        simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), mul_pow]
        have h1 : 1 + (δ⁻¹) ^ 2 * ‖η‖ ^ 2 = (δ ^ 2)⁻¹ * (δ ^ 2 + ‖η‖ ^ 2) := by
          field_simp [hδ.ne']
        have h2 : δ ^ (2 * r) * (δ⁻¹) ^ i * ((δ ^ 2)⁻¹) ^ (r - (i : ℝ) / 2) = 1 := by
          rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast δ 2,
            ← Real.rpow_mul hδ.le, ← Real.rpow_natCast δ i, ← Real.rpow_neg hδ.le,
            ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
          ring_nf; exact Real.rpow_zero δ
        rw [h1, Real.mul_rpow (by positivity) (by positivity)]
        calc δ ^ (2 * r) * (C * (((δ ^ 2)⁻¹) ^ (r - (i : ℝ) / 2) *
              (δ ^ 2 + ‖η‖ ^ 2) ^ (r - (i : ℝ) / 2)) * (δ⁻¹) ^ i)
            = C * (δ ^ (2 * r) * (δ⁻¹) ^ i * ((δ ^ 2)⁻¹) ^ (r - (i : ℝ) / 2)) *
                (δ ^ 2 + ‖η‖ ^ 2) ^ (r - (i : ℝ) / 2) := by ring
          _ = C * (δ ^ 2 + ‖η‖ ^ 2) ^ (r - (i : ℝ) / 2) := by rw [h2, mul_one]

private lemma one_add_pow_le_pow_one_add {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    1 + a ^ (n + 1) ≤ (1 + a) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 1 + a ^ (n + 2) ≤ (1 + a) * (1 + a ^ (n + 1)) := by
      have : (1 + a) * (1 + a ^ (n + 1)) - (1 + a ^ (n + 2)) = a + a ^ (n + 1) := by
        rw [pow_succ a (n + 1)]; ring
      linarith [pow_nonneg ha (n + 1)]
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq
      (pow_succ' (1 + a) (n + 1)).symm)

private lemma integral_one_add_norm_pow_fourierInv_schwartz_le
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σ : _ → ℂ) y‖ ≤
      (2 : ℝ) ^ (2 * d + 2) *
        (∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖y‖) ^ (-((d + 1 : ℕ) : ℝ))) *
        ((∫ η, ‖σ η‖) + ∫ η, ‖iteratedFDeriv ℝ (2 * d + 2) (σ : _ → ℂ) η‖) := by
  set N := 2 * d + 2
  set A := (∫ η, ‖σ η‖) + ∫ η, ‖iteratedFDeriv ℝ N (σ : _ → ℂ) η‖
  have hint_iter : ∀ n ≤ N, Integrable (iteratedFDeriv ℝ n (σ : _ → ℂ)) volume := fun n _ ↦
    (SchwartzMap.integrable_norm_iteratedFDeriv σ n).mono'
      ((σ.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hpt_decay (y : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖y‖) ^ N * ‖𝓕⁻ (σ : _ → ℂ) y‖ ≤ (2 : ℝ) ^ N * A := by
    rw [Real.fourierInv_eq_fourier_neg]
    rcases le_total ‖y‖ 1 with hy | hy
    · have h1 : (1 + ‖y‖) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      have h2 : ‖𝓕 (σ : _ → ℂ) (-y)‖ ≤ A :=
        (Real.norm_fourier_le_integral_norm _ (-y)).trans
          (le_add_of_nonneg_right (integral_nonneg fun _ ↦ norm_nonneg _))
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · have h1 : (1 + ‖y‖) ^ N ≤ (2 : ℝ) ^ N * (2 * Real.pi * ‖-y‖) ^ N := by
        rw [norm_neg, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.two_le_pi]) N
      have h2 := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := N)
        (fun n _ ↦ (σ.smooth (n + 1)).differentiable_iteratedFDeriv
          (by norm_cast; exact lt_add_one n)) hint_iter (-y)
      calc (1 + ‖y‖) ^ N * ‖𝓕 (σ : _ → ℂ) (-y)‖
          ≤ (2 : ℝ) ^ N * ((2 * Real.pi * ‖-y‖) ^ N * ‖𝓕 (σ : _ → ℂ) (-y)‖) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ (2 : ℝ) ^ N * ∫ η, ‖iteratedFDeriv ℝ N (σ : _ → ℂ) η‖ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (2 : ℝ) ^ N * A :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (integral_nonneg fun _ ↦ norm_nonneg _)) (by positivity)
  have hpt (y : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σ : _ → ℂ) y‖ ≤
        ((2 : ℝ) ^ N * A) * (1 + ‖y‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ (d + 1)), mul_assoc, mul_comm _ ((1 + ‖y‖) ^ _),
      ← mul_assoc, mul_comm (1 + ‖y‖ ^ (d + 1))]
    have hpow : (1 + ‖y‖) ^ (d + 1) * (1 + ‖y‖ ^ (d + 1)) ≤ (1 + ‖y‖) ^ N := by
      rw [show N = (d + 1) + (d + 1) by omega, pow_add (1 + ‖y‖) (d + 1) (d + 1)]
      exact mul_le_mul_of_nonneg_left (one_add_pow_le_pow_one_add (norm_nonneg y) d)
        (by positivity)
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hpt_decay y)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  have hint_w : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖y‖) ^ (-((d + 1 : ℕ) : ℝ))) volume := integrable_one_add_norm hdim
  have hcont_finv : Continuous fun y ↦ ‖𝓕⁻ (σ : _ → ℂ) y‖ := by
    have hcoe : (fun y ↦ ‖𝓕⁻ (σ : _ → ℂ) y‖) = fun y ↦ ‖(𝓕⁻ σ) y‖ := by
      ext y; rw [SchwartzMap.fourierInv_coe]
    rw [hcoe]; exact (𝓕⁻ σ).continuous.norm
  have hint_lhs : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σ : _ → ℂ) y‖) volume :=
    (hint_w.const_mul ((2 : ℝ) ^ N * A)).mono'
      ((continuous_const.add (continuous_norm.pow (d + 1))).mul hcont_finv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt y)
  calc ∫ y, (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σ : _ → ℂ) y‖
      ≤ ∫ y, ((2 : ℝ) ^ N * A) * (1 + ‖y‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
        integral_mono hint_lhs (hint_w.const_mul _) hpt
    _ = (2 : ℝ) ^ N * (∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖y‖) ^ (-((d + 1 : ℕ) : ℝ))) * A := by
        rw [integral_const_mul]; ring

/-- **Uniform polynomial-weighted $L^1$ bound for dyadic Bessel--Rychkov kernels.**
For `0 < c`, `s ≤ 1`, and any Rychkov admissible kernel `φ₀` of vanishing-moment order
`L ≥ 2 * d + 2` (in particular `L = 2 * d + 5`), there exists `M > 0` such that
`∫ x, (1 + ‖x‖ ^ (d + 1)) * |besselRychkovKernel c s (rychkovBlock φ₀ j) x| ≤ M * 2 ^ (-s * j)`
for all `j : ℕ`. -/
theorem exists_integral_one_add_norm_pow_besselRychkovKernel_rychkovBlock_le
    {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) {L : ℕ}
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ₀ : IsRychkovKernel L φ₀)
    (hL : 2 * d + 2 ≤ L) :
    ∃ M > 0, ∀ j : ℕ,
      ∫ x : EuclideanSpace ℝ (Fin d),
        (1 + ‖x‖ ^ (d + 1)) * |besselRychkovKernel c s (rychkovBlock φ₀ j) x| ≤
          M * (2 : ℝ) ^ (-s * (j : ℝ)) := by
  set φ := rychkovDiff φ₀
  have hφ_vm : HasVanishingMoments L φ := (isRychkovKernel_iff.mp hφ₀).2
  let φS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM Complex.ofRealCLM
  have hφS_coe : (φS : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ (φ x : ℂ) := by
    ext x; simp [φS]
  set Fφ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 φS
  have hFφ_coe : (Fφ : EuclideanSpace ℝ (Fin d) → ℂ) =
      𝓕 fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ) := by
    rw [SchwartzMap.fourier_coe, hφS_coe]
  set B_tay : ℝ := SchwartzMap.seminorm ℂ 0 (L + 1) Fφ
  have hB_tay_nn : 0 ≤ B_tay := apply_nonneg _ Fφ
  have hFφ_tay {n : ℕ} (hn : n ≤ L + 1) (η : EuclideanSpace ℝ (Fin d)) :
      ‖iteratedFDeriv ℝ n (Fφ : _ → ℂ) η‖ ≤ B_tay * ‖η‖ ^ (L + 1 - n) :=
    norm_iteratedFDeriv_le_pow_of_zero (Fφ.smooth ⊤)
      (fun m hm ↦ by
        rw [hFφ_coe]
        exact iteratedFDeriv_fourier_zero_of_hasVanishingMoments hφ_vm hm)
      hB_tay_nn (fun z ↦ Fφ.norm_iteratedFDeriv_le_seminorm ℂ (L + 1) z) hn η
  set c' : ℝ := c * (2 * Real.pi) ^ 2
  have hc' : 0 < c' := by positivity
  set N : ℕ := 2 * d + 2
  choose C_g hCg_nn hCg using fun i : ℕ ↦
    exists_norm_iteratedFDeriv_delta_bessel_le (d := d) hc' (-s / 2) i
  set m₀ : ℕ := Nat.ceil (max 0 (-s))
  set K_far : ℕ := m₀ + (d + 1)
  set S_sch : ℕ → ℝ := fun n ↦
    (2 : ℝ) ^ K_far * (Finset.Iic (K_far, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) Fφ
  have hS_nn (n : ℕ) : 0 ≤ S_sch n := by positivity
  have hFφ_far (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖η‖) ^ K_far * ‖iteratedFDeriv ℝ n (Fφ : _ → ℂ) η‖ ≤ S_sch n :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (K_far, n)) le_rfl le_rfl Fφ η
  set termConst : ℕ → ℕ → ℝ := fun k i ↦
    (k.choose i : ℝ) * C_g i *
      max ((2 : ℝ) ^ (d + 1) * max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) * B_tay) (S_sch (k - i))
  set A_bound : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), termConst k i
  have hA_nn (k : ℕ) : 0 ≤ A_bound k := Finset.sum_nonneg fun i _ ↦ by
    have := hCg_nn i; have := hS_nn (k - i); positivity
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  have hint_w : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) volume := integrable_one_add_norm hdim
  set I_w : ℝ := ∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))
  have hIw_nn : 0 ≤ I_w := integral_nonneg fun _ ↦ by positivity
  -- Uniform bound on `∫ ‖iteratedFDeriv ℝ k σ_δ‖` for any `k ≤ N` and `δ ∈ (0, 1]`
  have hσ_deriv_int {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} (hkN : k ≤ N) :
      let gδ : EuclideanSpace ℝ (Fin d) → ℝ := fun η ↦ (δ ^ 2 + c' * ‖η‖ ^ 2) ^ (-s / 2)
      have hgδ_tg : (fun η ↦ (gδ η : ℂ)).HasTemperateGrowth := by
        have hfun : (fun η : EuclideanSpace ℝ (Fin d) ↦ (gδ η : ℂ)) =
            fun η ↦ ((δ ^ (-s) : ℝ) : ℂ) *
              (((1 + ‖(Real.sqrt c' * δ⁻¹) • η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
          ext η; dsimp only [gδ]; rw [← Complex.ofReal_mul]
          congr 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow,
            Real.sq_sqrt hc'.le]
          have hf : δ ^ 2 + c' * ‖η‖ ^ 2 = δ ^ 2 * (1 + c' * (δ⁻¹) ^ 2 * ‖η‖ ^ 2) := by
            field_simp [hδ0.ne']
          rw [hf, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast δ 2,
            ← Real.rpow_mul hδ0.le]
          ring_nf
        rw [hfun]
        exact (Function.HasTemperateGrowth.const _).mul
          (Complex.hasTemperateGrowth_ofReal.comp
            (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow _ _))
      let σδ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
        SchwartzMap.smulLeftCLM ℂ (fun η ↦ (gδ η : ℂ)) Fφ
      ∫ η, ‖iteratedFDeriv ℝ k (σδ : _ → ℂ) η‖ ≤ A_bound k * I_w := by
    intro gδ hgδ_tg σδ
    have hgδ_smooth : ContDiff ℝ (⊤ : ℕ∞) gδ :=
      (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).rpow_const_of_ne
        fun _ ↦ by positivity
    have hσ_eq : (σδ : EuclideanSpace ℝ (Fin d) → ℂ) = fun η ↦ gδ η • Fφ η := by
      ext η
      rw [SchwartzMap.smulLeftCLM_apply_apply hgδ_tg, smul_eq_mul, ← Complex.real_smul]
    have hpt (η : EuclideanSpace ℝ (Fin d)) :
        ‖iteratedFDeriv ℝ k (σδ : _ → ℂ) η‖ ≤
          A_bound k * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
      rw [hσ_eq]
      refine (norm_iteratedFDeriv_smul_le hgδ_smooth (Fφ.smooth ⊤) η
        (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hkL : k ≤ L := hkN.trans hL
      have hgi := hCg i hδ0 η
      rw [show -s / 2 - (i : ℝ) / 2 = (-s - (i : ℝ)) / 2 by ring] at hgi
      rcases le_or_gt ‖η‖ 1 with hη1 | hη1
      · -- Near-origin regime `‖η‖ ≤ 1`: vanishing moments cancel `(δ^2 + ‖η‖^2)^((-s - i)/2)`
        have hFtay := hFφ_tay ((Nat.sub_le k i).trans (hkL.trans (Nat.le_succ L))) η
        have hprod_ball : (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) * ‖η‖ ^ (L + 1 - (k - i)) ≤
            max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) := by
          have hpos_exp : L + 1 - (k - i) ≠ 0 := by omega
          rcases eq_or_ne η 0 with rfl | hη0
          · rw [norm_zero, zero_pow hpos_exp, mul_zero]
            exact le_max_of_le_left zero_le_one
          · have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
            rcases le_or_gt 0 ((-s - (i : ℝ)) / 2) with hexp | hexp
            · have hle2 : δ ^ 2 + ‖η‖ ^ 2 ≤ 2 := by
                linarith [pow_le_one₀ hδ0.le hδ1 (n := 2), pow_le_one₀ hη_pos.le hη1 (n := 2)]
              calc (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) * ‖η‖ ^ (L + 1 - (k - i))
                  ≤ (2 : ℝ) ^ ((-s - (i : ℝ)) / 2) * 1 :=
                    mul_le_mul (Real.rpow_le_rpow (by positivity) hle2 hexp)
                      (pow_le_one₀ hη_pos.le hη1) (by positivity) (by positivity)
                _ ≤ max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) := by
                    rw [mul_one]; exact le_max_right _ _
            · have hbase : (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) ≤ ‖η‖ ^ (-s - (i : ℝ)) := by
                calc (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2)
                    ≤ (‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) :=
                      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hη_pos)
                        (by linarith [sq_nonneg δ]) hexp.le
                  _ = ‖η‖ ^ (-s - (i : ℝ)) := by
                      rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hη_pos.le]; ring_nf
              have hexp_rem : 0 ≤ -s - (i : ℝ) + ((L + 1 - (k - i) : ℕ) : ℝ) := by
                have h1 : 1 + i ≤ L + 1 - (k - i) := by omega
                have h2 : (1 : ℝ) + (i : ℝ) ≤ ((L + 1 - (k - i) : ℕ) : ℝ) := by exact_mod_cast h1
                linarith
              calc (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) * ‖η‖ ^ (L + 1 - (k - i))
                  ≤ ‖η‖ ^ (-s - (i : ℝ)) * ‖η‖ ^ (((L + 1 - (k - i) : ℕ) : ℝ)) := by
                    rw [Real.rpow_natCast]
                    exact mul_le_mul_of_nonneg_right hbase (by positivity)
                _ = ‖η‖ ^ (-s - (i : ℝ) + ((L + 1 - (k - i) : ℕ) : ℝ)) :=
                    (Real.rpow_add hη_pos _ _).symm
                _ ≤ 1 := Real.rpow_le_one hη_pos.le hη1 hexp_rem
                _ ≤ max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) := le_max_left _ _
        have h1_w : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
            one_le_div (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (by linarith) (d + 1)
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i gδ η‖ *
              ‖iteratedFDeriv ℝ (k - i) (Fφ : _ → ℂ) η‖
            ≤ (k.choose i : ℝ) * (C_g i * (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2)) *
                (B_tay * ‖η‖ ^ (L + 1 - (k - i))) := by
              have := hCg_nn i; gcongr
          _ = (k.choose i : ℝ) * C_g i * B_tay *
                ((δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) * ‖η‖ ^ (L + 1 - (k - i))) := by ring
          _ ≤ (k.choose i : ℝ) * C_g i * B_tay * max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) := by
              have := hCg_nn i; gcongr
          _ ≤ (k.choose i : ℝ) * C_g i *
                ((2 : ℝ) ^ (d + 1) * max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) * B_tay) *
                (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
              have hnn : 0 ≤ (k.choose i : ℝ) * C_g i * B_tay *
                  max 1 ((2 : ℝ) ^ ((-s - (i : ℝ)) / 2)) := by
                have := hCg_nn i; positivity
              nlinarith [mul_le_mul_of_nonneg_left h1_w hnn]
          _ ≤ termConst k i * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
              dsimp only [termConst]; have := hCg_nn i; gcongr; exact le_max_left _ _
      · -- Far-from-origin regime `‖η‖ > 1`: Schwartz decay dominates polynomial growth
        have hbase_far : (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2) ≤ (1 + ‖η‖) ^ m₀ := by
          rcases le_or_gt 0 ((-s - (i : ℝ)) / 2) with hexp | hexp
          · have hle_sq : δ ^ 2 + ‖η‖ ^ 2 ≤ (1 + ‖η‖) ^ 2 := by
              have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
              nlinarith
            have hexp_le : (-s - (i : ℝ)) / 2 ≤ (m₀ : ℝ) / 2 := by
              have : -s ≤ (m₀ : ℝ) := (le_max_right 0 (-s)).trans (Nat.le_ceil _)
              linarith [Nat.cast_nonneg (α := ℝ) i]
            calc (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2)
                ≤ ((1 + ‖η‖) ^ 2) ^ ((-s - (i : ℝ)) / 2) :=
                  Real.rpow_le_rpow (by positivity) hle_sq hexp
              _ ≤ ((1 + ‖η‖) ^ 2) ^ ((m₀ : ℝ) / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by nlinarith) hexp_le
              _ = (1 + ‖η‖) ^ m₀ := by
                  rw [← Real.rpow_natCast (1 + ‖η‖) 2, ← Real.rpow_mul (by positivity),
                    show ((2 : ℕ) : ℝ) * ((m₀ : ℝ) / 2) = (m₀ : ℝ) by push_cast; ring,
                    Real.rpow_natCast]
          · calc (δ ^ 2 + ‖η‖ ^ 2) ^ ((-s - (i : ℝ)) / 2)
                ≤ (1 : ℝ) ^ ((-s - (i : ℝ)) / 2) :=
                  Real.rpow_le_rpow_of_nonpos zero_lt_one
                    (by nlinarith [sq_nonneg δ]) hexp.le
              _ = 1 := Real.one_rpow _
              _ ≤ (1 + ‖η‖) ^ m₀ := one_le_pow₀ (by linarith)
        have hF_far : ‖iteratedFDeriv ℝ (k - i) (Fφ : _ → ℂ) η‖ ≤
            S_sch (k - i) * ((1 + ‖η‖) ^ K_far)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
          exact hFφ_far (k - i) η
        have hK_cancel : (1 + ‖η‖) ^ m₀ * ((1 + ‖η‖) ^ K_far)⁻¹ =
            (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [show K_far = m₀ + (d + 1) from rfl, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i gδ η‖ *
              ‖iteratedFDeriv ℝ (k - i) (Fφ : _ → ℂ) η‖
            ≤ (k.choose i : ℝ) * (C_g i * (1 + ‖η‖) ^ m₀) *
                (S_sch (k - i) * ((1 + ‖η‖) ^ K_far)⁻¹) := by
              have := hCg_nn i
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (hgi.trans
                  (mul_le_mul_of_nonneg_left hbase_far (hCg_nn i))) (by positivity))
                hF_far (norm_nonneg _) (by positivity)
          _ = (k.choose i : ℝ) * C_g i * S_sch (k - i) *
                ((1 + ‖η‖) ^ m₀ * ((1 + ‖η‖) ^ K_far)⁻¹) := by ring
          _ = (k.choose i : ℝ) * C_g i * S_sch (k - i) *
                (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by rw [hK_cancel]
          _ ≤ termConst k i * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
              dsimp only [termConst]; have := hCg_nn i; gcongr; exact le_max_right _ _
    exact (integral_mono (SchwartzMap.integrable_norm_iteratedFDeriv σδ k)
      (hint_w.const_mul (A_bound k)) hpt).trans_eq (integral_const_mul _ _)
  -- Combine `j = 0` and `j ≥ 1`
  set M₁ : ℝ := (2 : ℝ) ^ N * I_w * I_w * (A_bound 0 + A_bound N)
  set I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin d),
    (1 + ‖x‖ ^ (d + 1)) * |besselRychkovKernel c s φ₀ x|
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  set M : ℝ := max I₀ M₁ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max I₀ M₁ := le_max_of_le_left hI₀_nn
    linarith
  refine ⟨M, hM_pos, fun j ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [rychkovBlock_zero, CharP.cast_eq_zero, mul_zero, Real.rpow_zero, mul_one]
    linarith [le_max_left I₀ M₁]
  · have hblock : rychkovBlock φ₀ j = dyadicRescale j φ := by simp [rychkovBlock_def, hj0, φ]
    rw [hblock]
    set δ : ℝ := ((2 : ℝ) ^ j)⁻¹
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    set gδ : EuclideanSpace ℝ (Fin d) → ℝ := fun η ↦ (δ ^ 2 + c' * ‖η‖ ^ 2) ^ (-s / 2)
    have hgδ_tg : (fun η ↦ (gδ η : ℂ)).HasTemperateGrowth := by
      have hfun : (fun η : EuclideanSpace ℝ (Fin d) ↦ (gδ η : ℂ)) =
          fun η ↦ ((δ ^ (-s) : ℝ) : ℂ) *
            (((1 + ‖(Real.sqrt c' * δ⁻¹) • η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
        ext η; dsimp only [gδ]; rw [← Complex.ofReal_mul]; congr 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt hc'.le]
        have hf : δ ^ 2 + c' * ‖η‖ ^ 2 = δ ^ 2 * (1 + c' * (δ⁻¹) ^ 2 * ‖η‖ ^ 2) := by
          field_simp [hδ0.ne']
        rw [hf, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast δ 2,
          ← Real.rpow_mul hδ0.le]
        ring_nf
      rw [hfun]
      exact (Function.HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp
          (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow _ _))
    set σδ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun η ↦ (gδ η : ℂ)) Fφ
    have hscale_ker (x : EuclideanSpace ℝ (Fin d)) :
        |besselRychkovKernel c s (dyadicRescale j φ) x| =
          (2 : ℝ) ^ (-s * (j : ℝ)) * (2 : ℝ) ^ (d * j) *
            ‖𝓕⁻ (σδ : _ → ℂ) ((2 : ℝ) ^ j • x)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_besselRychkovKernel_eq_fourierInv hc.le]
      have hF_resc (ξ : EuclideanSpace ℝ (Fin d)) :
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (dyadicRescale j φ y : ℂ)) ξ = Fφ (δ • ξ) := by
        have hcoe : (fun y : EuclideanSpace ℝ (Fin d) ↦ (dyadicRescale j φ y : ℂ)) =
            ((2 : ℝ) ^ (d * j)) •
              fun y : EuclideanSpace ℝ (Fin d) ↦ (φ ((2 : ℝ) ^ j • y) : ℂ) := by
          ext y; simp [dyadicRescale_apply, Complex.real_smul]
        have hsmul_f (a : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ) (ζ : EuclideanSpace ℝ (Fin d)) :
            𝓕 (a • h) ζ = a • 𝓕 h ζ := by
          rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            simp only [Pi.smul_apply]; rw [smul_comm])
        rw [hcoe, hsmul_f,
          TauCeti.fourier_comp_smul (fun y : EuclideanSpace ℝ (Fin d) ↦ (φ y : ℂ)) ((2 : ℝ) ^ j) ξ,
          finrank_euclideanSpace_fin, abs_of_pos (by positivity), ← pow_mul, mul_comm j d,
          smul_smul, mul_inv_cancel₀ (by positivity), one_smul, hFφ_coe]
      simp_rw [hF_resc]
      have hcov := TauCeti.fourierInv_comp_smul (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
        (fun η ↦ (((1 + c' * ((2 : ℝ) ^ j) ^ 2 * ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * Fφ η)
        δ x
      rw [finrank_euclideanSpace_fin, inv_pow, abs_inv, abs_of_pos (by positivity), inv_inv,
        inv_inv, ← pow_mul ((2 : ℝ)) j d, mul_comm j d] at hcov
      have hfun_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            (((1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * Fφ (δ • ξ)) =
          fun ξ ↦ (((1 + c' * ((2 : ℝ) ^ j) ^ 2 * ‖δ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
            Fφ (δ • ξ) := by
        ext ξ; congr 3
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, mul_pow]
        dsimp only [δ, c']
        field_simp
      rw [hfun_eq, hcov]
      have hσ_pull : (fun η : EuclideanSpace ℝ (Fin d) ↦
            (((1 + c' * ((2 : ℝ) ^ j) ^ 2 * ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * Fφ η) =
          ((2 : ℝ) ^ (-s * (j : ℝ))) • (σδ : EuclideanSpace ℝ (Fin d) → ℂ) := by
        ext η
        rw [Pi.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgδ_tg, Complex.real_smul,
          smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        dsimp only [gδ, δ]
        have hf : 1 + c' * ((2 : ℝ) ^ j) ^ 2 * ‖η‖ ^ 2 =
            ((2 : ℝ) ^ j) ^ 2 * ((((2 : ℝ) ^ j)⁻¹) ^ 2 + c' * ‖η‖ ^ 2) := by
          field_simp
        rw [hf, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        congr 1; push_cast; ring
      have hsmul_inv (a : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ) (ζ : EuclideanSpace ℝ (Fin d)) :
          𝓕⁻ (a • h) ζ = a • 𝓕⁻ h ζ := by
        rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_smul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          simp only [Pi.smul_apply]; rw [smul_comm])
      rw [hσ_pull, hsmul_inv, norm_smul,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    have hint_scaled : ∫ x : EuclideanSpace ℝ (Fin d),
          (1 + ‖x‖ ^ (d + 1)) * |besselRychkovKernel c s (dyadicRescale j φ) x| =
        (2 : ℝ) ^ (-s * (j : ℝ)) *
          ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖δ • y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖ := by
      simp_rw [hscale_ker]
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖x‖ ^ (d + 1)) * ((2 : ℝ) ^ (-s * (j : ℝ)) * (2 : ℝ) ^ (d * j) *
              ‖𝓕⁻ (σδ : _ → ℂ) ((2 : ℝ) ^ j • x)‖)) =
          fun x ↦ (2 : ℝ) ^ (-s * (j : ℝ)) * ((2 : ℝ) ^ (d * j) *
            ((1 + ‖δ • ((2 : ℝ) ^ j • x)‖ ^ (d + 1)) *
              ‖𝓕⁻ (σδ : _ → ℂ) ((2 : ℝ) ^ j • x)‖)) by
        ext x; dsimp only [δ]; rw [inv_smul_smul₀ (by positivity)]; ring,
        integral_const_mul, integral_const_mul,
        Measure.integral_comp_smul volume
          (fun y ↦ (1 + ‖δ • y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖) ((2 : ℝ) ^ j)]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow, abs_two, ← pow_mul,
        mul_comm j d]
      rw [← mul_assoc ((2 : ℝ) ^ (d * j)), mul_inv_cancel₀ (by positivity), one_mul]
    rw [hint_scaled]
    have hle_y : ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖δ • y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖ ≤
        ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖ := by
      have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖) volume := by
        have h1 : Integrable (fun y ↦ ‖(𝓕⁻ σδ) y‖) volume := (𝓕⁻ σδ).integrable.norm
        have h2 : Integrable (fun y ↦ ‖y‖ ^ (d + 1) * ‖(𝓕⁻ σδ) y‖) volume := by
          simpa [norm_iteratedFDeriv_zero] using
            SchwartzMap.integrable_pow_mul_norm_iteratedFDeriv (𝓕⁻ σδ) (d + 1) 0
        exact (h1.add h2).congr (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [Pi.add_apply]; rw [← congrFun (SchwartzMap.fourierInv_coe σδ) y]; ring)
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
        hint_rhs (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ 1) (norm_nonneg _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (d + 1)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      exact mul_le_of_le_one_left (norm_nonneg y) hδ1
    have h0_bound : ∫ η, ‖σδ η‖ ≤ A_bound 0 * I_w := by
      simpa [norm_iteratedFDeriv_zero] using hσ_deriv_int hδ0 hδ1 (Nat.zero_le N)
    have hN_bound : ∫ η, ‖iteratedFDeriv ℝ N (σδ : _ → ℂ) η‖ ≤ A_bound N * I_w :=
      hσ_deriv_int hδ0 hδ1 le_rfl
    have hM1_bound : ∫ y : EuclideanSpace ℝ (Fin d),
        (1 + ‖y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖ ≤ M₁ :=
      (integral_one_add_norm_pow_fourierInv_schwartz_le σδ).trans <| by
        calc (2 : ℝ) ^ N * I_w * ((∫ η, ‖σδ η‖) + ∫ η, ‖iteratedFDeriv ℝ N (σδ : _ → ℂ) η‖)
            ≤ (2 : ℝ) ^ N * I_w * (A_bound 0 * I_w + A_bound N * I_w) := by gcongr
          _ = M₁ := by dsimp [M₁]; ring
    calc (2 : ℝ) ^ (-s * (j : ℝ)) *
          ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖δ • y‖ ^ (d + 1)) * ‖𝓕⁻ (σδ : _ → ℂ) y‖
        ≤ (2 : ℝ) ^ (-s * (j : ℝ)) * M :=
          mul_le_mul_of_nonneg_left
            ((hle_y.trans hM1_bound).trans ((le_max_right I₀ M₁).trans (by linarith)))
            (by positivity)
      _ = M * (2 : ℝ) ^ (-s * (j : ℝ)) := mul_comm _ _

end DyadicKernelBound

end TestFunction

end
