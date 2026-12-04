module

public import PaperLib.Analysis.Asymptotics.Tauberian.InghamKernel
public import PaperLib.Analysis.Matrix.MatrixPinching.Pinching
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Fejér Kernel Integral Representation, Loewner Pinching, and Kronecker Spectrum Bounds

This module develops three analytic and spectral components of the matrix pinching method:

1. **The Fejér probability density and measure**: For any bandwidth parameter $\Delta > 0$,
   `PaperLib.Real.fejerProbDensity Δ s = (Δ / (2 * π)) * Asymptotics.fejerKernel (Δ * s)` defines
   a continuous, nonnegative, integrable probability density on $\mathbb{R}$ whose characteristic
   function is the compactly supported tent function $\omega \mapsto \max(1 - |\omega| / \Delta, 0)$
   (proved by Fourier inversion against `Asymptotics.fejerKernel_eq_intervalIntegral`). The
   associated density measure `PaperLib.MeasureTheory.fejerProbMeasure Δ` is a probability measure.
2. **Integral representation and Loewner lower bound for spectral pinching**: When a Hermitian
   matrix $H \in \mathbb{C}^{d \times d}$ has minimal spectral gap $\Delta > 0$, its spectral
   pinching $E_H(X)$ equals the unitary-conjugation average
   $\int_{\mathbb{R}} \mathrm{e}^{\mathrm{i} s H} X \mathrm{e}^{-\mathrm{i} s H}
   \,\mathrm{d}\mu_{\Delta}(s)$ (`PaperLib.Matrix.IsHermitian.pinch_eq_integral_fejer`). For
   every Hermitian matrix $H$ over an `RCLike` scalar field $\mathbb{K}$ and every positive
   semidefinite matrix $X$, discrete Fourier averaging over the eigenspace projectors yields the
   sharp Loewner pinching inequality $X \le |\mathrm{spec}_{\mathbb{R}}(H)| \cdot E_H(X)$
   (`PaperLib.Matrix.IsHermitian.le_nsmul_pinch` and `PaperLib.Matrix.IsHermitian.smul_le_pinch`).
3. **Kronecker power Hermiticity, unitarity, and polynomial spectrum bounds**: The Kronecker
   power $A^{\otimes \kappa}$ preserves Hermiticity and unitarity, and for a Hermitian matrix
   $A \in \mathbb{K}^{n \times n}$ and $m \in \mathbb{N}$, the real eigenvalues of
   $A^{\otimes m}$ are products of $m$-element multisets of eigenvalues of $A$, giving the sharp
   stars-and-bars bound
   $|\mathrm{spec}_{\mathbb{R}}(A^{\otimes m})| \le
   \binom{m + |\mathrm{spec}_{\mathbb{R}}(A)| - 1}{|\mathrm{spec}_{\mathbb{R}}(A)| - 1}
   \le (m + 1)^{|n|}$ (`PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_ncard_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Real.fejerProbDensity`, `PaperLib.Real.fejerProbDensity_def`,
  `PaperLib.Real.fejerProbDensity_zero_right`, `PaperLib.Real.fejerProbDensity_zero_left`,
  `PaperLib.Real.fejerProbDensity_neg`, `PaperLib.Real.fejerProbDensity_nonneg`,
  `PaperLib.Real.continuous_fejerProbDensity`, `PaperLib.Real.integrable_fejerProbDensity`,
  `PaperLib.Real.integral_fejerProbDensity`, `PaperLib.Real.integral_cexp_mul_fejerProbDensity`.
- `PaperLib.MeasureTheory.fejerProbMeasure`, `PaperLib.MeasureTheory.fejerProbMeasure_def`,
  `PaperLib.MeasureTheory.isProbabilityMeasure_fejerProbMeasure`,
  `PaperLib.MeasureTheory.integral_fejerProbMeasure_eq_integral_smul`.
- `PaperLib.Matrix.IsHermitian.pinch_eq_integral_fejer`,
  `PaperLib.Matrix.IsHermitian.pinch_eq_integral_fejerProbDensity`,
  `PaperLib.Matrix.IsHermitian.le_nsmul_pinch`, `PaperLib.Matrix.IsHermitian.smul_le_pinch`.
- `PaperLib.Matrix.conjTranspose_kroneckerPower`, `PaperLib.Matrix.IsHermitian.kroneckerPower`,
  `PaperLib.Matrix.unitary_kroneckerPower`,
  `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_eq`,
  `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_subset`,
  `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_ncard_le_choose`,
  `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_ncard_le`,
  `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_ncard_le_choose_card`,
  `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_ncard_le_pow`.
- `PaperLib.Matrix.kroneckerPower_diagonal_fin_two_ncard_eq_three`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexOrder FourierTransform MatrixOrder Topology

/-! ### 1. Fejér Probability Density and Characteristic Function -/

namespace PaperLib.Real

open _root_.Real

/-- The normalized Fejér probability density of bandwidth parameter $\Delta \in \mathbb{R}$,
defined by $\rho_\Delta(s) = \frac{\Delta}{2\pi} K(\Delta s)$ where $K$ is
`Asymptotics.fejerKernel`. For $\Delta > 0$, this is a probability density on $\mathbb{R}$ whose
characteristic function is $\omega \mapsto \max(1 - |\omega| / \Delta, 0)$. -/
def fejerProbDensity (Δ s : ℝ) : ℝ :=
  (Δ / (2 * Real.pi)) * Asymptotics.fejerKernel (Δ * s)

/-- Definitional unfolding of `PaperLib.Real.fejerProbDensity`. -/
theorem fejerProbDensity_def (Δ s : ℝ) :
    fejerProbDensity Δ s = (Δ / (2 * Real.pi)) * Asymptotics.fejerKernel (Δ * s) := by
  rfl

/-- Evaluation of `PaperLib.Real.fejerProbDensity` at $s = 0$. -/
@[simp]
theorem fejerProbDensity_zero_right (Δ : ℝ) :
    fejerProbDensity Δ 0 = Δ / (2 * Real.pi) := by
  simp [fejerProbDensity_def]

/-- Vanishing of `PaperLib.Real.fejerProbDensity` at bandwidth parameter $\Delta = 0$. -/
@[simp]
theorem fejerProbDensity_zero_left (s : ℝ) :
    fejerProbDensity 0 s = 0 := by
  simp [fejerProbDensity_def]

/-- Evenness of `PaperLib.Real.fejerProbDensity` in the spatial variable $s$. -/
@[simp]
theorem fejerProbDensity_neg (Δ s : ℝ) :
    fejerProbDensity Δ (-s) = fejerProbDensity Δ s := by
  simp [fejerProbDensity_def, mul_neg, Asymptotics.fejerKernel_neg]

/-- Nonnegativity of `PaperLib.Real.fejerProbDensity` when $\Delta \ge 0$. -/
theorem fejerProbDensity_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : ℝ) :
    0 ≤ fejerProbDensity Δ s := by
  rw [fejerProbDensity_def]
  exact mul_nonneg (div_nonneg hΔ (by positivity)) (Asymptotics.fejerKernel_nonneg _)

/-- Continuity of `PaperLib.Real.fejerProbDensity Δ` for every $\Delta \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_fejerProbDensity (Δ : ℝ) : Continuous (fejerProbDensity Δ) := by
  have h : fejerProbDensity Δ =
      fun s ↦ (Δ / (2 * Real.pi)) * Asymptotics.fejerKernel (Δ * s) :=
    funext (fejerProbDensity_def Δ)
  rw [h]
  exact continuous_const.mul
    (Asymptotics.continuous_fejerKernel.comp (continuous_const.mul continuous_id))

/-- Integrability of `PaperLib.Real.fejerProbDensity Δ` on $\mathbb{R}$ for every
$\Delta \in \mathbb{R}$. -/
theorem integrable_fejerProbDensity (Δ : ℝ) : Integrable (fejerProbDensity Δ) := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    have h0 : fejerProbDensity 0 = 0 := funext fejerProbDensity_zero_left
    rw [h0]
    exact integrable_zero ℝ ℝ volume
  · have h : fejerProbDensity Δ =
        fun s ↦ (Δ / (2 * Real.pi)) * Asymptotics.fejerKernel (Δ * s) :=
      funext (fejerProbDensity_def Δ)
    rw [h]
    exact (Asymptotics.integrable_fejerKernel.comp_mul_left' hΔ).const_mul _

/-- Total integral $\int_{\mathbb{R}} \rho_\Delta(s)\,\mathrm{d}s = 1$ for every $\Delta > 0$. -/
theorem integral_fejerProbDensity {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ s : ℝ, fejerProbDensity Δ s = 1 := by
  have h : (fun s : ℝ ↦ fejerProbDensity Δ s) =
      fun s ↦ (Δ / (2 * Real.pi)) * Asymptotics.fejerKernel (Δ * s) :=
    funext (fejerProbDensity_def Δ)
  rw [h, integral_const_mul, Measure.integral_comp_mul_left, Asymptotics.integral_fejerKernel,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hΔ)]
  field_simp [hΔ.ne', Real.pi_ne_zero]

private def fejerTent (v : ℝ) : ℂ :=
  ((max (1 - |v|) 0 : ℝ) : ℂ)

private lemma continuous_fejerTent : Continuous fejerTent :=
  Complex.continuous_ofReal.comp
    ((continuous_const.sub continuous_abs).max continuous_const)

private lemma fejerTent_eq_zero_of_notMem {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) :
    fejerTent v = 0 := by
  have habs : 1 < |v| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with h | h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl h)
  simp [fejerTent, max_eq_right (by linarith : 1 - |v| ≤ 0)]

private lemma integrable_fejerTent : Integrable fejerTent := by
  have hind : fejerTent = (Icc (-1 : ℝ) 1).indicator fejerTent := by
    ext v
    by_cases hv : v ∈ Icc (-1 : ℝ) 1
    · simp [hv]
    · simp [hv, fejerTent_eq_zero_of_notMem hv]
  rw [hind]
  exact (continuous_fejerTent.continuousOn.integrableOn_compact
    (μ := volume) isCompact_Icc).integrable_indicator measurableSet_Icc

private lemma fourierInv_fejerTent (w : ℝ) :
    𝓕⁻ fejerTent w = ((Asymptotics.fejerKernel (2 * Real.pi * w) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq']
  have h_compl : ∀ v : ℝ, v ∉ Icc (-1 : ℝ) 1 →
      Complex.exp (↑(2 * Real.pi * inner ℝ v w) * Complex.I) • fejerTent v = 0 := by
    intro v hv
    rw [fejerTent_eq_zero_of_notMem hv, smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    Asymptotics.fejerKernel_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
  have habs : |v| ≤ 1 := abs_le.mpr hv
  simp only [fejerTent, smul_eq_mul, max_eq_left (by linarith : 0 ≤ 1 - |v|),
    RCLike.inner_apply, conj_trivial]
  rw [mul_comm (Complex.exp _) _]
  congr 2
  push_cast
  ring

private lemma fourier_fejerTent (u : ℝ) :
    𝓕 fejerTent u = ((Asymptotics.fejerKernel (2 * Real.pi * u) : ℝ) : ℂ) := by
  have h := Real.fourierInv_eq_fourier_neg fejerTent (-u)
  rw [neg_neg] at h
  rw [← h, fourierInv_fejerTent, mul_neg, Asymptotics.fejerKernel_neg]

private lemma integrable_fourier_fejerTent : Integrable (𝓕 fejerTent) := by
  have hfun : 𝓕 fejerTent =
      fun u : ℝ ↦ ((Asymptotics.fejerKernel (2 * Real.pi * u) : ℝ) : ℂ) :=
    funext fourier_fejerTent
  rw [hfun]
  have hreal : Integrable (fun u : ℝ ↦ Asymptotics.fejerKernel (2 * Real.pi * u)) :=
    Asymptotics.integrable_fejerKernel.comp_mul_left' (by positivity)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.integrable_comp hreal

/-- Characteristic function of the Fejér probability density: for every $\Delta > 0$ and
$\omega \in \mathbb{R}$,
$\int_{\mathbb{R}} \mathrm{e}^{\mathrm{i}\omega s} \rho_\Delta(s)\,\mathrm{d}s
= \max(1 - |\omega| / \Delta, 0)$. -/
theorem integral_cexp_mul_fejerProbDensity {Δ : ℝ} (hΔ : 0 < Δ) (ω : ℝ) :
    ∫ s : ℝ, Complex.exp (Complex.I * ω * s) * (fejerProbDensity Δ s : ℂ) =
      ((max (1 - |ω| / Δ) 0 : ℝ) : ℂ) := by
  have hinv := congrFun
    (Continuous.fourier_fourierInv_eq continuous_fejerTent integrable_fejerTent
      integrable_fourier_fejerTent) (-ω / Δ)
  rw [Real.fourier_real_eq_integral_exp_smul] at hinv
  have h_g : ∫ w : ℝ,
      Complex.exp (↑(2 * Real.pi * w * (ω / Δ)) * Complex.I) *
        ((Asymptotics.fejerKernel (2 * Real.pi * w) : ℝ) : ℂ) =
      ((max (1 - |ω| / Δ) 0 : ℝ) : ℂ) := by
    have htent : fejerTent (-ω / Δ) = ((max (1 - |ω| / Δ) 0 : ℝ) : ℂ) := by
      simp only [fejerTent, neg_div, abs_neg, abs_div, abs_of_pos hΔ]
    rw [← htent, ← hinv]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [fourierInv_fejerTent w, smul_eq_mul]
    congr 2
    push_cast
    ring
  let g : ℝ → ℂ := fun w ↦
    Complex.exp (↑(2 * Real.pi * w * (ω / Δ)) * Complex.I) *
      ((Asymptotics.fejerKernel (2 * Real.pi * w) : ℝ) : ℂ)
  have hcomp := Measure.integral_comp_mul_left g (Δ / (2 * Real.pi))
  have h_eval : (fun s : ℝ ↦
      Complex.exp (Complex.I * ω * s) * (fejerProbDensity Δ s : ℂ)) =
      fun s ↦ ((Δ / (2 * Real.pi) : ℝ) : ℂ) * g ((Δ / (2 * Real.pi)) * s) := by
    ext s
    simp only [g, fejerProbDensity_def, Complex.ofReal_mul]
    have h1r : ω * s = 2 * Real.pi * (Δ / (2 * Real.pi) * s) * (ω / Δ) := by
      field_simp [hΔ.ne', Real.pi_ne_zero]
    have h1 : Complex.I * (ω : ℂ) * (s : ℂ) =
        ↑(2 * Real.pi * (Δ / (2 * Real.pi) * s) * (ω / Δ)) * Complex.I := by
      rw [mul_assoc Complex.I (ω : ℂ) (s : ℂ), ← Complex.ofReal_mul, h1r]
      push_cast
      ring
    have h2 : 2 * Real.pi * (Δ / (2 * Real.pi) * s) = Δ * s := by
      field_simp [Real.pi_ne_zero]
    rw [mul_left_comm (Complex.exp _) ((Δ / (2 * Real.pi) : ℝ) : ℂ)]
    congr 1
    refine congrArg₂ (· * ·) (congrArg Complex.exp ?_)
      (congrArg (fun x ↦ Complex.ofReal (Asymptotics.fejerKernel x)) h2.symm)
    push_cast at h1 ⊢
    exact h1
  rw [h_eval, integral_const_mul, hcomp]
  change ((Δ / (2 * Real.pi) : ℝ) : ℂ) *
      (|(Δ / (2 * Real.pi))⁻¹| • ∫ y : ℝ, g y) = _
  rw [h_g, abs_of_pos (inv_pos.mpr (div_pos hΔ (by positivity))),
    Complex.real_smul]
  have hcancel : ((Δ / (2 * Real.pi) : ℝ) : ℂ) *
      (((Δ / (2 * Real.pi))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (div_pos hΔ (by positivity)).ne',
      Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul]

end PaperLib.Real

/-! ### 2. Fejér Probability Measure -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- The Fejér probability measure $\mu_\Delta$ on $\mathbb{R}$ with density
`PaperLib.Real.fejerProbDensity Δ` with respect to Lebesgue measure. -/
def fejerProbMeasure (Δ : ℝ) : Measure ℝ :=
  volume.withDensity (fun s ↦ ENNReal.ofReal (Real.fejerProbDensity Δ s))

/-- Definitional unfolding of `PaperLib.MeasureTheory.fejerProbMeasure`. -/
theorem fejerProbMeasure_def (Δ : ℝ) :
    fejerProbMeasure Δ =
      volume.withDensity (fun s ↦ ENNReal.ofReal (Real.fejerProbDensity Δ s)) := by
  rfl

/-- For every $\Delta > 0$, `PaperLib.MeasureTheory.fejerProbMeasure Δ` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_fejerProbMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    IsProbabilityMeasure (fejerProbMeasure Δ) where
  measure_univ := by
    rw [fejerProbMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (Real.integrable_fejerProbDensity Δ)
        (ae_of_all _ (Real.fejerProbDensity_nonneg hΔ.le)),
      Real.integral_fejerProbDensity hΔ, ENNReal.ofReal_one]

/-- Integration against `PaperLib.MeasureTheory.fejerProbMeasure Δ` reduces to Lebesgue integration
weighted by `PaperLib.Real.fejerProbDensity Δ` when $\Delta \ge 0$. -/
theorem integral_fejerProbMeasure_eq_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Δ : ℝ} (hΔ : 0 ≤ Δ) (f : ℝ → E) :
    ∫ s : ℝ, f s ∂(fejerProbMeasure Δ) = ∫ s : ℝ, Real.fejerProbDensity Δ s • f s := by
  rw [fejerProbMeasure_def]
  change ∫ s : ℝ, f s ∂(volume.withDensity (ENNReal.ofReal ∘ Real.fejerProbDensity Δ)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (Real.continuous_fejerProbDensity Δ).measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (Real.fejerProbDensity_nonneg hΔ s)]

end PaperLib.MeasureTheory

/-! ### 3. Integral Representation and Loewner Bounds for Spectral Pinching -/

namespace PaperLib.Matrix

open _root_.Matrix

section FejerIntegral

open PaperLib.MeasureTheory
open scoped Matrix.Norms.L2Operator

private def entryCLM {d : Type*} [Fintype d] [DecidableEq d] (i j : d) :
    Matrix d d ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
    1
    (fun A ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A i j)

private lemma entryCLM_apply {d : Type*} [Fintype d] [DecidableEq d] (i j : d)
    (A : Matrix d d ℂ) : entryCLM i j A = A i j := rfl

private lemma l2_opNorm_unitary_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (U : unitaryGroup d ℂ) : ‖(U : Matrix d d ℂ)‖ ≤ 1 := by
  have hmul : ‖(U : Matrix d d ℂ)‖ * ‖(U : Matrix d d ℂ)‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self (U : Matrix d d ℂ),
      ← star_eq_conjTranspose, Unitary.coe_star_mul_self U]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg (U : Matrix d d ℂ)]

private def conjUnitCLM {d : Type*} [Fintype d] [DecidableEq d]
    (U : unitaryGroup d ℂ) : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
  let L : Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ :=
    { toFun := fun A ↦ (U : Matrix d d ℂ) * A * star (U : Matrix d d ℂ)
      map_add' := fun A B ↦ by noncomm_ring
      map_smul' := fun r A ↦ by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] }
  LinearMap.mkContinuous L 1 fun A ↦ by
    have hU : ‖(U : Matrix d d ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one U
    have hUs : ‖star (U : Matrix d d ℂ)‖ ≤ 1 := by
      simpa only [star_eq_conjTranspose, l2_opNorm_conjTranspose] using hU
    rw [one_mul]
    calc ‖(U : Matrix d d ℂ) * A * star (U : Matrix d d ℂ)‖
        ≤ ‖(U : Matrix d d ℂ) * A‖ * ‖star (U : Matrix d d ℂ)‖ := l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix d d ℂ)‖ * ‖A‖) * ‖star (U : Matrix d d ℂ)‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring

private lemma conjUnitCLM_apply {d : Type*} [Fintype d] [DecidableEq d]
    (U : unitaryGroup d ℂ) (A : Matrix d d ℂ) :
    conjUnitCLM U A = (U : Matrix d d ℂ) * A * star (U : Matrix d d ℂ) := rfl

private lemma unitary_exp_conj {d : Type*} [Fintype d] [DecidableEq d]
    (U : unitaryGroup d ℂ) (D : Matrix d d ℂ) :
    NormedSpace.exp ((U : Matrix d d ℂ) * D * star (U : Matrix d d ℂ)) =
      (U : Matrix d d ℂ) * NormedSpace.exp D * star (U : Matrix d d ℂ) := by
  let u : (Matrix d d ℂ)ˣ := Unitary.toUnits U
  have hu : (u : Matrix d d ℂ) = (U : Matrix d d ℂ) := rfl
  have hu_inv : ((u⁻¹ : (Matrix d d ℂ)ˣ) : Matrix d d ℂ) = star (U : Matrix d d ℂ) := by
    simp [u]
  rw [← hu_inv, ← hu]
  exact Matrix.exp_units_conj u D

private lemma continuous_diagonal_l2 {d : Type*} [DecidableEq d] :
    Continuous (diagonal : (d → ℂ) → Matrix d d ℂ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · simpa only [diagonal_apply_eq, hij] using
      (continuous_apply i : Continuous fun v : d → ℂ ↦ v i)
  · simpa only [diagonal_apply_ne _ hij] using
      (continuous_const : Continuous fun _ : d → ℂ ↦ (0 : ℂ))

/-- **Fejér integral representation of spectral pinching.** If a Hermitian matrix
$H \in \mathbb{C}^{d \times d}$ has pairwise distinct eigenvalues separated by at least
$\Delta > 0$, then for every matrix $X \in \mathbb{C}^{d \times d}$,
$$E_H(X) = \int_{\mathbb{R}} \mathrm{e}^{\mathrm{i} s H} X \mathrm{e}^{-\mathrm{i} s H}
\,\mathrm{d}\mu_\Delta(s)$$
where $\mu_\Delta$ is `PaperLib.MeasureTheory.fejerProbMeasure Δ`. -/
theorem IsHermitian.pinch_eq_integral_fejer {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (X : Matrix d d ℂ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ μ ∈ spectrum ℝ H, ∀ ν ∈ spectrum ℝ H, μ ≠ ν → Δ ≤ |μ - ν|) :
    pinch H X =
      ∫ s : ℝ,
        NormedSpace.exp ((Complex.I * s) • H) * X * NormedSpace.exp ((-Complex.I * s) • H)
        ∂(fejerProbMeasure Δ) := by
  let : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  let : IsProbabilityMeasure (fejerProbMeasure Δ) :=
    isProbabilityMeasure_fejerProbMeasure hΔ
  let U : unitaryGroup d ℂ := hH.eigenvectorUnitary
  let a : d → ℝ := hH.eigenvalues
  let D : Matrix d d ℂ := diagonal (RCLike.ofReal ∘ a)
  let Y : Matrix d d ℂ := star (U : Matrix d d ℂ) * X * (U : Matrix d d ℂ)
  have hH_spec : H = (U : Matrix d d ℂ) * D * star (U : Matrix d d ℂ) :=
    hH.spectral_theorem
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have hpinch_conj : pinch H X = (U : Matrix d d ℂ) * pinch D Y * star (U : Matrix d d ℂ) := by
    have hX_eq : X = (U : Matrix d d ℂ) * Y * star (U : Matrix d d ℂ) := by
      simp only [Y, ← mul_assoc, Unitary.mul_star_self_of_mem U.2, one_mul]
      simp only [mul_assoc, Unitary.mul_star_self_of_mem U.2, mul_one]
    nth_rw 1 [hH_spec, hX_eq]
    exact IsHermitian.pinch_unitary_conj hD_herm U Y
  have hD_smul (z : ℂ) : z • D = diagonal (fun i ↦ z * a i) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  have hexp_conj (s : ℝ) :
      NormedSpace.exp ((Complex.I * s) • H) * X * NormedSpace.exp ((-Complex.I * s) • H) =
        (U : Matrix d d ℂ) *
          (diagonal (fun i ↦ Complex.exp (Complex.I * s * a i)) * Y *
            diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i))) *
          star (U : Matrix d d ℂ) := by
    have hsmul1 : (Complex.I * (s : ℂ)) • H =
        (U : Matrix d d ℂ) * diagonal (fun i ↦ Complex.I * s * a i) *
          star (U : Matrix d d ℂ) := by
      rw [hH_spec, ← smul_mul_assoc, ← mul_smul_comm, hD_smul]
    have hsmul2 : (-Complex.I * (s : ℂ)) • H =
        (U : Matrix d d ℂ) * diagonal (fun i ↦ -Complex.I * s * a i) *
          star (U : Matrix d d ℂ) := by
      rw [hH_spec, ← smul_mul_assoc, ← mul_smul_comm, hD_smul]
    rw [hsmul1, hsmul2, unitary_exp_conj, unitary_exp_conj,
      Matrix.exp_diagonal, Matrix.exp_diagonal]
    have h_exp_fn (z : d → ℂ) : NormedSpace.exp z = fun i ↦ Complex.exp (z i) := by
      ext i
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rw [h_exp_fn, h_exp_fn]
    calc ((U : Matrix d d ℂ) * diagonal (fun i ↦ Complex.exp (Complex.I * s * a i)) *
            star (U : Matrix d d ℂ)) * X *
            ((U : Matrix d d ℂ) * diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i)) *
              star (U : Matrix d d ℂ))
        = (U : Matrix d d ℂ) *
            (diagonal (fun i ↦ Complex.exp (Complex.I * s * a i)) *
              (star (U : Matrix d d ℂ) * X * (U : Matrix d d ℂ)) *
              diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i))) *
            star (U : Matrix d d ℂ) := by
          simp only [mul_assoc]
      _ = (U : Matrix d d ℂ) *
            (diagonal (fun i ↦ Complex.exp (Complex.I * s * a i)) * Y *
              diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i))) *
            star (U : Matrix d d ℂ) := rfl
  let F : ℝ → Matrix d d ℂ := fun s ↦
    diagonal (fun i ↦ Complex.exp (Complex.I * s * a i)) * Y *
      diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i))
  have hF_cont : Continuous F := by
    have hd1 : Continuous fun s : ℝ ↦ diagonal (fun i : d ↦ Complex.exp (Complex.I * s * a i)) :=
      continuous_diagonal_l2.comp (continuous_pi fun i ↦ Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hd2 : Continuous fun s : ℝ ↦ diagonal (fun i : d ↦ Complex.exp (-Complex.I * s * a i)) :=
      continuous_diagonal_l2.comp (continuous_pi fun i ↦ Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    exact (hd1.mul continuous_const).mul hd2
  have hF_int : Integrable F (fejerProbMeasure Δ) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable ‖Y‖ (ae_of_all _ fun s ↦ ?_)
    have hn1 : ‖diagonal (fun i : d ↦ Complex.exp (Complex.I * s * a i))‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [show Complex.I * (s : ℂ) * (a i : ℂ) = ((s * a i : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    have hn2 : ‖diagonal (fun i : d ↦ Complex.exp (-Complex.I * s * a i))‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [show -Complex.I * (s : ℂ) * (a i : ℂ) = ((-(s * a i) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    calc ‖F s‖
        ≤ ‖diagonal (fun i ↦ Complex.exp (Complex.I * s * a i)) * Y‖ *
            ‖diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i))‖ := l2_opNorm_mul _ _
      _ ≤ (‖diagonal (fun i ↦ Complex.exp (Complex.I * s * a i))‖ * ‖Y‖) *
            ‖diagonal (fun i ↦ Complex.exp (-Complex.I * s * a i))‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Y‖) * 1 := by gcongr
      _ = ‖Y‖ := by ring
  have h_int_F : ∫ s : ℝ, F s ∂(fejerProbMeasure Δ) = pinch D Y := by
    ext i j
    change entryCLM i j (∫ s : ℝ, F s ∂fejerProbMeasure Δ) = pinch D Y i j
    rw [← (entryCLM i j).integral_comp_comm hF_int]
    have hentry_fn : (fun s : ℝ ↦ entryCLM i j (F s)) =
        fun s : ℝ ↦ Complex.exp (Complex.I * (a i - a j : ℝ) * (s : ℂ)) * Y i j := by
      ext s
      simp only [entryCLM_apply, F, mul_diagonal, diagonal_mul, mul_right_comm]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hentry_fn, integral_fejerProbMeasure_eq_integral_smul hΔ.le]
    have h_int_mul :
        ∫ s : ℝ, (Complex.exp (Complex.I * (a i - a j : ℝ) * s) *
            (Real.fejerProbDensity Δ s : ℂ)) * Y i j =
          (∫ s : ℝ, Complex.exp (Complex.I * (a i - a j : ℝ) * s) *
            (Real.fejerProbDensity Δ s : ℂ)) * Y i j :=
      integral_mul_const (Y i j)
        (fun s : ℝ ↦ Complex.exp (Complex.I * (a i - a j : ℝ) * s) *
          (Real.fejerProbDensity Δ s : ℂ))
    rw [show (fun s : ℝ ↦ Real.fejerProbDensity Δ s •
          (Complex.exp (Complex.I * (a i - a j : ℝ) * (s : ℂ)) * Y i j)) =
        fun s : ℝ ↦ (Complex.exp (Complex.I * (a i - a j : ℝ) * (s : ℂ)) *
          (Real.fejerProbDensity Δ s : ℂ)) * Y i j by
      ext s; rw [Complex.real_smul]; ring]
    rw [h_int_mul, Real.integral_cexp_mul_fejerProbDensity hΔ (a i - a j)]
    by_cases hij : a i = a j
    · rw [hij, sub_self, abs_zero, zero_div, sub_zero, max_eq_left zero_le_one,
        Complex.ofReal_one, one_mul, pinch_diagonal_apply_of_eq a Y hij]
    · have hle : Δ ≤ |a i - a j| :=
        hgap (a i) (hH.eigenvalues_mem_spectrum_real i)
          (a j) (hH.eigenvalues_mem_spectrum_real j) hij
      have hdiv : 1 ≤ |a i - a j| / Δ := (one_le_div hΔ).mpr hle
      rw [max_eq_right (by linarith : 1 - |a i - a j| / Δ ≤ 0),
        Complex.ofReal_zero, zero_mul, pinch_diagonal_apply_of_ne a Y hij]
  have h_eq_integrand : (fun s : ℝ ↦
      NormedSpace.exp ((Complex.I * s) • H) * X * NormedSpace.exp ((-Complex.I * s) • H)) =
      fun s ↦ conjUnitCLM U (F s) :=
    funext hexp_conj
  rw [hpinch_conj, h_eq_integrand, (conjUnitCLM U).integral_comp_comm hF_int, h_int_F,
    conjUnitCLM_apply]

/-- Lebesgue-integral form of `PaperLib.Matrix.IsHermitian.pinch_eq_integral_fejer` weighted by
`PaperLib.Real.fejerProbDensity Δ`. -/
theorem IsHermitian.pinch_eq_integral_fejerProbDensity {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (X : Matrix d d ℂ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ μ ∈ spectrum ℝ H, ∀ ν ∈ spectrum ℝ H, μ ≠ ν → Δ ≤ |μ - ν|) :
    pinch H X =
      ∫ s : ℝ, Real.fejerProbDensity Δ s •
        (NormedSpace.exp ((Complex.I * s) • H) * X * NormedSpace.exp ((-Complex.I * s) • H)) := by
  rw [IsHermitian.pinch_eq_integral_fejer hH X hΔ hgap,
    integral_fejerProbMeasure_eq_integral_smul hΔ.le]

end FejerIntegral

section LoewnerPinching

private lemma posSemidef_map_algebraMap_iff {d 𝕜 : Type*} [Finite d] [RCLike 𝕜]
    (A : Matrix d d ℝ) :
    (A.map (algebraMap ℝ 𝕜)).PosSemidef ↔ A.PosSemidef := by
  classical
  let := Fintype.ofFinite d
  constructor
  · intro hA'
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      have hij := congr_fun₂ hA'.isHermitian.eq i j
      simp only [conjTranspose_apply, map_apply, RCLike.star_def, star_trivial] at hij ⊢
      have hre := congrArg RCLike.re hij
      simpa only [RCLike.conj_re, RCLike.re_to_real,
        ← RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re] using hre
    · have hre := hA'.re_dotProduct_nonneg (fun i ↦ algebraMap ℝ 𝕜 (x i))
      have hdot : star (fun i ↦ algebraMap ℝ 𝕜 (x i)) ⬝ᵥ
          ((A.map (algebraMap ℝ 𝕜)) *ᵥ (fun i ↦ algebraMap ℝ 𝕜 (x i))) =
          algebraMap ℝ 𝕜 (star x ⬝ᵥ (A *ᵥ x)) := by
        simp only [dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def,
          star_trivial, ← RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
          map_sum, map_mul]
      rw [hdot, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re] at hre
      exact hre
  · intro hA
    obtain ⟨C, hC⟩ : ∃ C : Matrix d d ℝ, A = Cᴴ * C := by
      let U : Matrix d d ℝ := hA.isHermitian.eigenvectorUnitary
      let s : d → ℝ := fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)
      refine ⟨diagonal s * star U, ?_⟩
      have hs : diagonal s * diagonal s = diagonal hA.isHermitian.eigenvalues := by
        rw [diagonal_mul_diagonal]
        congr 1
        ext i
        exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
      have hspec := hA.isHermitian.spectral_theorem
      have hspec' : A = U * diagonal hA.isHermitian.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hspec
      have hds : (diagonal s)ᴴ = diagonal s := by
        ext i j
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij]
      rw [hspec']
      calc U * diagonal hA.isHermitian.eigenvalues * star U
          = U * ((diagonal s * diagonal s) * star U) := by rw [hs, mul_assoc]
        _ = (U * diagonal s) * (diagonal s * star U) := by simp only [mul_assoc]
        _ = (diagonal s * star U)ᴴ * (diagonal s * star U) := by
            rw [conjTranspose_mul, hds, star_eq_conjTranspose, conjTranspose_conjTranspose]
    have hmap : A.map (algebraMap ℝ 𝕜) =
        (C.map (algebraMap ℝ 𝕜))ᴴ * C.map (algebraMap ℝ 𝕜) := by
      rw [hC, Matrix.map_mul]
      congr 1
      ext i j
      simp [conjTranspose_apply, ← RCLike.algebraMap_eq_ofReal]
    rw [hmap]
    exact posSemidef_conjTranspose_mul_self _

private lemma spectrum_real_map_algebraMap {d 𝕜 : Type*} [Fintype d] [DecidableEq d]
    [RCLike 𝕜] (H : Matrix d d ℝ) :
    spectrum ℝ (H.map (algebraMap ℝ 𝕜)) = spectrum ℝ H := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
    not_not]
  have hsub : (algebraMap ℝ (Matrix d d 𝕜) μ - H.map (algebraMap ℝ 𝕜)) =
      (algebraMap ℝ (Matrix d d ℝ) μ - H).map (algebraMap ℝ 𝕜) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij, sub_smul]
  rw [hsub]
  change ((algebraMap ℝ 𝕜).mapMatrix (algebraMap ℝ (Matrix d d ℝ) μ - H)).det = 0 ↔
    (algebraMap ℝ (Matrix d d ℝ) μ - H).det = 0
  rw [← RingHom.map_det (algebraMap ℝ 𝕜), map_eq_zero]

private lemma le_nsmul_pinch_of_im_I_eq_one {d 𝕜 : Type*} [Fintype d] [DecidableEq d]
    [RCLike 𝕜] (hI : RCLike.im (RCLike.I : 𝕜) = 1) {H X : Matrix d d 𝕜}
    (hH : H.IsHermitian) (hX : X.PosSemidef) :
    X ≤ (spectrum ℝ H).ncard • pinch H X := by
  classical
  by_cases hd : IsEmpty d
  · have hX0 : X = 0 := by ext i; exact isEmptyElim i
    rw [hX0, pinch_zero_right, smul_zero]
  have hne : Nonempty d := not_isEmpty_iff.mp hd
  let sp : Finset ℝ := H.finite_real_spectrum.toFinset
  let m : ℕ := sp.card
  have hm_eq : (spectrum ℝ H).ncard = m := by
    change (spectrum ℝ H).ncard = sp.card
    rw [← Set.ncard_coe_finset sp]
    congr 1
    simp [sp]
  have hm_pos : 0 < m := by
    rw [← hm_eq]
    have hmem : hH.eigenvalues (Classical.arbitrary d) ∈ spectrum ℝ H :=
      hH.eigenvalues_mem_spectrum_real _
    exact (Set.ncard_pos H.finite_real_spectrum).mpr ⟨_, hmem⟩
  let : NeZero m := ⟨hm_pos.ne'⟩
  let e : sp ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let φ : ℂ →+* 𝕜 := (RCLike.complexRingEquiv hI).symm.toRingHom
  have hφ_star (z : ℂ) : star (φ z) = φ (star z) := by
    apply (RCLike.complexRingEquiv hI).injective
    have hst : ∀ w : 𝕜, RCLike.complexRingEquiv hI (star w) =
        star (RCLike.complexRingEquiv hI w) := by
      intro w
      apply Complex.ext <;> simp [RCLike.complexRingEquiv, RCLike.star_def]
    rw [hst]
    change star ((RCLike.complexRingEquiv hI) ((RCLike.complexRingEquiv hI).symm z)) =
      (RCLike.complexRingEquiv hI) ((RCLike.complexRingEquiv hI).symm (star z))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let V : Fin m → Matrix d d 𝕜 := fun k ↦
    ∑ μ : sp,
      φ (Complex.exp (2 * Real.pi * Complex.I * ((e μ : ℕ) : ℂ) * (k : ℂ) / (m : ℂ))) •
        eigenspaceProj H (μ : ℝ)
  have hV_conj (k : Fin m) : (V k)ᴴ = ∑ ν : sp,
      φ (Complex.exp (-(2 * Real.pi * Complex.I * ((e ν : ℕ) : ℂ) * (k : ℂ) / (m : ℂ)))) •
        eigenspaceProj H (ν : ℝ) := by
    simp only [V, conjTranspose_sum, conjTranspose_smul, eigenspaceProj_conjTranspose]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    rw [hφ_star, Complex.star_def, ← Complex.exp_conj]
    congr 1
    have hre : 2 * Real.pi * Complex.I * ((e ν : ℕ) : ℂ) * (k : ℂ) / (m : ℂ) =
        ((2 * Real.pi * ((e ν : ℕ) : ℝ) * ((k : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          Complex.I := by
      push_cast
      ring
    rw [hre, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← hre]
  have hV_zero : V 0 = 1 := by
    simp only [V, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero,
      map_one, one_smul]
    rw [Finset.sum_coe_sort sp (fun μ ↦ eigenspaceProj H μ)]
    exact IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH (by simp [sp])
  have hchar (μ ν : sp) :
      ∑ k : Fin m,
        φ (Complex.exp (2 * Real.pi * Complex.I * (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) *
          (k : ℂ) / (m : ℂ))) =
        if μ = ν then (m : 𝕜) else 0 := by
    have h_inner_c :
        ∑ k : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) *
            (k : ℂ) / (m : ℂ)) =
          if μ = ν then (m : ℂ) else 0 := by
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I *
        (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) / (m : ℂ))
      have h_pow (k : ℕ) :
          Complex.exp (2 * Real.pi * Complex.I * (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) *
            (k : ℂ) / (m : ℂ)) = ω ^ k := by
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      have h_sum_eq :
          ∑ k : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) *
              (k : ℂ) / (m : ℂ)) = ∑ k ∈ Finset.range m, ω ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ω ^ k) m]
        exact Finset.sum_congr rfl fun k _ ↦ h_pow k
      rw [h_sum_eq]
      by_cases hμν : μ = ν
      · subst hμν
        have hω1 : ω = 1 := by simp [ω]
        simp [hω1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμν]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hω_pow : ω ^ m = 1 := by
          rw [← h_pow m]
          have hexp_eq : 2 * Real.pi * Complex.I * (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) *
              (m : ℂ) / (m : ℂ) =
              ((((e μ : ℤ) - (e ν : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [hm_ne]
          rw [hexp_eq]
          exact Complex.exp_int_mul_two_pi_mul_I _
        have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨n, hn⟩ := h1
          have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hdiv : (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) / (m : ℂ) = (n : ℂ) := by
            apply mul_left_cancel₀ hpi_ne
            calc 2 * Real.pi * Complex.I *
                  ((((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) / (m : ℂ))
                = 2 * Real.pi * Complex.I * (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) / (m : ℂ) := by
                    ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
              _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
          have hreal : (((e μ : ℕ) : ℝ) - ((e ν : ℕ) : ℝ)) / (m : ℝ) = (n : ℝ) := by
            have := congrArg Complex.re hdiv
            simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
              ← Complex.ofReal_div, Complex.ofReal_re] using this
          have hmul_int : ((e μ : ℤ) - (e ν : ℤ)) = n * (m : ℤ) := by
            have hmul_r : ((e μ : ℝ) - (e ν : ℝ)) = (n : ℝ) * (m : ℝ) :=
              (div_eq_iff (Nat.cast_ne_zero.mpr hm_pos.ne')).mp hreal
            exact_mod_cast hmul_r
          have hlt1 : -(m : ℤ) < (e μ : ℤ) - (e ν : ℤ) := by
            have _ha := (e μ).isLt
            have _hb := (e ν).isLt
            omega
          have hlt2 : (e μ : ℤ) - (e ν : ℤ) < (m : ℤ) := by
            have _ha := (e μ).isLt
            have _hb := (e ν).isLt
            omega
          have hn0 : n = 0 := by
            rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
            · have : n * (m : ℤ) ≤ -1 * (m : ℤ) :=
                mul_le_mul_of_nonneg_right (by omega) (by positivity)
              linarith
            · rfl
            · have : 1 * (m : ℤ) ≤ n * (m : ℤ) :=
                mul_le_mul_of_nonneg_right (by omega) (by positivity)
              linarith
          subst hn0
          simp only [zero_mul] at hmul_int
          have he_eq : e μ = e ν := Fin.ext (by omega)
          exact hμν (e.injective he_eq)
        have hgeom := geom_sum_mul ω m
        rw [hω_pow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
    rw [← map_sum, h_inner_c]
    split_ifs <;> simp
  have h_sum_V : ∑ k : Fin m, V k * X * (V k)ᴴ = m • pinch H X := by
    have hV_term (k : Fin m) : V k * X * (V k)ᴴ =
        ∑ μ : sp, ∑ ν : sp,
          φ (Complex.exp (2 * Real.pi * Complex.I *
            (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) * (k : ℂ) / (m : ℂ))) •
            (eigenspaceProj H (μ : ℝ) * X * eigenspaceProj H (ν : ℝ)) := by
      rw [hV_conj]
      dsimp only [V]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← map_mul, ← Complex.exp_add]
      simp only [mul_assoc]
      congr 2
      congr 1
      ring
    simp_rw [hV_term]
    rw [Finset.sum_comm]
    have h_swap :
        (∑ μ : sp, ∑ k : Fin m, ∑ ν : sp,
          φ (Complex.exp (2 * Real.pi * Complex.I *
            (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) * (k : ℂ) / (m : ℂ))) •
            (eigenspaceProj H (μ : ℝ) * X * eigenspaceProj H (ν : ℝ))) =
        ∑ μ : sp, ∑ ν : sp,
          (∑ k : Fin m,
            φ (Complex.exp (2 * Real.pi * Complex.I *
              (((e μ : ℕ) : ℂ) - ((e ν : ℕ) : ℂ)) * (k : ℂ) / (m : ℂ)))) •
            (eigenspaceProj H (μ : ℝ) * X * eigenspaceProj H (ν : ℝ)) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_smul]
    rw [h_swap]
    simp_rw [hchar]
    have h_diag (μ : sp) :
        ∑ ν : sp, (if μ = ν then (m : 𝕜) else 0) •
            (eigenspaceProj H (μ : ℝ) * X * eigenspaceProj H (ν : ℝ)) =
          (m : 𝕜) • (eigenspaceProj H (μ : ℝ) * X * eigenspaceProj H (μ : ℝ)) := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hνμ
        simp [hνμ.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ μ))
    simp_rw [h_diag, ← Finset.smul_sum]
    rw [Finset.sum_coe_sort sp (fun μ ↦ eigenspaceProj H μ * X * eigenspaceProj H μ),
      ← pinch_eq_sum_of_subset_spectrum H X (s := sp) (by simp [sp]),
      Nat.cast_smul_eq_nsmul]
  rw [hm_eq, Matrix.le_iff]
  have hsplit : m • pinch H X =
      V 0 * X * (V 0)ᴴ + ∑ k ∈ Finset.univ.erase (0 : Fin m), V k * X * (V k)ᴴ := by
    rw [← h_sum_V]
    exact (Finset.add_sum_erase Finset.univ (fun k ↦ V k * X * (V k)ᴴ)
      (Finset.mem_univ (0 : Fin m))).symm
  have h0_eq : V 0 * X * (V 0)ᴴ = X := by
    rw [hV_zero, conjTranspose_one, one_mul, mul_one]
  rw [hsplit, h0_eq, add_sub_cancel_left]
  exact posSemidef_sum _ fun k _ ↦ hX.mul_mul_conjTranspose_same (V k)

/-- **Loewner pinching bound (integer-multiple form).** For every Hermitian matrix
$H \in \mathbb{K}^{d \times d}$ over an `RCLike` scalar field $\mathbb{K}$ and every positive
semidefinite matrix $X \in \mathbb{K}^{d \times d}$,
$$X \le |\mathrm{spec}_{\mathbb{R}}(H)| \cdot E_H(X)$$
in the Loewner partial order. -/
theorem IsHermitian.le_nsmul_pinch {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    {H X : Matrix d d 𝕜} (hH : H.IsHermitian) (hX : X.PosSemidef) :
    X ≤ (spectrum ℝ H).ncard • pinch H X := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · let e : 𝕜 ≃+* ℝ := RCLike.realRingEquiv hI0
    let H₀ : Matrix d d ℝ := H.map e
    let X₀ : Matrix d d ℝ := X.map e
    have h_alg_symm (r : ℝ) : e.symm r = algebraMap ℝ 𝕜 r := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      dsimp only [e]
      rw [RCLike.realRingEquiv_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
    have he_eq (w : 𝕜) : algebraMap ℝ 𝕜 (e w) = w := by
      rw [← h_alg_symm, RingEquiv.symm_apply_apply]
    have hH_eq : H = H₀.map (algebraMap ℝ 𝕜) := by
      ext i j
      simp only [H₀, map_apply, he_eq]
    have hX_eq : X = X₀.map (algebraMap ℝ 𝕜) := by
      ext i j
      simp only [X₀, map_apply, he_eq]
    have h_star_triv (w : 𝕜) : star w = w := by
      have hw : w = (RCLike.re w : 𝕜) := by
        calc w = (RCLike.re w : 𝕜) + RCLike.im w * RCLike.I := (RCLike.re_add_im w).symm
          _ = (RCLike.re w : 𝕜) := by simp [hI0]
      nth_rw 1 [hw]
      rw [RCLike.star_def, RCLike.conj_ofReal, ← hw]
    have hH₀ : H₀.IsHermitian := by
      ext i j
      have hij := congr_fun₂ hH.eq i j
      simp only [H₀, conjTranspose_apply, map_apply, star_trivial, RCLike.star_def] at hij ⊢
      have hij' : H j i = H i j := by
        simpa only [← RCLike.star_def, h_star_triv] using hij
      exact congrArg e hij'
    have hX₀ : X₀.PosSemidef := by
      rw [← posSemidef_map_algebraMap_iff (𝕜 := 𝕜) X₀, ← hX_eq]
      exact hX
    have hC : (X₀.map (algebraMap ℝ ℂ)) ≤
        (spectrum ℝ (H₀.map (algebraMap ℝ ℂ))).ncard •
          (pinch (H₀.map (algebraMap ℝ ℂ)) (X₀.map (algebraMap ℝ ℂ))) :=
      le_nsmul_pinch_of_im_I_eq_one Complex.I_im
        (hH₀.map (algebraMap ℝ ℂ) fun r ↦ by simp)
        ((posSemidef_map_algebraMap_iff (𝕜 := ℂ) X₀).mpr hX₀)
    have hR_le : X₀ ≤ (spectrum ℝ H₀).ncard • pinch H₀ X₀ := by
      rw [Matrix.le_iff] at hC ⊢
      rw [spectrum_real_map_algebraMap, IsHermitian.pinch_map_ofReal hH₀ X₀] at hC
      have hsub :
          (spectrum ℝ H₀).ncard • (pinch H₀ X₀).map (algebraMap ℝ ℂ) -
            X₀.map (algebraMap ℝ ℂ) =
          ((spectrum ℝ H₀).ncard • pinch H₀ X₀ - X₀).map (algebraMap ℝ ℂ) := by
        ext i j
        change (spectrum ℝ H₀).ncard • algebraMap ℝ ℂ (pinch H₀ X₀ i j) -
            algebraMap ℝ ℂ (X₀ i j) =
          algebraMap ℝ ℂ ((spectrum ℝ H₀).ncard • pinch H₀ X₀ i j - X₀ i j)
        rw [map_sub, map_nsmul]
      rw [hsub, posSemidef_map_algebraMap_iff] at hC
      exact hC
    rw [Matrix.le_iff] at hR_le ⊢
    rw [hH_eq, hX_eq, spectrum_real_map_algebraMap, IsHermitian.pinch_map_ofReal hH₀ X₀]
    have hsub :
        (spectrum ℝ H₀).ncard • (pinch H₀ X₀).map (algebraMap ℝ 𝕜) -
          X₀.map (algebraMap ℝ 𝕜) =
        ((spectrum ℝ H₀).ncard • pinch H₀ X₀ - X₀).map (algebraMap ℝ 𝕜) := by
      ext i j
      change (spectrum ℝ H₀).ncard • algebraMap ℝ 𝕜 (pinch H₀ X₀ i j) -
          algebraMap ℝ 𝕜 (X₀ i j) =
        algebraMap ℝ 𝕜 ((spectrum ℝ H₀).ncard • pinch H₀ X₀ i j - X₀ i j)
      rw [map_sub, map_nsmul]
    rw [hsub, posSemidef_map_algebraMap_iff]
    exact hR_le
  · exact le_nsmul_pinch_of_im_I_eq_one hI1 hH hX

/-- **Loewner pinching bound (scaled form).** For every Hermitian matrix
$H \in \mathbb{K}^{d \times d}$ over an `RCLike` scalar field $\mathbb{K}$ and every positive
semidefinite matrix $X \in \mathbb{K}^{d \times d}$,
$$|\mathrm{spec}_{\mathbb{R}}(H)|^{-1} \cdot X \le E_H(X)$$
in the Loewner partial order (holding trivially when $d$ is empty, since $X = 0$). -/
theorem IsHermitian.smul_le_pinch {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    {H X : Matrix d d 𝕜} (hH : H.IsHermitian) (hX : X.PosSemidef) :
    ((spectrum ℝ H).ncard : ℝ)⁻¹ • X ≤ pinch H X := by
  by_cases hd : IsEmpty d
  · have hX0 : X = 0 := by ext i; exact isEmptyElim i
    rw [hX0, pinch_zero_right, smul_zero]
  have hne : Nonempty d := not_isEmpty_iff.mp hd
  have hm_pos : 0 < (spectrum ℝ H).ncard :=
    (Set.ncard_pos H.finite_real_spectrum).mpr
      ⟨_, hH.eigenvalues_mem_spectrum_real (Classical.arbitrary d)⟩
  have hm_real_pos : (0 : ℝ) < ((spectrum ℝ H).ncard : ℝ) :=
    Nat.cast_pos.mpr hm_pos
  have hnsmul := (Matrix.le_iff).mp (IsHermitian.le_nsmul_pinch hH hX)
  rw [Matrix.le_iff]
  have h_eq : pinch H X - ((spectrum ℝ H).ncard : ℝ)⁻¹ • X =
      ((spectrum ℝ H).ncard : ℝ)⁻¹ • ((spectrum ℝ H).ncard • pinch H X - X) := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_real_pos.ne', one_smul]
  rw [h_eq]
  exact hnsmul.smul (inv_nonneg.mpr hm_real_pos.le)

end LoewnerPinching

/-! ### 4. Kronecker Power Hermiticity, Unitarity, and Polynomial Spectrum Bounds -/

section KroneckerSpectrum

/-- Conjugate-transpose commutes with `Matrix.kroneckerPower`. -/
@[simp]
theorem conjTranspose_kroneckerPower {R m n : Type*} (κ : Type*) [CommMonoid R] [StarMul R]
    [Fintype κ] (A : Matrix m n R) :
    (A.kroneckerPower κ)ᴴ = Aᴴ.kroneckerPower κ := by
  ext v u
  simp only [conjTranspose_apply, kroneckerPower_apply]
  exact star_prod _ _

/-- The Kronecker power of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.kroneckerPower {R n : Type*} (κ : Type*) [CommMonoid R] [StarMul R]
    [Fintype κ] {A : Matrix n n R} (hA : A.IsHermitian) :
    (A.kroneckerPower κ).IsHermitian := by
  rw [IsHermitian, conjTranspose_kroneckerPower, hA.eq]

/-- The Kronecker power of a unitary matrix is unitary. -/
theorem unitary_kroneckerPower {R n κ : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {U : Matrix n n R} (hU : U ∈ unitaryGroup n R) :
    U.kroneckerPower κ ∈ unitaryGroup (κ → n) R := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kroneckerPower,
    ← kroneckerPower_mul]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  rw [hU, kroneckerPower_one]

private lemma spectrum_unitary_conj {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (W : unitaryGroup ι 𝕜) (M : Matrix ι ι 𝕜) :
    spectrum ℝ ((W : Matrix ι ι 𝕜) * M * star (W : Matrix ι ι 𝕜)) = spectrum ℝ M := by
  ext μ
  have hW_unit : IsUnit (W : Matrix ι ι 𝕜) :=
    ⟨Unitary.toUnits W, rfl⟩
  have hWs_unit : IsUnit (star (W : Matrix ι ι 𝕜)) :=
    ⟨(Unitary.toUnits W)⁻¹, rfl⟩
  have hsub : algebraMap ℝ (Matrix ι ι 𝕜) μ -
        (W : Matrix ι ι 𝕜) * M * star (W : Matrix ι ι 𝕜) =
      (W : Matrix ι ι 𝕜) * (algebraMap ℝ (Matrix ι ι 𝕜) μ - M) *
        star (W : Matrix ι ι 𝕜) := by
    symm
    calc (W : Matrix ι ι 𝕜) * (algebraMap ℝ (Matrix ι ι 𝕜) μ - M) * star (W : Matrix ι ι 𝕜)
        = (W : Matrix ι ι 𝕜) * (μ • (1 : Matrix ι ι 𝕜)) * star (W : Matrix ι ι 𝕜) -
            (W : Matrix ι ι 𝕜) * M * star (W : Matrix ι ι 𝕜) := by
          rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul]
      _ = μ • ((W : Matrix ι ι 𝕜) * 1 * star (W : Matrix ι ι 𝕜)) -
            (W : Matrix ι ι 𝕜) * M * star (W : Matrix ι ι 𝕜) := by
          rw [mul_smul_comm, smul_mul_assoc]
      _ = algebraMap ℝ (Matrix ι ι 𝕜) μ -
            (W : Matrix ι ι 𝕜) * M * star (W : Matrix ι ι 𝕜) := by
          rw [mul_one, Unitary.mul_star_self_of_mem W.2, Algebra.algebraMap_eq_smul_one]
  simp only [spectrum.mem_iff, hsub]
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp [hW_unit, hWs_unit]

private lemma spectrum_real_diagonal_ofReal {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (d : ι → ℝ) :
    spectrum ℝ (diagonal (RCLike.ofReal ∘ d) : Matrix ι ι 𝕜) = Set.range d := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
    not_not, Set.mem_range]
  have hsub : algebraMap ℝ (Matrix ι ι 𝕜) μ - diagonal (RCLike.ofReal ∘ d) =
      diagonal (fun i ↦ ((μ - d i : ℝ) : 𝕜)) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij, sub_smul]
  rw [hsub, det_diagonal, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, ← RCLike.algebraMap_eq_ofReal, map_eq_zero, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

/-- Exact real spectrum of a Kronecker power of a Hermitian matrix:
$\mathrm{spec}_{\mathbb{R}}(A^{\otimes \kappa}) =
\{\prod_{i \in \kappa} \lambda_{v(i)} : v \in n^\kappa\}$. -/
theorem IsHermitian.spectrum_kroneckerPower_eq {n 𝕜 κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    spectrum ℝ (A.kroneckerPower κ) =
      Set.range fun v : κ → n ↦ ∏ i : κ, hA.eigenvalues (v i) := by
  let U : unitaryGroup n 𝕜 := hA.eigenvectorUnitary
  let D : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = (U : Matrix n n 𝕜) * D * star (U : Matrix n n 𝕜) := hA.spectral_theorem
  have hA_pow : A.kroneckerPower κ =
      ((U : Matrix n n 𝕜).kroneckerPower κ) * (D.kroneckerPower κ) *
        star ((U : Matrix n n 𝕜).kroneckerPower κ) := by
    nth_rw 1 [hspec]
    rw [kroneckerPower_mul, kroneckerPower_mul, star_eq_conjTranspose,
      ← conjTranspose_kroneckerPower, ← star_eq_conjTranspose]
  have hW : (U : Matrix n n 𝕜).kroneckerPower κ ∈ unitaryGroup (κ → n) 𝕜 :=
    unitary_kroneckerPower U.2
  have hD_pow : D.kroneckerPower κ =
      diagonal (RCLike.ofReal ∘ fun v : κ → n ↦ ∏ i : κ, hA.eigenvalues (v i)) := by
    rw [kroneckerPower_diagonal]
    congr 1
    ext v
    simp only [Function.comp_apply, RCLike.ofReal_prod]
  rw [hA_pow, spectrum_unitary_conj ⟨(U : Matrix n n 𝕜).kroneckerPower κ, hW⟩, hD_pow,
    spectrum_real_diagonal_ofReal]

/-- Every real eigenvalue of the $m$-th Kronecker power $A^{\otimes m}$ of a Hermitian matrix $A$
is the product of an $m$-element multiset (`Sym`) of eigenvalues of $A$. -/
theorem IsHermitian.spectrum_kroneckerPower_subset {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℕ) :
    spectrum ℝ (A.kroneckerPower (Fin m)) ⊆
      Set.range fun s : Sym (spectrum ℝ A) m ↦
        ((s : Multiset (spectrum ℝ A)).map (Subtype.val : spectrum ℝ A → ℝ)).prod := by
  intro μ hμ
  rw [IsHermitian.spectrum_kroneckerPower_eq hA] at hμ
  obtain ⟨v, rfl⟩ := hμ
  let w : List.Vector (spectrum ℝ A) m :=
    List.Vector.ofFn fun i : Fin m ↦ ⟨hA.eigenvalues (v i), hA.eigenvalues_mem_spectrum_real _⟩
  refine ⟨Sym.ofVector w, ?_⟩
  change (((Sym.ofVector w : Sym (spectrum ℝ A) m) : Multiset (spectrum ℝ A)).map
    (Subtype.val : spectrum ℝ A → ℝ)).prod = _
  have hw_coe : ((Sym.ofVector w : Sym (spectrum ℝ A) m) : Multiset (spectrum ℝ A)) =
      Multiset.ofList w.toList := rfl
  rw [hw_coe, Multiset.map_coe, Multiset.prod_coe]
  dsimp only [w]
  rw [List.Vector.toList_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Sharp symmetric stars-and-bars bound on the number of distinct real eigenvalues of the
$m$-th Kronecker power $A^{\otimes m}$:
$|\mathrm{spec}_{\mathbb{R}}(A^{\otimes m})| \le
\binom{|\mathrm{spec}_{\mathbb{R}}(A)| + m - 1}{m}$. -/
theorem IsHermitian.spectrum_kroneckerPower_ncard_le_choose {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℕ) :
    (spectrum ℝ (A.kroneckerPower (Fin m))).ncard ≤
      ((spectrum ℝ A).ncard + m - 1).choose m := by
  classical
  let : Fintype (spectrum ℝ A) := A.finite_real_spectrum.fintype
  have hsub := IsHermitian.spectrum_kroneckerPower_subset hA m
  have hle1 : (spectrum ℝ (A.kroneckerPower (Fin m))).ncard ≤
      (Set.range fun s : Sym (spectrum ℝ A) m ↦
        ((s : Multiset (spectrum ℝ A)).map (Subtype.val : spectrum ℝ A → ℝ)).prod).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : (Set.range fun s : Sym (spectrum ℝ A) m ↦
      ((s : Multiset (spectrum ℝ A)).map (Subtype.val : spectrum ℝ A → ℝ)).prod).ncard ≤
      Fintype.card (Sym (spectrum ℝ A) m) := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hcard : Fintype.card (Sym (spectrum ℝ A) m) =
      ((spectrum ℝ A).ncard + m - 1).choose m := by
    rw [Sym.card_sym_eq_choose, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hle1.trans (hle2.trans_eq hcard)

private lemma choose_add_sub_one_le (k m : ℕ) :
    (k + m - 1).choose m ≤ (m + k - 1).choose (k - 1) := by
  cases k with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [zero_add, Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      exact Nat.zero_le _
  | succ k =>
    have h1 : k + 1 + m - 1 = k + m := by omega
    have h2 : m + (k + 1) - 1 = k + m := by omega
    have h3 : k + 1 - 1 = k := by omega
    rw [h1, h2, h3, Nat.choose_symm_add]

/-- Sharp stars-and-bars bound on the number of distinct real eigenvalues of $A^{\otimes m}$:
$|\mathrm{spec}_{\mathbb{R}}(A^{\otimes m})| \le
\binom{m + |\mathrm{spec}_{\mathbb{R}}(A)| - 1}{|\mathrm{spec}_{\mathbb{R}}(A)| - 1}$. -/
theorem IsHermitian.spectrum_kroneckerPower_ncard_le {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℕ) :
    (spectrum ℝ (A.kroneckerPower (Fin m))).ncard ≤
      (m + (spectrum ℝ A).ncard - 1).choose ((spectrum ℝ A).ncard - 1) :=
  (IsHermitian.spectrum_kroneckerPower_ncard_le_choose hA m).trans (choose_add_sub_one_le _ _)

/-- Dimension-based stars-and-bars bound on the number of distinct real eigenvalues of
$A^{\otimes m}$:
$|\mathrm{spec}_{\mathbb{R}}(A^{\otimes m})| \le \binom{m + |n| - 1}{|n| - 1}$. -/
theorem IsHermitian.spectrum_kroneckerPower_ncard_le_choose_card {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℕ) :
    (spectrum ℝ (A.kroneckerPower (Fin m))).ncard ≤
      (m + Fintype.card n - 1).choose (Fintype.card n - 1) := by
  have hspec_le : (spectrum ℝ A).ncard ≤ Fintype.card n := by
    rw [hA.spectrum_real_eq_range_eigenvalues, ← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hmono : ((spectrum ℝ A).ncard + m - 1).choose m ≤ (Fintype.card n + m - 1).choose m :=
    Nat.choose_le_choose m (by omega)
  exact ((IsHermitian.spectrum_kroneckerPower_ncard_le_choose hA m).trans hmono).trans
    (choose_add_sub_one_le _ _)

/-- Polynomial upper bound $(m + 1)^{|n|}$ on the number of distinct real eigenvalues of the
$m$-th Kronecker power $A^{\otimes m}$ of a Hermitian matrix $A \in \mathbb{K}^{n \times n}$. -/
theorem IsHermitian.spectrum_kroneckerPower_ncard_le_pow {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℕ) :
    (spectrum ℝ (A.kroneckerPower (Fin m))).ncard ≤ (m + 1) ^ Fintype.card n := by
  let d : ℕ := Fintype.card n
  have hspec_le : (spectrum ℝ A).ncard ≤ d := by
    rw [hA.spectrum_real_eq_range_eigenvalues, ← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hmono : ((spectrum ℝ A).ncard + m - 1).choose m ≤ (d + m - 1).choose m :=
    Nat.choose_le_choose m (by omega)
  have hsym : (d + m - 1).choose m ≤ (m + 1) ^ d := by
    let f : Sym (Fin d) m → (Fin d → Fin (m + 1)) := fun s i ↦
      ⟨Multiset.count i (s : Multiset (Fin d)),
        Nat.lt_succ_of_le ((Multiset.count_le_card i _).trans_eq s.card_coe)⟩
    have hf : Function.Injective f := by
      intro s₁ s₂ h
      apply Sym.coe_injective
      ext i
      exact congrArg Fin.val (congrFun h i)
    have hcard := Fintype.card_le_of_injective f hf
    simpa [Sym.card_sym_eq_choose, Fintype.card_fin] using hcard
  exact ((IsHermitian.spectrum_kroneckerPower_ncard_le_choose hA m).trans hmono).trans hsym

end KroneckerSpectrum

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $2 \times 2$ Kronecker-power sharpness witness: for $A = \mathrm{diag}(1, 2)$,
$A^{\otimes 2}$ has distinct real eigenvalues $\{1, 2, 4\}$ of cardinality $3$, attaining equality
in `PaperLib.Matrix.IsHermitian.spectrum_kroneckerPower_ncard_le`. -/
theorem kroneckerPower_diagonal_fin_two_ncard_eq_three :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    A.IsHermitian ∧ (spectrum ℝ A).ncard = 2 ∧
      (spectrum ℝ (A.kroneckerPower (Fin 2))).ncard = 3 ∧
      (2 + (spectrum ℝ A).ncard - 1).choose ((spectrum ℝ A).ncard - 1) = 3 := by
  intro A
  have hA : A.IsHermitian := isHermitian_diagonal _
  have hspA : spectrum ℝ A = {1, 2} := by
    have hD : A = diagonal (RCLike.ofReal ∘ (![1, 2] : Fin 2 → ℝ)) := by
      dsimp only [A]
      simp [RCLike.ofReal_real_eq_id]
    rw [hD, spectrum_real_diagonal_ofReal]
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> (rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm])
  have hncA : (spectrum ℝ A).ncard = 2 := by
    have hs2 : (({1, 2} : Finset ℝ) : Set ℝ) = {1, 2} := by ext x; simp
    rw [hspA, ← hs2, Set.ncard_coe_finset]
    norm_num
  have hspK : spectrum ℝ (A.kroneckerPower (Fin 2)) = {1, 2, 4} := by
    have hD : A = diagonal (RCLike.ofReal ∘ (![1, 2] : Fin 2 → ℝ)) := by
      dsimp only [A]
      simp [RCLike.ofReal_real_eq_id]
    rw [hD, kroneckerPower_diagonal]
    have hmap : (diagonal fun v : Fin 2 → Fin 2 ↦
        ∏ i : Fin 2, (RCLike.ofReal (K := ℝ) ∘ (![1, 2] : Fin 2 → ℝ)) (v i)) =
        diagonal (RCLike.ofReal (K := ℝ) ∘ fun v : Fin 2 → Fin 2 ↦
          ∏ i : Fin 2, (![1, 2] : Fin 2 → ℝ) (v i)) := by
      simp [RCLike.ofReal_real_eq_id]
    rw [hmap, spectrum_real_diagonal_ofReal]
    ext x
    simp only [Set.mem_range, Fin.prod_univ_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl⟩
      have h0 : v 0 = 0 ∨ v 0 = 1 := by omega
      have h1 : v 1 = 0 ∨ v 1 = 1 := by omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1]; norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨![0, 0], by norm_num⟩
      · exact ⟨![0, 1], by norm_num⟩
      · exact ⟨![1, 1], by norm_num⟩
  have hncK : (spectrum ℝ (A.kroneckerPower (Fin 2))).ncard = 3 := by
    have hs3 : (({1, 2, 4} : Finset ℝ) : Set ℝ) = {1, 2, 4} := by ext x; simp
    rw [hspK, ← hs3, Set.ncard_coe_finset]
    norm_num
  refine ⟨hA, hncA, hncK, ?_⟩
  rw [hncA]
  norm_num

/-- Sharpness witness for `PaperLib.Matrix.IsHermitian.le_nsmul_pinch` and
`PaperLib.Matrix.IsHermitian.smul_le_pinch` on $2 \times 2$ real matrices: for
$H = \mathrm{diag}(1, 2)$ and the rank-one positive semidefinite matrix
$X = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, $|\mathrm{spec}_{\mathbb{R}}(H)| = 2$,
$E_H(X) = I_2$, and equality $X \le 2 I_2$ holds with kernel vector $(1, -1)$ on the boundary. -/
private theorem pinch_fin_two_loewner_sharp_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ 1
    H.IsHermitian ∧ X.PosSemidef ∧ (spectrum ℝ H).ncard = 2 ∧
      pinch H X = 1 ∧ (2 : ℝ)⁻¹ • X ≤ pinch H X ∧ X ≤ (2 : ℕ) • pinch H X := by
  intro H X
  have hH : H.IsHermitian := isHermitian_diagonal _
  have hX : X.PosSemidef := by
    have hX_eq : X = vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (star fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j; simp [X, vecMulVec_apply]
    rw [hX_eq]
    exact posSemidef_vecMulVec_self_star _
  have hsp : spectrum ℝ H = {1, 2} := by
    have hD : H = diagonal (RCLike.ofReal ∘ (![1, 2] : Fin 2 → ℝ)) := by
      dsimp only [H]
      simp [RCLike.ofReal_real_eq_id]
    rw [hD, spectrum_real_diagonal_ofReal]
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> (rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm])
  have hnc : (spectrum ℝ H).ncard = 2 := by
    have hs2 : (({1, 2} : Finset ℝ) : Set ℝ) = {1, 2} := by ext x; simp
    rw [hsp, ← hs2, Set.ncard_coe_finset]
    norm_num
  have hpinch : pinch H X = 1 := by
    have hD : H = diagonal (RCLike.ofReal ∘ (![1, 2] : Fin 2 → ℝ)) := by
      dsimp only [H]
      simp [RCLike.ofReal_real_eq_id]
    have hinj : Function.Injective (![1, 2] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [hD, pinch_diagonal_of_injective hinj X]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have h1 := IsHermitian.smul_le_pinch hH hX
  have h2 := IsHermitian.le_nsmul_pinch hH hX
  rw [hnc] at h1 h2
  exact ⟨hH, hX, hnc, hpinch, h1, h2⟩

end Witnesses

end PaperLib.Matrix
