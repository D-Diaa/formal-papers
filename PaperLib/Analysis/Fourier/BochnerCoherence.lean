module

public import PaperLib.Analysis.Fourier.FresnelPropagator
public import TauCeti.Analysis.Bochner.Fourier.Convention
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Convolution

/-!
# Bochner–Fourier Positive-Semidefinite Kernels, Coherence Invariance, and Spectral Contraction

On a finite-dimensional real inner product space $E$ with Lebesgue measure, an integrable real
spectral density $g \in L^1(E; \mathbb{R})$ generates the translation-invariant Bochner--Fourier
coherence kernel $K_g(x, y) = (\mathcal{F} g)(x - y)
= \int_E e^{-2\pi i \langle \xi, x - y \rangle} g(\xi)\,\mathrm{d}\xi$. We establish Hermitian
symmetry, diagonal trace, finite-configuration positive semidefiniteness, and continuous Fubini
quadratic-form positivity for $g \ge 0$; prove stationary mutual-coherence invariance under unitary
Fourier multipliers and four-point Gaussian-regularized Fresnel propagation as
$\varepsilon \to 0^+$; and derive the $L^2$ Schur norm bound and $[0, 1]$ eigenvalue containment for
Hermitian positive-semidefinite $L^1$ convolution operators.

## Main declarations

* `MeasureTheory.fourierSpectrumKernel`, `MeasureTheory.fourierSpectrumKernel_hermitian`,
  `MeasureTheory.fourierSpectrumKernel_diag`,
  `MeasureTheory.isPositiveDefiniteSub_fourierSpectrumKernel`,
  `MeasureTheory.posSemidef_fourierSpectrumKernel`,
  `MeasureTheory.integral_conj_mul_fourierSpectrumKernel`,
  `MeasureTheory.integral_conj_mul_fourierSpectrumKernel_nonneg`: Bochner--Fourier coherence kernel,
  Hermitian symmetry, diagonal evaluation, finite-configuration positive semidefiniteness, and
  continuous double-integral Parseval positivity.
* `MeasureTheory.kernelConvOp`, `MeasureTheory.memLp_top_fourier`,
  `MeasureTheory.convMultiplierCLM`, `MeasureTheory.coeFn_convMultiplierCLM_toLp`: pointwise
  convolution and bounded $L^2$ multiplier.
* `MeasureTheory.norm_sq_mul_spectrum_eq`,
  `MeasureTheory.stationaryCoherence_unitaryMultiplier_invariant`,
  `MeasureTheory.stationaryCoherence_fourierSpectrumKernel_invariant`,
  `MeasureTheory.integral_fourPoint_fourierSpectrumKernel`: spectral invariance and mutual-coherence
  conservation under unitary Fourier multipliers.
* `MeasureTheory.fresnelRegKernel`, `MeasureTheory.integrable_fresnelRegKernel`,
  `MeasureTheory.fourier_fresnelRegKernel`, `MeasureTheory.norm_fourier_fresnelRegKernel_le_one`,
  `MeasureTheory.tendsto_fourier_fresnelRegKernel`,
  `MeasureTheory.tendsto_fresnelFourPoint_fourierSpectrumKernel`: Gaussian-regularized Fresnel
  kernels, uniform unit Fourier bound, and four-point coherence convergence as
  $\varepsilon \to 0^+$.
* `MeasureTheory.norm_kernelConvOp_L2_le`, `MeasureTheory.opNorm_convMultiplierCLM_le`,
  `MeasureTheory.fourier_im_eq_zero_of_conj_neg`, `MeasureTheory.fourier_eq_re_of_conj_neg`,
  `MeasureTheory.eigenvalue_bounds_of_posSemidef_schur`: $L^2$ Schur contraction and real $[0, 1]$
  eigenvalue localization for Hermitian positive-semidefinite $L^1$ convolution operators.
* `MeasureTheory.fresnelMultiplierCLM_stationaryCoherence_invariant`,
  `MeasureTheory.gaussianSpectrum`, `MeasureTheory.fourierSpectrumKernel_gaussianSpectrum`,
  `MeasureTheory.schurGaussianKernel`: paraxial Fresnel multiplier and Gaussian Schur benchmarks.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter
open scoped ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace MeasureTheory

private def fourierPhase (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

private theorem fourierPhase_add (s t : ℝ) :
    fourierPhase (s + t) = fourierPhase s * fourierPhase t := by
  simp only [fourierPhase, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem conj_fourierPhase (t : ℝ) :
    starRingEnd ℂ (fourierPhase t) = fourierPhase (-t) := by
  simp only [fourierPhase, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

private theorem norm_fourierPhase (t : ℝ) : ‖fourierPhase t‖ = 1 := Circle.norm_coe _

private theorem continuous_fourierPhase : Continuous fourierPhase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

private theorem fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    Real.fourierChar t • z = fourierPhase t * z := Circle.smul_def _ z

/-! ### Bochner–Fourier positive-semidefinite coherence kernels -/

section FourierSpectrumKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Translation-invariant Bochner--Fourier coherence kernel `K_g(x, y) = 𝓕 g (x - y)` attached to a
real-valued spectral density `g : E → ℝ`. -/
def fourierSpectrumKernel (g : E → ℝ) (x y : E) : ℂ :=
  𝓕 (fun ξ : E ↦ (g ξ : ℂ)) (x - y)

/-- Definitional unfolding of `fourierSpectrumKernel`. -/
theorem fourierSpectrumKernel_def (g : E → ℝ) (x y : E) :
    fourierSpectrumKernel g x y = 𝓕 (fun ξ : E ↦ (g ξ : ℂ)) (x - y) := rfl

/-- Evaluation formula for `fourierSpectrumKernel`. -/
@[simp, grind =]
theorem fourierSpectrumKernel_apply (g : E → ℝ) (x y : E) :
    fourierSpectrumKernel g x y = 𝓕 (fun ξ : E ↦ (g ξ : ℂ)) (x - y) := rfl

/-- Joint continuity of `fourierSpectrumKernel g` on `E × E` for integrable `g : E → ℝ`. -/
theorem continuous_fourierSpectrumKernel {g : E → ℝ} (hg : Integrable g) :
    Continuous (fun p : E × E ↦ fourierSpectrumKernel g p.1 p.2) :=
  hg.ofReal.continuous_fourier.comp (continuous_fst.sub continuous_snd)

/-- Hermitian symmetry `conj (fourierSpectrumKernel g y x) = fourierSpectrumKernel g x y` for
integrable `g : E → ℝ`. -/
theorem fourierSpectrumKernel_hermitian {g : E → ℝ} (hg : Integrable g) (x y : E) :
    starRingEnd ℂ (fourierSpectrumKernel g y x) = fourierSpectrumKernel g x y := by
  rw [fourierSpectrumKernel_def, fourierSpectrumKernel_def, Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable fun ξ : E ↦ Real.fourierChar (-⟪ξ, y - x⟫_ℝ) • (g ξ : ℂ) :=
    (Real.fourierIntegral_convergent_iff (y - x)).2 hg.ofReal
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourierChar_smul_eq, fourierChar_smul_eq, map_mul, conj_fourierPhase, Complex.conj_ofReal]
  congr 1
  rw [inner_sub_right, inner_sub_right]
  ring_nf

/-- Diagonal evaluation `fourierSpectrumKernel g x x = ∫ ξ, g ξ`. -/
theorem fourierSpectrumKernel_diag {g : E → ℝ} (x : E) :
    fourierSpectrumKernel g x x = ((∫ ξ, g ξ : ℝ) : ℂ) := by
  rw [fourierSpectrumKernel_def, sub_self, Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    integral_complex_ofReal]

/-- Subtraction-form positive definiteness of `u ↦ 𝓕 (fun ξ ↦ (g ξ : ℂ)) u` for nonnegative
integrable `g : E → ℝ`. -/
theorem isPositiveDefiniteSub_fourierSpectrumKernel {g : E → ℝ} (hg : Integrable g)
    (hg_nonneg : ∀ ξ, 0 ≤ g ξ) :
    TauCeti.IsPositiveDefiniteSub (fun u : E ↦ 𝓕 (fun ξ : E ↦ (g ξ : ℂ)) u) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hint : ∀ i j : Fin n, Integrable fun ξ : E ↦
      c i * starRingEnd ℂ (c j) * (Real.fourierChar (-⟪ξ, v i - v j⟫_ℝ) • (g ξ : ℂ)) :=
    fun i j ↦ ((Real.fourierIntegral_convergent_iff (v i - v j)).2 hg.ofReal).const_mul _
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * starRingEnd ℂ (c j) * 𝓕 (fun ξ : E ↦ (g ξ : ℂ)) (v i - v j)) =
      ((∫ ξ : E, ‖∑ i : Fin n, c i * fourierPhase (-⟪ξ, v i⟫_ℝ)‖ ^ 2 * g ξ : ℝ) : ℂ) := by
    calc ∑ i : Fin n, ∑ j : Fin n,
          c i * starRingEnd ℂ (c j) * 𝓕 (fun ξ : E ↦ (g ξ : ℂ)) (v i - v j)
        = ∑ i : Fin n, ∑ j : Fin n, ∫ ξ : E,
            c i * starRingEnd ℂ (c j) * (Real.fourierChar (-⟪ξ, v i - v j⟫_ℝ) • (g ξ : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Real.fourier_eq, integral_const_mul]
      _ = ∫ ξ : E, ∑ i : Fin n, ∑ j : Fin n,
            c i * starRingEnd ℂ (c j) * (Real.fourierChar (-⟪ξ, v i - v j⟫_ℝ) • (g ξ : ℂ)) := by
          simp_rw [← integral_finsetSum _ fun j _ ↦ hint _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      _ = ∫ ξ : E, ((‖∑ i : Fin n, c i * fourierPhase (-⟪ξ, v i⟫_ℝ)‖ ^ 2 *
            g ξ : ℝ) : ℂ) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          set z : ℂ := ∑ i : Fin n, c i * fourierPhase (-⟪ξ, v i⟫_ℝ)
          have hprod : z * starRingEnd ℂ z = ∑ i : Fin n, ∑ j : Fin n,
              c i * starRingEnd ℂ (c j) * fourierPhase (-⟪ξ, v i - v j⟫_ℝ) := by
            dsimp only [z]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, conj_fourierPhase]
            have hchar : fourierPhase (-⟪ξ, v i⟫_ℝ) * fourierPhase (- -⟪ξ, v j⟫_ℝ) =
                fourierPhase (-⟪ξ, v i - v j⟫_ℝ) := by
              rw [← fourierPhase_add, inner_sub_right]; ring_nf
            rw [← hchar]; ring
          have hnsq : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj']; push_cast; rfl
          rw [Complex.ofReal_mul, ← hnsq, hprod, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fourierChar_smul_eq]; ring
      _ = ((∫ ξ : E, ‖∑ i : Fin n, c i * fourierPhase (-⟪ξ, v i⟫_ℝ)‖ ^ 2 *
            g ξ : ℝ) : ℂ) := integral_complex_ofReal
  rw [hsum]
  exact Complex.nonneg_iff.mpr
    ⟨integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (hg_nonneg ξ), rfl⟩

/-- Finite-configuration positive semidefiniteness of `fourierSpectrumKernel g` for nonnegative
integrable `g : E → ℝ`. -/
theorem posSemidef_fourierSpectrumKernel {g : E → ℝ} (hg : Integrable g)
    (hg_nonneg : ∀ ξ, 0 ≤ g ξ) {n : ℕ} (x : Fin n → E) :
    Matrix.PosSemidef (fun i j ↦ fourierSpectrumKernel g (x i) (x j)) :=
  (TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp
    (isPositiveDefiniteSub_fourierSpectrumKernel hg hg_nonneg)).submatrix x

/-- Two-function Fubini--Parseval identity for `fourierSpectrumKernel g`:
`∫ x, ∫ y, conj(ψ₁ x) * fourierSpectrumKernel g x y * ψ₂ y =
∫ ξ, g ξ * conj(𝓕 ψ₁ (-ξ)) * 𝓕 ψ₂ (-ξ)`. -/
theorem integral_conj_mul_fourierSpectrumKernel_pair {g : E → ℝ} (hg : Integrable g)
    {ψ₁ ψ₂ : E → ℂ} (hψ₁ : Integrable ψ₁) (hψ₂ : Integrable ψ₂) :
    ∫ x, ∫ y, starRingEnd ℂ (ψ₁ x) * fourierSpectrumKernel g x y * ψ₂ y =
      ∫ ξ, (g ξ : ℂ) * starRingEnd ℂ (𝓕 ψ₁ (-ξ)) * 𝓕 ψ₂ (-ξ) := by
  let F : E → E → E → ℂ := fun x y ξ ↦
    starRingEnd ℂ (ψ₁ x) * (fourierPhase (-⟪ξ, x - y⟫_ℝ) * (g ξ : ℂ)) * ψ₂ y
  have hF_swap : ∀ x : E, (∫ y, ∫ ξ, F x y ξ) = ∫ ξ, ∫ y, F x y ξ := fun x ↦ by
    refine integral_integral_swap ?_
    refine ((hψ₂.norm.const_mul ‖ψ₁ x‖).mul_prod hg.norm).mono' ?_
      (.of_forall fun ⟨y, ξ⟩ ↦ ?_)
    · have hc : Continuous fun p : E × E ↦ fourierPhase (-⟪p.2, x - p.1⟫_ℝ) :=
        continuous_fourierPhase.comp
          (continuous_snd.inner (continuous_const.sub continuous_fst)).neg
      exact ((aestronglyMeasurable_const.mul
        (hc.aestronglyMeasurable.mul hg.ofReal.aestronglyMeasurable.comp_snd)).mul
          hψ₂.aestronglyMeasurable.comp_fst)
    · dsimp only [F, Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_fourierPhase, one_mul,
        Complex.norm_real]
      exact le_of_eq (by ring)
  have h_inner_y : ∀ x y : E, (∫ ξ, F x y ξ) =
      starRingEnd ℂ (ψ₁ x) * fourierSpectrumKernel g x y * ψ₂ y := fun x y ↦ by
    have hrew : (fun ξ ↦ F x y ξ) = fun ξ ↦
        (starRingEnd ℂ (ψ₁ x) * ψ₂ y) * (Real.fourierChar (-⟪ξ, x - y⟫_ℝ) • (g ξ : ℂ)) :=
      funext fun ξ ↦ by dsimp only [F]; rw [fourierChar_smul_eq]; ring
    rw [hrew, integral_const_mul, ← Real.fourier_eq, ← fourierSpectrumKernel_def]; ring
  have h_inner_ξ : ∀ x ξ : E, (∫ y, F x y ξ) =
      (g ξ : ℂ) * (starRingEnd ℂ (ψ₁ x) * fourierPhase (-⟪ξ, x⟫_ℝ)) * 𝓕 ψ₂ (-ξ) := fun x ξ ↦ by
    have hrew : (fun y ↦ F x y ξ) = fun y ↦
        ((g ξ : ℂ) * (starRingEnd ℂ (ψ₁ x) * fourierPhase (-⟪ξ, x⟫_ℝ))) *
          (Real.fourierChar (-⟪y, -ξ⟫_ℝ) • ψ₂ y) := funext fun y ↦ by
      have hchar : fourierPhase (-⟪ξ, x - y⟫_ℝ) =
          fourierPhase (-⟪ξ, x⟫_ℝ) * fourierPhase (-⟪y, -ξ⟫_ℝ) := by
        rw [← fourierPhase_add, inner_sub_right, inner_neg_right, real_inner_comm y ξ]; ring_nf
      dsimp only [F]; rw [hchar, fourierChar_smul_eq]; ring
    rw [hrew, integral_const_mul, ← Real.fourier_eq]
  simp_rw [← h_inner_y, hF_swap, h_inner_ξ]
  let G : E × E → ℂ := fun p ↦
    (g p.2 : ℂ) * (starRingEnd ℂ (ψ₁ p.1) * fourierPhase (-⟪p.2, p.1⟫_ℝ)) * 𝓕 ψ₂ (-p.2)
  have hG_int : Integrable G (volume.prod volume) := by
    refine (hψ₁.norm.mul_prod (hg.norm.const_mul (∫ z, ‖ψ₂ z‖))).mono' ?_
      (.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    · have hc : Continuous fun p : E × E ↦ fourierPhase (-⟪p.2, p.1⟫_ℝ) :=
        continuous_fourierPhase.comp (continuous_snd.inner continuous_fst).neg
      exact ((hg.ofReal.aestronglyMeasurable.comp_snd.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable hψ₁.aestronglyMeasurable).comp_fst.mul
          hc.aestronglyMeasurable)).mul
        (hψ₂.continuous_fourier.comp continuous_neg).aestronglyMeasurable.comp_snd)
    · dsimp only [G, Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
        norm_fourierPhase, mul_one]
      have hbd : ‖𝓕 ψ₂ (-ξ)‖ ≤ ∫ z, ‖ψ₂ z‖ := Real.norm_fourier_le_integral_norm ψ₂ (-ξ)
      calc ‖g ξ‖ * ‖ψ₁ x‖ * ‖𝓕 ψ₂ (-ξ)‖
          ≤ ‖g ξ‖ * ‖ψ₁ x‖ * (∫ z, ‖ψ₂ z‖) := by gcongr
        _ = ‖ψ₁ x‖ * ((∫ z, ‖ψ₂ z‖) * ‖g ξ‖) := by ring
  rw [integral_integral_swap hG_int]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [G]
  have hrew : (fun x ↦
      (g ξ : ℂ) * (starRingEnd ℂ (ψ₁ x) * fourierPhase (-⟪ξ, x⟫_ℝ)) * 𝓕 ψ₂ (-ξ)) =
      fun x ↦ ((g ξ : ℂ) * 𝓕 ψ₂ (-ξ)) *
        starRingEnd ℂ (Real.fourierChar (-⟪x, -ξ⟫_ℝ) • ψ₁ x) := funext fun x ↦ by
    have hconj : starRingEnd ℂ (fourierPhase (-⟪x, -ξ⟫_ℝ)) = fourierPhase (-⟪ξ, x⟫_ℝ) := by
      rw [conj_fourierPhase, inner_neg_right, real_inner_comm x ξ]; ring_nf
    rw [fourierChar_smul_eq, map_mul, hconj]; ring
  rw [hrew, integral_const_mul, integral_conj, ← Real.fourier_eq]; ring

/-- Continuous Fubini--Parseval identity for `fourierSpectrumKernel g`:
`∫ x, ∫ y, conj(ψ x) * fourierSpectrumKernel g x y * ψ y = ∫ ξ, g ξ * ‖𝓕 ψ (-ξ)‖ ^ 2`. -/
theorem integral_conj_mul_fourierSpectrumKernel {g : E → ℝ} (hg : Integrable g)
    {ψ : E → ℂ} (hψ : Integrable ψ) :
    ∫ x, ∫ y, starRingEnd ℂ (ψ x) * fourierSpectrumKernel g x y * ψ y =
      ((∫ ξ, g ξ * ‖𝓕 ψ (-ξ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_conj_mul_fourierSpectrumKernel_pair hg hψ hψ]
  have hrew : (fun ξ ↦ (g ξ : ℂ) * starRingEnd ℂ (𝓕 ψ (-ξ)) * 𝓕 ψ (-ξ)) =
      fun ξ ↦ ((g ξ * ‖𝓕 ψ (-ξ)‖ ^ 2 : ℝ) : ℂ) := funext fun ξ ↦ by
    have hnsq : 𝓕 ψ (-ξ) * starRingEnd ℂ (𝓕 ψ (-ξ)) = ((‖𝓕 ψ (-ξ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']; push_cast; rfl
    rw [Complex.ofReal_mul, ← hnsq]; ring
  rw [hrew, integral_complex_ofReal]

/-- Nonnegativity of the real part of the double integral against `fourierSpectrumKernel g`
when `g ≥ 0`. -/
theorem re_integral_conj_mul_fourierSpectrumKernel_nonneg {g : E → ℝ} (hg : Integrable g)
    (hg_nonneg : ∀ ξ, 0 ≤ g ξ) {ψ : E → ℂ} (hψ : Integrable ψ) :
    0 ≤ (∫ x, ∫ y, starRingEnd ℂ (ψ x) * fourierSpectrumKernel g x y * ψ y).re := by
  rw [integral_conj_mul_fourierSpectrumKernel hg hψ, Complex.ofReal_re]
  exact integral_nonneg fun ξ ↦ mul_nonneg (hg_nonneg ξ) (sq_nonneg _)

/-- Vanishing of the imaginary part of the double integral against `fourierSpectrumKernel g`. -/
theorem im_integral_conj_mul_fourierSpectrumKernel_eq_zero {g : E → ℝ} (hg : Integrable g)
    {ψ : E → ℂ} (hψ : Integrable ψ) :
    (∫ x, ∫ y, starRingEnd ℂ (ψ x) * fourierSpectrumKernel g x y * ψ y).im = 0 := by
  rw [integral_conj_mul_fourierSpectrumKernel hg hψ, Complex.ofReal_im]

/-- Continuous double-integral positive semidefiniteness of `fourierSpectrumKernel g`: for
integrable `g ≥ 0` and integrable `ψ`, the double integral has nonnegative real part and zero
imaginary part. -/
theorem integral_conj_mul_fourierSpectrumKernel_nonneg {g : E → ℝ} (hg : Integrable g)
    (hg_nonneg : ∀ ξ, 0 ≤ g ξ) {ψ : E → ℂ} (hψ : Integrable ψ) :
    0 ≤ (∫ x, ∫ y, starRingEnd ℂ (ψ x) * fourierSpectrumKernel g x y * ψ y).re ∧
      (∫ x, ∫ y, starRingEnd ℂ (ψ x) * fourierSpectrumKernel g x y * ψ y).im = 0 :=
  ⟨re_integral_conj_mul_fourierSpectrumKernel_nonneg hg hg_nonneg hψ,
    im_integral_conj_mul_fourierSpectrumKernel_eq_zero hg hψ⟩

end FourierSpectrumKernel

/-! ### Convolution multipliers and stationary coherence invariance -/

section StationaryCoherence

/-- Spectral invariance: multiplying `g : E → ℝ` by `‖m ξ‖ ^ 2` for a unit-modulus symbol `m`
leaves `g` unchanged. -/
theorem norm_sq_mul_spectrum_eq {E : Type*} {m : E → ℂ} (hm : ∀ ξ, ‖m ξ‖ = 1)
    (g : E → ℝ) (ξ : E) :
    ‖m ξ‖ ^ 2 * g ξ = g ξ := by
  rw [hm ξ, one_pow, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise convolution operator `(K * u)(x) = ∫ y, K (x - y) * u y`. -/
def kernelConvOp (K : E → ℂ) (u : E → ℂ) (x : E) : ℂ := ∫ y, K (x - y) * u y

/-- Definitional unfolding of `kernelConvOp`. -/
theorem kernelConvOp_def (K u : E → ℂ) (x : E) :
    kernelConvOp K u x = ∫ y, K (x - y) * u y := rfl

/-- Evaluation formula for `kernelConvOp`. -/
@[simp, grind =]
theorem kernelConvOp_apply (K u : E → ℂ) (x : E) :
    kernelConvOp K u x = ∫ y, K (x - y) * u y := rfl

/-- `kernelConvOp K u` agrees with Mathlib's convolution `K ⋆[ContinuousLinearMap.mul ℂ ℂ] u`. -/
theorem kernelConvOp_eq_convolution (K u : E → ℂ) :
    kernelConvOp K u = K ⋆[ContinuousLinearMap.mul ℂ ℂ] u := by
  ext x; rw [kernelConvOp_def, convolution_mul_swap]

/-- The Fourier transform `𝓕 K` of an integrable kernel `K : E → ℂ` belongs to `L^∞(E; ℂ)`. -/
theorem memLp_top_fourier (K : E → ℂ) (hK : Integrable K) :
    MemLp (𝓕 K) ∞ (volume : Measure E) :=
  memLp_top_of_bound hK.continuous_fourier.aestronglyMeasurable (∫ y, ‖K y‖)
    (ae_of_all _ (Real.norm_fourier_le_integral_norm K))

/-- The `L^∞` norm of `𝓕 K` is bounded by `∫ y, ‖K y‖`. -/
theorem norm_toLp_fourier_le (K : E → ℂ) (hK : Integrable K) :
    ‖(memLp_top_fourier K hK).toLp (𝓕 K)‖ ≤ ∫ y, ‖K y‖ := by
  have hC : 0 ≤ ∫ y, ‖K y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Lp.norm_def, eLpNorm_congr_ae (memLp_top_fourier K hK).coeFn_toLp,
    eLpNorm_exponent_top hK.continuous_fourier.aestronglyMeasurable]
  have hess : eLpNormEssSup (𝓕 K) volume ≤ ENNReal.ofReal (∫ y, ‖K y‖) :=
    eLpNormEssSup_le_of_ae_bound (ae_of_all _ (Real.norm_fourier_le_integral_norm K))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hC)

/-- Bounded `L²` Fourier-multiplier operator `T_K = 𝓕⁻ (𝓕 K · 𝓕 u)` for integrable `K : E → ℂ`. -/
def convMultiplierCLM (K : E → ℂ) (hK : Integrable K) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  MeasureTheory.Lp.fourierMultiplierCLM ℂ ((memLp_top_fourier K hK).toLp (𝓕 K))

/-- Definitional unfolding of `convMultiplierCLM`. -/
theorem convMultiplierCLM_def (K : E → ℂ) (hK : Integrable K) :
    convMultiplierCLM K hK =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ ((memLp_top_fourier K hK).toLp (𝓕 K)) := rfl

/-- On `L¹(E; ℂ) ∩ L²(E; ℂ)`, `convMultiplierCLM K hK` agrees almost everywhere with
`kernelConvOp K`. -/
theorem coeFn_convMultiplierCLM_toLp {K : E → ℂ} (hK : Integrable K)
    {u : E → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    (⇑(convMultiplierCLM K hK (hu₂.toLp u)) : E → ℂ) =ᵐ[volume] kernelConvOp K u := by
  have hconv₁ : Integrable (kernelConvOp K u) := by
    rw [kernelConvOp_eq_convolution]
    exact hK.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hu₁
  have hconv₂ : MemLp (kernelConvOp K u) 2 := by
    rw [kernelConvOp_eq_convolution, memLp_iff]
    have h_enorm := eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
      hK.aestronglyMeasurable hu₂.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hK_top : eLpNorm K 1 volume < ⊤ := (memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top
    have hu_top : eLpNorm u 2 volume < ⊤ := hu₂.eLpNorm_lt_top
    exact h_enorm.trans_lt (by finiteness)
  have hmult : convMultiplierCLM K hK (hu₂.toLp u) = hconv₂.toLp (kernelConvOp K u) := by
    rw [convMultiplierCLM_def]
    apply (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).injective
    change 𝓕 (MeasureTheory.Lp.fourierMultiplierCLM ℂ
        ((memLp_top_fourier K hK).toLp (𝓕 K)) (hu₂.toLp u)) =
      𝓕 (hconv₂.toLp (kernelConvOp K u))
    rw [MeasureTheory.Lp.fourier_fourierMultiplierCLM]
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2)
        ((memLp_top_fourier K hK).toLp (𝓕 K)) (𝓕 (hu₂.toLp u)),
      (memLp_top_fourier K hK).coeFn_toLp, hu₁.coeFn_fourier_toLp hu₂,
      hconv₁.coeFn_fourier_toLp hconv₂] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply', h₂, h₃, h₄, smul_eq_mul, kernelConvOp_eq_convolution,
      Real.fourier_mul_convolution_eq hK hu₁ ξ]
  rw [hmult]
  exact hconv₂.coeFn_toLp

/-- Every measurable unit-modulus symbol `m : E → ℂ` (`∀ ξ, ‖m ξ‖ = 1`) lies in `L^∞(E; ℂ)`. -/
theorem memLp_top_of_norm_eq_one {m : E → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm : ∀ ξ, ‖m ξ‖ = 1) :
    MemLp m ∞ (volume : Measure E) :=
  memLp_top_of_bound hm_meas 1 (ae_of_all _ fun ξ ↦ (hm ξ).le)

/-- Coherence kernel invariance under unit-modulus spectral scaling `ξ ↦ ‖m ξ‖ ^ 2 * g ξ`. -/
theorem fourierSpectrumKernel_norm_sq_mul_eq {m : E → ℂ} (hm : ∀ ξ, ‖m ξ‖ = 1)
    (g : E → ℝ) (x y : E) :
    fourierSpectrumKernel (fun ξ ↦ ‖m ξ‖ ^ 2 * g ξ) x y = fourierSpectrumKernel g x y := by
  simp_rw [norm_sq_mul_spectrum_eq hm]

/-- Conjugating any `L²` Fourier multiplier `T_k` by a unitary Fourier multiplier `T_m`
(`∀ᵐ ξ, ‖m ξ‖ = 1`) preserves `⟪u, T_k u⟫`. -/
theorem inner_fourierMultiplierCLM_unitary_conj
    {m k : Lp ℂ ∞ (volume : Measure E)} (hm : ∀ᵐ ξ, ‖m ξ‖ = 1)
    (u : Lp ℂ 2 (volume : Measure E)) :
    inner ℂ (MeasureTheory.Lp.fourierMultiplierCLM ℂ m u)
        (MeasureTheory.Lp.fourierMultiplierCLM ℂ k
          (MeasureTheory.Lp.fourierMultiplierCLM ℂ m u)) =
      inner ℂ u (MeasureTheory.Lp.fourierMultiplierCLM ℂ k u) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, MeasureTheory.Lp.adjoint_fourierMultiplierCLM,
    MeasureTheory.Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    MeasureTheory.Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  have hsym : ((star m • k) • m : Lp ℂ ∞ (volume : Measure E)) = k := by
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := ∞) (star m • k) m,
      MeasureTheory.Lp.coeFn_lpSMul (r := ∞) (star m) k,
      MeasureTheory.Lp.coeFn_star m, hm] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply', h₂, Pi.smul_apply', h₃, smul_eq_mul, smul_eq_mul]
    change (starRingEnd ℂ (m ξ) * k ξ) * m ξ = k ξ
    have hnsq : m ξ * starRingEnd ℂ (m ξ) = (1 : ℂ) := by rw [Complex.mul_conj', h₄]; simp
    calc (starRingEnd ℂ (m ξ) * k ξ) * m ξ
        = (m ξ * starRingEnd ℂ (m ξ)) * k ξ := by ring
      _ = k ξ := by rw [hnsq, one_mul]
  rw [hsym]

/-- Spatial integral representation of `⟪u, convMultiplierCLM K hK u⟫` on `L¹ ∩ L²`. -/
theorem inner_convMultiplierCLM_toLp_eq_integral {K : E → ℂ} (hK : Integrable K)
    {u : E → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    inner ℂ (hu₂.toLp u) (convMultiplierCLM K hK (hu₂.toLp u)) =
      ∫ x, starRingEnd ℂ (u x) * kernelConvOp K u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu₂.coeFn_toLp, coeFn_convMultiplierCLM_toLp hK hu₁ hu₂] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply]; ring

/-- Fourier-side representation of `⟪u, convMultiplierCLM K hK u⟫` on `L¹ ∩ L²`. -/
theorem inner_convMultiplierCLM_toLp_eq_fourier {K : E → ℂ} (hK : Integrable K)
    {u : E → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    inner ℂ (hu₂.toLp u) (convMultiplierCLM K hK (hu₂.toLp u)) =
      ∫ ξ, 𝓕 K ξ * ((‖𝓕 u ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [convMultiplierCLM_def, MeasureTheory.Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top_fourier K hK).coeFn_toLp,
    hu₁.coeFn_fourier_toLp hu₂] with ξ hξ₁ hξ₂
  rw [hξ₁, hξ₂, RCLike.inner_apply, Complex.mul_conj']; push_cast; rfl

/-- **Stationary mutual-coherence propagation invariance under unitary Fourier multipliers**:
propagating `u ∈ L¹ ∩ L²` by a unitary Fourier multiplier `T_m` (`∀ ξ, ‖m ξ‖ = 1`) preserves
`⟪T_m u, T_K (T_m u)⟫ = ⟪u, T_K u⟫ = ∫ x, conj(u x) * (K * u)(x)`. -/
theorem stationaryCoherence_unitaryMultiplier_invariant
    {m : E → ℂ} (hm_meas : AEStronglyMeasurable m volume) (hm : ∀ ξ, ‖m ξ‖ = 1)
    {K : E → ℂ} (hK : Integrable K)
    {u : E → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    let T_m := MeasureTheory.Lp.fourierMultiplierCLM ℂ
      ((memLp_top_of_norm_eq_one hm_meas hm).toLp m)
    let T_K := convMultiplierCLM K hK
    inner ℂ (T_m (hu₂.toLp u)) (T_K (T_m (hu₂.toLp u))) =
        inner ℂ (hu₂.toLp u) (T_K (hu₂.toLp u)) ∧
      inner ℂ (hu₂.toLp u) (T_K (hu₂.toLp u)) =
        ∫ x, starRingEnd ℂ (u x) * kernelConvOp K u x := by
  refine ⟨?_, inner_convMultiplierCLM_toLp_eq_integral hK hu₁ hu₂⟩
  refine inner_fourierMultiplierCLM_unitary_conj ?_ (hu₂.toLp u)
  exact (memLp_top_of_norm_eq_one hm_meas hm).coeFn_toLp.mono fun ξ hξ ↦ hξ ▸ hm ξ

/-- Coherence-kernel form of unitary multiplier invariance: when `K x = fourierSpectrumKernel g x 0`
is integrable, the propagated quadratic form equals the double coherence integral against
`fourierSpectrumKernel g`. -/
theorem stationaryCoherence_fourierSpectrumKernel_invariant
    {m : E → ℂ} (hm_meas : AEStronglyMeasurable m volume) (hm : ∀ ξ, ‖m ξ‖ = 1)
    {g : E → ℝ} (hK : Integrable (fun x ↦ fourierSpectrumKernel g x 0))
    {u : E → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    let T_m := MeasureTheory.Lp.fourierMultiplierCLM ℂ
      ((memLp_top_of_norm_eq_one hm_meas hm).toLp m)
    let T_K := convMultiplierCLM (fun x ↦ fourierSpectrumKernel g x 0) hK
    inner ℂ (T_m (hu₂.toLp u)) (T_K (T_m (hu₂.toLp u))) =
      ∫ x, ∫ y, starRingEnd ℂ (u x) * fourierSpectrumKernel g x y * u y := by
  dsimp only
  obtain ⟨hinv, hint⟩ := stationaryCoherence_unitaryMultiplier_invariant hm_meas hm hK hu₁ hu₂
  rw [hinv, hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [kernelConvOp_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [fourierSpectrumKernel_def, fourierSpectrumKernel_def, sub_zero]; ring

private theorem fourier_comp_sub_left_neg {h : E → ℂ} (x₀ ξ : E) :
    𝓕 (fun z ↦ h (x₀ - z)) (-ξ) = fourierPhase ⟪x₀, ξ⟫_ℝ * 𝓕 h ξ := by
  rw [Real.fourier_eq, ← integral_sub_left_eq_self
    (fun z ↦ Real.fourierChar (-⟪z, -ξ⟫_ℝ) • h (x₀ - z)) volume x₀]
  simp only [sub_sub_cancel]
  rw [Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hchar : fourierPhase ⟪x₀, ξ⟫_ℝ * fourierPhase (-⟪z, ξ⟫_ℝ) =
      fourierPhase (-⟪x₀ - z, -ξ⟫_ℝ) := by
    rw [← fourierPhase_add, inner_sub_left, inner_neg_right, inner_neg_right]; congr 1; ring
  rw [fourierChar_smul_eq, fourierChar_smul_eq, ← mul_assoc, hchar]

/-- **Four-point Fourier coherence propagation identity**: for integrable `h : E → ℂ` and
`g : E → ℝ`,
`∫ x₁', ∫ x₂', conj(h(x₁ - x₁')) * h(x₂ - x₂') * fourierSpectrumKernel g x₁' x₂' =
fourierSpectrumKernel (fun ξ ↦ ‖𝓕 h ξ‖ ^ 2 * g ξ) x₁ x₂`. -/
theorem integral_fourPoint_fourierSpectrumKernel {h : E → ℂ} (hh : Integrable h)
    {g : E → ℝ} (hg : Integrable g) (x₁ x₂ : E) :
    ∫ x₁', ∫ x₂',
        starRingEnd ℂ (h (x₁ - x₁')) * h (x₂ - x₂') * fourierSpectrumKernel g x₁' x₂' =
      fourierSpectrumKernel (fun ξ ↦ ‖𝓕 h ξ‖ ^ 2 * g ξ) x₁ x₂ := by
  have hpair := integral_conj_mul_fourierSpectrumKernel_pair hg
    (hh.comp_sub_left x₁) (hh.comp_sub_left x₂)
  have hlhs :
      (∫ x₁', ∫ x₂', starRingEnd ℂ (h (x₁ - x₁')) * h (x₂ - x₂') *
        fourierSpectrumKernel g x₁' x₂') =
      ∫ x₁', ∫ x₂', starRingEnd ℂ (h (x₁ - x₁')) * fourierSpectrumKernel g x₁' x₂' *
        h (x₂ - x₂') :=
    integral_congr_ae (.of_forall fun x₁' ↦ integral_congr_ae (.of_forall fun x₂' ↦ by ring))
  rw [hlhs, hpair, fourierSpectrumKernel_def, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_comp_sub_left_neg x₁ ξ, fourier_comp_sub_left_neg x₂ ξ, map_mul, conj_fourierPhase,
    fourierChar_smul_eq]
  have hdiff : fourierPhase (-⟪x₁, ξ⟫_ℝ) * fourierPhase ⟪x₂, ξ⟫_ℝ =
      fourierPhase (-⟪ξ, x₁ - x₂⟫_ℝ) := by
    rw [← fourierPhase_add, inner_sub_right, real_inner_comm ξ x₁, real_inner_comm ξ x₂]; ring_nf
  have hnorm : starRingEnd ℂ (𝓕 h ξ) * 𝓕 h ξ = ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj']; push_cast; rfl
  rw [Complex.ofReal_mul]
  calc (g ξ : ℂ) * (fourierPhase (-⟪x₁, ξ⟫_ℝ) * starRingEnd ℂ (𝓕 h ξ)) *
        (fourierPhase ⟪x₂, ξ⟫_ℝ * 𝓕 h ξ)
      = (fourierPhase (-⟪x₁, ξ⟫_ℝ) * fourierPhase ⟪x₂, ξ⟫_ℝ) *
          ((starRingEnd ℂ (𝓕 h ξ) * 𝓕 h ξ) * (g ξ : ℂ)) := by ring
    _ = fourierPhase (-⟪ξ, x₁ - x₂⟫_ℝ) * (((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ)) := by
          rw [hdiff, hnorm]

end StationaryCoherence

/-! ### Gaussian-regularized Fresnel kernels and four-point convergence -/

section FresnelFourPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian-regularized paraxial Fresnel kernel on `E` for dispersion `α : ℝ` and damping
`ε : ℝ`: `fresnelRegKernel α ε z = ((i π / α) ^ (d / 2))⁻¹ * exp (-(ε - i α) ‖z‖²)`. -/
def fresnelRegKernel (α ε : ℝ) (z : E) : ℂ :=
  ((Complex.I * (Real.pi / α)) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ))⁻¹ *
    Complex.exp (-((ε : ℂ) - Complex.I * (α : ℂ)) * (‖z‖ : ℂ) ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `fresnelRegKernel`. -/
theorem fresnelRegKernel_def (α ε : ℝ) (z : E) :
    fresnelRegKernel α ε z =
      ((Complex.I * (Real.pi / α)) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ))⁻¹ *
        Complex.exp (-((ε : ℂ) - Complex.I * (α : ℂ)) * (‖z‖ : ℂ) ^ 2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation formula for `fresnelRegKernel`. -/
@[simp, grind =]
theorem fresnelRegKernel_apply (α ε : ℝ) (z : E) :
    fresnelRegKernel α ε z =
      ((Complex.I * (Real.pi / α)) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ))⁻¹ *
        Complex.exp (-((ε : ℂ) - Complex.I * (α : ℂ)) * (‖z‖ : ℂ) ^ 2) := rfl

/-- For every `ε > 0`, `fresnelRegKernel α ε` is integrable on `E`. -/
theorem integrable_fresnelRegKernel (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fresnelRegKernel (E := E) α ε) := by
  have hre : 0 < ((ε : ℂ) - Complex.I * (α : ℂ)).re := by simpa using hε
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hre 0 (0 : E)
  have hsimp : (fun z : E ↦
      Complex.exp (-((ε : ℂ) - Complex.I * (α : ℂ)) * (‖z‖ : ℂ) ^ 2 +
        0 * (⟪(0 : E), z⟫_ℝ : ℂ))) =
      fun z : E ↦ Complex.exp (-((ε : ℂ) - Complex.I * (α : ℂ)) * (‖z‖ : ℂ) ^ 2) :=
    funext fun z ↦ by simp
  rw [hsimp] at hg
  exact hg.const_mul _

/-- Closed-form Fourier transform of `fresnelRegKernel α ε` for `ε > 0`. -/
theorem fourier_fresnelRegKernel (α : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : E) :
    𝓕 (fresnelRegKernel (E := E) α ε) ξ =
      ((Complex.I * (Real.pi / α)) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ))⁻¹ *
        (Real.pi / ((ε : ℂ) - Complex.I * (α : ℂ))) ^
          (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * (α : ℂ))) := by
  have hre : 0 < ((ε : ℂ) - Complex.I * (α : ℂ)).re := by simpa using hε
  have hfg := fourier_gaussian_innerProductSpace (V := E) hre ξ
  have hpull : 𝓕 (fresnelRegKernel (E := E) α ε) ξ =
      ((Complex.I * (Real.pi / α)) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ))⁻¹ *
        𝓕 (fun z : E ↦ Complex.exp (-((ε : ℂ) - Complex.I * (α : ℂ)) * (‖z‖ : ℂ) ^ 2)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    simp_rw [fresnelRegKernel_def, Circle.smul_def, smul_eq_mul, mul_left_comm, integral_const_mul]
  rw [hpull, hfg, ← mul_assoc]
  congr 2; push_cast; rfl

/-- Uniform unit bound `‖𝓕 (fresnelRegKernel α ε) ξ‖ ≤ 1` for `α ≠ 0` and `ε > 0`. -/
theorem norm_fourier_fresnelRegKernel_le_one {α : ℝ} (hα : α ≠ 0) {ε : ℝ} (hε : 0 < ε) (ξ : E) :
    ‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ≤ 1 := by
  rw [fourier_fresnelRegKernel α hε ξ, norm_mul, norm_mul]
  set b : ℂ := (ε : ℂ) - Complex.I * (α : ℂ)
  set r : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have hr : 0 ≤ r := by positivity
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hb_re : b.re = ε := by simp [b]
  have hb_im : b.im = -α := by simp [b]
  have hb_norm_sq : ‖b‖ ^ 2 = ε ^ 2 + α ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hb_re, hb_im]; ring
  have hα_le_b : |α| ≤ ‖b‖ := by
    rw [← Real.sqrt_sq hα_pos.le, ← Real.sqrt_sq (norm_nonneg b), hb_norm_sq, sq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ε))
  have hnorm_c0 :
      ‖((Complex.I * (Real.pi / α)) ^ (r : ℂ))⁻¹‖ = ((Real.pi / |α|) ^ r)⁻¹ := by
    rw [norm_inv, Complex.norm_cpow_real, norm_mul, Complex.norm_I, one_mul, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  have hnorm_bpow : ‖(Real.pi / b) ^ (r : ℂ)‖ = (Real.pi / ‖b‖) ^ r := by
    rw [Complex.norm_cpow_real, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpow_le : (Real.pi / ‖b‖) ^ r ≤ (Real.pi / |α|) ^ r :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le hα_pos hα_le_b) hr
  have hpref_le :
      ‖((Complex.I * (Real.pi / α)) ^ (r : ℂ))⁻¹‖ * ‖(Real.pi / b) ^ (r : ℂ)‖ ≤ 1 := by
    rw [hnorm_c0, hnorm_bpow]
    have hpos_pow : 0 < (Real.pi / |α|) ^ r := Real.rpow_pos_of_pos (by positivity) r
    exact (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hpos_pow.le)).trans_eq
      (inv_mul_cancel₀ hpos_pow.ne')
  have hexp_le : ‖Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have hnum_eq : (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2) = ((-(Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum_eq, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div,
      add_zero, hb_re]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hε.le)
      (Complex.normSq_nonneg b)
  exact (mul_le_mul hpref_le hexp_le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Pointwise convergence of `𝓕 (fresnelRegKernel α ε) ξ` as `ε → 0⁺` to
`exp (-i (π² / α) ‖ξ‖²)`. -/
theorem tendsto_fourier_fresnelRegKernel {α : ℝ} (hα : α ≠ 0) (ξ : E) :
    Tendsto (fun ε : ℝ ↦ 𝓕 (fresnelRegKernel (E := E) α ε) ξ)
      (𝓝[>] 0) (𝓝 (Complex.exp (-Complex.I * (Real.pi ^ 2 / α) * (‖ξ‖ : ℂ) ^ 2))) := by
  set r : ℝ := (Module.finrank ℝ E : ℝ) / 2
  set b : ℝ → ℂ := fun ε ↦ (ε : ℂ) - Complex.I * (α : ℂ)
  have hb_lim : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * (α : ℂ))) := by
    have hc : Continuous b := Complex.continuous_ofReal.sub continuous_const
    simpa [b] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_ne : (-Complex.I * (α : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hα)
  have hratio_eq : (Real.pi : ℂ) / (-Complex.I * (α : ℂ)) = Complex.I * (Real.pi / α) := by
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    field_simp [hαc]; simp [Complex.I_sq]
  have hratio_lim :
      Tendsto (fun ε ↦ (Real.pi : ℂ) / b ε) (𝓝[>] 0) (𝓝 (Complex.I * (Real.pi / α))) := by
    rw [← hratio_eq]; exact tendsto_const_nhds.div hb_lim hlim_ne
  have hslit : Complex.I * (Real.pi / α) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp [Real.pi_ne_zero, hα]
  have hpow_lim :
      Tendsto (fun ε ↦ ((Real.pi : ℂ) / b ε) ^ (r : ℂ)) (𝓝[>] 0)
        (𝓝 ((Complex.I * (Real.pi / α)) ^ (r : ℂ))) :=
    (continuousAt_cpow_const hslit).tendsto.comp hratio_lim
  have hcpow_ne : (Complex.I * (Real.pi / α)) ^ (r : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hslit))
  have hpref_lim :
      Tendsto (fun ε ↦
        ((Complex.I * (Real.pi / α)) ^ (r : ℂ))⁻¹ * ((Real.pi : ℂ) / b ε) ^ (r : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun ε ↦
        ((Complex.I * (Real.pi / α)) ^ (r : ℂ))⁻¹ * ((Real.pi : ℂ) / b ε) ^ (r : ℂ))
        (𝓝[>] 0) (𝓝 (((Complex.I * (Real.pi / α)) ^ (r : ℂ))⁻¹ *
          (Complex.I * (Real.pi / α)) ^ (r : ℂ))) :=
      tendsto_const_nhds.mul hpow_lim
    rwa [inv_mul_cancel₀ hcpow_ne] at hmul
  have hexp_arg_eq :
      -Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (-Complex.I * (α : ℂ)) =
        -Complex.I * (Real.pi ^ 2 / α) * (‖ξ‖ : ℂ) ^ 2 := by
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    field_simp [hαc]; simp [Complex.I_sq]
  have hexp_lim :
      Tendsto (fun ε ↦ Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b ε))
        (𝓝[>] 0) (𝓝 (Complex.exp (-Complex.I * (Real.pi ^ 2 / α) * (‖ξ‖ : ℂ) ^ 2))) := by
    rw [← hexp_arg_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.div hb_lim hlim_ne)
  have hprod_lim := hpref_lim.mul hexp_lim
  rw [one_mul] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (fourier_fresnelRegKernel α hε ξ).symm

/-- Pointwise convergence of `‖𝓕 (fresnelRegKernel α ε) ξ‖ ^ 2` to `1` as `ε → 0⁺`. -/
theorem tendsto_norm_sq_fourier_fresnelRegKernel {α : ℝ} (hα : α ≠ 0) (ξ : E) :
    Tendsto (fun ε : ℝ ↦ ‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  have hnorm : Tendsto (fun ε : ℝ ↦ ‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2) (𝓝[>] 0)
      (𝓝 (‖Complex.exp (-Complex.I * (Real.pi ^ 2 / α) * (‖ξ‖ : ℂ) ^ 2)‖ ^ 2)) :=
    (tendsto_fourier_fresnelRegKernel (E := E) hα ξ).norm.pow 2
  have hunit : ‖Complex.exp (-Complex.I * (Real.pi ^ 2 / α) * (‖ξ‖ : ℂ) ^ 2)‖ ^ 2 = 1 := by
    have harg : -Complex.I * (Real.pi ^ 2 / α) * (‖ξ‖ : ℂ) ^ 2 =
        ((-(Real.pi ^ 2 / α * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]
  rwa [hunit] at hnorm

/-- Four-point coherence identity for `fresnelRegKernel`. -/
theorem integral_fresnelFourPoint_fourierSpectrumKernel (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {g : E → ℝ} (hg : Integrable g) (x₁ x₂ : E) :
    ∫ x₁', ∫ x₂',
        starRingEnd ℂ (fresnelRegKernel α ε (x₁ - x₁')) *
          fresnelRegKernel α ε (x₂ - x₂') * fourierSpectrumKernel g x₁' x₂' =
      fourierSpectrumKernel (fun ξ ↦ ‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2 * g ξ) x₁ x₂ :=
  integral_fourPoint_fourierSpectrumKernel (integrable_fresnelRegKernel α hε) hg x₁ x₂

/-- **Four-point Fresnel coherence convergence**: as `ε → 0⁺`, the four-point propagated coherence
integral converges pointwise to `fourierSpectrumKernel g x₁ x₂`. -/
theorem tendsto_fresnelFourPoint_fourierSpectrumKernel {α : ℝ} (hα : α ≠ 0)
    {g : E → ℝ} (hg : Integrable g) (x₁ x₂ : E) :
    Tendsto (fun ε : ℝ ↦
      ∫ x₁', ∫ x₂',
        starRingEnd ℂ (fresnelRegKernel α ε (x₁ - x₁')) *
          fresnelRegKernel α ε (x₂ - x₂') * fourierSpectrumKernel g x₁' x₂')
      (𝓝[>] 0) (𝓝 (fourierSpectrumKernel g x₁ x₂)) := by
  have h_eq : ∀ ε : ℝ,
      fourierSpectrumKernel (fun ξ ↦ ‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2 * g ξ) x₁ x₂ =
      ∫ ξ : E, fourierPhase (-⟪ξ, x₁ - x₂⟫_ℝ) *
        ((‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2 * g ξ : ℝ) : ℂ) := fun ε ↦ by
    rw [fourierSpectrumKernel_def, Real.fourier_eq]; simp_rw [fourierChar_smul_eq]
  have h_lim_eq :
      fourierSpectrumKernel g x₁ x₂ =
      ∫ ξ : E, fourierPhase (-⟪ξ, x₁ - x₂⟫_ℝ) * (g ξ : ℂ) := by
    rw [fourierSpectrumKernel_def, Real.fourier_eq]; simp_rw [fourierChar_smul_eq]
  have hlim :
      Tendsto (fun ε : ℝ ↦
        fourierSpectrumKernel (fun ξ ↦ ‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2 * g ξ) x₁ x₂)
        (𝓝[>] 0) (𝓝 (fourierSpectrumKernel g x₁ x₂)) := by
    simp_rw [h_eq, h_lim_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖) ?_ ?_ hg.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hc : Continuous fun ξ : E ↦ fourierPhase (-⟪ξ, x₁ - x₂⟫_ℝ) :=
        continuous_fourierPhase.comp (continuous_id.inner continuous_const).neg
      exact hc.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((integrable_fresnelRegKernel α hε).continuous_fourier.norm.pow 2).aestronglyMeasurable.mul
          hg.aestronglyMeasurable))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with ξ
      rw [norm_mul, norm_fourierPhase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (sq_le_one_iff₀ (norm_nonneg _) |>.mpr (norm_fourier_fresnelRegKernel_le_one hα hε ξ))
    · filter_upwards with ξ
      have hspec : Tendsto (fun ε : ℝ ↦
          ((‖𝓕 (fresnelRegKernel (E := E) α ε) ξ‖ ^ 2 * g ξ : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 ((g ξ : ℂ))) := by
        have hmul := (tendsto_norm_sq_fourier_fresnelRegKernel (E := E) hα ξ).mul_const (g ξ)
        rw [one_mul] at hmul
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hmul
      exact (tendsto_const_nhds (x := fourierPhase (-⟪ξ, x₁ - x₂⟫_ℝ))).mul hspec
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_fresnelFourPoint_fourierSpectrumKernel α hε hg x₁ x₂).symm

end FresnelFourPoint

/-! ### Convolution `L²` norm and Schur spectral bounds -/

section ConvolutionSpectralBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`L²` Schur norm bound**: for `K ∈ L¹(E; ℂ)` and `u ∈ L²(E; ℂ)`,
`‖convMultiplierCLM K hK u‖ ≤ (∫ y, ‖K y‖) * ‖u‖`. -/
theorem norm_kernelConvOp_L2_le (K : E → ℂ) (hK : Integrable K)
    (u : Lp ℂ 2 (volume : Measure E)) :
    ‖convMultiplierCLM K hK u‖ ≤ (∫ y, ‖K y‖) * ‖u‖ := by
  rw [convMultiplierCLM_def]
  exact (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ u).trans
    (mul_le_mul_of_nonneg_right (norm_toLp_fourier_le K hK) (norm_nonneg u))

/-- Operator-norm bound `‖convMultiplierCLM K hK‖ ≤ ∫ y, ‖K y‖` for integrable `K : E → ℂ`. -/
theorem opNorm_convMultiplierCLM_le (K : E → ℂ) (hK : Integrable K) :
    ‖convMultiplierCLM K hK‖ ≤ ∫ y, ‖K y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _)
    (norm_kernelConvOp_L2_le K hK)

/-- Vanishing imaginary part of `𝓕 K ξ` for a Hermitian-symmetric integrable kernel `K`
(`∀ u, conj (K (-u)) = K u`). -/
theorem fourier_im_eq_zero_of_conj_neg {K : E → ℂ} (hK : Integrable K)
    (hHerm : ∀ u, starRingEnd ℂ (K (-u)) = K u) (ξ : E) :
    (𝓕 K ξ).im = 0 := by
  rw [Real.fourier_eq]
  have hint : Integrable fun u : E ↦ Real.fourierChar (-⟪u, ξ⟫_ℝ) • K u :=
    (Real.fourierIntegral_convergent_iff ξ).2 hK
  have hconj : starRingEnd ℂ (∫ u : E, Real.fourierChar (-⟪u, ξ⟫_ℝ) • K u) =
      ∫ u : E, Real.fourierChar (-⟪u, ξ⟫_ℝ) • K u := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
    rw [← hcomm]
    have hpt : (fun u : E ↦ starRingEnd ℂ (Real.fourierChar (-⟪u, ξ⟫_ℝ) • K u)) =
        fun u : E ↦ Real.fourierChar (-⟪-u, ξ⟫_ℝ) • K (-u) := funext fun u ↦ by
      have hu : starRingEnd ℂ (K u) = K (-u) := by simpa only [neg_neg] using hHerm (-u)
      rw [fourierChar_smul_eq, fourierChar_smul_eq, map_mul, conj_fourierPhase, hu,
        inner_neg_left, neg_neg]
    rw [hpt, integral_neg_eq_self (fun u : E ↦ Real.fourierChar (-⟪u, ξ⟫_ℝ) • K u) volume]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Real-valuedness of `𝓕 K ξ` for a Hermitian-symmetric integrable kernel `K`. -/
theorem fourier_eq_re_of_conj_neg {K : E → ℂ} (hK : Integrable K)
    (hHerm : ∀ u, starRingEnd ℂ (K (-u)) = K u) (ξ : E) :
    𝓕 K ξ = ((𝓕 K ξ).re : ℂ) :=
  Complex.ext rfl (by simp [fourier_im_eq_zero_of_conj_neg hK hHerm ξ])

/-- **Spectral localization of positive-semidefinite Hermitian Schur convolution operators**: if
`K ∈ L¹(E; ℂ)` satisfies `∀ u, conj (K (-u)) = K u`, `∀ ξ, 0 ≤ (𝓕 K ξ).re`, and
`∫ y, ‖K y‖ ≤ 1`, then every eigenvalue `μ : ℂ` of `convMultiplierCLM K hK` satisfies
`μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1`. -/
theorem eigenvalue_bounds_of_posSemidef_schur {K : E → ℂ} (hK : Integrable K)
    (hHerm : ∀ u, starRingEnd ℂ (K (-u)) = K u)
    (hPSD : ∀ ξ, 0 ≤ (𝓕 K ξ).re)
    (hSchur : ∫ y, ‖K y‖ ≤ 1)
    {u : Lp ℂ 2 (volume : Measure E)} (hu : u ≠ 0) {μ : ℂ}
    (heig : convMultiplierCLM K hK u = μ • u) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 := by
  have hF_le : ∀ ξ : E, (𝓕 K ξ).re ≤ 1 := fun ξ ↦
    (Complex.re_le_norm (𝓕 K ξ)).trans
      ((Real.norm_fourier_le_integral_norm K ξ).trans hSchur)
  have h_lhs : inner ℂ u (convMultiplierCLM K hK u) = μ * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  let I_val : ℝ := ∫ ξ : E, (𝓕 K ξ).re * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2
  have h_rhs : inner ℂ u (convMultiplierCLM K hK u) = (I_val : ℂ) := by
    rw [convMultiplierCLM_def, MeasureTheory.Lp.inner_fourierMultiplierCLM_apply]
    have hcongr :
        (∫ ξ : E, ((memLp_top_fourier K hK).toLp (𝓕 K) ξ) *
          inner ℂ ((𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ)
            ((𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ)) =
        ∫ ξ : E, (((𝓕 K ξ).re *
          ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_top_fourier K hK).coeFn_toLp] with ξ hξ
      rw [hξ, fourier_eq_re_of_conj_neg hK hHerm ξ, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hcongr, integral_complex_ofReal]
  have hnorm_sq_int :
      Integrable fun ξ : E ↦ ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    have hinner := L2.integrable_inner (𝕜 := ℂ)
      (𝓕 u : Lp ℂ 2 (volume : Measure E)) (𝓕 u : Lp ℂ 2 (volume : Measure E))
    refine hinner.re.congr (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
  have hnorm_sq_eq :
      (∫ ξ : E, ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) = ‖u‖ ^ 2 := by
    have hre : ‖(𝓕 u : Lp ℂ 2 (volume : Measure E))‖ ^ 2 =
        RCLike.re (inner ℂ (𝓕 u : Lp ℂ 2 (volume : Measure E))
          (𝓕 u : Lp ℂ 2 (volume : Measure E))) :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (𝓕 u : Lp ℂ 2 (volume : Measure E))).symm
    rw [MeasureTheory.Lp.norm_fourier_eq] at hre
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) ((𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ)).symm
  have hI_nonneg : 0 ≤ I_val := integral_nonneg fun ξ ↦ mul_nonneg (hPSD ξ) (sq_nonneg _)
  have hI_le : I_val ≤ ‖u‖ ^ 2 := by
    have hprod_int :
        Integrable fun ξ : E ↦ (𝓕 K ξ).re * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 :=
      hnorm_sq_int.bdd_mul
        (Complex.continuous_re.comp hK.continuous_fourier).aestronglyMeasurable
        (.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (hPSD ξ)]; exact hF_le ξ)
    calc I_val
        ≤ ∫ ξ : E, ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 :=
          integral_mono hprod_int hnorm_sq_int fun ξ ↦ mul_le_of_le_one_left (sq_nonneg _) (hF_le ξ)
      _ = ‖u‖ ^ 2 := hnorm_sq_eq
  have h_eq : μ * ((‖u‖ ^ 2 : ℝ) : ℂ) = (I_val : ℂ) := h_lhs.symm.trans h_rhs
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have him : μ.im = 0 := by
    have h0 := congrArg Complex.im h_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hu_pos.ne'
  have hre : μ.re * ‖u‖ ^ 2 = I_val := by
    have h0 := congrArg Complex.re h_eq
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h0
  exact ⟨him, by nlinarith, by nlinarith⟩

end ConvolutionSpectralBounds

/-! ### Canonical paraxial Fresnel multiplier and Gaussian coherence benchmarks -/

section Benchmarks

/-- Isotropic Gaussian spectral density `ξ ↦ exp (-a ‖ξ‖²)` (`a > 0`). -/
def gaussianSpectrum {E : Type*} [NormedAddCommGroup E] (a : ℝ) (ξ : E) : ℝ :=
  Real.exp (-a * ‖ξ‖ ^ 2)

/-- Definitional unfolding of `gaussianSpectrum`. -/
theorem gaussianSpectrum_def {E : Type*} [NormedAddCommGroup E] (a : ℝ) (ξ : E) :
    gaussianSpectrum a ξ = Real.exp (-a * ‖ξ‖ ^ 2) := rfl

/-- Evaluation formula for `gaussianSpectrum`. -/
@[simp, grind =]
theorem gaussianSpectrum_apply {E : Type*} [NormedAddCommGroup E] (a : ℝ) (ξ : E) :
    gaussianSpectrum a ξ = Real.exp (-a * ‖ξ‖ ^ 2) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Benchmark: `Lp.fresnelMultiplierCLM c` preserves stationary mutual coherence for every
integrable `K` and `u ∈ L¹ ∩ L²`. -/
theorem fresnelMultiplierCLM_stationaryCoherence_invariant (c : ℝ)
    {K : E → ℂ} (hK : Integrable K) {u : E → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    inner ℂ (Lp.fresnelMultiplierCLM c (hu₂.toLp u))
        (convMultiplierCLM K hK (Lp.fresnelMultiplierCLM c (hu₂.toLp u))) =
      inner ℂ (hu₂.toLp u) (convMultiplierCLM K hK (hu₂.toLp u)) :=
  (stationaryCoherence_unitaryMultiplier_invariant
    (continuous_fresnelSymbol c).aestronglyMeasurable (norm_fresnelSymbol c) hK hu₁ hu₂).1

/-- Closed-form Gaussian Bochner--Fourier coherence kernel benchmark for `a > 0`. -/
theorem fourierSpectrumKernel_gaussianSpectrum {a : ℝ} (ha : 0 < a) (x y : E) :
    fourierSpectrumKernel (gaussianSpectrum a) x y =
      ((Real.pi : ℂ) / a) ^ (Module.finrank ℝ E / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (‖x - y‖ : ℂ) ^ 2 / a) := by
  have hre : 0 < (a : ℂ).re := by simpa using ha
  have hfg := fourier_gaussian_innerProductSpace (V := E) hre (x - y)
  have hrew : (fun ξ : E ↦ (gaussianSpectrum a ξ : ℂ)) =
      fun ξ : E ↦ Complex.exp (-(a : ℂ) * (‖ξ‖ : ℂ) ^ 2) := funext fun ξ ↦ by
    rw [gaussianSpectrum_def, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [fourierSpectrumKernel_def, hrew, hfg]

/-- Normalized isotropic Gaussian Schur kernel `x ↦ (a / π)^(d / 2) * exp (-a ‖x‖²)` (`a > 0`),
witnessing joint satisfiability of all hypotheses of `eigenvalue_bounds_of_posSemidef_schur`. -/
def schurGaussianKernel (a : ℝ) (x : E) : ℂ :=
  (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `schurGaussianKernel`. -/
theorem schurGaussianKernel_def (a : ℝ) (x : E) :
    schurGaussianKernel a x =
      (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation formula for `schurGaussianKernel`. -/
@[simp, grind =]
theorem schurGaussianKernel_apply (a : ℝ) (x : E) :
    schurGaussianKernel a x =
      (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := rfl

/-- Integrability of `schurGaussianKernel a` for `a > 0`. -/
theorem integrable_schurGaussianKernel {a : ℝ} (ha : 0 < a) :
    Integrable (schurGaussianKernel (E := E) a) := by
  have hre : 0 < (a : ℂ).re := by simpa using ha
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hre 0 (0 : E)
  have hsimp : (fun z : E ↦
      Complex.exp (-(a : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (⟪(0 : E), z⟫_ℝ : ℂ))) =
      fun z : E ↦ Complex.exp (-(a : ℂ) * (‖z‖ : ℂ) ^ 2) := funext fun z ↦ by simp
  rw [hsimp] at hg
  exact hg.const_mul _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Hermitian symmetry of `schurGaussianKernel a`. -/
theorem schurGaussianKernel_hermitian (a : ℝ) (u : E) :
    starRingEnd ℂ (schurGaussianKernel a (-u)) = schurGaussianKernel a u := by
  rw [schurGaussianKernel_def, schurGaussianKernel_def, norm_neg, map_mul, Complex.conj_ofReal]
  congr 1
  have hexp : Complex.exp (-(a : ℂ) * (‖u‖ : ℂ) ^ 2) =
      ((Real.exp (-a * ‖u‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, Complex.conj_ofReal]

/-- Positive-semidefinite Fourier transform `𝓕 (schurGaussianKernel a) ξ = exp (-π² ‖ξ‖² / a)`
for `a > 0`. -/
theorem fourier_schurGaussianKernel {a : ℝ} (ha : 0 < a) (ξ : E) :
    𝓕 (schurGaussianKernel (E := E) a) ξ =
      ((Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) : ℝ) : ℂ) := by
  have hre : 0 < (a : ℂ).re := by simpa using ha
  have hfg := fourier_gaussian_innerProductSpace (V := E) hre ξ
  have hpull : 𝓕 (schurGaussianKernel (E := E) a) ξ =
      (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        𝓕 (fun z : E ↦ Complex.exp (-(a : ℂ) * (‖z‖ : ℂ) ^ 2)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    simp_rw [schurGaussianKernel_def, Circle.smul_def, smul_eq_mul, mul_left_comm,
      integral_const_mul]
  have hpref : (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / a) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    have h1 : (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) =
        ((a / Real.pi : ℝ) : ℂ) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]
    have h2 : ((Real.pi : ℂ) / a) ^ (Module.finrank ℝ E / 2 : ℂ) =
        ((Real.pi / a : ℝ) : ℂ) ^ (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h1, h2, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    have hmul : ((a / Real.pi : ℝ) : ℂ) * ((Real.pi / a : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp [ha.ne', Real.pi_ne_zero]
    rw [hmul, Complex.one_cpow]
  rw [hpull, hfg, ← mul_assoc, hpref, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Unit `L¹` Schur normalization `∫ y, ‖schurGaussianKernel a y‖ = 1` for `a > 0`. -/
theorem integral_norm_schurGaussianKernel {a : ℝ} (ha : 0 < a) :
    ∫ y : E, ‖schurGaussianKernel a y‖ = 1 := by
  have hpt : (fun y : E ↦ ((‖schurGaussianKernel a y‖ : ℝ) : ℂ)) =
      schurGaussianKernel a := funext fun y ↦ by
    have hreal : schurGaussianKernel a y =
        (((a / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-a * ‖y‖ ^ 2) : ℝ) : ℂ) := by
      rw [schurGaussianKernel_def, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint : ((∫ y : E, ‖schurGaussianKernel a y‖ : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal, hpt]
    have hf0 := fourier_schurGaussianKernel (E := E) ha 0
    rw [Real.fourier_eq] at hf0
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero,
      Complex.ofReal_one] at hf0
    exact hf0
  exact Complex.ofReal_injective hint

end Benchmarks

end MeasureTheory
