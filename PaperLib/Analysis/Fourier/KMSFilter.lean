module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# KMS Filter Functions and Thermal Fourier Kernels

This module develops frequency-domain KMS (Kubo–Martin–Schwinger) detailed-balance filter functions
and associated thermal Fourier kernels on the real line:

1. **Positive-frequency Fourier convention**: `KMSFilter.posFreqFourier f ν` computes
   `∫ t : ℝ, f t * Complex.exp (Complex.I * ν * t)`.
2. **KMS detailed-balance filter conditions**: `KMSFilter.IsKMSFilter β fHat` asserts
   `star (fHat ν) = fHat (-ν) * exp (-β * ν / 2)` for all `ν : ℝ`, and
   `KMSFilter.IsBoundedKMSFilter β fHat` requires uniform bounds on both `‖fHat ν‖` and
   `exp (β * ν / 2) * ‖fHat ν‖`, yielding exponential interpolation for `θ ∈ [0, 1 / 2]`.
3. **Smooth Metropolis filter and stretched-exponential regularization**:
   `KMSFilter.metropolisFilter` is a positive, antitone (for `0 ≤ β`) bounded KMS filter with
   sharp one-sided exponential lower bounds, and `KMSFilter.regularizedMetropolisFilter` preserves
   the bounded KMS property for `0 ≤ δ`.
4. **Gaussian convolution semigroup**: `KMSFilter.gaussianEnvelope` and
   `KMSFilter.gaussianConvolutionDensity` satisfy normalization, exact Fourier duality, and the
   exact convolution semigroup law.
5. **Hyperbolic secant and Fermi-Dirac drift kernels**: `KMSFilter.sechWeight` integrates to `1 / 2`
   for `0 < β`, `KMSFilter.sechKernel` satisfies exact exponential-tilt identities, and
   `KMSFilter.fermiDriftSymbol` and `KMSFilter.gaussianDriftKernel` satisfy exact algebraic
   identities, integrability, and uniform norm bounds.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace KMSFilter

open MeasureTheory Filter
open scoped Topology

/-! ### 1. Positive-frequency Fourier convention -/

/-- Positive-frequency Fourier integral of `f : ℝ → ℂ` at frequency `ν : ℝ`. -/
def posFreqFourier (f : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))

/-- Unapplied definitional equation for `posFreqFourier`. -/
theorem posFreqFourier_def :
    posFreqFourier =
      fun (f : ℝ → ℂ) (ν : ℝ) ↦ ∫ t : ℝ, f t * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) := by
  rfl

/-- Evaluation of `posFreqFourier`. -/
@[simp]
theorem posFreqFourier_apply (f : ℝ → ℂ) (ν : ℝ) :
    posFreqFourier f ν = ∫ t : ℝ, f t * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) := by
  rfl

/-- At zero frequency, `posFreqFourier f 0` equals the integral of `f`. -/
theorem posFreqFourier_zero (f : ℝ → ℂ) : posFreqFourier f 0 = ∫ t : ℝ, f t := by
  simp [posFreqFourier_apply]

/-! ### 2. Frequency-domain KMS filter condition -/

/-- Frequency-domain KMS detailed-balance symmetry at inverse temperature `β`. -/
def IsKMSFilter (β : ℝ) (fHat : ℝ → ℂ) : Prop :=
  ∀ ν : ℝ, star (fHat ν) = fHat (-ν) * (Real.exp (-β * ν / 2) : ℂ)

/-- Unapplied definitional equation for `IsKMSFilter`. -/
theorem isKMSFilter_def :
    IsKMSFilter =
      fun β fHat ↦ ∀ ν : ℝ, star (fHat ν) = fHat (-ν) * (Real.exp (-β * ν / 2) : ℂ) := by
  rfl

/-- Characterization of `IsKMSFilter`. -/
@[simp]
theorem isKMSFilter_iff (β : ℝ) (fHat : ℝ → ℂ) :
    IsKMSFilter β fHat ↔ ∀ ν : ℝ, star (fHat ν) = fHat (-ν) * (Real.exp (-β * ν / 2) : ℂ) := by
  rfl

/-- Norm identity relating `‖fHat ν‖` to `‖fHat (-ν)‖` for a KMS filter. -/
theorem IsKMSFilter.norm_eq_exp_mul_neg {β : ℝ} {fHat : ℝ → ℂ} (h : IsKMSFilter β fHat) (ν : ℝ) :
    ‖fHat ν‖ = Real.exp (-β * ν / 2) * ‖fHat (-ν)‖ := by
  have hν := congrArg norm (h ν)
  rw [norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    at hν
  exact hν

/-- Reflected norm identity `‖fHat (-ν)‖ = exp (β * ν / 2) * ‖fHat ν‖` for a KMS filter. -/
theorem IsKMSFilter.norm_neg {β : ℝ} {fHat : ℝ → ℂ} (h : IsKMSFilter β fHat) (ν : ℝ) :
    ‖fHat (-ν)‖ = Real.exp (β * ν / 2) * ‖fHat ν‖ := by
  simpa [mul_neg, neg_neg] using h.norm_eq_exp_mul_neg (-ν)

/-- Multiplying a KMS filter by an even real-valued function preserves `IsKMSFilter`. -/
theorem IsKMSFilter.mul_even {β : ℝ} {fHat : ℝ → ℂ} (h : IsKMSFilter β fHat) {g : ℝ → ℝ}
    (hg : ∀ ν : ℝ, g (-ν) = g ν) :
    IsKMSFilter β (fun ν ↦ fHat ν * (g ν : ℂ)) := by
  intro ν
  dsimp only
  rw [star_mul', h ν, Complex.star_def, Complex.conj_ofReal, hg ν]
  ring

/-! ### 3. Bounded KMS filters and exponential interpolation -/

/-- A KMS filter whose unweighted and `exp (β * ν / 2)`-weighted norms are uniformly bounded. -/
def IsBoundedKMSFilter (β : ℝ) (fHat : ℝ → ℂ) : Prop :=
  IsKMSFilter β fHat ∧
    ∃ C : ℝ, 0 < C ∧ (∀ ν : ℝ, ‖fHat ν‖ ≤ C) ∧ (∀ ν : ℝ, Real.exp (β * ν / 2) * ‖fHat ν‖ ≤ C)

/-- Unapplied definitional equation for `IsBoundedKMSFilter`. -/
theorem isBoundedKMSFilter_def :
    IsBoundedKMSFilter =
      fun β fHat ↦
        IsKMSFilter β fHat ∧
          ∃ C : ℝ,
            0 < C ∧ (∀ ν : ℝ, ‖fHat ν‖ ≤ C) ∧ (∀ ν : ℝ, Real.exp (β * ν / 2) * ‖fHat ν‖ ≤ C) := by
  rfl

/-- Characterization of `IsBoundedKMSFilter`. -/
@[simp]
theorem isBoundedKMSFilter_iff (β : ℝ) (fHat : ℝ → ℂ) :
    IsBoundedKMSFilter β fHat ↔
      IsKMSFilter β fHat ∧
        ∃ C : ℝ,
          0 < C ∧ (∀ ν : ℝ, ‖fHat ν‖ ≤ C) ∧ (∀ ν : ℝ, Real.exp (β * ν / 2) * ‖fHat ν‖ ≤ C) := by
  rfl

/-- Every bounded KMS filter satisfies `IsKMSFilter`. -/
theorem IsBoundedKMSFilter.isKMSFilter {β : ℝ} {fHat : ℝ → ℂ}
    (h : IsBoundedKMSFilter β fHat) : IsKMSFilter β fHat :=
  h.1

/-- Exponential interpolation between the `θ = 0` and `θ = 1 / 2` weighted norm bounds. -/
theorem IsBoundedKMSFilter.norm_mul_exp_theta_le {β C θ : ℝ} {fHat : ℝ → ℂ}
    (h0 : ∀ ν : ℝ, ‖fHat ν‖ ≤ C)
    (h1 : ∀ ν : ℝ, Real.exp (β * ν / 2) * ‖fHat ν‖ ≤ C)
    (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) (ν : ℝ) :
    Real.exp (θ * β * ν) * ‖fHat ν‖ ≤ C := by
  rcases le_total 0 (β * ν) with hsign | hsign
  · have hexp : Real.exp (θ * β * ν) ≤ Real.exp (β * ν / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hθ.2])
    exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (h1 ν)
  · have hexp : Real.exp (θ * β * ν) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hθ.1])
    calc
      Real.exp (θ * β * ν) * ‖fHat ν‖ ≤ 1 * ‖fHat ν‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = ‖fHat ν‖ := one_mul _
      _ ≤ C := h0 ν

/-- Quarter-temperature specialization (`θ = 1 / 4`) of exponential interpolation. -/
theorem IsBoundedKMSFilter.norm_mul_exp_quarter_le {β C : ℝ} {fHat : ℝ → ℂ}
    (h0 : ∀ ν : ℝ, ‖fHat ν‖ ≤ C)
    (h1 : ∀ ν : ℝ, Real.exp (β * ν / 2) * ‖fHat ν‖ ≤ C) (ν : ℝ) :
    Real.exp (β * ν / 4) * ‖fHat ν‖ ≤ C := by
  have h := norm_mul_exp_theta_le h0 h1 (by constructor <;> norm_num : (1 / 4 : ℝ) ∈ _) ν
  rwa [show (1 / 4 : ℝ) * β * ν = β * ν / 4 by ring] at h

/-- Multiplying a bounded KMS filter by an even bounded real function preserves boundedness. -/
theorem IsBoundedKMSFilter.mul_even_bounded {β M : ℝ} {fHat : ℝ → ℂ}
    (h : IsBoundedKMSFilter β fHat) {g : ℝ → ℝ} (hge : ∀ ν : ℝ, g (-ν) = g ν)
    (hgb : ∀ ν : ℝ, |g ν| ≤ M) :
    IsBoundedKMSFilter β (fun ν ↦ fHat ν * (g ν : ℂ)) := by
  refine ⟨h.1.mul_even hge, ?_⟩
  rcases h.2 with ⟨C, hC, h0, h1⟩
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hgb 0)
  refine ⟨C * (M + 1), mul_pos hC (by linarith), ?_, ?_⟩
  · intro ν
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (h0 ν) ((hgb ν).trans (by linarith)) (abs_nonneg _) hC.le
  · intro ν
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul (h1 ν) ((hgb ν).trans (by linarith)) (abs_nonneg _) hC.le

/-! ### 4. Smooth Metropolis filter -/

private theorem abs_lt_sqrt_one_add_sq (x : ℝ) : |x| < Real.sqrt (1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private theorem sqrt_one_add_sq_add_mono {x y : ℝ} (hxy : x ≤ y) :
    Real.sqrt (1 + x ^ 2) + x ≤ Real.sqrt (1 + y ^ 2) + y := by
  have hx : 0 < Real.sqrt (1 + x ^ 2) + x := by linarith [neg_le_abs x, abs_lt_sqrt_one_add_sq x]
  have hy : 0 < Real.sqrt (1 + y ^ 2) + y := by linarith [neg_le_abs y, abs_lt_sqrt_one_add_sq y]
  have hsum : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have h1 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hmul :
      (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)) *
          (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) ≤
        (y - x) * (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) := by
    nlinarith
  linarith [le_of_mul_le_mul_right hmul hsum]

private theorem sqrt_one_add_sq_sub_anti {x y : ℝ} (hxy : x ≤ y) :
    Real.sqrt (1 + y ^ 2) - y ≤ Real.sqrt (1 + x ^ 2) - x := by
  have hpx : 0 < Real.sqrt (1 + x ^ 2) + x := by linarith [neg_le_abs x, abs_lt_sqrt_one_add_sq x]
  have hx_inv : Real.sqrt (1 + x ^ 2) - x = (Real.sqrt (1 + x ^ 2) + x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)])
  have hy_inv : Real.sqrt (1 + y ^ 2) - y = (Real.sqrt (1 + y ^ 2) + y)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + y ^ 2)])
  rw [hx_inv, hy_inv]
  exact inv_anti₀ hpx (sqrt_one_add_sq_add_mono hxy)

/-- Smooth Metropolis frequency filter at inverse temperature `β`. -/
def metropolisFilter (β ν : ℝ) : ℝ :=
  Real.exp (-(Real.sqrt (1 + (β * ν) ^ 2) + β * ν) / 4)

/-- Unapplied definitional equation for `metropolisFilter`. -/
theorem metropolisFilter_def :
    metropolisFilter = fun β ν ↦ Real.exp (-(Real.sqrt (1 + (β * ν) ^ 2) + β * ν) / 4) := by
  rfl

/-- Evaluation of `metropolisFilter`. -/
@[simp]
theorem metropolisFilter_apply (β ν : ℝ) :
    metropolisFilter β ν = Real.exp (-(Real.sqrt (1 + (β * ν) ^ 2) + β * ν) / 4) := by
  rfl

/-- The smooth Metropolis filter is strictly positive. -/
theorem metropolisFilter_pos (β ν : ℝ) : 0 < metropolisFilter β ν :=
  Real.exp_pos _

/-- The smooth Metropolis filter is bounded above by `1`. -/
theorem metropolisFilter_le_one (β ν : ℝ) : metropolisFilter β ν ≤ 1 := by
  rw [metropolisFilter_apply, Real.exp_le_one_iff]
  linarith [neg_le_abs (β * ν), abs_lt_sqrt_one_add_sq (β * ν)]

/-- Exponential decay bound `metropolisFilter β ν ≤ exp (-β * ν / 2)`. -/
theorem metropolisFilter_le_exp_neg_half (β ν : ℝ) :
    metropolisFilter β ν ≤ Real.exp (-β * ν / 2) := by
  rw [metropolisFilter_apply]
  exact Real.exp_le_exp.mpr (by linarith [le_abs_self (β * ν), abs_lt_sqrt_one_add_sq (β * ν)])

/-- Weighted uniform bound `exp (β * ν / 2) * metropolisFilter β ν ≤ 1`. -/
theorem metropolisFilter_mul_exp_half_le_one (β ν : ℝ) :
    Real.exp (β * ν / 2) * metropolisFilter β ν ≤ 1 := by
  calc
    Real.exp (β * ν / 2) * metropolisFilter β ν
      ≤ Real.exp (β * ν / 2) * Real.exp (-β * ν / 2) :=
        mul_le_mul_of_nonneg_left (metropolisFilter_le_exp_neg_half β ν) (Real.exp_pos _).le
    _ = Real.exp (β * ν / 2 + -β * ν / 2) := (Real.exp_add _ _).symm
    _ = 1 := by ring_nf; exact Real.exp_zero

/-- Reflection identity `metropolisFilter β (-ν) * exp (-β * ν / 2) = metropolisFilter β ν`. -/
theorem metropolisFilter_neg (β ν : ℝ) :
    metropolisFilter β (-ν) * Real.exp (-β * ν / 2) = metropolisFilter β ν := by
  rw [metropolisFilter_apply, metropolisFilter_apply, ← Real.exp_add]
  congr 1
  rw [show (β * -ν) ^ 2 = (β * ν) ^ 2 by ring]
  ring

/-- For `0 ≤ β`, `metropolisFilter β` is antitone in the frequency `ν`. -/
theorem metropolisFilter_antitone {β : ℝ} (hβ : 0 ≤ β) : Antitone (metropolisFilter β) := by
  intro ν₁ ν₂ hν
  rw [metropolisFilter_apply, metropolisFilter_apply]
  exact Real.exp_le_exp.mpr (by
    linarith [sqrt_one_add_sq_add_mono (mul_le_mul_of_nonneg_left hν hβ)])

/-- The complex-valued smooth Metropolis filter satisfies `IsKMSFilter β`. -/
theorem isKMSFilter_metropolisFilter (β : ℝ) :
    IsKMSFilter β (fun ν ↦ (metropolisFilter β ν : ℂ)) := by
  intro ν
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, metropolisFilter_neg]

/-- The smooth Metropolis filter is a bounded KMS filter (with constant `C = 1`). -/
theorem isBoundedKMSFilter_metropolisFilter (β : ℝ) :
    IsBoundedKMSFilter β (fun ν ↦ (metropolisFilter β ν : ℂ)) := by
  refine ⟨isKMSFilter_metropolisFilter β, 1, zero_lt_one, ?_, ?_⟩
  · intro ν
    rw [Complex.norm_real, Real.norm_of_nonneg (metropolisFilter_pos β ν).le]
    exact metropolisFilter_le_one β ν
  · intro ν
    rw [Complex.norm_real, Real.norm_of_nonneg (metropolisFilter_pos β ν).le]
    exact metropolisFilter_mul_exp_half_le_one β ν

/-- Sharp lower bound on `metropolisFilter β ν` for `ν ≥ C` and `0 < β`. -/
theorem metropolisFilter_ge_of_ge {β C ν : ℝ} (hβ : 0 < β) (hC : C ≤ ν) :
    Real.exp (-(Real.sqrt (1 + (β * C) ^ 2) - β * C) / 4) * Real.exp (-β * ν / 2) ≤
      metropolisFilter β ν := by
  rw [← Real.exp_add, metropolisFilter_apply]
  exact Real.exp_le_exp.mpr (by
    linarith [sqrt_one_add_sq_sub_anti (mul_le_mul_of_nonneg_left hC hβ.le)])

/-- Lower bound on `metropolisFilter β ν` for `ν ≤ c` and `0 ≤ β`. -/
theorem metropolisFilter_ge_of_le {β c ν : ℝ} (hβ : 0 ≤ β) (hν : ν ≤ c) :
    metropolisFilter β c ≤ metropolisFilter β ν :=
  metropolisFilter_antitone hβ hν

/-! ### 5. Stretched-exponential regularized Metropolis filter -/

/-- Even stretched-exponential regularization weight `exp ((1 + (β * ν) ^ 2) ^ θ)`. -/
def regularizedMetropolisWeight (β θ ν : ℝ) : ℝ :=
  Real.exp ((1 + (β * ν) ^ 2) ^ θ)

/-- Unapplied definitional equation for `regularizedMetropolisWeight`. -/
theorem regularizedMetropolisWeight_def :
    regularizedMetropolisWeight = fun β θ ν ↦ Real.exp ((1 + (β * ν) ^ 2) ^ θ) := by
  rfl

/-- Evaluation of `regularizedMetropolisWeight`. -/
@[simp]
theorem regularizedMetropolisWeight_apply (β θ ν : ℝ) :
    regularizedMetropolisWeight β θ ν = Real.exp ((1 + (β * ν) ^ 2) ^ θ) := by
  rfl

/-- Positivity of `regularizedMetropolisWeight`. -/
theorem regularizedMetropolisWeight_pos (β θ ν : ℝ) :
    0 < regularizedMetropolisWeight β θ ν :=
  Real.exp_pos _

/-- Evenness of `regularizedMetropolisWeight` in the frequency variable. -/
theorem regularizedMetropolisWeight_even (β θ ν : ℝ) :
    regularizedMetropolisWeight β θ (-ν) = regularizedMetropolisWeight β θ ν := by
  rw [regularizedMetropolisWeight_apply, regularizedMetropolisWeight_apply,
    show (β * -ν) ^ 2 = (β * ν) ^ 2 by ring]

/-- Smooth Metropolis filter modulated by a stretched-exponential decay factor. -/
def regularizedMetropolisFilter (β δ θ ν : ℝ) : ℝ :=
  metropolisFilter β ν * Real.exp (-δ * regularizedMetropolisWeight β θ ν)

/-- Unapplied definitional equation for `regularizedMetropolisFilter`. -/
theorem regularizedMetropolisFilter_def :
    regularizedMetropolisFilter =
      fun β δ θ ν ↦ metropolisFilter β ν * Real.exp (-δ * regularizedMetropolisWeight β θ ν) := by
  rfl

/-- Evaluation of `regularizedMetropolisFilter`. -/
@[simp]
theorem regularizedMetropolisFilter_apply (β δ θ ν : ℝ) :
    regularizedMetropolisFilter β δ θ ν =
      metropolisFilter β ν * Real.exp (-δ * regularizedMetropolisWeight β θ ν) := by
  rfl

/-- Positivity of `regularizedMetropolisFilter`. -/
theorem regularizedMetropolisFilter_pos (β δ θ ν : ℝ) :
    0 < regularizedMetropolisFilter β δ θ ν :=
  mul_pos (metropolisFilter_pos β ν) (Real.exp_pos _)

/-- For `0 ≤ δ`, the regularized Metropolis filter is bounded above by `metropolisFilter`. -/
theorem regularizedMetropolisFilter_le_metropolisFilter {β δ θ ν : ℝ} (hδ : 0 ≤ δ) :
    regularizedMetropolisFilter β δ θ ν ≤ metropolisFilter β ν := by
  rw [regularizedMetropolisFilter_apply]
  have hexp : Real.exp (-δ * regularizedMetropolisWeight β θ ν) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(regularizedMetropolisWeight_pos β θ ν).le])
  exact (mul_le_mul_of_nonneg_left hexp (metropolisFilter_pos β ν).le).trans (mul_one _).le

/-- For `0 ≤ δ`, the regularized Metropolis filter is bounded above by `1`. -/
theorem regularizedMetropolisFilter_le_one {β δ θ ν : ℝ} (hδ : 0 ≤ δ) :
    regularizedMetropolisFilter β δ θ ν ≤ 1 :=
  (regularizedMetropolisFilter_le_metropolisFilter hδ).trans (metropolisFilter_le_one β ν)

/-- The regularized Metropolis filter satisfies `IsKMSFilter β`. -/
theorem isKMSFilter_regularizedMetropolisFilter (β δ θ : ℝ) :
    IsKMSFilter β (fun ν ↦ (regularizedMetropolisFilter β δ θ ν : ℂ)) := by
  have heq :
      (fun ν ↦ (regularizedMetropolisFilter β δ θ ν : ℂ)) =
        fun ν ↦ (metropolisFilter β ν : ℂ) *
          ((Real.exp (-δ * regularizedMetropolisWeight β θ ν) : ℝ) : ℂ) := by
    funext ν; rw [regularizedMetropolisFilter_apply, Complex.ofReal_mul]
  rw [heq]
  exact (isKMSFilter_metropolisFilter β).mul_even fun ν ↦ by rw [regularizedMetropolisWeight_even]

/-- For `0 ≤ δ`, the regularized Metropolis filter is a bounded KMS filter. -/
theorem isBoundedKMSFilter_regularizedMetropolisFilter {β δ θ : ℝ} (hδ : 0 ≤ δ) :
    IsBoundedKMSFilter β (fun ν ↦ (regularizedMetropolisFilter β δ θ ν : ℂ)) := by
  refine ⟨isKMSFilter_regularizedMetropolisFilter β δ θ, 1, zero_lt_one, ?_, ?_⟩
  · intro ν
    rw [Complex.norm_real, Real.norm_of_nonneg (regularizedMetropolisFilter_pos β δ θ ν).le]
    exact regularizedMetropolisFilter_le_one hδ
  · intro ν
    rw [Complex.norm_real, Real.norm_of_nonneg (regularizedMetropolisFilter_pos β δ θ ν).le]
    exact (mul_le_mul_of_nonneg_left (regularizedMetropolisFilter_le_metropolisFilter hδ)
      (Real.exp_pos _).le).trans (metropolisFilter_mul_exp_half_le_one β ν)

/-! ### 6. Gaussian envelope and convolution density -/

/-- Frequency-domain Gaussian envelope `exp (-ν ^ 2 / (8 * σ ^ 2))`. -/
def gaussianEnvelope (σ ν : ℝ) : ℝ :=
  Real.exp (-ν ^ 2 / (8 * σ ^ 2))

/-- Unapplied definitional equation for `gaussianEnvelope`. -/
theorem gaussianEnvelope_def :
    gaussianEnvelope = fun σ ν ↦ Real.exp (-ν ^ 2 / (8 * σ ^ 2)) := by
  rfl

/-- Evaluation of `gaussianEnvelope`. -/
@[simp]
theorem gaussianEnvelope_apply (σ ν : ℝ) :
    gaussianEnvelope σ ν = Real.exp (-ν ^ 2 / (8 * σ ^ 2)) := by
  rfl

/-- Positivity of `gaussianEnvelope`. -/
theorem gaussianEnvelope_pos (σ ν : ℝ) : 0 < gaussianEnvelope σ ν :=
  Real.exp_pos _

/-- Upper bound `gaussianEnvelope σ ν ≤ 1`. -/
theorem gaussianEnvelope_le_one (σ ν : ℝ) : gaussianEnvelope σ ν ≤ 1 := by
  rw [gaussianEnvelope_apply, Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- Evenness of `gaussianEnvelope` in the frequency variable. -/
theorem gaussianEnvelope_even (σ ν : ℝ) : gaussianEnvelope σ (-ν) = gaussianEnvelope σ ν := by
  rw [gaussianEnvelope_apply, gaussianEnvelope_apply]; ring_nf

/-- Value of `gaussianEnvelope` at zero frequency. -/
theorem gaussianEnvelope_zero (σ : ℝ) : gaussianEnvelope σ 0 = 1 := by
  simp [gaussianEnvelope_apply]

/-- Time-domain normalized Gaussian density `σ * √(2 / π) * exp (-2 * σ ^ 2 * s ^ 2)`. -/
def gaussianConvolutionDensity (σ s : ℝ) : ℝ :=
  σ * Real.sqrt (2 / Real.pi) * Real.exp (-2 * σ ^ 2 * s ^ 2)

/-- Unapplied definitional equation for `gaussianConvolutionDensity`. -/
theorem gaussianConvolutionDensity_def :
    gaussianConvolutionDensity =
      fun σ s ↦ σ * Real.sqrt (2 / Real.pi) * Real.exp (-2 * σ ^ 2 * s ^ 2) := by
  rfl

/-- Evaluation of `gaussianConvolutionDensity`. -/
@[simp]
theorem gaussianConvolutionDensity_apply (σ s : ℝ) :
    gaussianConvolutionDensity σ s =
      σ * Real.sqrt (2 / Real.pi) * Real.exp (-2 * σ ^ 2 * s ^ 2) := by
  rfl

/-- Nonnegativity of `gaussianConvolutionDensity` for `0 ≤ σ`. -/
theorem gaussianConvolutionDensity_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) :
    0 ≤ gaussianConvolutionDensity σ s := by
  rw [gaussianConvolutionDensity_apply]; positivity

/-- Positivity of `gaussianConvolutionDensity` for `0 < σ`. -/
theorem gaussianConvolutionDensity_pos {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    0 < gaussianConvolutionDensity σ s := by
  rw [gaussianConvolutionDensity_apply]; positivity

/-- Evenness of `gaussianConvolutionDensity` in the time variable. -/
theorem gaussianConvolutionDensity_even (σ s : ℝ) :
    gaussianConvolutionDensity σ (-s) = gaussianConvolutionDensity σ s := by
  rw [gaussianConvolutionDensity_apply, gaussianConvolutionDensity_apply]; ring_nf

/-- Integrability of `gaussianConvolutionDensity σ` for `0 < σ`. -/
theorem integrable_gaussianConvolutionDensity {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianConvolutionDensity σ) := by
  have heq :
      gaussianConvolutionDensity σ =
        fun s ↦ (σ * Real.sqrt (2 / Real.pi)) * Real.exp (-(2 * σ ^ 2) * s ^ 2) := by
    funext s; rw [gaussianConvolutionDensity_apply]; ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * σ ^ 2)).const_mul _

private theorem gaussian_prefactor_mul_sqrt {σ : ℝ} (hσ : 0 < σ) :
    σ * Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2)) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod :
      Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2)) = Real.sqrt (1 / σ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [mul_assoc, hprod, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hσ.le]
  field_simp

/-- The Gaussian convolution density integrates to `1` for `0 < σ`. -/
theorem integral_gaussianConvolutionDensity {σ : ℝ} (hσ : 0 < σ) :
    ∫ s : ℝ, gaussianConvolutionDensity σ s = 1 := by
  have heq :
      (fun s : ℝ ↦ gaussianConvolutionDensity σ s) =
        fun s ↦ (σ * Real.sqrt (2 / Real.pi)) * Real.exp (-(2 * σ ^ 2) * s ^ 2) := by
    funext s; rw [gaussianConvolutionDensity_apply]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian (2 * σ ^ 2)]
  exact gaussian_prefactor_mul_sqrt hσ

/-- Fourier duality: the positive-frequency Fourier integral of `gaussianConvolutionDensity σ`
equals `gaussianEnvelope σ`. -/
theorem fourier_gaussianConvolutionDensity {σ : ℝ} (hσ : 0 < σ) (ν : ℝ) :
    ∫ s : ℝ,
        (gaussianConvolutionDensity σ s : ℂ) * Complex.exp (Complex.I * (ν : ℂ) * (s : ℂ)) =
      (gaussianEnvelope σ ν : ℂ) := by
  set b : ℂ := ((2 * σ ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    change 0 < ((2 * σ ^ 2 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; positivity
  have hint_eq :
      (fun s : ℝ ↦
          (gaussianConvolutionDensity σ s : ℂ) *
            Complex.exp (Complex.I * (ν : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦
          ((σ * Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (ν : ℂ) * (s : ℂ)) * Complex.exp (-b * (s : ℂ) ^ 2)) := by
    funext s
    rw [gaussianConvolutionDensity_apply, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [show ((-2 * σ ^ 2 * s ^ 2 : ℝ) : ℂ) = -b * (s : ℂ) ^ 2 by simp only [b]; push_cast; ring]
    ring
  rw [hint_eq, integral_const_mul, fourierIntegral_gaussian hb (ν : ℂ)]
  have hcpow :
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    have hnn : 0 ≤ Real.pi / (2 * σ ^ 2) := by positivity
    have hdiv : (Real.pi : ℂ) / b = ((Real.pi / (2 * σ ^ 2) : ℝ) : ℂ) := by simp [b]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [Real.sqrt_eq_rpow, hdiv, h12, ← Complex.ofReal_cpow hnn]
  have hcexp : Complex.exp (-(ν : ℂ) ^ 2 / (4 * b)) = (gaussianEnvelope σ ν : ℂ) := by
    rw [gaussianEnvelope_apply, Complex.ofReal_exp]; congr 1; simp only [b]; push_cast; ring
  rw [hcpow, hcexp, ← mul_assoc, ← Complex.ofReal_mul, gaussian_prefactor_mul_sqrt hσ,
    Complex.ofReal_one, one_mul]

/-- Exact convolution semigroup law for `gaussianConvolutionDensity`. -/
theorem gaussianConvolutionDensity_convolution {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (t : ℝ) :
    ∫ s : ℝ, gaussianConvolutionDensity σ₁ (t - s) * gaussianConvolutionDensity σ₂ s =
      gaussianConvolutionDensity (σ₁ * σ₂ / Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) t := by
  set S : ℝ := σ₁ ^ 2 + σ₂ ^ 2
  have hS : 0 < S := by positivity
  set σs : ℝ := σ₁ * σ₂ / Real.sqrt S
  set μ : ℝ := σ₁ ^ 2 / S * t
  have hσs_sq : σs ^ 2 = σ₁ ^ 2 * σ₂ ^ 2 / S := by
    simp only [σs, div_pow, mul_pow, Real.sq_sqrt hS.le]
  have hquad : ∀ s : ℝ,
      -2 * σ₁ ^ 2 * (t - s) ^ 2 + -2 * σ₂ ^ 2 * s ^ 2 =
        -(2 * S) * (s - μ) ^ 2 + -2 * σs ^ 2 * t ^ 2 := by
    intro s; rw [hσs_sq]; have hSne : S ≠ 0 := hS.ne'; simp only [μ]; field_simp; simp only [S]
    ring
  have hpref :
      σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
          Real.sqrt (Real.pi / (2 * S)) =
        σs * Real.sqrt (2 / Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq2pi : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hrt :
        (2 / Real.pi) * Real.sqrt (Real.pi / (2 * S)) = Real.sqrt (2 / Real.pi) / Real.sqrt S := by
      rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hsS : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
      field_simp; nlinarith
    calc
      σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
          Real.sqrt (Real.pi / (2 * S))
        = σ₁ * σ₂ * ((Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            Real.sqrt (Real.pi / (2 * S))) := by ring
      _ = σ₁ * σ₂ * (Real.sqrt (2 / Real.pi) / Real.sqrt S) := by rw [hsq2pi, hrt]
      _ = σs * Real.sqrt (2 / Real.pi) := by simp only [σs]; ring
  have hint_eq :
      (fun s : ℝ ↦ gaussianConvolutionDensity σ₁ (t - s) * gaussianConvolutionDensity σ₂ s) =
        fun s ↦
          (σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
              Real.exp (-2 * σs ^ 2 * t ^ 2)) *
            Real.exp (-(2 * S) * (s - μ) ^ 2) := by
    funext s
    rw [gaussianConvolutionDensity_apply, gaussianConvolutionDensity_apply]
    have hexp :
        Real.exp (-2 * σ₁ ^ 2 * (t - s) ^ 2) * Real.exp (-2 * σ₂ ^ 2 * s ^ 2) =
          Real.exp (-2 * σs ^ 2 * t ^ 2) * Real.exp (-(2 * S) * (s - μ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hquad s, add_comm]
    linarith [show
      σ₁ * Real.sqrt (2 / Real.pi) * Real.exp (-2 * σ₁ ^ 2 * (t - s) ^ 2) *
          (σ₂ * Real.sqrt (2 / Real.pi) * Real.exp (-2 * σ₂ ^ 2 * s ^ 2)) =
        σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
          (Real.exp (-2 * σ₁ ^ 2 * (t - s) ^ 2) * Real.exp (-2 * σ₂ ^ 2 * s ^ 2)) by ring,
      show
        σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
            (Real.exp (-2 * σs ^ 2 * t ^ 2) * Real.exp (-(2 * S) * (s - μ) ^ 2)) =
          (σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
            Real.exp (-2 * σs ^ 2 * t ^ 2)) * Real.exp (-(2 * S) * (s - μ) ^ 2) by ring,
      congrArg (fun z ↦ σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) * z) hexp]
  rw [hint_eq, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(2 * S) * u ^ 2)) μ,
    integral_gaussian (2 * S), gaussianConvolutionDensity_apply]
  calc
    σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
        Real.exp (-2 * σs ^ 2 * t ^ 2) * Real.sqrt (Real.pi / (2 * S))
      = (σ₁ * Real.sqrt (2 / Real.pi) * (σ₂ * Real.sqrt (2 / Real.pi)) *
          Real.sqrt (Real.pi / (2 * S))) * Real.exp (-2 * σs ^ 2 * t ^ 2) := by ring
    _ = σs * Real.sqrt (2 / Real.pi) * Real.exp (-2 * σs ^ 2 * t ^ 2) := by rw [hpref]

/-! ### 7. Hyperbolic secant weight and kernel -/

/-- Time-domain hyperbolic secant thermal weight `1 / (β * cosh (2 * π * t / β))`. -/
def sechWeight (β t : ℝ) : ℝ :=
  1 / (β * Real.cosh (2 * Real.pi * t / β))

/-- Unapplied definitional equation for `sechWeight`. -/
theorem sechWeight_def :
    sechWeight = fun β t ↦ 1 / (β * Real.cosh (2 * Real.pi * t / β)) := by
  rfl

/-- Evaluation of `sechWeight`. -/
@[simp]
theorem sechWeight_apply (β t : ℝ) :
    sechWeight β t = 1 / (β * Real.cosh (2 * Real.pi * t / β)) := by
  rfl

/-- Positivity of `sechWeight` for `0 < β`. -/
theorem sechWeight_pos {β : ℝ} (hβ : 0 < β) (t : ℝ) : 0 < sechWeight β t :=
  div_pos one_pos (mul_pos hβ (Real.cosh_pos _))

/-- Evenness of `sechWeight` in the time variable. -/
theorem sechWeight_even (β t : ℝ) : sechWeight β (-t) = sechWeight β t := by
  rw [sechWeight_apply, sechWeight_apply, show 2 * Real.pi * -t / β = -(2 * Real.pi * t / β) by
    ring, Real.cosh_neg]

private theorem inv_cosh_le_four_div_one_add_sq (u : ℝ) :
    (Real.cosh u)⁻¹ ≤ 4 * (1 + u ^ 2)⁻¹ := by
  have hcosh_ge : (1 + u ^ 2) / 4 ≤ Real.cosh u := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    have hcosh_abs : Real.exp |u| / 2 ≤ Real.cosh u := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_pos (-|u|)]
    linarith [abs_nonneg u]
  calc
    (Real.cosh u)⁻¹ ≤ ((1 + u ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) hcosh_ge
    _ = 4 * (1 + u ^ 2)⁻¹ := by field_simp

/-- Integrability of `sechWeight β` for `0 < β`. -/
theorem integrable_sechWeight {β : ℝ} (hβ : 0 < β) : Integrable (sechWeight β) := by
  set c : ℝ := 2 * Real.pi / β
  have hc : c ≠ 0 := by have hpi := Real.pi_pos; positivity
  have hdom : Integrable (fun t : ℝ ↦ (4 / β) * (1 + (c * t) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' hc).const_mul (4 / β)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    rw [sechWeight_def]
    refine continuous_const.div ?_ (fun t ↦ (mul_pos hβ (Real.cosh_pos _)).ne')
    exact continuous_const.mul (Real.continuous_cosh.comp (by fun_prop))
  · rw [Real.norm_of_nonneg (sechWeight_pos hβ t).le, sechWeight_apply, one_div, mul_inv,
      show 2 * Real.pi * t / β = c * t by simp only [c]; ring]
    calc
      β⁻¹ * (Real.cosh (c * t))⁻¹ ≤ β⁻¹ * (4 * (1 + (c * t) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (inv_cosh_le_four_div_one_add_sq (c * t)) (inv_nonneg.mpr hβ.le)
      _ = (4 / β) * (1 + (c * t) ^ 2)⁻¹ := by ring

private theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have heq : Real.sinh = fun x ↦ (Real.exp x + -Real.exp (-x)) / 2 := by
    funext x; rw [Real.sinh_eq, sub_eq_add_neg]
  rw [heq]
  have hneg : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  exact (Real.tendsto_exp_atTop.atTop_add hneg.neg).atTop_div_const (by norm_num)

private theorem tendsto_sinh_atBot : Tendsto Real.sinh atBot atBot := by
  have heq : Real.sinh = fun x ↦ -Real.sinh (-x) := by funext x; rw [Real.sinh_neg, neg_neg]
  rw [heq]
  exact tendsto_neg_atTop_atBot.comp (tendsto_sinh_atTop.comp tendsto_neg_atBot_atTop)

/-- Exact integral of `sechWeight β` on `ℝ` for `0 < β`. -/
theorem integral_sechWeight {β : ℝ} (hβ : 0 < β) : ∫ t : ℝ, sechWeight β t = 1 / 2 := by
  set F : ℝ → ℝ := fun t ↦ (1 / (2 * Real.pi)) * Real.arctan (Real.sinh (2 * Real.pi * t / β))
  have hderiv : ∀ t : ℝ, HasDerivAt F (sechWeight β t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x / β) (2 * Real.pi / β) t := by
      convert (hasDerivAt_id t).const_mul (2 * Real.pi / β) using 1
      · ext x; simp; ring
      · simp
    have hsinh :
        HasDerivAt (fun x : ℝ ↦ Real.sinh (2 * Real.pi * x / β))
          (Real.cosh (2 * Real.pi * t / β) * (2 * Real.pi / β)) t :=
      hlin.sinh
    have harctan :
        HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.sinh (2 * Real.pi * x / β)))
          ((1 / (1 + Real.sinh (2 * Real.pi * t / β) ^ 2)) *
            (Real.cosh (2 * Real.pi * t / β) * (2 * Real.pi / β))) t :=
      HasDerivAt.comp t (Real.hasDerivAt_arctan _) hsinh
    convert harctan.const_mul (1 / (2 * Real.pi)) using 1
    rw [sechWeight_apply, show 1 + Real.sinh (2 * Real.pi * t / β) ^ 2 =
        Real.cosh (2 * Real.pi * t / β) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * Real.pi * t / β)]]
    have hcosh : Real.cosh (2 * Real.pi * t / β) ≠ 0 := (Real.cosh_pos _).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hβne : β ≠ 0 := hβ.ne'
    field_simp
  have hc : 0 < 2 * Real.pi / β := by have hpi := Real.pi_pos; positivity
  have hmul_top : Tendsto (fun t : ℝ ↦ 2 * Real.pi * t / β) atTop atTop := by
    convert tendsto_id.const_mul_atTop hc using 1; ext t; dsimp; ring
  have hmul_bot : Tendsto (fun t : ℝ ↦ 2 * Real.pi * t / β) atBot atBot := by
    convert tendsto_id.const_mul_atBot hc using 1; ext t; dsimp; ring
  have htop : Tendsto F atTop (𝓝 (1 / 4 : ℝ)) := by
    have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_sinh_atTop.comp hmul_top)).const_mul (1 / (2 * Real.pi))
    have hval : (1 / (2 * Real.pi)) * (Real.pi / 2) = (1 / 4 : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rwa [hval] at h
  have hbot : Tendsto F atBot (𝓝 (-(1 / 4 : ℝ))) := by
    have h := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_sinh_atBot.comp hmul_bot)).const_mul (1 / (2 * Real.pi))
    have hval : (1 / (2 * Real.pi)) * (-(Real.pi / 2)) = -(1 / 4 : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rwa [hval] at h
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_sechWeight hβ) hbot htop]
  norm_num

/-- Frequency-domain hyperbolic secant kernel `1 / (2 * cosh (β * ν / 4))`. -/
def sechKernel (β ν : ℝ) : ℝ :=
  1 / (2 * Real.cosh (β * ν / 4))

/-- Unapplied definitional equation for `sechKernel`. -/
theorem sechKernel_def :
    sechKernel = fun β ν ↦ 1 / (2 * Real.cosh (β * ν / 4)) := by
  rfl

/-- Evaluation of `sechKernel`. -/
@[simp]
theorem sechKernel_apply (β ν : ℝ) :
    sechKernel β ν = 1 / (2 * Real.cosh (β * ν / 4)) := by
  rfl

/-- Positivity of `sechKernel`. -/
theorem sechKernel_pos (β ν : ℝ) : 0 < sechKernel β ν :=
  div_pos one_pos (mul_pos two_pos (Real.cosh_pos _))

/-- Upper bound `sechKernel β ν ≤ 1 / 2`. -/
theorem sechKernel_le_half (β ν : ℝ) : sechKernel β ν ≤ 1 / 2 := by
  rw [sechKernel_apply]
  exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith [Real.one_le_cosh (β * ν / 4)])

/-- Evenness of `sechKernel` in the frequency variable. -/
theorem sechKernel_even (β ν : ℝ) : sechKernel β (-ν) = sechKernel β ν := by
  rw [sechKernel_apply, sechKernel_apply, show β * -ν / 4 = -(β * ν / 4) by ring, Real.cosh_neg]

/-- Positive exponential tilt of `sechKernel` yields the logistic factor
`(1 + exp (-β * ν / 2))⁻¹`. -/
theorem sechKernel_mul_exp_quarter (β ν : ℝ) :
    sechKernel β ν * Real.exp (β * ν / 4) = 1 / (1 + Real.exp (-β * ν / 2)) := by
  rw [sechKernel_apply, Real.cosh_eq,
    show 2 * ((Real.exp (β * ν / 4) + Real.exp (-(β * ν / 4))) / 2) =
      Real.exp (β * ν / 4) + Real.exp (-(β * ν / 4)) by ring,
    show -β * ν / 2 = -(β * ν / 2) by ring]
  have hne1 : Real.exp (β * ν / 4) + Real.exp (-(β * ν / 4)) ≠ 0 := by positivity
  have hne2 : 1 + Real.exp (-(β * ν / 2)) ≠ 0 := by positivity
  have hexp : Real.exp (β * ν / 4) * Real.exp (-(β * ν / 2)) = Real.exp (-(β * ν / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp; linarith

/-- Negative exponential tilt of `sechKernel` yields the Fermi-Dirac factor
`(1 + exp (β * ν / 2))⁻¹`. -/
theorem sechKernel_mul_exp_neg_quarter (β ν : ℝ) :
    sechKernel β ν * Real.exp (-β * ν / 4) = 1 / (1 + Real.exp (β * ν / 2)) := by
  have h := sechKernel_mul_exp_quarter β (-ν)
  rw [sechKernel_even, show β * -ν / 4 = -β * ν / 4 by ring,
    show -β * -ν / 2 = β * ν / 2 by ring] at h
  exact h

/-! ### 8. Fermi-Dirac drift symbol and Gaussian drift kernel -/

/-- Frequency-domain Fermi-Dirac drift symbol `-(1 + tanh (-β * ν / 4)) / 2`. -/
def fermiDriftSymbol (β ν : ℝ) : ℝ :=
  -(1 + Real.tanh (-β * ν / 4)) / 2

/-- Unapplied definitional equation for `fermiDriftSymbol`. -/
theorem fermiDriftSymbol_def :
    fermiDriftSymbol = fun β ν ↦ -(1 + Real.tanh (-β * ν / 4)) / 2 := by
  rfl

/-- Evaluation of `fermiDriftSymbol`. -/
@[simp]
theorem fermiDriftSymbol_apply (β ν : ℝ) :
    fermiDriftSymbol β ν = -(1 + Real.tanh (-β * ν / 4)) / 2 := by
  rfl

/-- Logistic representation of `fermiDriftSymbol`. -/
theorem fermiDriftSymbol_eq_neg_inv_one_add_exp (β ν : ℝ) :
    fermiDriftSymbol β ν = -(1 / (1 + Real.exp (β * ν / 2))) := by
  rw [fermiDriftSymbol_apply, show -β * ν / 4 = -(β * ν / 4) by ring,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, neg_neg]
  have hne1 : Real.exp (-(β * ν / 4)) + Real.exp (β * ν / 4) ≠ 0 := by positivity
  have hne2 : 1 + Real.exp (β * ν / 2) ≠ 0 := by positivity
  have hexp : Real.exp (-(β * ν / 4)) * Real.exp (β * ν / 2) = Real.exp (β * ν / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp; linarith

/-- Representation of `fermiDriftSymbol` in terms of `sechKernel`. -/
theorem fermiDriftSymbol_eq_neg_sechKernel (β ν : ℝ) :
    fermiDriftSymbol β ν = -(sechKernel β ν * Real.exp (-β * ν / 4)) := by
  rw [fermiDriftSymbol_eq_neg_inv_one_add_exp, sechKernel_mul_exp_neg_quarter]

/-- Uniform bound `|fermiDriftSymbol β ν| ≤ 1`. -/
theorem fermiDriftSymbol_abs_le_one (β ν : ℝ) : |fermiDriftSymbol β ν| ≤ 1 := by
  rw [fermiDriftSymbol_eq_neg_inv_one_add_exp, abs_neg]
  have hpos : 0 < 1 + Real.exp (β * ν / 2) := by positivity
  rw [abs_of_pos (div_pos one_pos hpos)]
  exact div_le_one_of_le₀ (by linarith [Real.exp_pos (β * ν / 2)]) hpos.le

/-- Gaussian-regularized Fermi-Dirac drift kernel in the time domain. -/
def gaussianDriftKernel (β σ t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ ν : ℝ, ((gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))

/-- Unapplied definitional equation for `gaussianDriftKernel`. -/
theorem gaussianDriftKernel_def :
    gaussianDriftKernel =
      fun β σ (t : ℝ) ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ ν : ℝ, ((gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) := by
  rfl

/-- Evaluation of `gaussianDriftKernel`. -/
@[simp]
theorem gaussianDriftKernel_apply (β σ t : ℝ) :
    gaussianDriftKernel β σ t =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ ν : ℝ, ((gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) := by
  rfl

private theorem norm_cexp_neg_I_mul (ν t : ℝ) :
    ‖Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (-Complex.I * (ν : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero]

private theorem integrable_gaussianEnvelope {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianEnvelope σ) := by
  have heq : gaussianEnvelope σ = fun ν : ℝ ↦ Real.exp (-(1 / (8 * σ ^ 2)) * ν ^ 2) := by
    funext ν; rw [gaussianEnvelope_apply]; congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * σ ^ 2))

/-- Integrability of the frequency-domain integrand defining `gaussianDriftKernel` for `0 < σ`. -/
theorem integrable_gaussianDriftIntegrand (β : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Integrable (fun ν : ℝ ↦
      ((gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))) := by
  refine (integrable_gaussianEnvelope hσ).mono' ?_ (Filter.Eventually.of_forall fun ν ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hcont1 : Continuous (fun ν : ℝ ↦ gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2))) := by
      rw [gaussianEnvelope_def]
      exact (Real.continuous_exp.comp (by fun_prop)).div
        (continuous_const.add (Real.continuous_exp.comp (by fun_prop))) (fun _ ↦ by positivity)
    exact (Complex.continuous_ofReal.comp hcont1).mul (Complex.continuous_exp.comp (by fun_prop))
  · rw [norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real]
    have hden_ge : 1 ≤ 1 + Real.exp (β * ν / 2) := by linarith [Real.exp_pos (β * ν / 2)]
    rw [Real.norm_of_nonneg (div_nonneg (gaussianEnvelope_pos σ ν).le (by linarith))]
    exact div_le_self (gaussianEnvelope_pos σ ν).le hden_ge

/-- Uniform norm bound `‖gaussianDriftKernel β σ t‖ ≤ σ * √(2 / π)` for `0 < σ`. -/
theorem norm_gaussianDriftKernel_le (β : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖gaussianDriftKernel β σ t‖ ≤ σ * Real.sqrt (2 / Real.pi) := by
  rw [gaussianDriftKernel_apply, norm_mul, norm_inv]
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2pi_norm]
  have hint_le :
      ‖∫ ν : ℝ, ((gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))‖ ≤
        ∫ ν : ℝ, gaussianEnvelope σ ν := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (integrable_gaussianDriftIntegrand β hσ t).norm
      (integrable_gaussianEnvelope hσ) (fun ν ↦ ?_)
    rw [norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real]
    have hden_ge : 1 ≤ 1 + Real.exp (β * ν / 2) := by linarith [Real.exp_pos (β * ν / 2)]
    rw [Real.norm_of_nonneg (div_nonneg (gaussianEnvelope_pos σ ν).le (by linarith))]
    exact div_le_self (gaussianEnvelope_pos σ ν).le hden_ge
  have hgauss : ∫ ν : ℝ, gaussianEnvelope σ ν = 2 * σ * Real.sqrt (2 * Real.pi) := by
    have heq : gaussianEnvelope σ = fun ν : ℝ ↦ Real.exp (-(1 / (8 * σ ^ 2)) * ν ^ 2) := by
      funext ν; rw [gaussianEnvelope_apply]; congr 1; ring
    rw [heq, integral_gaussian (1 / (8 * σ ^ 2))]
    have hrew : Real.pi / (1 / (8 * σ ^ 2)) = (2 * σ) ^ 2 * (2 * Real.pi) := by field_simp; ring
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hfinal :
      (2 * Real.pi)⁻¹ * (2 * σ * Real.sqrt (2 * Real.pi)) = σ * Real.sqrt (2 / Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    field_simp; nlinarith
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ ν : ℝ, ((gaussianEnvelope σ ν / (1 + Real.exp (β * ν / 2)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * ∫ ν : ℝ, gaussianEnvelope σ ν :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * Real.pi)⁻¹ * (2 * σ * Real.sqrt (2 * Real.pi)) := by rw [hgauss]
    _ = σ * Real.sqrt (2 / Real.pi) := hfinal

end KMSFilter
