module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Unitary Angular-Frequency Fourier Transform

This module develops the paper-independent, universe-polymorphic theory of the unitary
angular-frequency Fourier transform on finite-dimensional real inner product spaces $E$ of
dimension $d = \dim_{\mathbb{R}} E$:
$$\hat{f}(k) = (2\pi)^{-d/2} \int_E e^{i\langle k, x\rangle} f(x)\,\mathrm{d}x,
  \qquad
  \check{g}(x) = (2\pi)^{-d/2} \int_E e^{-i\langle k, x\rangle} g(k)\,\mathrm{d}k.$$

We define the pointwise integrals `MeasureTheory.unitaryAngularFourier` and
`MeasureTheory.unitaryAngularFourierInv`, relate them to Mathlib's $2\pi$-normalized transforms
`𝓕⁻` and `𝓕`, establish conjugation, parity, and orthogonal/radial symmetries, construct the
continuous linear maps `SchwartzMap.unitaryAngularFourierCLM`,
`SchwartzMap.unitaryAngularFourierInvCLM`, and continuous linear equivalence
`SchwartzMap.unitaryAngularFourierCLE` on Schwartz space $\mathcal{S}(E, F)$, prove the
angular-frequency derivative, Laplacian, Parseval, and Plancherel identities, and prove
high-order vanishing at the origin from vanishing moments of Schwartz functions.

## Main declarations

* `MeasureTheory.unitaryAngularFourier`, `MeasureTheory.unitaryAngularFourier_def`,
  `MeasureTheory.unitaryAngularFourier_zero`, `MeasureTheory.unitaryAngularFourier_neg`,
  `MeasureTheory.unitaryAngularFourier_smul`, `MeasureTheory.unitaryAngularFourier_add`,
  `MeasureTheory.unitaryAngularFourier_congr_ae`, `MeasureTheory.norm_unitaryAngularFourier_le`,
  `MeasureTheory.unitaryAngularFourier_eq_fourierInv`: pointwise angular-frequency Fourier
  integral and its link to `𝓕⁻`.
* `MeasureTheory.unitaryAngularFourierInv`, `MeasureTheory.unitaryAngularFourierInv_def`,
  `MeasureTheory.unitaryAngularFourierInv_zero`, `MeasureTheory.unitaryAngularFourierInv_neg`,
  `MeasureTheory.unitaryAngularFourierInv_smul`, `MeasureTheory.unitaryAngularFourierInv_add`,
  `MeasureTheory.unitaryAngularFourierInv_congr_ae`,
  `MeasureTheory.unitaryAngularFourierInv_eq_fourier`,
  `MeasureTheory.unitaryAngularFourierInv_eq_unitaryAngularFourier_neg`,
  `MeasureTheory.unitaryAngularFourier_eq_unitaryAngularFourierInv_neg`,
  `MeasureTheory.Integrable.unitaryAngularFourierInv_unitaryAngularFourier_eq`: pointwise
  angular-frequency inverse transform, link to `𝓕`, and $L^1$ inversion.
* `MeasureTheory.unitaryAngularFourier_ofReal_neg`, `MeasureTheory.unitaryAngularFourier_neg_arg`,
  `MeasureTheory.unitaryAngularFourier_even_of_even`,
  `MeasureTheory.unitaryAngularFourier_ofReal_im_eq_zero_of_even`,
  `MeasureTheory.unitaryAngularFourier_comp_linearIsometryEquiv`,
  `MeasureTheory.unitaryAngularFourier_eq_of_norm_eq_of_radial`: Hermitian conjugation, evenness,
  reality, orthogonal equivariance, and radial invariance.
* `SchwartzMap.unitaryAngularFourierCLM`, `SchwartzMap.unitaryAngularFourierCLM_def`,
  `SchwartzMap.unitaryAngularFourierCLM_apply`, `SchwartzMap.unitaryAngularFourierInvCLM`,
  `SchwartzMap.unitaryAngularFourierInvCLM_def`, `SchwartzMap.unitaryAngularFourierInvCLM_apply`,
  `SchwartzMap.unitaryAngularFourierInvCLM_unitaryAngularFourierCLM`,
  `SchwartzMap.unitaryAngularFourierCLM_unitaryAngularFourierInvCLM`,
  `SchwartzMap.unitaryAngularFourierCLE`,
  `SchwartzMap.unitaryAngularFourierCLE_toContinuousLinearMap`,
  `SchwartzMap.unitaryAngularFourierCLE_symm_toContinuousLinearMap`,
  `SchwartzMap.unitaryAngularFourierCLE_apply`,
  `SchwartzMap.unitaryAngularFourierCLE_symm_apply`: continuous linear operators and equivalence on
  Schwartz space.
* `SchwartzMap.unitaryAngularFourierCLM_lineDerivOp_apply`,
  `SchwartzMap.unitaryAngularFourierCLM_laplacian_apply`,
  `SchwartzMap.lineDerivOp_unitaryAngularFourierCLM_apply`: derivative and Laplacian rules on
  `𝓢(E, F)`.
* `SchwartzMap.integral_inner_unitaryAngularFourierCLM`,
  `SchwartzMap.integral_norm_sq_unitaryAngularFourierCLM`: Parseval and Plancherel identities on
  `𝓢(E, H)`.
* `SchwartzMap.unitaryAngularFourier_isBigO_of_vanishing_moments`,
  `SchwartzMap.unitaryAngularFourier_isBigO_pow_four_of_even_vanishing_moments`: $O(\|k\|^{N+1})$
  and even $O(\|k\|^4)$ decay near the origin from vanishing moments.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Real Topology

private lemma two_pi_rpow_neg_half_sq_mul_inv_pow (d : ℕ) :
    ((2 * Real.pi) ^ (-(d : ℝ) / 2)) * ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        |(2 * Real.pi)⁻¹ ^ d|⁻¹ =
      1 := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [abs_of_pos (pow_pos (inv_pos.mpr hpi) d), inv_pow, inv_inv, ← Real.rpow_add hpi,
    ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_add hpi]
  have hexp : -(d : ℝ) / 2 + -(d : ℝ) / 2 + (d : ℝ) = 0 := by ring
  rw [hexp, Real.rpow_zero]

namespace MeasureTheory

section Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The unitary angular-frequency Fourier transform of `f : E → F` at `k : E`, defined by
`(2π)^{-d/2} • ∫ x, exp (i ⟪k, x⟫) • f x`, where `d = Module.finrank ℝ E`. -/
def unitaryAngularFourier (f : E → F) (k : E) : F :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp (Complex.I * (inner ℝ k x : ℂ)) • f x

/-- Definitional unfolding of `MeasureTheory.unitaryAngularFourier`. -/
theorem unitaryAngularFourier_def (f : E → F) (k : E) :
    unitaryAngularFourier f k =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (Complex.I * (inner ℝ k x : ℂ)) • f x := by
  unfold unitaryAngularFourier
  rfl

/-- `unitaryAngularFourier` vanishes on the zero function. -/
@[simp]
theorem unitaryAngularFourier_zero (k : E) :
    unitaryAngularFourier (0 : E → F) k = 0 := by
  simp [unitaryAngularFourier_def]

/-- `unitaryAngularFourier` commutes with negation of the function. -/
theorem unitaryAngularFourier_neg (f : E → F) (k : E) :
    unitaryAngularFourier (-f) k = -unitaryAngularFourier f k := by
  rw [unitaryAngularFourier_def, unitaryAngularFourier_def, ← smul_neg]
  congr 1
  simp_rw [Pi.neg_apply, smul_neg, integral_neg]

/-- `unitaryAngularFourier` commutes with complex scalar multiplication. -/
theorem unitaryAngularFourier_smul (c : ℂ) (f : E → F) (k : E) :
    unitaryAngularFourier (c • f) k = c • unitaryAngularFourier f k := by
  rw [unitaryAngularFourier_def, unitaryAngularFourier_def]
  have hint :
      (∫ x : E, Complex.exp (Complex.I * (inner ℝ k x : ℂ)) • (c • f) x) =
        c • ∫ x : E, Complex.exp (Complex.I * (inner ℝ k x : ℂ)) • f x := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, smul_comm]
  rw [hint, smul_comm]

/-- `unitaryAngularFourier` is additive on integrable functions. -/
theorem unitaryAngularFourier_add {f g : E → F} (hf : Integrable f) (hg : Integrable g) (k : E) :
    unitaryAngularFourier (f + g) k =
      unitaryAngularFourier f k + unitaryAngularFourier g k := by
  have hint : ∀ {h : E → F}, Integrable h →
      Integrable (fun x : E ↦ Complex.exp (Complex.I * (inner ℝ k x : ℂ)) • h x) := by
    intro h hh
    have hcont : Continuous (fun x : E ↦ Complex.exp (Complex.I * (inner ℝ k x : ℂ))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp
    refine hh.norm.mono' (hcont.aestronglyMeasurable.smul hh.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
  rw [unitaryAngularFourier_def, unitaryAngularFourier_def, unitaryAngularFourier_def, ← smul_add]
  congr 1
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add (hint hf) (hint hg)

/-- `unitaryAngularFourier` respects almost-everywhere equality. -/
theorem unitaryAngularFourier_congr_ae {f₁ f₂ : E → F} (hf : f₁ =ᵐ[volume] f₂) (k : E) :
    unitaryAngularFourier f₁ k = unitaryAngularFourier f₂ k := by
  rw [unitaryAngularFourier_def, unitaryAngularFourier_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [hx]

/-- Pointwise norm bound for `unitaryAngularFourier` in terms of the $L^1$ norm. -/
theorem norm_unitaryAngularFourier_le (f : E → F) (k : E) :
    ‖unitaryAngularFourier f k‖ ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖f x‖ := by
  rw [unitaryAngularFourier_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Real.two_pi_pos.le _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Exact rescaling relation linking `unitaryAngularFourier` to Mathlib's inverse Fourier
integral `𝓕⁻`. -/
theorem unitaryAngularFourier_eq_fourierInv (f : E → F) (k : E) :
    unitaryAngularFourier f k =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        𝓕⁻ f ((2 * Real.pi)⁻¹ • k) := by
  rw [unitaryAngularFourier_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  have hinner : ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪k, x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [hinner]
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- The unitary angular-frequency inverse Fourier transform of `g : E → F` at `x : E`, defined by
`(2π)^{-d/2} • ∫ k, exp (-i ⟪k, x⟫) • g k`, where `d = Module.finrank ℝ E`. -/
def unitaryAngularFourierInv (g : E → F) (x : E) : F :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ k : E, Complex.exp (-(Complex.I * (inner ℝ k x : ℂ))) • g k

/-- Definitional unfolding of `MeasureTheory.unitaryAngularFourierInv`. -/
theorem unitaryAngularFourierInv_def (g : E → F) (x : E) :
    unitaryAngularFourierInv g x =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ k : E, Complex.exp (-(Complex.I * (inner ℝ k x : ℂ))) • g k := by
  unfold unitaryAngularFourierInv
  rfl

/-- `unitaryAngularFourierInv` vanishes on the zero function. -/
@[simp]
theorem unitaryAngularFourierInv_zero (x : E) :
    unitaryAngularFourierInv (0 : E → F) x = 0 := by
  simp [unitaryAngularFourierInv_def]

/-- `unitaryAngularFourierInv` commutes with negation of the function. -/
theorem unitaryAngularFourierInv_neg (g : E → F) (x : E) :
    unitaryAngularFourierInv (-g) x = -unitaryAngularFourierInv g x := by
  rw [unitaryAngularFourierInv_def, unitaryAngularFourierInv_def, ← smul_neg]
  congr 1
  simp_rw [Pi.neg_apply, smul_neg, integral_neg]

/-- `unitaryAngularFourierInv` commutes with complex scalar multiplication. -/
theorem unitaryAngularFourierInv_smul (c : ℂ) (g : E → F) (x : E) :
    unitaryAngularFourierInv (c • g) x = c • unitaryAngularFourierInv g x := by
  rw [unitaryAngularFourierInv_def, unitaryAngularFourierInv_def]
  have hint :
      (∫ k : E, Complex.exp (-(Complex.I * (inner ℝ k x : ℂ))) • (c • g) k) =
        c • ∫ k : E, Complex.exp (-(Complex.I * (inner ℝ k x : ℂ))) • g k := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, smul_comm]
  rw [hint, smul_comm]

/-- `unitaryAngularFourierInv` is additive on integrable functions. -/
theorem unitaryAngularFourierInv_add {g₁ g₂ : E → F} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (x : E) :
    unitaryAngularFourierInv (g₁ + g₂) x =
      unitaryAngularFourierInv g₁ x + unitaryAngularFourierInv g₂ x := by
  have hint : ∀ {h : E → F}, Integrable h →
      Integrable (fun k : E ↦ Complex.exp (-(Complex.I * (inner ℝ k x : ℂ))) • h k) := by
    intro h hh
    have hcont : Continuous (fun k : E ↦ Complex.exp (-(Complex.I * (inner ℝ k x : ℂ)))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).neg.cexp
    refine hh.norm.mono' (hcont.aestronglyMeasurable.smul hh.aestronglyMeasurable)
      (.of_forall fun k ↦ ?_)
    rw [norm_smul,
      show -(Complex.I * (inner ℝ k x : ℂ)) = Complex.I * ((-inner ℝ k x : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  rw [unitaryAngularFourierInv_def, unitaryAngularFourierInv_def, unitaryAngularFourierInv_def,
    ← smul_add]
  congr 1
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add (hint hg₁) (hint hg₂)

/-- `unitaryAngularFourierInv` respects almost-everywhere equality. -/
theorem unitaryAngularFourierInv_congr_ae {g₁ g₂ : E → F} (hg : g₁ =ᵐ[volume] g₂) (x : E) :
    unitaryAngularFourierInv g₁ x = unitaryAngularFourierInv g₂ x := by
  rw [unitaryAngularFourierInv_def, unitaryAngularFourierInv_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with k hk
  rw [hk]

/-- Exact rescaling relation linking `unitaryAngularFourierInv` to Mathlib's Fourier integral
`𝓕`. -/
theorem unitaryAngularFourierInv_eq_fourier (g : E → F) (x : E) :
    unitaryAngularFourierInv g x =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        𝓕 g ((2 * Real.pi)⁻¹ • x) := by
  rw [unitaryAngularFourierInv_def, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only
  congr 2
  have hinner : ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪k, x⟫_ℝ :=
    real_inner_smul_right k x (2 * Real.pi)⁻¹
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [hinner]
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- Pointwise reflection symmetry: `unitaryAngularFourierInv g x = unitaryAngularFourier g (-x)`.
-/
theorem unitaryAngularFourierInv_eq_unitaryAngularFourier_neg (g : E → F) (x : E) :
    unitaryAngularFourierInv g x = unitaryAngularFourier g (-x) := by
  rw [unitaryAngularFourierInv_def, unitaryAngularFourier_def]
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only
  simp [inner_neg_left, real_inner_comm]

/-- Pointwise reflection symmetry: `unitaryAngularFourier f k = unitaryAngularFourierInv f (-k)`.
-/
theorem unitaryAngularFourier_eq_unitaryAngularFourierInv_neg (f : E → F) (k : E) :
    unitaryAngularFourier f k = unitaryAngularFourierInv f (-k) := by
  rw [unitaryAngularFourierInv_eq_unitaryAngularFourier_neg, neg_neg]

/-- **Pointwise $L^1$ Fourier inversion** for the unitary angular-frequency Fourier transform at
every continuity point of `f` whenever both `f` and `unitaryAngularFourier f` are integrable. -/
theorem Integrable.unitaryAngularFourierInv_unitaryAngularFourier_eq [CompleteSpace F] {f : E → F}
    (hf : Integrable f) (hF : Integrable (unitaryAngularFourier f)) {x : E}
    (hx : ContinuousAt f x) :
    unitaryAngularFourierInv (unitaryAngularFourier f) x = f x := by
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  have hFun : unitaryAngularFourier f = fun k ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        𝓕⁻ f ((2 * Real.pi)⁻¹ • k) := by
    ext k
    exact unitaryAngularFourier_eq_fourierInv f k
  have hF_inv_dil : Integrable (fun k : E ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ • k)) := by
    have hsm : Integrable (fun k : E ↦
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕⁻ f ((2 * Real.pi)⁻¹ • k)) :=
      hFun ▸ hF
    exact (integrable_smul_iff hc_pos.ne' (fun k : E ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ • k))).mp hsm
  have hF_inv : Integrable (𝓕⁻ f) :=
    (integrable_comp_smul_iff volume (𝓕⁻ f) (inv_ne_zero hpi_ne)).mp hF_inv_dil
  have hF_fourier : Integrable (𝓕 f) := by
    have hneg : 𝓕 f = fun y : E ↦ 𝓕⁻ f (-y) := by
      ext y
      simp [Real.fourierInv_eq_fourier_neg]
    rw [hneg]
    exact hF_inv.comp_neg
  have hconst : 𝓕 (fun k : E ↦
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕⁻ f ((2 * Real.pi)⁻¹ • k))
      ((2 * Real.pi)⁻¹ • x) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        𝓕 (fun k : E ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ • k)) ((2 * Real.pi)⁻¹ • x) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← MeasureTheory.integral_smul]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [← Complex.coe_smul, smul_comm, Complex.coe_smul]
  have hdil : 𝓕 (fun k : E ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ • k)) ((2 * Real.pi)⁻¹ • x) =
      |(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E|⁻¹ • 𝓕 (𝓕⁻ f) x := by
    rw [TauCeti.fourier_comp_smul, inv_inv, smul_smul, mul_inv_cancel₀ hpi_ne, one_smul]
  rw [unitaryAngularFourierInv_eq_fourier, hFun, hconst, hdil, smul_smul, smul_smul,
    two_pi_rpow_neg_half_sq_mul_inv_pow, one_smul]
  exact hf.fourier_fourierInv_eq hF_fourier hx

end Pointwise

section Symmetries

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Hermitian conjugation symmetry for real-valued functions:
`star (unitaryAngularFourier (fun x ↦ (f x : ℂ)) k)` equals
`unitaryAngularFourier (fun x ↦ (f x : ℂ)) (-k)`. -/
theorem unitaryAngularFourier_ofReal_neg (f : E → ℝ) (k : E) :
    star (unitaryAngularFourier (fun x ↦ (f x : ℂ)) k) =
      unitaryAngularFourier (fun x ↦ (f x : ℂ)) (-k) := by
  rw [unitaryAngularFourier_def, unitaryAngularFourier_def, Complex.real_smul,
    Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
    mul_comm _ (((2 * Real.pi) ^ _ : ℝ) : ℂ), ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp

/-- Negating the frequency argument equals negating the spatial argument of the input function:
`unitaryAngularFourier f (-k) = unitaryAngularFourier (fun x ↦ f (-x)) k`. -/
theorem unitaryAngularFourier_neg_arg (f : E → F) (k : E) :
    unitaryAngularFourier f (-k) = unitaryAngularFourier (fun x ↦ f (-x)) k := by
  rw [unitaryAngularFourier_def, unitaryAngularFourier_def]
  congr 1
  rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp [inner_neg_left, inner_neg_right]

/-- Parity symmetry: if `f` is even (`∀ x, f (-x) = f x`), then `unitaryAngularFourier f` is
even. -/
theorem unitaryAngularFourier_even_of_even {f : E → F} (hf : ∀ x : E, f (-x) = f x) (k : E) :
    unitaryAngularFourier f (-k) = unitaryAngularFourier f k := by
  rw [unitaryAngularFourier_neg_arg]
  congr 1
  ext x
  exact hf x

/-- Reality of the transform of an even real-valued function:
if `f : E → ℝ` is even, then `(unitaryAngularFourier (fun x ↦ (f x : ℂ)) k).im = 0`. -/
theorem unitaryAngularFourier_ofReal_im_eq_zero_of_even {f : E → ℝ}
    (hf : ∀ x : E, f (-x) = f x) (k : E) :
    (unitaryAngularFourier (fun x ↦ (f x : ℂ)) k).im = 0 := by
  have heven : ∀ x : E, (f (-x) : ℂ) = (f x : ℂ) := fun x ↦ congrArg Complex.ofReal (hf x)
  have hconj : star (unitaryAngularFourier (fun x ↦ (f x : ℂ)) k) =
      unitaryAngularFourier (fun x ↦ (f x : ℂ)) k :=
    (unitaryAngularFourier_ofReal_neg f k).trans (unitaryAngularFourier_even_of_even heven k)
  exact Complex.conj_eq_iff_im.mp hconj

/-- Orthogonal equivariance: for every linear isometry equivalence `U : E₁ ≃ₗᵢ[ℝ] E₂`,
`unitaryAngularFourier (f ∘ U) k = unitaryAngularFourier f (U k)`. -/
theorem unitaryAngularFourier_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) (f : E₂ → F) (k : E₁) :
    unitaryAngularFourier (f ∘ U) k = unitaryAngularFourier f (U k) := by
  rw [unitaryAngularFourier_eq_fourierInv, unitaryAngularFourier_eq_fourierInv,
    U.toLinearEquiv.finrank_eq, Real.fourierInv_comp_linearIsometry, map_smul]

/-- Radial invariance: if `f` depends only on `‖x‖`, then `unitaryAngularFourier f` depends only
on `‖k‖`. -/
theorem unitaryAngularFourier_eq_of_norm_eq_of_radial {f : E → F}
    (hf : ∀ x y : E, ‖x‖ = ‖y‖ → f x = f y) {k₁ k₂ : E} (hk : ‖k₁‖ = ‖k₂‖) :
    unitaryAngularFourier f k₁ = unitaryAngularFourier f k₂ := by
  let U : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (k₁ - k₂))ᗮ
  have hU : U k₁ = k₂ := Submodule.reflection_sub hk
  have hcomp : f ∘ U = f := by
    ext x
    exact hf (U x) x (U.norm_map x)
  rw [← hU, ← unitaryAngularFourier_comp_linearIsometryEquiv U f k₁, hcomp]

end Symmetries

end MeasureTheory

namespace SchwartzMap

open scoped LineDeriv Laplacian

private def twoPiInvCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))

private lemma twoPiInvCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    twoPiInvCLE E x = (2 * Real.pi)⁻¹ • x :=
  rfl

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The unitary angular-frequency Fourier transform as a continuous `ℂ`-linear map on Schwartz
space `𝓢(E, F)`. -/
def unitaryAngularFourierCLM : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    ((compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE E)) ∘L
      (FourierTransform.fourierInvCLM ℂ 𝓢(E, F)))

/-- Definitional unfolding of `SchwartzMap.unitaryAngularFourierCLM`. -/
theorem unitaryAngularFourierCLM_def :
    (unitaryAngularFourierCLM : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
        ((compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹
            (inv_ne_zero Real.two_pi_pos.ne')) : E ≃L[ℝ] E)) ∘L
          (FourierTransform.fourierInvCLM ℂ 𝓢(E, F))) := by
  unfold unitaryAngularFourierCLM twoPiInvCLE
  rfl

/-- Pointwise evaluation of `unitaryAngularFourierCLM` coincides with
`MeasureTheory.unitaryAngularFourier`. -/
@[simp]
theorem unitaryAngularFourierCLM_apply (f : 𝓢(E, F)) (k : E) :
    (unitaryAngularFourierCLM f : E → F) k = MeasureTheory.unitaryAngularFourier f k := by
  rw [unitaryAngularFourierCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    FourierTransform.fourierInvCLM_apply, smul_apply, compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
    Units.val_mk0, Complex.coe_smul, MeasureTheory.unitaryAngularFourier_eq_fourierInv,
    ← SchwartzMap.fourierInv_coe]

/-- The unitary angular-frequency inverse Fourier transform as a continuous `ℂ`-linear map on
Schwartz space `𝓢(E, F)`. -/
def unitaryAngularFourierInvCLM : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    ((compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE E)) ∘L
      (FourierTransform.fourierCLM ℂ 𝓢(E, F)))

/-- Definitional unfolding of `SchwartzMap.unitaryAngularFourierInvCLM`. -/
theorem unitaryAngularFourierInvCLM_def :
    (unitaryAngularFourierInvCLM : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
        ((compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹
            (inv_ne_zero Real.two_pi_pos.ne')) : E ≃L[ℝ] E)) ∘L
          (FourierTransform.fourierCLM ℂ 𝓢(E, F))) := by
  unfold unitaryAngularFourierInvCLM twoPiInvCLE
  rfl

/-- Pointwise evaluation of `unitaryAngularFourierInvCLM` coincides with
`MeasureTheory.unitaryAngularFourierInv`. -/
@[simp]
theorem unitaryAngularFourierInvCLM_apply (f : 𝓢(E, F)) (x : E) :
    (unitaryAngularFourierInvCLM f : E → F) x = MeasureTheory.unitaryAngularFourierInv f x := by
  rw [unitaryAngularFourierInvCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    FourierTransform.fourierCLM_apply, smul_apply, compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
    Units.val_mk0, Complex.coe_smul, MeasureTheory.unitaryAngularFourierInv_eq_fourier,
    ← SchwartzMap.fourier_coe]

section Inversion

variable [CompleteSpace F]

/-- Left inversion for the unitary angular-frequency Fourier transform on Schwartz space. -/
@[simp]
theorem unitaryAngularFourierInvCLM_unitaryAngularFourierCLM (f : 𝓢(E, F)) :
    unitaryAngularFourierInvCLM (unitaryAngularFourierCLM f) = f := by
  ext x
  rw [unitaryAngularFourierInvCLM_apply]
  have hfun : (fun k : E ↦ (unitaryAngularFourierCLM f : E → F) k) =
      MeasureTheory.unitaryAngularFourier (f : E → F) := by
    ext k
    exact unitaryAngularFourierCLM_apply f k
  have hF : Integrable (MeasureTheory.unitaryAngularFourier (f : E → F)) := by
    rw [← hfun]
    exact (unitaryAngularFourierCLM f).integrable
  have hcongr : MeasureTheory.unitaryAngularFourierInv
      (fun k : E ↦ (unitaryAngularFourierCLM f : E → F) k) x =
      MeasureTheory.unitaryAngularFourierInv
        (MeasureTheory.unitaryAngularFourier (f : E → F)) x :=
    MeasureTheory.unitaryAngularFourierInv_congr_ae (.of_forall fun k ↦ by
      exact unitaryAngularFourierCLM_apply f k) x
  change MeasureTheory.unitaryAngularFourierInv
    (fun k : E ↦ (unitaryAngularFourierCLM f : E → F) k) x = f x
  rw [hcongr]
  exact f.integrable.unitaryAngularFourierInv_unitaryAngularFourier_eq hF
    f.continuous.continuousAt

/-- Right inversion for the unitary angular-frequency Fourier transform on Schwartz space. -/
@[simp]
theorem unitaryAngularFourierCLM_unitaryAngularFourierInvCLM (f : 𝓢(E, F)) :
    unitaryAngularFourierCLM (unitaryAngularFourierInvCLM f) = f := by
  ext x
  rw [unitaryAngularFourierCLM_apply,
    MeasureTheory.unitaryAngularFourier_eq_unitaryAngularFourierInv_neg]
  have heven_neg : (fun k : E ↦ MeasureTheory.unitaryAngularFourierInv (f : E → F) k) =
      fun k : E ↦ MeasureTheory.unitaryAngularFourier (fun y : E ↦ f (-y)) k := by
    ext k
    exact (MeasureTheory.unitaryAngularFourierInv_eq_unitaryAngularFourier_neg (f : E → F) k).trans
      (MeasureTheory.unitaryAngularFourier_neg_arg (f : E → F) k)
  have hf_neg_int : Integrable (fun y : E ↦ f (-y)) := f.integrable.comp_neg
  have hF_neg_int : Integrable (MeasureTheory.unitaryAngularFourier (fun y : E ↦ f (-y))) := by
    have h1 : Integrable (fun k : E ↦ (unitaryAngularFourierInvCLM f : E → F) k) :=
      (unitaryAngularFourierInvCLM f).integrable
    simpa only [unitaryAngularFourierInvCLM_apply, heven_neg] using h1
  have hf_neg_cont : ContinuousAt (fun y : E ↦ f (-y)) (-x) :=
    (f.continuous.comp continuous_neg).continuousAt
  have hcongr : MeasureTheory.unitaryAngularFourierInv
      (fun k : E ↦ (unitaryAngularFourierInvCLM f : E → F) k) (-x) =
      MeasureTheory.unitaryAngularFourierInv
        (MeasureTheory.unitaryAngularFourier (fun y : E ↦ f (-y))) (-x) := by
    refine MeasureTheory.unitaryAngularFourierInv_congr_ae (.of_forall fun k ↦ ?_) (-x)
    rw [unitaryAngularFourierInvCLM_apply]
    exact congrFun heven_neg k
  change MeasureTheory.unitaryAngularFourierInv
    (fun k : E ↦ (unitaryAngularFourierInvCLM f : E → F) k) (-x) = f x
  rw [hcongr, hf_neg_int.unitaryAngularFourierInv_unitaryAngularFourier_eq hF_neg_int hf_neg_cont,
    neg_neg]

/-- The unitary angular-frequency Fourier transform on Schwartz space `𝓢(E, F)` as a continuous
`ℂ`-linear equivalence. -/
def unitaryAngularFourierCLE : 𝓢(E, F) ≃L[ℂ] 𝓢(E, F) where
  toLinearEquiv :=
    { toFun := unitaryAngularFourierCLM
      invFun := unitaryAngularFourierInvCLM
      left_inv := unitaryAngularFourierInvCLM_unitaryAngularFourierCLM
      right_inv := unitaryAngularFourierCLM_unitaryAngularFourierInvCLM
      map_add' := unitaryAngularFourierCLM.map_add
      map_smul' := unitaryAngularFourierCLM.map_smul }
  continuous_toFun := unitaryAngularFourierCLM.continuous
  continuous_invFun := unitaryAngularFourierInvCLM.continuous

/-- Coercion of `unitaryAngularFourierCLE` to a continuous linear map equals
`unitaryAngularFourierCLM`. -/
theorem unitaryAngularFourierCLE_toContinuousLinearMap :
    (unitaryAngularFourierCLE (E := E) (F := F) : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) =
      unitaryAngularFourierCLM := by
  unfold unitaryAngularFourierCLE
  rfl

/-- Coercion of `unitaryAngularFourierCLE.symm` to a continuous linear map equals
`unitaryAngularFourierInvCLM`. -/
theorem unitaryAngularFourierCLE_symm_toContinuousLinearMap :
    ((unitaryAngularFourierCLE (E := E) (F := F)).symm : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) =
      unitaryAngularFourierInvCLM := by
  unfold unitaryAngularFourierCLE
  rfl

/-- Evaluation of `unitaryAngularFourierCLE` equals `unitaryAngularFourierCLM`. -/
@[simp]
theorem unitaryAngularFourierCLE_apply (f : 𝓢(E, F)) :
    unitaryAngularFourierCLE f = unitaryAngularFourierCLM f := by
  unfold unitaryAngularFourierCLE
  rfl

/-- Evaluation of `unitaryAngularFourierCLE.symm` equals `unitaryAngularFourierInvCLM`. -/
@[simp]
theorem unitaryAngularFourierCLE_symm_apply (f : 𝓢(E, F)) :
    unitaryAngularFourierCLE.symm f = unitaryAngularFourierInvCLM f := by
  unfold unitaryAngularFourierCLE
  rfl

end Inversion

section Derivatives

/-- The unitary angular-frequency Fourier transform sends the directional derivative `∂_{v} f` to
multiplication by `-i ⟪k, v⟫`. -/
theorem unitaryAngularFourierCLM_lineDerivOp_apply (f : 𝓢(E, F)) (v k : E) :
    unitaryAngularFourierCLM (∂_{v} f) k =
      (-(Complex.I * (inner ℝ k v : ℂ))) • unitaryAngularFourierCLM f k := by
  rw [unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_eq_fourierInv,
    ← SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_apply_eq_fourier_neg,
    SchwartzMap.fourier_lineDerivOp_apply, unitaryAngularFourierCLM_apply,
    MeasureTheory.unitaryAngularFourier_eq_fourierInv, ← SchwartzMap.fourierInv_coe,
    SchwartzMap.fourierInv_apply_eq_fourier_neg, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, smul_smul, mul_comm (((2 * Real.pi) ^ _ : ℝ) : ℂ)]
  congr 2
  rw [inner_neg_left, real_inner_smul_left]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- The unitary angular-frequency Fourier transform sends the Laplacian `Δ f` to multiplication by
`-‖k‖ ^ 2`. -/
theorem unitaryAngularFourierCLM_laplacian_apply (f : 𝓢(E, F)) (k : E) :
    unitaryAngularFourierCLM (Δ f) k =
      (-(‖k‖ ^ 2 : ℝ) : ℂ) • unitaryAngularFourierCLM f k := by
  rw [unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_eq_fourierInv,
    ← SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_apply_eq_fourier_neg,
    SchwartzMap.fourier_laplacian_apply, unitaryAngularFourierCLM_apply,
    MeasureTheory.unitaryAngularFourier_eq_fourierInv, ← SchwartzMap.fourierInv_coe,
    SchwartzMap.fourierInv_apply_eq_fourier_neg, ← Complex.coe_smul, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, smul_smul, mul_comm (((2 * Real.pi) ^ _ : ℝ) : ℂ)]
  congr 2
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos), mul_pow]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- Differentiating `unitaryAngularFourierCLM f` in direction `v` corresponds to multiplying `f`
by `i ⟪x, v⟫` in physical space. -/
theorem lineDerivOp_unitaryAngularFourierCLM_apply (f : 𝓢(E, F)) (v k : E) :
    ∂_{v} (unitaryAngularFourierCLM f) k =
      Complex.I •
        unitaryAngularFourierCLM
          (SchwartzMap.smulLeftCLM F (fun x ↦ (inner ℝ x v : ℂ)) f) k := by
  have hv_real : (fun x : E ↦ inner ℝ x v).HasTemperateGrowth := by fun_prop
  have hsmul_eq : SchwartzMap.smulLeftCLM F (fun x ↦ (inner ℝ x v : ℂ)) f =
      SchwartzMap.smulLeftCLM F (fun x ↦ inner ℝ x v) f := by
    simpa using SchwartzMap.smulLeftCLM_ofReal (𝕜' := ℂ) hv_real f
  conv_lhs =>
    unfold unitaryAngularFourierCLM
    rw [smul_apply, ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
      LineDeriv.lineDerivOp_smul, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
      twoPiInvCLE_apply, LineDeriv.lineDerivOp_left_smul, SchwartzMap.lineDerivOp_fourierInv_eq,
      smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      twoPiInvCLE_apply, smul_apply, FourierTransform.fourierInv_smul, smul_apply, ← hsmul_eq]
  rw [unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_eq_fourierInv,
    ← SchwartzMap.fourierInv_coe, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

end Derivatives

section Plancherel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Parseval identity** for the unitary angular-frequency Fourier transform on `𝓢(E, H)`. -/
theorem integral_inner_unitaryAngularFourierCLM (f g : 𝓢(E, H)) :
    ∫ k : E, ⟪unitaryAngularFourierCLM f k, unitaryAngularFourierCLM g k⟫_ℂ =
      ∫ x : E, ⟪f x, g x⟫_ℂ := by
  have hrew : (fun k : E ↦ ⟪unitaryAngularFourierCLM f k, unitaryAngularFourierCLM g k⟫_ℂ) =
      fun k : E ↦
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) : ℝ) •
          ⟪(𝓕⁻ f) ((2 * Real.pi)⁻¹ • k), (𝓕⁻ g) ((2 * Real.pi)⁻¹ • k)⟫_ℂ := by
    ext k
    simp only [unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_eq_fourierInv,
      ← SchwartzMap.fourierInv_coe]
    conv_lhs =>
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.real_smul]
  have hcov := Measure.integral_comp_smul volume
    (fun y : E ↦ ⟪(𝓕⁻ f) y, (𝓕⁻ g) y⟫_ℂ) (2 * Real.pi)⁻¹
  rw [hrew, integral_smul, hcov, smul_smul, abs_inv, two_pi_rpow_neg_half_sq_mul_inv_pow,
    one_smul]
  have hneg : ∫ y : E, ⟪(𝓕⁻ f) y, (𝓕⁻ g) y⟫_ℂ = ∫ y : E, ⟪(𝓕 f) y, (𝓕 g) y⟫_ℂ := by
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    simp [SchwartzMap.fourierInv_apply_eq_fourier_neg]
  rw [hneg]
  exact SchwartzMap.integral_inner_fourier_fourier f g

/-- **Plancherel identity** for the unitary angular-frequency Fourier transform on `𝓢(E, H)`. -/
theorem integral_norm_sq_unitaryAngularFourierCLM (f : 𝓢(E, H)) :
    ∫ k : E, ‖unitaryAngularFourierCLM f k‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using
    integral_inner_unitaryAngularFourierCLM f f

end Plancherel

end Operators

section VanishingMoments

private def expIMulRem (N : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ)) -
    ∑ m ∈ Finset.range (N + 1), (Complex.I * (s : ℂ)) ^ m / (Nat.factorial m : ℂ)

private lemma expIMulRem_zero (N : ℕ) : expIMulRem N 0 = 0 := by
  simp [expIMulRem, Finset.sum_range_succ']

private lemma expIMulRem_neg (N : ℕ) (s : ℝ) :
    expIMulRem N (-s) = star (expIMulRem N s) := by
  simp only [expIMulRem, star_sub, Complex.star_def, map_sum]
  congr 1
  · rw [← Complex.exp_conj]
    simp
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [map_div₀]

private lemma continuous_expIMulRem (N : ℕ) : Continuous (expIMulRem N) := by
  change Continuous (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) -
    ∑ m ∈ Finset.range (N + 1), (Complex.I * (s : ℂ)) ^ m / (Nat.factorial m : ℂ))
  refine (continuous_const.mul Complex.continuous_ofReal).cexp.sub ?_
  exact continuous_finsetSum _ fun m _ ↦
    ((continuous_const.mul Complex.continuous_ofReal).pow m).div_const _

private lemma hasDerivAt_expIMulRem_succ (N : ℕ) (t : ℝ) :
    HasDerivAt (expIMulRem (N + 1)) (Complex.I * expIMulRem N t) t := by
  have ht : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    simpa [mul_comm] using ht.cexp
  have hterm : ∀ m : ℕ,
      HasDerivAt (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ))
        (Complex.I * ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ))) t := by
    intro m
    have hpow := (ht.pow (m + 1)).div_const (Nat.factorial (m + 1) : ℂ)
    convert hpow using 1
    have hfac : (Nat.factorial (m + 1) : ℂ) = ((m : ℂ) + 1) * (Nat.factorial m : ℂ) := by
      push_cast [Nat.factorial_succ]
      ring
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hfm : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hfac]
    field_simp [hm1, hfm]
    simp [Nat.cast_add, Nat.cast_one]
    ring
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ m ∈ Finset.range (N + 2),
        (Complex.I * (x : ℂ)) ^ m / (Nat.factorial m : ℂ))
      (Complex.I * ∑ m ∈ Finset.range (N + 1),
        (Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ))
      t := by
    have hrew : (fun x : ℝ ↦ ∑ m ∈ Finset.range (N + 2),
        (Complex.I * (x : ℂ)) ^ m / (Nat.factorial m : ℂ)) =
        fun x : ℝ ↦ 1 + ∑ m ∈ Finset.range (N + 1),
          (Complex.I * (x : ℂ)) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ) := by
      ext x
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hrew]
    have hsum_deriv : HasDerivAt
        (fun x : ℝ ↦ ∑ m ∈ Finset.range (N + 1),
          (Complex.I * (x : ℂ)) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ))
        (∑ m ∈ Finset.range (N + 1),
          Complex.I * ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ))) t :=
      HasDerivAt.fun_sum fun m _ ↦ hterm m
    convert (hasDerivAt_const t (1 : ℂ)).add hsum_deriv using 1
    rw [zero_add, Finset.mul_sum]
  change HasDerivAt
    (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) -
      ∑ m ∈ Finset.range (N + 2), (Complex.I * (x : ℂ)) ^ m / (Nat.factorial m : ℂ))
    (Complex.I * expIMulRem N t) t
  convert hexp.sub hsum using 1
  simp [expIMulRem, mul_sub]

private lemma norm_expIMulRem_nonneg (N : ℕ) :
    ∀ s : ℝ, 0 ≤ s → ‖expIMulRem N s‖ ≤ s ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
  induction N with
  | zero =>
    intro s hs
    have ht : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) - 1)
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      intro t
      have h0 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
      simpa [mul_comm] using (h0.cexp).sub_const 1
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ))) volume 0 s :=
      (continuous_const.mul
        ((continuous_const.mul Complex.continuous_ofReal).cexp)).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ht t) hint
    have hval : Complex.exp (Complex.I * (s : ℂ)) - 1 =
        ∫ t in (0 : ℝ)..s, Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
      simpa using hftc.symm
    have hbound : ‖∫ t in (0 : ℝ)..s, Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤
        (1 : ℝ) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]
    simpa [expIMulRem, hval, abs_of_nonneg hs] using hbound
  | succ N ih =>
    intro s hs
    have hint_rem : IntervalIntegrable (fun t : ℝ ↦ Complex.I * expIMulRem N t) volume 0 s :=
      (continuous_const.mul (continuous_expIMulRem N)).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_expIMulRem_succ N t) hint_rem
    rw [expIMulRem_zero, sub_zero] at hftc
    rw [← hftc]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖Complex.I * expIMulRem N t‖) volume 0 s :=
      (continuous_const.mul (continuous_expIMulRem N)).norm.intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
        volume 0 s :=
      ((continuous_pow (N + 1)).div_const _).intervalIntegrable 0 s
    calc
      ‖∫ t in (0 : ℝ)..s, Complex.I * expIMulRem N t‖
        ≤ ∫ t in (0 : ℝ)..s, ‖Complex.I * expIMulRem N t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs
      _ ≤ ∫ t in (0 : ℝ)..s, t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
          refine intervalIntegral.integral_mono_on hs hint1 hint2 fun t ht ↦ ?_
          rw [norm_mul, Complex.norm_I, one_mul]
          exact ih t ht.1
      _ = s ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero (N + 1)),
            sub_zero]
          have hfac : (Nat.factorial (N + 2) : ℝ) =
              ((N : ℝ) + 2) * (Nat.factorial (N + 1) : ℝ) := by
            push_cast [Nat.factorial_succ]
            ring
          rw [hfac, show N + 1 + 1 = N + 2 from rfl, Nat.cast_add, Nat.cast_one]
          simp only [div_eq_mul_inv, mul_inv]
          ring

private lemma norm_exp_I_mul_sub_taylorSum_le (N : ℕ) (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) -
        ∑ m ∈ Finset.range (N + 1), (Complex.I * (s : ℂ)) ^ m / (Nat.factorial m : ℂ)‖ ≤
      |s| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
  change ‖expIMulRem N s‖ ≤ |s| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using norm_expIMulRem_nonneg N s hs
  · rw [show ‖expIMulRem N s‖ = ‖expIMulRem N (-s)‖ by rw [expIMulRem_neg, norm_star],
      abs_of_nonpos hs]
    exact norm_expIMulRem_nonneg N (-s) (neg_nonneg.mpr hs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moment-vanishing decay near the origin**: if a Schwartz function `f : 𝓢(E, ℂ)` has all
directional moments of order `m ≤ N` equal to zero, then `unitaryAngularFourierCLM f` is
`O(‖k‖ ^ (N + 1))` as `k → 0`. -/
theorem unitaryAngularFourier_isBigO_of_vanishing_moments (f : 𝓢(E, ℂ)) (N : ℕ)
    (hN : ∀ m ≤ N, ∀ v : Fin m → E,
      ∫ x : E, (∏ i, (inner ℝ x (v i) : ℂ)) * f x = 0) :
    unitaryAngularFourierCLM f =O[𝓝 0] (fun k ↦ ‖k‖ ^ (N + 1)) := by
  have hint_pow : ∀ m : ℕ, Integrable (fun x : E ↦ ‖x‖ ^ m * ‖f x‖) volume :=
    fun m ↦ f.integrable_pow_mul volume m
  let C : ℝ :=
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) / (Nat.factorial (N + 1) : ℝ)) *
      ∫ x : E, ‖x‖ ^ (N + 1) * ‖f x‖
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun k ↦ ?_)
  have hint_exp : Integrable (fun x : E ↦ Complex.exp (Complex.I * (inner ℝ k x : ℂ)) * f x) := by
    have hcont : Continuous (fun x : E ↦ Complex.exp (Complex.I * (inner ℝ k x : ℂ))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp
    refine f.integrable.norm.mono'
      (hcont.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hint_term : ∀ m : ℕ,
      Integrable (fun x : E ↦
        ((Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) := by
    intro m
    have hcont : Continuous
        (fun x : E ↦ (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).pow m).div_const _
    refine ((hint_pow m).const_mul (‖k‖ ^ m / (Nat.factorial m : ℝ))).mono'
      (hcont.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs]
    have hcs : |inner ℝ k x| ^ m ≤ ‖k‖ ^ m * ‖x‖ ^ m := by
      calc |inner ℝ k x| ^ m ≤ (‖k‖ * ‖x‖) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k x) m
        _ = ‖k‖ ^ m * ‖x‖ ^ m := mul_pow _ _ _
    calc |inner ℝ k x| ^ m / (Nat.factorial m : ℝ) * ‖f x‖
        ≤ (‖k‖ ^ m * ‖x‖ ^ m) / (Nat.factorial m : ℝ) * ‖f x‖ := by
          gcongr
      _ = (‖k‖ ^ m / (Nat.factorial m : ℝ)) * (‖x‖ ^ m * ‖f x‖) := by ring
  have hint_sum : Integrable (fun x : E ↦
      (∑ m ∈ Finset.range (N + 1),
        (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) := by
    have hrew : (fun x : E ↦
        (∑ m ∈ Finset.range (N + 1),
          (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) =
        fun x : E ↦ ∑ m ∈ Finset.range (N + 1),
          ((Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x := by
      ext x
      rw [Finset.sum_mul]
    rw [hrew]
    exact integrable_finsetSum _ fun m _ ↦ hint_term m
  have hzero_sum : (∫ x : E,
      (∑ m ∈ Finset.range (N + 1),
        (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) = 0 := by
    have hrew : (fun x : E ↦
        (∑ m ∈ Finset.range (N + 1),
          (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) =
        fun x : E ↦ ∑ m ∈ Finset.range (N + 1),
          ((Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x := by
      ext x
      rw [Finset.sum_mul]
    rw [hrew, integral_finsetSum _ fun m _ ↦ hint_term m]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hfac : (fun x : E ↦
        ((Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) =
        fun x : E ↦ (Complex.I ^ m / (Nat.factorial m : ℂ)) *
          ((∏ _ : Fin m, (inner ℝ x k : ℂ)) * f x) := by
      ext x
      rw [mul_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, real_inner_comm k x]
      ring
    rw [hfac, integral_const_mul, hN m hm_le (fun _ ↦ k), mul_zero]
  have hint_sub : Integrable (fun x : E ↦
      (Complex.exp (Complex.I * (inner ℝ k x : ℂ)) -
        ∑ m ∈ Finset.range (N + 1),
          (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x) := by
    refine (hint_exp.sub hint_sum).congr (.of_forall fun x ↦ ?_)
    simp [sub_mul]
  have hdiff : ∫ x : E, Complex.exp (Complex.I * (inner ℝ k x : ℂ)) * f x =
      ∫ x : E, (Complex.exp (Complex.I * (inner ℝ k x : ℂ)) -
        ∑ m ∈ Finset.range (N + 1),
          (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x := by
    have hsub := integral_sub hint_exp hint_sum
    rw [hzero_sum, sub_zero] at hsub
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [sub_mul]
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_nonneg Real.two_pi_pos.le _
  have hint_bound : ‖∫ x : E, (Complex.exp (Complex.I * (inner ℝ k x : ℂ)) -
        ∑ m ∈ Finset.range (N + 1),
          (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x‖ ≤
      (‖k‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * ∫ x : E, ‖x‖ ^ (N + 1) * ‖f x‖ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint_sub.norm ((hint_pow (N + 1)).const_mul _) fun x ↦ ?_
    rw [norm_mul]
    have hrem := norm_exp_I_mul_sub_taylorSum_le N (inner ℝ k x)
    have hcs : |inner ℝ k x| ^ (N + 1) ≤ ‖k‖ ^ (N + 1) * ‖x‖ ^ (N + 1) := by
      calc |inner ℝ k x| ^ (N + 1) ≤ (‖k‖ * ‖x‖) ^ (N + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k x) (N + 1)
        _ = ‖k‖ ^ (N + 1) * ‖x‖ ^ (N + 1) := mul_pow _ _ _
    have h1 : ‖Complex.exp (Complex.I * (inner ℝ k x : ℂ)) -
          ∑ m ∈ Finset.range (N + 1),
            (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)‖ ≤
        (‖k‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * ‖x‖ ^ (N + 1) := by
      refine hrem.trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcs (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg (f x))).trans_eq (by ring)
  rw [unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_def,
    Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_nn,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) (N + 1))]
  simp only [smul_eq_mul] at hdiff ⊢
  rw [hdiff]
  calc (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ‖∫ x : E, (Complex.exp (Complex.I * (inner ℝ k x : ℂ)) -
          ∑ m ∈ Finset.range (N + 1),
            (Complex.I * (inner ℝ k x : ℂ)) ^ m / (Nat.factorial m : ℂ)) * f x‖
      ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ((‖k‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) *
            ∫ x : E, ‖x‖ ^ (N + 1) * ‖f x‖) :=
        mul_le_mul_of_nonneg_left hint_bound hpi_nn
    _ = C * ‖k‖ ^ (N + 1) := by dsimp [C]; ring

/-- **Even vanishing-moment corollary**: if `f : 𝓢(E, ℂ)` is even and its zeroth and second
moments vanish, then all odd moments vanish automatically and `unitaryAngularFourierCLM f` is
`O(‖k‖ ^ 4)` as `k → 0`. -/
theorem unitaryAngularFourier_isBigO_pow_four_of_even_vanishing_moments (f : 𝓢(E, ℂ))
    (heven : ∀ x : E, f (-x) = f x) (h0 : ∫ x : E, f x = 0)
    (h2 : ∀ v w : E, ∫ x : E, (inner ℝ x v : ℂ) * (inner ℝ x w : ℂ) * f x = 0) :
    unitaryAngularFourierCLM f =O[𝓝 0] (fun k ↦ ‖k‖ ^ 4) := by
  have hodd : ∀ m : ℕ, Odd m → ∀ v : Fin m → E,
      ∫ x : E, (∏ i, (inner ℝ x (v i) : ℂ)) * f x = 0 := by
    intro m hm v
    have hneg : ∫ x : E, (∏ i, (inner ℝ x (v i) : ℂ)) * f x =
        -∫ x : E, (∏ i, (inner ℝ x (v i) : ℂ)) * f x := by
      conv_lhs => rw [← integral_neg_eq_self _ volume]
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      simp only [inner_neg_left, Complex.ofReal_neg, Finset.prod_neg, Finset.card_univ,
        Fintype.card_fin, hm.neg_one_pow, heven x]
      ring
    have htwo : 2 * ∫ x : E, (∏ i, (inner ℝ x (v i) : ℂ)) * f x = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  refine unitaryAngularFourier_isBigO_of_vanishing_moments f 3 fun m hm v ↦ ?_
  rcases Nat.le_succ_iff.mp hm with hm2 | rfl
  · rcases Nat.le_succ_iff.mp hm2 with hm1 | rfl
    · rcases Nat.le_succ_iff.mp hm1 with hm0 | rfl
      · obtain rfl : m = 0 := Nat.le_zero.mp hm0
        simpa using h0
      · exact hodd 1 (by decide) v
    · simpa [Fin.prod_univ_two, mul_assoc] using h2 (v 0) (v 1)
  · exact hodd 3 (by decide) v

end VanishingMoments

end SchwartzMap
