/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.TwoDim
public import PaperLib.Analysis.Quaternion.AxialSphere
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Convolution.Young
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Two-Dimensional Two-Sided Quaternionic Linear Canonical Transform

This module develops the two-dimensional two-sided quaternionic Linear Canonical Transform (QLCT)
parameterized by `μ, ν ∈ Quaternion.imaginaryUnitSphere` and `A₁, A₂ : SL(2, ℝ)` on
`ℝ × ℝ → ℍ`, Schwartz space `𝓢(ℝ × ℝ, ℍ)`, and `Lp ℍ 2 volume`:

1. **Slice projections, exponentials, and eigenspaces (`Quaternion`)**: `sliceProj`, `sliceProjCLM`,
   `expSlice`, `sliceSplitCLE_eq_add_mul_star`, and orthogonal eigenspaces `eigPlus`/`eigMinus`.
2. **1D kernel and 2D QLCT (`MeasureTheory`)**: `qlctKernel1D`, four-branch `qlct2D`, `L¹` bounds,
   linearity, `qlct2D_sliceEmbed_eq`, and `ℂ_μ`-left / `ℂ_ν`-right linearity.
3. **Splitting, continuity, and $L^1$ inversion**: eigenspace splitting to `(A₁, A₂)` and
   `(A₁, offsetConj A₂)` 2D complex transforms, `continuous_qlct2D`, `qlct2D_inv_ae`, and
   `qlct2D_inv_of_continuous`.
4. **Schwartz & unitary $L^2$ theory**: `qlct2DSchwartzEquiv`, `qlct2DL2`, `L¹ ∩ L²` agreement,
   Plancherel and Parseval identities, `eLpNorm_quatConvolution_le` (`1 ≤ p ≤ ⊤`), and the
   non-vacuity witness `exists_nonzero_qlct2D_inv`.

## Main declarations

* `Quaternion.sliceProj`, `Quaternion.sliceProjCLM`, `Quaternion.expSlice`,
  `Quaternion.sliceSplitCLE_eq_add_mul_star`, `Quaternion.eigPlus`, `Quaternion.eigMinus`.
* `MeasureTheory.qlctKernel1D`, `MeasureTheory.qlct2D`, `MeasureTheory.continuous_qlct2D`,
  `MeasureTheory.qlct2D_inv_ae`, `MeasureTheory.qlct2D_inv_of_continuous`.
* `MeasureTheory.qlct2DSchwartzEquiv`, `MeasureTheory.qlct2DSchwartz`, `MeasureTheory.qlct2DL2`,
  `MeasureTheory.coeFn_qlct2DL2_toLp`, `MeasureTheory.eLpNorm_qlct2D_two`,
  `MeasureTheory.integral_norm_sq_qlct2D`, `MeasureTheory.integral_inner_qlct2D`.
* `MeasureTheory.eLpNorm_quatConvolution_le`, `MeasureTheory.memLp_quatConvolution`,
  `MeasureTheory.integrable_quatConvolution`.
* `MeasureTheory.exists_nonzero_qlct2D_inv`.
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped Convolution ENNReal InnerProductSpace MatrixGroups NNReal Quaternion Real
open scoped RealInnerProductSpace Topology

/-! ### 1. Quaternionic slice projections, exponentials, and eigenspace splitting -/

namespace Quaternion

section SliceHelpers

/-- Canonical complex slice projection `q ↦ q.re + i ⟪q, I⟫` along `I : ℍ`. -/
def sliceProj (I q : ℍ) : ℂ := ⟨q.re, ⟪q, I⟫⟩

/-- Definitional unfolding of `Quaternion.sliceProj`. -/
theorem sliceProj_def (I q : ℍ) : sliceProj I q = ⟨q.re, ⟪q, I⟫⟩ := by rfl

/-- Evaluation of `Quaternion.sliceProj I q`. -/
theorem sliceProj_apply (I q : ℍ) : sliceProj I q = ⟨q.re, ⟪q, I⟫⟩ := by rfl

/-- The slice projection `Quaternion.sliceProj I` bundled as a continuous `ℝ`-linear map
`ℍ →L[ℝ] ℂ`. -/
def sliceProjCLM (I : ℍ) : ℍ →L[ℝ] ℂ where
  toFun := sliceProj I
  map_add' p q := Complex.ext (re_add p q) (inner_add_left p q I)
  map_smul' r q := Complex.ext (by simp [sliceProj_def]) (by simp [sliceProj_def, inner_smul_left])
  cont := by
    have h : sliceProj I = fun q : ℍ ↦ (q.re : ℂ) + (⟪q, I⟫ : ℂ) * Complex.I :=
      funext fun q ↦ Complex.ext (by simp [sliceProj_def]) (by simp [sliceProj_def])
    rw [h]
    exact (Complex.continuous_ofReal.comp continuous_re).add
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

/-- Evaluation of `Quaternion.sliceProjCLM I` at `q : ℍ`. -/
@[simp, grind =]
theorem sliceProjCLM_apply (I q : ℍ) : sliceProjCLM I q = sliceProj I q := by rfl

/-- On any imaginary unit `I ∈ 𝕊`, `sliceProj I` is a left inverse to `sliceEmbed I`. -/
theorem sliceProj_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceProj I (sliceEmbed I z) = z := by
  have h1I : ⟪(z.re : ℍ), I⟫ = 0 := by
    rw [inner_def, star_eq_neg_of_mem_imaginaryUnitSphere hI, mul_neg, re_neg, coe_mul_eq_smul,
      re_smul, hI.1, smul_zero, neg_zero]
  exact Complex.ext (by simp [sliceProj_def, re_sliceEmbed hI])
    (by simp [sliceProj_def, sliceEmbed_def, inner_add_left, inner_smul_left, h1I, hI.2])

/-- For `I ∈ 𝕊`, `sliceProj I` is contractive: `‖sliceProj I q‖ ≤ ‖q‖`. -/
theorem norm_sliceProj_le {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (q : ℍ) :
    ‖sliceProj I q‖ ≤ ‖q‖ := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  let e := sliceSplitCLE hI hJ hIJ
  have hnorm := norm_sliceSplitCLE hI hJ hIJ (e.symm q)
  rw [e.apply_symm_apply] at hnorm
  have hqsq : ‖q‖ ^ 2 = ‖sliceProj I q‖ ^ 2 + ‖(e.symm q).2‖ ^ 2 := by
    rw [hnorm, Real.sq_sqrt (by positivity)]; rfl
  nlinarith [norm_nonneg (sliceProj I q), norm_nonneg q, sq_nonneg ‖(e.symm q).2‖]

/-- Slice exponential `expSlice I θ = sliceEmbed I (exp (i θ))` on `ℍ`. -/
def expSlice (I : ℍ) (θ : ℝ) : ℍ := sliceEmbed I (Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `Quaternion.expSlice`. -/
theorem expSlice_def (I : ℍ) (θ : ℝ) :
    expSlice I θ = sliceEmbed I (Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

/-- Evaluation of `Quaternion.expSlice I θ`. -/
theorem expSlice_apply (I : ℍ) (θ : ℝ) :
    expSlice I θ = sliceEmbed I (Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

/-- Continuity of `θ ↦ expSlice I θ`. -/
@[continuity, fun_prop]
theorem continuous_expSlice (I : ℍ) : Continuous (expSlice I) :=
  (Quaternion.continuous_sliceEmbed I).comp ((Complex.continuous_ofReal.mul continuous_const).cexp)

/-- For `I ∈ 𝕊`, `expSlice I θ` has unit norm. -/
theorem norm_expSlice {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (θ : ℝ) : ‖expSlice I θ‖ = 1 := by
  rw [expSlice_def, norm_sliceEmbed hI, Complex.norm_exp_ofReal_mul_I]

/-- `expSlice I 0 = 1`. -/
theorem expSlice_zero (I : ℍ) : expSlice I 0 = 1 := by simp [expSlice_def]

/-- Addition formula for `expSlice I` when `I ∈ 𝕊`. -/
theorem expSlice_add {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (θ₁ θ₂ : ℝ) :
    expSlice I (θ₁ + θ₂) = expSlice I θ₁ * expSlice I θ₂ := by
  rw [expSlice_def, Complex.ofReal_add, add_mul, Complex.exp_add, sliceEmbed_mul hI,
    ← expSlice_def, ← expSlice_def]

/-- Inversion formula `expSlice I (-θ) = (expSlice I θ)⁻¹` when `I ∈ 𝕊`. -/
theorem expSlice_neg {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (θ : ℝ) :
    expSlice I (-θ) = (expSlice I θ)⁻¹ := by
  rw [expSlice_def, Complex.ofReal_neg, neg_mul, Complex.exp_neg, sliceEmbed_inv hI, ← expSlice_def]

/-- Conjugation formula `star (expSlice I θ) = expSlice I (-θ)` when `I ∈ 𝕊`. -/
theorem star_expSlice {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (θ : ℝ) :
    star (expSlice I θ) = expSlice I (-θ) := by
  rw [expSlice_def, expSlice_def, star_sliceEmbed hI, Complex.star_def, ← Complex.exp_conj]; simp

/-- Along `⟨0, 1, 0, 0⟩`, `expSlice` coincides with the standard complex exponential coercion. -/
theorem expSlice_imI (θ : ℝ) :
    expSlice ⟨0, 1, 0, 0⟩ θ = (Complex.exp ((θ : ℂ) * Complex.I) : ℍ) := by
  rw [expSlice_def, sliceEmbed_imI]

/-- Euler formula `expSlice I θ = cos θ + sin θ • I` for any `I : ℍ`. -/
theorem expSlice_eq_cos_add_sin (I : ℍ) (θ : ℝ) :
    expSlice I θ = (Real.cos θ : ℍ) + Real.sin θ • I := by
  rw [expSlice_def, sliceEmbed_def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Alternative left-multiplied `J` form of the orthogonal slice splitting `sliceSplitCLE`. -/
theorem sliceSplitCLE_eq_add_mul_star {I J : ℍ} (hI : I ∈ imaginaryUnitSphere)
    (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (p : ℂ × ℂ) :
    sliceSplitCLE hI hJ hIJ p = sliceEmbed I p.1 + J * sliceEmbed I (star p.2) := by
  rw [sliceSplitCLE_apply, sliceEmbed_mul_symm_of_inner_eq_zero hI hJ hIJ p.2]

end SliceHelpers

section Eigenspaces

/-- `+1`-eigenspace projection `q ↦ (1 / 2) • (q - μ * q * ν)` for `q ↦ -μ * q * ν` on `ℍ`
(equivalently `q * ν = μ * q`). -/
def eigPlus (μ ν q : ℍ) : ℍ := (1 / 2 : ℝ) • (q - μ * q * ν)

/-- Definitional unfolding of `Quaternion.eigPlus`. -/
theorem eigPlus_def (μ ν q : ℍ) : eigPlus μ ν q = (1 / 2 : ℝ) • (q - μ * q * ν) := by rfl

/-- Evaluation of `Quaternion.eigPlus μ ν q`. -/
theorem eigPlus_apply (μ ν q : ℍ) : eigPlus μ ν q = (1 / 2 : ℝ) • (q - μ * q * ν) := by rfl

/-- Plus-eigenspace projection `Quaternion.eigPlus μ ν` as a continuous `ℝ`-linear map. -/
def eigPlusCLM (μ ν : ℍ) : ℍ →L[ℝ] ℍ where
  toFun := eigPlus μ ν
  map_add' p q := by simp only [eigPlus_def, add_mul, mul_add]; abel_nf; module
  map_smul' r q := by
    simp only [eigPlus_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, RingHom.id_apply,
      smul_comm (1 / 2 : ℝ) r]
  cont := by unfold eigPlus; fun_prop

/-- Evaluation of `Quaternion.eigPlusCLM μ ν` at `q : ℍ`. -/
@[simp, grind =]
theorem eigPlusCLM_apply (μ ν q : ℍ) : eigPlusCLM μ ν q = eigPlus μ ν q := by rfl

/-- `-1`-eigenspace projection `q ↦ (1 / 2) • (q + μ * q * ν)` for `q ↦ -μ * q * ν` on `ℍ`
(equivalently `q * ν = -(μ * q)`). -/
def eigMinus (μ ν q : ℍ) : ℍ := (1 / 2 : ℝ) • (q + μ * q * ν)

/-- Definitional unfolding of `Quaternion.eigMinus`. -/
theorem eigMinus_def (μ ν q : ℍ) : eigMinus μ ν q = (1 / 2 : ℝ) • (q + μ * q * ν) := by rfl

/-- Evaluation of `Quaternion.eigMinus μ ν q`. -/
theorem eigMinus_apply (μ ν q : ℍ) : eigMinus μ ν q = (1 / 2 : ℝ) • (q + μ * q * ν) := by rfl

/-- Minus-eigenspace projection `Quaternion.eigMinus μ ν` as a continuous `ℝ`-linear map. -/
def eigMinusCLM (μ ν : ℍ) : ℍ →L[ℝ] ℍ where
  toFun := eigMinus μ ν
  map_add' p q := by simp only [eigMinus_def, add_mul, mul_add]; abel_nf; module
  map_smul' r q := by
    simp only [eigMinus_def, mul_smul_comm, smul_mul_assoc, ← smul_add, RingHom.id_apply,
      smul_comm (1 / 2 : ℝ) r]
  cont := by unfold eigMinus; fun_prop

/-- Evaluation of `Quaternion.eigMinusCLM μ ν` at `q : ℍ`. -/
@[simp, grind =]
theorem eigMinusCLM_apply (μ ν q : ℍ) : eigMinusCLM μ ν q = eigMinus μ ν q := by rfl

/-- Completeness of the eigenspace decomposition: `eigPlus μ ν q + eigMinus μ ν q = q`. -/
theorem eigPlus_add_eigMinus (μ ν q : ℍ) : eigPlus μ ν q + eigMinus μ ν q = q := by
  simp only [eigPlus_def, eigMinus_def, ← smul_add]
  rw [show (q - μ * q * ν) + (q + μ * q * ν) = (2 : ℝ) • q by rw [two_smul]; abel, smul_smul]
  norm_num

private lemma involution_sq {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : μ * (μ * q * ν) * ν = q := by
  calc μ * (μ * q * ν) * ν = (μ * μ) * q * (ν * ν) := by simp only [mul_assoc]
    _ = q := by
      rw [mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hμ,
        mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hν]; simp

private lemma sliceEmbed_comm {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z w : ℂ) :
    sliceEmbed I z * sliceEmbed I w = sliceEmbed I w * sliceEmbed I z := by
  rw [← sliceEmbed_mul hI, mul_comm z w, sliceEmbed_mul hI]

/-- Eigenvector relation `μ * eigPlus μ ν q * ν = -eigPlus μ ν q`. -/
theorem mul_eigPlus_mul {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : μ * eigPlus μ ν q * ν = -eigPlus μ ν q := by
  rw [eigPlus_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, involution_sq hμ hν,
    ← smul_neg, neg_sub]

/-- Eigenvector relation `μ * eigMinus μ ν q * ν = eigMinus μ ν q`. -/
theorem mul_eigMinus_mul {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : μ * eigMinus μ ν q * ν = eigMinus μ ν q := by
  rw [eigMinus_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, involution_sq hμ hν, add_comm]

/-- Intertwining `eigPlus μ ν q * ν = μ * eigPlus μ ν q`. -/
theorem eigPlus_mul_right {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : eigPlus μ ν q * ν = μ * eigPlus μ ν q := by
  have h := congrArg (fun x ↦ μ * x) (mul_eigPlus_mul hμ hν q)
  rw [← mul_assoc, ← mul_assoc, mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hμ, neg_one_mul,
    neg_mul, mul_neg] at h
  exact neg_inj.mp h

/-- Anti-intertwining `eigMinus μ ν q * ν = -(μ * eigMinus μ ν q)`. -/
theorem eigMinus_mul_right {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) :
    eigMinus μ ν q * ν = -(μ * eigMinus μ ν q) := by
  have h := congrArg (fun x ↦ μ * x) (mul_eigMinus_mul hμ hν q)
  rw [← mul_assoc, ← mul_assoc, mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hμ, neg_one_mul,
    neg_mul] at h
  exact neg_eq_iff_eq_neg.mp h

/-- On the `+`-eigenspace, right multiplication by `sliceEmbed ν z` turns into left
multiplication by `sliceEmbed μ z`. -/
theorem eigPlus_mul_sliceEmbed {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) (z : ℂ) :
    eigPlus μ ν q * sliceEmbed ν z = sliceEmbed μ z * eigPlus μ ν q := by
  simp only [sliceEmbed_def, mul_add, add_mul, ← coe_mul_eq_smul]
  rw [coe_commutes z.re (eigPlus μ ν q), ← mul_assoc (eigPlus μ ν q) (z.im : ℍ) ν,
    ← coe_commutes z.im (eigPlus μ ν q), mul_assoc (z.im : ℍ) (eigPlus μ ν q) ν,
    eigPlus_mul_right hμ hν q, ← mul_assoc (z.im : ℍ) μ (eigPlus μ ν q)]

/-- On the `-`-eigenspace, right multiplication by `sliceEmbed ν z` turns into left
multiplication by `sliceEmbed μ (star z)`. -/
theorem eigMinus_mul_sliceEmbed {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) (z : ℂ) :
    eigMinus μ ν q * sliceEmbed ν z = sliceEmbed μ (star z) * eigMinus μ ν q := by
  simp only [sliceEmbed_def, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_add, add_mul,
    ← coe_mul_eq_smul, coe_neg, neg_mul]
  rw [coe_commutes z.re (eigMinus μ ν q), ← mul_assoc (eigMinus μ ν q) (z.im : ℍ) ν,
    ← coe_commutes z.im (eigMinus μ ν q), mul_assoc (z.im : ℍ) (eigMinus μ ν q) ν,
    eigMinus_mul_right hμ hν q, mul_neg, ← mul_assoc (z.im : ℍ) μ (eigMinus μ ν q)]

/-- `eigPlus μ ν` commutes with left multiplication by `sliceEmbed μ z`. -/
theorem eigPlus_sliceEmbed_mul {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere) (q : ℍ) (z : ℂ) :
    eigPlus μ ν (sliceEmbed μ z * q) = sliceEmbed μ z * eigPlus μ ν q := by
  have hcomm : μ * sliceEmbed μ z = sliceEmbed μ z * μ := by
    simpa [sliceEmbed_I] using sliceEmbed_comm hμ Complex.I z
  simp only [eigPlus_def, mul_sub, mul_smul_comm, ← mul_assoc μ (sliceEmbed μ z) q, hcomm,
    mul_assoc]

/-- `eigMinus μ ν` commutes with left multiplication by `sliceEmbed μ z`. -/
theorem eigMinus_sliceEmbed_mul {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere) (q : ℍ) (z : ℂ) :
    eigMinus μ ν (sliceEmbed μ z * q) = sliceEmbed μ z * eigMinus μ ν q := by
  have hcomm : μ * sliceEmbed μ z = sliceEmbed μ z * μ := by
    simpa [sliceEmbed_I] using sliceEmbed_comm hμ Complex.I z
  simp only [eigMinus_def, mul_add, mul_smul_comm, ← mul_assoc μ (sliceEmbed μ z) q, hcomm,
    mul_assoc]

/-- Idempotence of `eigPlus μ ν`. -/
theorem eigPlus_eigPlus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : eigPlus μ ν (eigPlus μ ν q) = eigPlus μ ν q := by
  rw [eigPlus_def, mul_eigPlus_mul hμ hν, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

/-- Idempotence of `eigMinus μ ν`. -/
theorem eigMinus_eigMinus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) :
    eigMinus μ ν (eigMinus μ ν q) = eigMinus μ ν q := by
  rw [eigMinus_def, mul_eigMinus_mul hμ hν, ← two_smul ℝ, smul_smul]; norm_num

/-- Annihilation `eigPlus μ ν (eigMinus μ ν q) = 0`. -/
theorem eigPlus_eigMinus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : eigPlus μ ν (eigMinus μ ν q) = 0 := by
  rw [eigPlus_def, mul_eigMinus_mul hμ hν, sub_self, smul_zero]

/-- Annihilation `eigMinus μ ν (eigPlus μ ν q) = 0`. -/
theorem eigMinus_eigPlus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) : eigMinus μ ν (eigPlus μ ν q) = 0 := by
  rw [eigMinus_def, mul_eigPlus_mul hμ hν, add_neg_cancel, smul_zero]

private lemma inner_sandwich_eq {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q r : ℍ) : ⟪μ * q * ν, μ * r * ν⟫ = ⟪q, r⟫ := by
  have hnorm (x : ℍ) : ‖μ * x * ν‖ = ‖x‖ := by
    rw [norm_mul, norm_mul, hμ.2, hν.2, one_mul, mul_one]
  have hadd : ‖μ * (q + r) * ν‖ ^ 2 = ‖q + r‖ ^ 2 := by rw [hnorm]
  rw [mul_add, add_mul, norm_add_sq_real, norm_add_sq_real, hnorm, hnorm] at hadd; linarith

/-- Orthogonality of the two eigenspaces: `⟪eigPlus μ ν q, eigMinus μ ν r⟫ = 0`. -/
theorem inner_eigPlus_eigMinus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q r : ℍ) : ⟪eigPlus μ ν q, eigMinus μ ν r⟫ = 0 := by
  have h1 := inner_sandwich_eq hμ hν q r
  have h2 : ⟪q, μ * r * ν⟫ = ⟪μ * q * ν, r⟫ := by
    simpa [involution_sq hμ hν] using (inner_sandwich_eq hμ hν q (μ * r * ν)).symm
  simp only [eigPlus_def, eigMinus_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_sub_left, inner_add_right]; linarith

/-- Pythagorean identity `‖q‖ ^ 2 = ‖eigPlus μ ν q‖ ^ 2 + ‖eigMinus μ ν q‖ ^ 2`. -/
theorem norm_sq_eq_norm_sq_eigPlus_add_eigMinus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q : ℍ) :
    ‖q‖ ^ 2 = ‖eigPlus μ ν q‖ ^ 2 + ‖eigMinus μ ν q‖ ^ 2 := by
  nth_rw 1 [← eigPlus_add_eigMinus μ ν q]
  rw [norm_add_sq_real, inner_eigPlus_eigMinus hμ hν q q, mul_zero, add_zero]

/-- Orthogonal inner-product splitting for `eigPlus μ ν` and `eigMinus μ ν`. -/
theorem inner_eq_inner_eigPlus_add_eigMinus {μ ν : ℍ} (hμ : μ ∈ imaginaryUnitSphere)
    (hν : ν ∈ imaginaryUnitSphere) (q r : ℍ) :
    ⟪q, r⟫ = ⟪eigPlus μ ν q, eigPlus μ ν r⟫ + ⟪eigMinus μ ν q, eigMinus μ ν r⟫ := by
  nth_rw 1 [← eigPlus_add_eigMinus μ ν q, ← eigPlus_add_eigMinus μ ν r]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_eigPlus_eigMinus hμ hν q r,
    real_inner_comm (eigPlus μ ν r) (eigMinus μ ν q), inner_eigPlus_eigMinus hμ hν r q]; ring

end Eigenspaces

end Quaternion

/-! ### 2. 1D quaternionic LCT kernel and 2D two-sided QLCT -/

namespace MeasureTheory

open scoped LCT2D

section Helpers

private lemma sl2_inv_zero_one' (A : SL(2, ℝ)) : (A⁻¹ : SL(2, ℝ)) 0 1 = -A 0 1 := by
  simp [SpecialLinearGroup.SL2_inv_expl]

private lemma offsetConj_mul (A B : SL(2, ℝ)) :
    offsetConj (A * B) = offsetConj A * offsetConj B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      offsetConj_apply_zero_zero, offsetConj_apply_zero_one,
      offsetConj_apply_one_zero, offsetConj_apply_one_one] <;> ring

private lemma offsetConj_one : offsetConj (1 : SL(2, ℝ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offsetConj_apply_zero_zero, offsetConj_apply_zero_one,
      offsetConj_apply_one_zero, offsetConj_apply_one_one]

private lemma offsetConj_inv (A : SL(2, ℝ)) : offsetConj A⁻¹ = (offsetConj A)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← offsetConj_mul, inv_mul_cancel, offsetConj_one])

private lemma offsetConj_ne {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) : (offsetConj A) 0 1 ≠ 0 := by
  rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb

private lemma lctKernel1D_eq_olct' (A : SL(2, ℝ)) (x u : ℝ) :
    lctKernel1D A x u = olctKernel1D A 0 0 x u := by
  rw [olctKernel1D_apply, sub_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul]

private lemma norm_lctKernel1D' {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    ‖lctKernel1D A x u‖ = (Real.sqrt (2 * π * |A 0 1|))⁻¹ := by
  rw [lctKernel1D_eq_olct', norm_olctKernel1D hb]

private lemma star_lctKernel1D' {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    star (lctKernel1D A x u) = lctKernel1D A⁻¹ u x := by
  have h := olctKernel1D_inv hb 0 0 x u
  simp only [offsetInvP_def, offsetInvQ_def, offsetInvPhase_def, mul_zero, sub_zero,
    zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div,
    Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at h
  rw [lctKernel1D_eq_olct', lctKernel1D_eq_olct', h]

private lemma star_lctKernel1D_conj' {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    star (lctKernel1D A x u) = lctKernel1D (offsetConj A) x u := by
  rw [lctKernel1D_eq_olct', lctKernel1D_eq_olct', star_olctKernel1D hb, neg_zero]

private lemma clm_integral_comm {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace α] {μ : Measure α} (L : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hRL : ∀ x, R (L x) = x) (g : α → E) : ∫ x, L (g x) ∂μ = L (∫ x, g x ∂μ) := by
  by_cases hg : Integrable g μ
  · exact L.integral_comp_comm hg
  rw [integral_undef hg, integral_undef fun h ↦
    hg ((R.integrable_comp h).congr (.of_forall fun x ↦ hRL (g x))), map_zero]

private lemma leftMul_integral_comm {α : Type*} [MeasurableSpace α] {μ : Measure α} (a : ℍ)
    (g : α → ℍ) : ∫ x, a * g x ∂μ = a * ∫ x, g x ∂μ := by
  by_cases ha : a = 0; · simp [ha]
  exact clm_integral_comm (ContinuousLinearMap.mul ℝ ℍ a) (ContinuousLinearMap.mul ℝ ℍ a⁻¹)
    (fun x ↦ by simp [ContinuousLinearMap.mul_apply', ← mul_assoc, inv_mul_cancel₀ ha]) g

private lemma rightMul_integral_comm {α : Type*} [MeasurableSpace α] {μ : Measure α} (a : ℍ)
    (g : α → ℍ) : ∫ x, g x * a ∂μ = (∫ x, g x ∂μ) * a := by
  by_cases ha : a = 0; · simp [ha]
  exact clm_integral_comm ((ContinuousLinearMap.mul ℝ ℍ).flip a)
    ((ContinuousLinearMap.mul ℝ ℍ).flip a⁻¹)
    (fun x ↦ by simp [ContinuousLinearMap.mul_apply', mul_assoc, mul_inv_cancel₀ ha]) g

private lemma sliceEmbed_integral_comm {α : Type*} [MeasurableSpace α] {m : Measure α}
    {μ : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (h : α → ℂ) :
    ∫ x, Quaternion.sliceEmbed μ (h x) ∂m = Quaternion.sliceEmbed μ (∫ x, h x ∂m) := by
  simpa using clm_integral_comm (Quaternion.sliceEmbedCLM μ) (Quaternion.sliceProjCLM μ)
    (fun z ↦ by simpa using Quaternion.sliceProj_sliceEmbed hμ z) h

end Helpers

section KernelAndDef

/-- One-dimensional quaternionic LCT kernel along imaginary unit `μ : ℍ`. -/
def qlctKernel1D (μ : ℍ) (A : SL(2, ℝ)) (x u : ℝ) : ℍ :=
  Quaternion.sliceEmbed μ (lctKernel1D A x u)

/-- Definitional unfolding of `MeasureTheory.qlctKernel1D`. -/
theorem qlctKernel1D_def (μ : ℍ) (A : SL(2, ℝ)) (x u : ℝ) :
    qlctKernel1D μ A x u = Quaternion.sliceEmbed μ (lctKernel1D A x u) := by rfl

/-- Evaluation of `MeasureTheory.qlctKernel1D`. -/
@[simp, grind =]
theorem qlctKernel1D_apply (μ : ℍ) (A : SL(2, ℝ)) (x u : ℝ) :
    qlctKernel1D μ A x u = Quaternion.sliceEmbed μ (lctKernel1D A x u) := by rfl

/-- Constant modulus of `qlctKernel1D` when `μ ∈ 𝕊` and `A 0 1 ≠ 0`. -/
theorem norm_qlctKernel1D {μ : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere) {A : SL(2, ℝ)}
    (hb : A 0 1 ≠ 0) (x u : ℝ) :
    ‖qlctKernel1D μ A x u‖ = (Real.sqrt (2 * π * |A 0 1|))⁻¹ := by
  rw [qlctKernel1D_def, Quaternion.norm_sliceEmbed hμ, norm_lctKernel1D' hb]

/-- Quaternionic conjugation of `qlctKernel1D` gives the inverse-matrix kernel with swapped
arguments. -/
theorem star_qlctKernel1D {μ : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere) {A : SL(2, ℝ)}
    (hb : A 0 1 ≠ 0) (x u : ℝ) : star (qlctKernel1D μ A x u) = qlctKernel1D μ A⁻¹ u x := by
  rw [qlctKernel1D_def, Quaternion.star_sliceEmbed hμ, star_lctKernel1D' hb, qlctKernel1D_def]

/-- Negating the imaginary unit `μ ↦ -μ` conjugates `qlctKernel1D` when `μ ∈ 𝕊`. -/
theorem qlctKernel1D_neg_unit {μ : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (A : SL(2, ℝ))
    (x u : ℝ) : qlctKernel1D (-μ) A x u = star (qlctKernel1D μ A x u) := by
  rw [qlctKernel1D_def, Quaternion.sliceEmbed_neg_left, ← Quaternion.star_sliceEmbed hμ]; rfl

/-- Negating the imaginary unit `μ ↦ -μ` acts on `SL(2, ℝ)` via `offsetConj`. -/
theorem qlctKernel1D_offsetConj (μ : ℍ) {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    qlctKernel1D (-μ) A x u = qlctKernel1D μ (offsetConj A) x u := by
  rw [qlctKernel1D_def, Quaternion.sliceEmbed_neg_left, star_lctKernel1D_conj' hb]; rfl

/-- Continuity of `x ↦ qlctKernel1D μ A x u`. -/
@[fun_prop]
theorem continuous_qlctKernel1D_fst (μ : ℍ) (A : SL(2, ℝ)) (u : ℝ) :
    Continuous (fun x : ℝ ↦ qlctKernel1D μ A x u) := by
  simp only [qlctKernel1D_def, lctKernel1D_eq_olct']
  exact (Quaternion.continuous_sliceEmbed μ).comp (continuous_olctKernel1D_fst A 0 0 u)

/-- Continuity of `u ↦ qlctKernel1D μ A x u`. -/
@[fun_prop]
theorem continuous_qlctKernel1D_snd (μ : ℍ) (A : SL(2, ℝ)) (x : ℝ) :
    Continuous (fun u : ℝ ↦ qlctKernel1D μ A x u) := by
  simp only [qlctKernel1D_def, lctKernel1D_eq_olct']
  exact (Quaternion.continuous_sliceEmbed μ).comp (continuous_olctKernel1D_snd A 0 0 x)

/-- Two-dimensional two-sided quaternionic Linear Canonical Transform `qlct2D μ ν A₁ A₂ f` on
`ℝ × ℝ → ℍ` covering all four `(A₁ 0 1 = 0, A₂ 0 1 = 0)` parameter branches. -/
def qlct2D (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ)) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) : ℍ :=
  if A₁ 0 1 = 0 then
    if A₂ 0 1 = 0 then
      Quaternion.sliceEmbed μ (lctDegenerateFactor A₁ w.1) *
        f (A₁ 1 1 * w.1, A₂ 1 1 * w.2) *
        Quaternion.sliceEmbed ν (lctDegenerateFactor A₂ w.2)
    else
      ∫ y : ℝ, Quaternion.sliceEmbed μ (lctDegenerateFactor A₁ w.1) *
        f (A₁ 1 1 * w.1, y) * qlctKernel1D ν A₂ y w.2
  else if A₂ 0 1 = 0 then
    ∫ x : ℝ, qlctKernel1D μ A₁ x w.1 * f (x, A₂ 1 1 * w.2) *
      Quaternion.sliceEmbed ν (lctDegenerateFactor A₂ w.2)
  else ∫ p : ℝ × ℝ, qlctKernel1D μ A₁ p.1 w.1 * f p * qlctKernel1D ν A₂ p.2 w.2

/-- Definitional unfolding of `MeasureTheory.qlct2D`. -/
theorem qlct2D_def (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ)) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w =
      if A₁ 0 1 = 0 then
        if A₂ 0 1 = 0 then
          Quaternion.sliceEmbed μ (lctDegenerateFactor A₁ w.1) *
            f (A₁ 1 1 * w.1, A₂ 1 1 * w.2) *
            Quaternion.sliceEmbed ν (lctDegenerateFactor A₂ w.2)
        else
          ∫ y : ℝ, Quaternion.sliceEmbed μ (lctDegenerateFactor A₁ w.1) *
            f (A₁ 1 1 * w.1, y) * qlctKernel1D ν A₂ y w.2
      else if A₂ 0 1 = 0 then
        ∫ x : ℝ, qlctKernel1D μ A₁ x w.1 * f (x, A₂ 1 1 * w.2) *
          Quaternion.sliceEmbed ν (lctDegenerateFactor A₂ w.2)
      else ∫ p : ℝ × ℝ, qlctKernel1D μ A₁ p.1 w.1 * f p * qlctKernel1D ν A₂ p.2 w.2 := by rfl

/-- Evaluation of `qlct2D` in the nondegenerate regime `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`. -/
theorem qlct2D_apply_of_ne_zero (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w =
      ∫ p : ℝ × ℝ, qlctKernel1D μ A₁ p.1 w.1 * f p * qlctKernel1D ν A₂ p.2 w.2 := by
  simp [qlct2D_def, hb₁, hb₂]

/-- Evaluation of `qlct2D` when `A₁ 0 1 = 0` and `A₂ 0 1 ≠ 0`. -/
theorem qlct2D_apply_zero_left (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 = 0)
    (hb₂ : A₂ 0 1 ≠ 0) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w =
      ∫ y : ℝ, Quaternion.sliceEmbed μ (lctDegenerateFactor A₁ w.1) *
        f (A₁ 1 1 * w.1, y) * qlctKernel1D ν A₂ y w.2 := by simp [qlct2D_def, hb₁, hb₂]

/-- Evaluation of `qlct2D` when `A₁ 0 1 ≠ 0` and `A₂ 0 1 = 0`. -/
theorem qlct2D_apply_zero_right (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 = 0) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w =
      ∫ x : ℝ, qlctKernel1D μ A₁ x w.1 * f (x, A₂ 1 1 * w.2) *
        Quaternion.sliceEmbed ν (lctDegenerateFactor A₂ w.2) := by simp [qlct2D_def, hb₁, hb₂]

/-- Evaluation of `qlct2D` when `A₁ 0 1 = 0` and `A₂ 0 1 = 0`. -/
theorem qlct2D_apply_zero_zero (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 = 0)
    (hb₂ : A₂ 0 1 = 0) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w =
      Quaternion.sliceEmbed μ (lctDegenerateFactor A₁ w.1) *
        f (A₁ 1 1 * w.1, A₂ 1 1 * w.2) *
        Quaternion.sliceEmbed ν (lctDegenerateFactor A₂ w.2) := by simp [qlct2D_def, hb₁, hb₂]

/-- The 2D two-sided QLCT with identity matrices `(1, 1)` is the identity map. -/
@[simp]
theorem qlct2D_one_one (μ ν : ℍ) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) : qlct2D μ ν 1 1 f w = f w := by
  rw [qlct2D_apply_zero_zero μ ν (by simp) (by simp)]; simp

/-- Almost-everywhere congruence of `qlct2D` in the nondegenerate regime. -/
theorem qlct2D_congr_ae (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f g : ℝ × ℝ → ℍ} (h : f =ᵐ[volume] g) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w = qlct2D μ ν A₁ A₂ g w := by
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂]
  exact integral_congr_ae (h.mono fun p hp ↦ by dsimp only; rw [hp])

/-- Integrability of the nondegenerate 2D two-sided QLCT integrand for `f ∈ L¹(ℝ × ℝ, ℍ)`. -/
theorem integrable_qlct2DIntegrand (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ qlctKernel1D μ A₁ p.1 w.1 * f p * qlctKernel1D ν A₂ p.2 w.2)
      volume := by
  have hbnd (I : ℍ) {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
      ‖qlctKernel1D I A x u‖ ≤ ‖Quaternion.sliceEmbedCLM I‖ * (Real.sqrt (2 * π * |A 0 1|))⁻¹ := by
    rw [qlctKernel1D_def, ← Quaternion.sliceEmbedCLM_apply, ← norm_lctKernel1D' hb x u]
    exact (Quaternion.sliceEmbedCLM I).le_opNorm _
  refine (hf.norm.const_mul ((‖Quaternion.sliceEmbedCLM μ‖ * (Real.sqrt (2 * π * |A₁ 0 1|))⁻¹) *
    (‖Quaternion.sliceEmbedCLM ν‖ * (Real.sqrt (2 * π * |A₂ 0 1|))⁻¹))).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hbnd μ hb₁ p.1 w.1) (norm_nonneg _))
    (hbnd ν hb₂ p.2 w.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Additivity of `qlct2D` on `L¹(ℝ × ℝ, ℍ)`. -/
theorem qlct2D_add (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f g : ℝ × ℝ → ℍ} (hf : Integrable f volume) (hg : Integrable g volume) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ (f + g) w = qlct2D μ ν A₁ A₂ f w + qlct2D μ ν A₁ A₂ g w := by
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂,
    qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, ← integral_add
      (integrable_qlct2DIntegrand μ ν hb₁ hb₂ hf w) (integrable_qlct2DIntegrand μ ν hb₁ hb₂ hg w)]
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [Pi.add_apply, mul_add, add_mul])

/-- Real homogeneity of `qlct2D`. -/
theorem qlct2D_smul (μ ν : ℍ) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (r : ℝ) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ (r • f) w = r • qlct2D μ ν A₁ A₂ f w := by
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, ← integral_smul]
  exact integral_congr_ae
    (.of_forall fun p ↦ by simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc])

/-- Uniform `L¹ → L^∞` bound for `qlct2D` when `μ, ν ∈ 𝕊` and `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`. -/
theorem norm_qlct2D_le {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    ‖qlct2D μ ν A₁ A₂ f w‖ ≤
      (Real.sqrt (2 * π * |A₁ 0 1|))⁻¹ * (Real.sqrt (2 * π * |A₂ 0 1|))⁻¹ * ∫ p, ‖f p‖ := by
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun p ↦ ?_))
  dsimp only; rw [norm_mul, norm_mul, norm_qlctKernel1D hμ hb₁, norm_qlctKernel1D hν hb₂]; ring

/-- Slice preservation: when `μ = ν ∈ 𝕊` and `f = sliceEmbed μ ∘ g`, `qlct2D μ μ A₁ A₂ f`
equals `sliceEmbed μ ∘ lct2D A₁ A₂ g` across all four `(A₁ 0 1 = 0, A₂ 0 1 = 0)` branches. -/
theorem qlct2D_sliceEmbed_eq {μ : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (A₁ A₂ : SL(2, ℝ)) (g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    qlct2D μ μ A₁ A₂ (fun p ↦ Quaternion.sliceEmbed μ (g p)) w =
      Quaternion.sliceEmbed μ (lct2D A₁ A₂ g w) := by
  by_cases hb₁ : A₁ 0 1 = 0 <;> by_cases hb₂ : A₂ 0 1 = 0
  · rw [qlct2D_apply_zero_zero μ μ hb₁ hb₂, lct2D_apply_zero_zero hb₁ hb₂,
      ← Quaternion.sliceEmbed_mul hμ, ← Quaternion.sliceEmbed_mul hμ]; congr 1; ring
  · rw [qlct2D_apply_zero_left μ μ hb₁ hb₂, lct2D_apply_zero_left hb₁ hb₂,
      ← sliceEmbed_integral_comm (m := volume) hμ]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [qlctKernel1D_def, ← Quaternion.sliceEmbed_mul hμ,
        ← Quaternion.sliceEmbed_mul hμ])
  · rw [qlct2D_apply_zero_right μ μ hb₁ hb₂, lct2D_apply_zero_right hb₁ hb₂,
      ← sliceEmbed_integral_comm (m := volume) hμ]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [qlctKernel1D_def, ← Quaternion.sliceEmbed_mul hμ,
        ← Quaternion.sliceEmbed_mul hμ]; congr 1; ring)
  · rw [qlct2D_apply_of_ne_zero μ μ hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hb₂,
      ← sliceEmbed_integral_comm (m := volume) hμ]
    exact integral_congr_ae (.of_forall fun p ↦ by
      dsimp only; simp only [qlctKernel1D_def, ← Quaternion.sliceEmbed_mul hμ]; congr 1; ring)

/-- Left `ℂ_μ`-linearity of `qlct2D μ ν A₁ A₂` when `μ ∈ 𝕊`. -/
theorem qlct2D_mul_left_sliceEmbed {μ : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (ν : ℍ)
    (A₁ A₂ : SL(2, ℝ)) (z : ℂ) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.sliceEmbed μ z * f p) w =
      Quaternion.sliceEmbed μ z * qlct2D μ ν A₁ A₂ f w := by
  have hc (c : ℂ) : Quaternion.sliceEmbed μ c * Quaternion.sliceEmbed μ z =
      Quaternion.sliceEmbed μ z * Quaternion.sliceEmbed μ c := by
    rw [← Quaternion.sliceEmbed_mul hμ, mul_comm c z, Quaternion.sliceEmbed_mul hμ]
  by_cases hb₁ : A₁ 0 1 = 0 <;> by_cases hb₂ : A₂ 0 1 = 0
  · rw [qlct2D_apply_zero_zero μ ν hb₁ hb₂, qlct2D_apply_zero_zero μ ν hb₁ hb₂]
    simp only [← mul_assoc]; rw [hc]
  · rw [qlct2D_apply_zero_left μ ν hb₁ hb₂, qlct2D_apply_zero_left μ ν hb₁ hb₂,
      ← leftMul_integral_comm]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [← mul_assoc]; rw [hc])
  · rw [qlct2D_apply_zero_right μ ν hb₁ hb₂, qlct2D_apply_zero_right μ ν hb₁ hb₂,
      ← leftMul_integral_comm]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [qlctKernel1D_def, ← mul_assoc]; rw [hc])
  · rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂,
      ← leftMul_integral_comm]
    exact integral_congr_ae (.of_forall fun p ↦ by
      simp only [qlctKernel1D_def, ← mul_assoc]; rw [hc])

/-- Right `ℂ_ν`-linearity of `qlct2D μ ν A₁ A₂` when `ν ∈ 𝕊`. -/
theorem qlct2D_mul_right_sliceEmbed (μ : ℍ) {ν : ℍ} (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (A₁ A₂ : SL(2, ℝ)) (z : ℂ) (f : ℝ × ℝ → ℍ) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ (fun p ↦ f p * Quaternion.sliceEmbed ν z) w =
      qlct2D μ ν A₁ A₂ f w * Quaternion.sliceEmbed ν z := by
  have hc (c : ℂ) : Quaternion.sliceEmbed ν z * Quaternion.sliceEmbed ν c =
      Quaternion.sliceEmbed ν c * Quaternion.sliceEmbed ν z := by
    rw [← Quaternion.sliceEmbed_mul hν, mul_comm z c, Quaternion.sliceEmbed_mul hν]
  by_cases hb₁ : A₁ 0 1 = 0 <;> by_cases hb₂ : A₂ 0 1 = 0
  · rw [qlct2D_apply_zero_zero μ ν hb₁ hb₂, qlct2D_apply_zero_zero μ ν hb₁ hb₂]
    simp only [mul_assoc]; rw [hc]
  · rw [qlct2D_apply_zero_left μ ν hb₁ hb₂, qlct2D_apply_zero_left μ ν hb₁ hb₂,
      ← rightMul_integral_comm]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [qlctKernel1D_def, mul_assoc]; rw [hc])
  · rw [qlct2D_apply_zero_right μ ν hb₁ hb₂, qlct2D_apply_zero_right μ ν hb₁ hb₂,
      ← rightMul_integral_comm]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only [mul_assoc]; rw [hc])
  · rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂,
      ← rightMul_integral_comm]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [qlctKernel1D_def, mul_assoc]; rw [hc])

end KernelAndDef

section SplittingAndInversion

private def splitProj₁ {I J : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (hJ : J ∈ Quaternion.imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) : ℍ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (Quaternion.sliceSplitCLE hI hJ hIJ).symm.toContinuousLinearMap

private def splitProj₂ {I J : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (hJ : J ∈ Quaternion.imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) : ℍ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (Quaternion.sliceSplitCLE hI hJ hIJ).symm.toContinuousLinearMap

private def splitEmb₁ {I J : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (hJ : J ∈ Quaternion.imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) : ℂ →L[ℝ] ℍ :=
  (Quaternion.sliceSplitCLE hI hJ hIJ).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

private def splitEmb₂ {I J : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (hJ : J ∈ Quaternion.imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) : ℂ →L[ℝ] ℍ :=
  (Quaternion.sliceSplitCLE hI hJ hIJ).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)

private lemma splitEmb_add {μ J : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hJ : J ∈ Quaternion.imaginaryUnitSphere) (hμJ : ⟪μ, J⟫ = 0) (a b : ℂ) :
    splitEmb₁ hμ hJ hμJ a + splitEmb₂ hμ hJ hμJ b = Quaternion.sliceSplitCLE hμ hJ hμJ (a, b) := by
  change Quaternion.sliceSplitCLE hμ hJ hμJ (a, 0) + Quaternion.sliceSplitCLE hμ hJ hμJ (0, b) = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma sliceEmbed_mul_sliceSplitCLE {μ J : ℍ}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere)
    (hμJ : ⟪μ, J⟫ = 0) (c : ℂ) (p : ℂ × ℂ) :
    Quaternion.sliceEmbed μ c * Quaternion.sliceSplitCLE hμ hJ hμJ p =
      Quaternion.sliceSplitCLE hμ hJ hμJ (c * p.1, c * p.2) := by
  rw [Quaternion.sliceSplitCLE_eq_add_mul_star, Quaternion.sliceSplitCLE_eq_add_mul_star,
    mul_add, Quaternion.sliceEmbed_mul hμ, ← mul_assoc,
    Quaternion.sliceEmbed_mul_symm_of_inner_eq_zero hμ hJ hμJ c, mul_assoc J,
    ← Quaternion.sliceEmbed_mul hμ, ← Quaternion.sliceEmbed_mul hμ, star_mul,
    mul_comm (star p.2) (star c)]

private lemma sliceEmbed_mul_sandwich_comm {μ ν : ℍ}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (z₁ z₂ : ℂ) (q : ℍ) :
    μ * (Quaternion.sliceEmbed μ z₁ * q * Quaternion.sliceEmbed ν z₂) * ν =
      Quaternion.sliceEmbed μ z₁ * (μ * q * ν) * Quaternion.sliceEmbed ν z₂ := by
  have h1 : μ * Quaternion.sliceEmbed μ z₁ = Quaternion.sliceEmbed μ z₁ * μ := by
    nth_rw 1 [← Quaternion.sliceEmbed_I μ]
    rw [← Quaternion.sliceEmbed_mul hμ, mul_comm, Quaternion.sliceEmbed_mul hμ,
      Quaternion.sliceEmbed_I]
  have h2 : Quaternion.sliceEmbed ν z₂ * ν = ν * Quaternion.sliceEmbed ν z₂ := by
    nth_rw 2 [← Quaternion.sliceEmbed_I ν]
    rw [← Quaternion.sliceEmbed_mul hν, mul_comm, Quaternion.sliceEmbed_mul hν,
      Quaternion.sliceEmbed_I]
  simp only [mul_assoc, h2, ← mul_assoc μ (Quaternion.sliceEmbed μ z₁), h1]

private lemma eigPlus_qlct2D_eq {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    Quaternion.eigPlus μ ν (qlct2D μ ν A₁ A₂ f w) =
      qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.eigPlus μ ν (f p)) w := by
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂,
    ← Quaternion.eigPlusCLM_apply μ ν,
    ← (Quaternion.eigPlusCLM μ ν).integral_comp_comm (integrable_qlct2DIntegrand μ ν hb₁ hb₂ hf w)]
  exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [Quaternion.eigPlusCLM_apply, Quaternion.eigPlus_def, qlctKernel1D_def, mul_smul_comm,
      smul_mul_assoc, mul_sub, sub_mul, sliceEmbed_mul_sandwich_comm hμ hν])

private lemma eigMinus_qlct2D_eq {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    Quaternion.eigMinus μ ν (qlct2D μ ν A₁ A₂ f w) =
      qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.eigMinus μ ν (f p)) w := by
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, qlct2D_apply_of_ne_zero μ ν hb₁ hb₂,
    ← Quaternion.eigMinusCLM_apply μ ν, ← (Quaternion.eigMinusCLM μ ν).integral_comp_comm
      (integrable_qlct2DIntegrand μ ν hb₁ hb₂ hf w)]
  exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [Quaternion.eigMinusCLM_apply, Quaternion.eigMinus_def, qlctKernel1D_def,
      mul_smul_comm, smul_mul_assoc, mul_add, add_mul, sliceEmbed_mul_sandwich_comm hμ hν])

private lemma qlct2D_eig_coord {μ ν J : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hJ : J ∈ Quaternion.imaginaryUnitSphere) (hμJ : ⟪μ, J⟫ = 0) {A₁ A₂ B : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (hB : B 0 1 ≠ 0) (Q : ℍ →L[ℝ] ℍ)
    (hker : ∀ q (x v : ℝ), Q q * qlctKernel1D ν A₂ x v = qlctKernel1D μ B x v * Q q)
    (L : ℂ × ℂ →L[ℂ] ℂ) {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    L ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm (qlct2D μ ν A₁ A₂ (fun p ↦ Q (f p)) w)) =
      lct2D A₁ B (fun p ↦ L ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm (Q (f p)))) w := by
  let e := Quaternion.sliceSplitCLE hμ hJ hμJ
  let P : ℍ →L[ℝ] ℂ := (L.restrictScalars ℝ).comp e.symm.toContinuousLinearMap
  have hQ : Integrable (fun p ↦ Q (f p)) volume := Q.integrable_comp hf
  rw [qlct2D_apply_of_ne_zero μ ν hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hB]
  change P (∫ p : ℝ × ℝ, qlctKernel1D μ A₁ p.1 w.1 * Q (f p) * qlctKernel1D ν A₂ p.2 w.2) = _
  rw [← P.integral_comp_comm (integrable_qlct2DIntegrand μ ν hb₁ hb₂ hQ w)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe]
  rw [mul_assoc, hker, qlctKernel1D_def, qlctKernel1D_def, ← mul_assoc,
    ← Quaternion.sliceEmbed_mul hμ]
  conv_lhs => rw [← e.apply_symm_apply (Q (f p)), sliceEmbed_mul_sliceSplitCLE hμ hJ hμJ,
    e.symm_apply_apply]
  change L ((lctKernel1D A₁ p.1 w.1 * lctKernel1D B p.2 w.2) • e.symm (Q (f p))) = _
  rw [L.map_smul, smul_eq_mul]; ring

/-- Eigenspace reduction on the `+`-eigenspace: `qlct2D μ ν A₁ A₂` applied to `eigPlus μ ν ∘ f`
reduces under `sliceSplitCLE hμ hJ hμJ` to a pair of complex 2D transforms `lct2D A₁ A₂`. -/
theorem qlct2D_eigPlus_eq {μ ν J : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere)
    (hμJ : ⟪μ, J⟫ = 0) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.eigPlus μ ν (f p)) w =
      Quaternion.sliceSplitCLE hμ hJ hμJ
        (lct2D A₁ A₂ (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigPlus μ ν (f p))).1) w,
         lct2D A₁ A₂ (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigPlus μ ν (f p))).2) w) := by
  let e := Quaternion.sliceSplitCLE hμ hJ hμJ
  have hk : ∀ q (x v : ℝ), Quaternion.eigPlusCLM μ ν q * qlctKernel1D ν A₂ x v =
      qlctKernel1D μ A₂ x v * Quaternion.eigPlusCLM μ ν q := fun q x v ↦ by
    rw [Quaternion.eigPlusCLM_apply, qlctKernel1D_def, qlctKernel1D_def,
      Quaternion.eigPlus_mul_sliceEmbed hμ hν q (lctKernel1D A₂ x v)]
  rw [← e.apply_symm_apply (qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.eigPlus μ ν (f p)) w)]
  exact congrArg e (Prod.ext
    (qlct2D_eig_coord hμ hJ hμJ hb₁ hb₂ hb₂ (Quaternion.eigPlusCLM μ ν) hk (.fst ℂ ℂ ℂ) hf w)
    (qlct2D_eig_coord hμ hJ hμJ hb₁ hb₂ hb₂ (Quaternion.eigPlusCLM μ ν) hk (.snd ℂ ℂ ℂ) hf w))

/-- Eigenspace reduction on the `-`-eigenspace: `qlct2D μ ν A₁ A₂` applied to `eigMinus μ ν ∘ f`
reduces under `sliceSplitCLE hμ hJ hμJ` to `lct2D A₁ (offsetConj A₂)`. -/
theorem qlct2D_eigMinus_eq {μ ν J : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere)
    (hμJ : ⟪μ, J⟫ = 0) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.eigMinus μ ν (f p)) w =
      Quaternion.sliceSplitCLE hμ hJ hμJ
        (lct2D A₁ (offsetConj A₂) (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigMinus μ ν (f p))).1) w,
         lct2D A₁ (offsetConj A₂) (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigMinus μ ν (f p))).2) w) := by
  let e := Quaternion.sliceSplitCLE hμ hJ hμJ
  have hk : ∀ q (x v : ℝ), Quaternion.eigMinusCLM μ ν q * qlctKernel1D ν A₂ x v =
      qlctKernel1D μ (offsetConj A₂) x v * Quaternion.eigMinusCLM μ ν q := fun q x v ↦ by
    rw [Quaternion.eigMinusCLM_apply, qlctKernel1D_def, qlctKernel1D_def,
      Quaternion.eigMinus_mul_sliceEmbed hμ hν q (lctKernel1D A₂ x v),
      star_lctKernel1D_conj' hb₂]
  rw [← e.apply_symm_apply (qlct2D μ ν A₁ A₂ (fun p ↦ Quaternion.eigMinus μ ν (f p)) w)]
  exact congrArg e (Prod.ext
    (qlct2D_eig_coord hμ hJ hμJ hb₁ hb₂ (offsetConj_ne hb₂) (Quaternion.eigMinusCLM μ ν) hk
      (.fst ℂ ℂ ℂ) hf w)
    (qlct2D_eig_coord hμ hJ hμJ hb₁ hb₂ (offsetConj_ne hb₂) (Quaternion.eigMinusCLM μ ν) hk
      (.snd ℂ ℂ ℂ) hf w))

/-- Orthogonal splitting of `qlct2D μ ν A₁ A₂ f` into four complex 2D LCT components along an
orthogonal slice frame `(μ, J)` when `μ, ν ∈ 𝕊` and `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`. -/
theorem qlct2D_split_eq {μ ν J : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere)
    (hμJ : ⟪μ, J⟫ = 0) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    qlct2D μ ν A₁ A₂ f w =
      Quaternion.sliceSplitCLE hμ hJ hμJ
        (lct2D A₁ A₂ (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigPlus μ ν (f p))).1) w,
         lct2D A₁ A₂ (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigPlus μ ν (f p))).2) w) +
      Quaternion.sliceSplitCLE hμ hJ hμJ
        (lct2D A₁ (offsetConj A₂) (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigMinus μ ν (f p))).1) w,
         lct2D A₁ (offsetConj A₂) (fun p ↦ ((Quaternion.sliceSplitCLE hμ hJ hμJ).symm
          (Quaternion.eigMinus μ ν (f p))).2) w) := by
  have hp : Integrable (fun p ↦ Quaternion.eigPlus μ ν (f p)) volume :=
    (Quaternion.eigPlusCLM μ ν).integrable_comp hf
  have hm : Integrable (fun p ↦ Quaternion.eigMinus μ ν (f p)) volume :=
    (Quaternion.eigMinusCLM μ ν).integrable_comp hf
  nth_rw 1 [show f = (fun p ↦ Quaternion.eigPlus μ ν (f p)) +
    (fun p ↦ Quaternion.eigMinus μ ν (f p)) from
    funext fun p ↦ (Quaternion.eigPlus_add_eigMinus μ ν (f p)).symm]
  rw [qlct2D_add μ ν hb₁ hb₂ hp hm w, qlct2D_eigPlus_eq hμ hν hJ hμJ hb₁ hb₂ hf w,
    qlct2D_eigMinus_eq hμ hν hJ hμJ hb₁ hb₂ hf w]

/-- Continuity of `w ↦ qlct2D μ ν A₁ A₂ f w` for integrable `f : ℝ × ℝ → ℍ` when `μ, ν ∈ 𝕊`
and `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`. -/
theorem continuous_qlct2D {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf : Integrable f volume) :
    Continuous (qlct2D μ ν A₁ A₂ f) := by
  obtain ⟨J, hJ, hμJ⟩ := Quaternion.exists_mem_imaginaryUnitSphere_orthogonal μ
  have hb₂' := offsetConj_ne hb₂
  rw [show qlct2D μ ν A₁ A₂ f = _ from funext (qlct2D_split_eq hμ hν hJ hμJ hb₁ hb₂ hf)]
  exact ((Quaternion.sliceSplitCLE hμ hJ hμJ).continuous.comp
      ((continuous_lct2D hb₁ hb₂
          (((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)).integrable_comp hf)).prodMk
        (continuous_lct2D hb₁ hb₂
          (((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)).integrable_comp hf)))).add
    ((Quaternion.sliceSplitCLE hμ hJ hμJ).continuous.comp
      ((continuous_lct2D hb₁ hb₂'
          (((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)).integrable_comp hf)).prodMk
        (continuous_lct2D hb₁ hb₂'
          (((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)).integrable_comp hf))))

/-- Almost-everywhere inverse-matrix inversion for `qlct2D`: when `μ, ν ∈ 𝕊`, `A₁ 0 1 ≠ 0`,
`A₂ 0 1 ≠ 0`, `f ∈ L¹(ℝ × ℝ, ℍ)`, and `qlct2D μ ν A₁ A₂ f ∈ L¹(ℝ × ℝ, ℍ)`, we have
`qlct2D μ ν A₁⁻¹ A₂⁻¹ (qlct2D μ ν A₁ A₂ f) =ᵐ[volume] f`. -/
theorem qlct2D_inv_ae {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf : Integrable f volume)
    (hF : Integrable (qlct2D μ ν A₁ A₂ f) volume) :
    qlct2D μ ν A₁⁻¹ A₂⁻¹ (qlct2D μ ν A₁ A₂ f) =ᵐ[volume] f := by
  obtain ⟨J, hJ, hμJ⟩ := Quaternion.exists_mem_imaginaryUnitSphere_orthogonal μ
  let e := Quaternion.sliceSplitCLE hμ hJ hμJ
  have hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one']; exact neg_ne_zero.mpr hb₁
  have hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one']; exact neg_ne_zero.mpr hb₂
  have hbc₂ := offsetConj_ne hb₂
  have hkp : ∀ q (x v : ℝ), Quaternion.eigPlusCLM μ ν q * qlctKernel1D ν A₂ x v =
      qlctKernel1D μ A₂ x v * Quaternion.eigPlusCLM μ ν q := fun q x v ↦ by
    rw [Quaternion.eigPlusCLM_apply, qlctKernel1D_def, qlctKernel1D_def,
      Quaternion.eigPlus_mul_sliceEmbed hμ hν q (lctKernel1D A₂ x v)]
  have hkm : ∀ q (x v : ℝ), Quaternion.eigMinusCLM μ ν q * qlctKernel1D ν A₂ x v =
      qlctKernel1D μ (offsetConj A₂) x v * Quaternion.eigMinusCLM μ ν q := fun q x v ↦ by
    rw [Quaternion.eigMinusCLM_apply, qlctKernel1D_def, qlctKernel1D_def,
      Quaternion.eigMinus_mul_sliceEmbed hμ hν q (lctKernel1D A₂ x v),
      star_lctKernel1D_conj' hb₂]
  have hFp (L : ℂ × ℂ →L[ℂ] ℂ) (w : ℝ × ℝ) :
      L (e.symm (Quaternion.eigPlus μ ν (qlct2D μ ν A₁ A₂ f w))) =
        lct2D A₁ A₂ (fun p ↦ L (e.symm (Quaternion.eigPlus μ ν (f p)))) w := by
    rw [eigPlus_qlct2D_eq hμ hν hb₁ hb₂ hf w]
    exact qlct2D_eig_coord hμ hJ hμJ hb₁ hb₂ hb₂ (Quaternion.eigPlusCLM μ ν) hkp L hf w
  have hFm (L : ℂ × ℂ →L[ℂ] ℂ) (w : ℝ × ℝ) :
      L (e.symm (Quaternion.eigMinus μ ν (qlct2D μ ν A₁ A₂ f w))) =
        lct2D A₁ (offsetConj A₂) (fun p ↦ L (e.symm (Quaternion.eigMinus μ ν (f p)))) w := by
    rw [eigMinus_qlct2D_eq hμ hν hb₁ hb₂ hf w]
    exact qlct2D_eig_coord hμ hJ hμJ hb₁ hb₂ hbc₂ (Quaternion.eigMinusCLM μ ν) hkm L hf w
  have hi (Q : ℍ →L[ℝ] ℍ) (L : ℂ × ℂ →L[ℂ] ℂ) {g : ℝ × ℝ → ℍ} (hg : Integrable g volume) :
      Integrable (fun p ↦ L (e.symm (Q (g p)))) volume :=
    ((L.restrictScalars ℝ).comp e.symm.toContinuousLinearMap |>.comp Q).integrable_comp hg
  filter_upwards
    [lct2D_inv_ae hb₁ hb₂ (hi (Quaternion.eigPlusCLM μ ν) (.fst ℂ ℂ ℂ) hf)
      ((hi (Quaternion.eigPlusCLM μ ν) (.fst ℂ ℂ ℂ) hF).congr (.of_forall (hFp (.fst ℂ ℂ ℂ)))),
     lct2D_inv_ae hb₁ hb₂ (hi (Quaternion.eigPlusCLM μ ν) (.snd ℂ ℂ ℂ) hf)
      ((hi (Quaternion.eigPlusCLM μ ν) (.snd ℂ ℂ ℂ) hF).congr (.of_forall (hFp (.snd ℂ ℂ ℂ)))),
     lct2D_inv_ae hb₁ hbc₂ (hi (Quaternion.eigMinusCLM μ ν) (.fst ℂ ℂ ℂ) hf)
      ((hi (Quaternion.eigMinusCLM μ ν) (.fst ℂ ℂ ℂ) hF).congr (.of_forall (hFm (.fst ℂ ℂ ℂ)))),
     lct2D_inv_ae hb₁ hbc₂ (hi (Quaternion.eigMinusCLM μ ν) (.snd ℂ ℂ ℂ) hf)
      ((hi (Quaternion.eigMinusCLM μ ν) (.snd ℂ ℂ ℂ) hF).congr (.of_forall (hFm (.snd ℂ ℂ ℂ))))]
    with p hp1 hp2 hp3 hp4
  simp only [Quaternion.eigPlusCLM_apply, Quaternion.eigMinusCLM_apply] at hp1 hp2 hp3 hp4
  rw [qlct2D_split_eq hμ hν hJ hμJ hb₁' hb₂' hF p,
    show (fun w ↦ (e.symm (Quaternion.eigPlus μ ν (qlct2D μ ν A₁ A₂ f w))).1) =
      lct2D A₁ A₂ _ from funext (hFp (.fst ℂ ℂ ℂ)),
    show (fun w ↦ (e.symm (Quaternion.eigPlus μ ν (qlct2D μ ν A₁ A₂ f w))).2) =
      lct2D A₁ A₂ _ from funext (hFp (.snd ℂ ℂ ℂ)),
    show (fun w ↦ (e.symm (Quaternion.eigMinus μ ν (qlct2D μ ν A₁ A₂ f w))).1) =
      lct2D A₁ (offsetConj A₂) _ from funext (hFm (.fst ℂ ℂ ℂ)),
    show (fun w ↦ (e.symm (Quaternion.eigMinus μ ν (qlct2D μ ν A₁ A₂ f w))).2) =
      lct2D A₁ (offsetConj A₂) _ from funext (hFm (.snd ℂ ℂ ℂ)),
    offsetConj_inv A₂, hp1, hp2, hp3, hp4]
  change e (e.symm (Quaternion.eigPlus μ ν (f p))) +
    e (e.symm (Quaternion.eigMinus μ ν (f p))) = f p
  rw [e.apply_symm_apply, e.apply_symm_apply, Quaternion.eigPlus_add_eigMinus]

/-- Pointwise inverse-matrix inversion for `qlct2D` when `f : ℝ × ℝ → ℍ` is continuous and
integrable with `qlct2D μ ν A₁ A₂ f ∈ L¹(ℝ × ℝ, ℍ)`. -/
theorem qlct2D_inv_of_continuous {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (qlct2D μ ν A₁ A₂ f) volume) (p : ℝ × ℝ) :
    qlct2D μ ν A₁⁻¹ A₂⁻¹ (qlct2D μ ν A₁ A₂ f) p = f p := by
  have hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one']; exact neg_ne_zero.mpr hb₁
  have hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one']; exact neg_ne_zero.mpr hb₂
  exact congrFun (((continuous_qlct2D hμ hν hb₁' hb₂' hF).ae_eq_iff_eq volume hcont).mp
    (qlct2D_inv_ae hμ hν hb₁ hb₂ hf hF)) p

end SplittingAndInversion

section SchwartzAndPlancherel

private noncomputable def orthUnit (μ : ℍ) : ℍ :=
  Classical.choose (Quaternion.exists_mem_imaginaryUnitSphere_orthogonal μ)

private lemma orthUnit_mem (μ : ℍ) : orthUnit μ ∈ Quaternion.imaginaryUnitSphere :=
  (Classical.choose_spec (Quaternion.exists_mem_imaginaryUnitSphere_orthogonal μ)).1

private lemma orthUnit_inner (μ : ℍ) : ⟪μ, orthUnit μ⟫ = 0 :=
  (Classical.choose_spec (Quaternion.exists_mem_imaginaryUnitSphere_orthogonal μ)).2

private def liftSchwartz2D (P : ℍ →L[ℝ] ℂ) (E : ℂ →L[ℝ] ℍ)
    (T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℍ) →L[ℝ] 𝓢(ℝ × ℝ, ℍ) :=
  (SchwartzMap.postcompCLM E).comp ((T.restrictScalars ℝ).comp (SchwartzMap.postcompCLM P))

private def qlct2DSchwartzMap (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    𝓢(ℝ × ℝ, ℍ) →L[ℝ] 𝓢(ℝ × ℝ, ℍ) :=
  let hJ := orthUnit_mem μ; let hμJ := orthUnit_inner μ
  let T₁ := lct2DSchwartz A₁ A₂ hb₁ hb₂
  let T₂ := lct2DSchwartz A₁ (offsetConj A₂) hb₁ (offsetConj_ne hb₂)
  (liftSchwartz2D ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)) (splitEmb₁ hμ hJ hμJ)
      T₁ +
    liftSchwartz2D ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)) (splitEmb₂ hμ hJ hμJ)
      T₁) +
  (liftSchwartz2D ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)) (splitEmb₁ hμ hJ hμJ)
      T₂ +
    liftSchwartz2D ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)) (splitEmb₂ hμ hJ hμJ)
      T₂)

private lemma qlct2DSchwartzMap_apply {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f : 𝓢(ℝ × ℝ, ℍ)) (w : ℝ × ℝ) :
    qlct2DSchwartzMap μ ν A₁ A₂ hμ hb₁ hb₂ f w = qlct2D μ ν A₁ A₂ f w := by
  let hJ := orthUnit_mem μ; let hμJ := orthUnit_inner μ
  rw [qlct2D_split_eq hμ hν hJ hμJ hb₁ hb₂ f.integrable w]
  simp only [qlct2DSchwartzMap, liftSchwartz2D, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', SchwartzMap.postcompCLM_apply,
    lct2DSchwartz_apply_of_ne_zero]
  rw [splitEmb_add, splitEmb_add]; rfl

private lemma qlct2DSchwartzMap_leftInv {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0) (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0) (f : 𝓢(ℝ × ℝ, ℍ)) :
    qlct2DSchwartzMap μ ν A₁⁻¹ A₂⁻¹ hμ hb₁' hb₂'
      (qlct2DSchwartzMap μ ν A₁ A₂ hμ hb₁ hb₂ f) = f := by
  refine SchwartzMap.ext fun p ↦ ?_
  have hF : (⇑(qlct2DSchwartzMap μ ν A₁ A₂ hμ hb₁ hb₂ f) : ℝ × ℝ → ℍ) = qlct2D μ ν A₁ A₂ f :=
    funext (qlct2DSchwartzMap_apply hμ hν hb₁ hb₂ f)
  rw [qlct2DSchwartzMap_apply hμ hν hb₁' hb₂', hF]
  exact qlct2D_inv_of_continuous hμ hν hb₁ hb₂ f.continuous f.integrable
    (by rw [← hF]; exact (qlct2DSchwartzMap μ ν A₁ A₂ hμ hb₁ hb₂ f).integrable) p

/-- The 2D two-sided QLCT as a continuous `ℝ`-linear equivalence on `𝓢(ℝ × ℝ, ℍ)` when
`μ, ν ∈ 𝕊` and `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`. -/
def qlct2DSchwartzEquiv (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) : 𝓢(ℝ × ℝ, ℍ) ≃L[ℝ] 𝓢(ℝ × ℝ, ℍ) :=
  have hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one']; exact neg_ne_zero.mpr hb₁
  have hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one']; exact neg_ne_zero.mpr hb₂
  ContinuousLinearEquiv.equivOfInverse
    (qlct2DSchwartzMap μ ν A₁ A₂ hμ hb₁ hb₂) (qlct2DSchwartzMap μ ν A₁⁻¹ A₂⁻¹ hμ hb₁' hb₂')
    (qlct2DSchwartzMap_leftInv hμ hν hb₁ hb₂ hb₁' hb₂') fun f ↦ by
      have hb₁'' : ((A₁⁻¹ : SL(2, ℝ))⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa using hb₁
      have hb₂'' : ((A₂⁻¹ : SL(2, ℝ))⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa using hb₂
      simpa only [inv_inv] using qlct2DSchwartzMap_leftInv hμ hν hb₁' hb₂' hb₁'' hb₂'' f

/-- The 2D two-sided QLCT as a continuous `ℝ`-linear map on `𝓢(ℝ × ℝ, ℍ)`. -/
def qlct2DSchwartz (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) : 𝓢(ℝ × ℝ, ℍ) →L[ℝ] 𝓢(ℝ × ℝ, ℍ) :=
  (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).toContinuousLinearMap

/-- Definitional unfolding of `MeasureTheory.qlct2DSchwartz`. -/
theorem qlct2DSchwartz_def (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    qlct2DSchwartz μ ν A₁ A₂ hμ hν hb₁ hb₂ =
      (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).toContinuousLinearMap := by rfl

/-- Evaluation of `MeasureTheory.qlct2DSchwartzEquiv` via `qlct2DSchwartz`. -/
@[simp, grind =]
theorem qlct2DSchwartzEquiv_apply (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f : 𝓢(ℝ × ℝ, ℍ)) :
    qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂ f =
      qlct2DSchwartz μ ν A₁ A₂ hμ hν hb₁ hb₂ f := by rfl

/-- On `𝓢(ℝ × ℝ, ℍ)`, `qlct2DSchwartz` agrees pointwise with `qlct2D`. -/
theorem qlct2DSchwartz_apply_of_ne_zero {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f : 𝓢(ℝ × ℝ, ℍ)) (w : ℝ × ℝ) :
    qlct2DSchwartz μ ν A₁ A₂ hμ hν hb₁ hb₂ f w = qlct2D μ ν A₁ A₂ f w :=
  qlct2DSchwartzMap_apply hμ hν hb₁ hb₂ f w

/-- Left inverse identity for `qlct2DSchwartz` on `𝓢(ℝ × ℝ, ℍ)`. -/
theorem qlct2DSchwartz_inv_comp_of_ne_zero {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      simpa [SpecialLinearGroup.SL2_inv_expl] using neg_ne_zero.mpr hb₁)
    (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      simpa [SpecialLinearGroup.SL2_inv_expl] using neg_ne_zero.mpr hb₂)
    (f : 𝓢(ℝ × ℝ, ℍ)) :
    qlct2DSchwartz μ ν A₁⁻¹ A₂⁻¹ hμ hν hb₁' hb₂'
      (qlct2DSchwartz μ ν A₁ A₂ hμ hν hb₁ hb₂ f) = f := by
  simpa [qlct2DSchwartz_def, qlct2DSchwartzEquiv] using
    (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).left_inv f

/-- Inverse evaluation of `qlct2DSchwartzEquiv` on `𝓢(ℝ × ℝ, ℍ)`. -/
theorem qlct2DSchwartzEquiv_symm_apply_of_ne_zero {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      simpa [SpecialLinearGroup.SL2_inv_expl] using neg_ne_zero.mpr hb₁)
    (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      simpa [SpecialLinearGroup.SL2_inv_expl] using neg_ne_zero.mpr hb₂)
    (f : 𝓢(ℝ × ℝ, ℍ)) :
    (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).symm f =
      qlct2DSchwartz μ ν A₁⁻¹ A₂⁻¹ hμ hν hb₁' hb₂' f :=
  (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply, qlct2DSchwartzEquiv_apply]
    simpa only [inv_inv] using (qlct2DSchwartz_inv_comp_of_ne_zero hμ hν hb₁' hb₂'
      (by simpa using hb₁) (by simpa using hb₂) f).symm

/-- The 2D two-sided QLCT of a function in `L¹(ℝ × ℝ, ℍ) ∩ L²(ℝ × ℝ, ℍ)` lies in `L²(ℝ × ℝ, ℍ)`. -/
theorem memLp_qlct2D_two {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (qlct2D μ ν A₁ A₂ f) 2 volume := by
  let hJ := orthUnit_mem μ; let hμJ := orthUnit_inner μ
  have hbc₂ := offsetConj_ne hb₂
  have hm (P : ℍ →L[ℝ] ℂ) (E : ℂ →L[ℝ] ℍ) {B : SL(2, ℝ)} (hB : B 0 1 ≠ 0) :
      MemLp (fun w ↦ E (lct2D A₁ B (fun p ↦ P (f p)) w)) 2 volume :=
    E.comp_memLp' (memLp_lct2D_two hb₁ hB (P.integrable_comp hf₁) (P.comp_memLp' hf₂))
  refine (((hm ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)) (splitEmb₁ hμ hJ hμJ)
      hb₂).add (hm ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν))
      (splitEmb₂ hμ hJ hμJ) hb₂)).add
    ((hm ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)) (splitEmb₁ hμ hJ hμJ)
      hbc₂).add (hm ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν))
      (splitEmb₂ hμ hJ hμJ) hbc₂))).ae_eq (.of_forall fun w ↦ ?_)
  rw [qlct2D_split_eq hμ hν hJ hμJ hb₁ hb₂ hf₁ w]
  dsimp only [Pi.add_apply]; rw [splitEmb_add, splitEmb_add]; rfl

/-- **Energy-conservation form of Plancherel's theorem on `L¹ ∩ L²` for `qlct2D`**:
`∫ w, ‖qlct2D μ ν A₁ A₂ f w‖ ^ 2 = ∫ p, ‖f p‖ ^ 2`. -/
theorem integral_norm_sq_qlct2D {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ w : ℝ × ℝ, ‖qlct2D μ ν A₁ A₂ f w‖ ^ 2 = ∫ p : ℝ × ℝ, ‖f p‖ ^ 2 := by
  let hJ := orthUnit_mem μ; let hμJ := orthUnit_inner μ
  let e := Quaternion.sliceSplitCLE hμ hJ hμJ
  have hbc₂ := offsetConj_ne hb₂
  let P₁ := (splitProj₁ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)
  let P₂ := (splitProj₂ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)
  let P₃ := (splitProj₁ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)
  let P₄ := (splitProj₂ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)
  have hI (P : ℍ →L[ℝ] ℂ) : Integrable (fun p ↦ P (f p)) volume := P.integrable_comp hf₁
  have hM (P : ℍ →L[ℝ] ℂ) : MemLp (fun p ↦ P (f p)) 2 volume := P.comp_memLp' hf₂
  have hL (P : ℍ →L[ℝ] ℂ) {B : SL(2, ℝ)} (hB : B 0 1 ≠ 0) :
      Integrable (fun w ↦ ‖lct2D A₁ B (fun p ↦ P (f p)) w‖ ^ 2) volume :=
    (memLp_lct2D_two hb₁ hB (hI P) (hM P)).norm.integrable_sq
  have hsqL (w : ℝ × ℝ) : ‖qlct2D μ ν A₁ A₂ f w‖ ^ 2 =
      (‖lct2D A₁ A₂ (fun p ↦ P₁ (f p)) w‖ ^ 2 + ‖lct2D A₁ A₂ (fun p ↦ P₂ (f p)) w‖ ^ 2) +
      (‖lct2D A₁ (offsetConj A₂) (fun p ↦ P₃ (f p)) w‖ ^ 2 +
        ‖lct2D A₁ (offsetConj A₂) (fun p ↦ P₄ (f p)) w‖ ^ 2) := by
    rw [Quaternion.norm_sq_eq_norm_sq_eigPlus_add_eigMinus hμ hν,
      eigPlus_qlct2D_eq hμ hν hb₁ hb₂ hf₁ w, eigMinus_qlct2D_eq hμ hν hb₁ hb₂ hf₁ w,
      qlct2D_eigPlus_eq hμ hν hJ hμJ hb₁ hb₂ hf₁ w, qlct2D_eigMinus_eq hμ hν hJ hμJ hb₁ hb₂ hf₁ w,
      Quaternion.norm_sliceSplitCLE, Real.sq_sqrt (by positivity),
      Quaternion.norm_sliceSplitCLE, Real.sq_sqrt (by positivity)]; rfl
  have hsqR (p : ℝ × ℝ) : ‖f p‖ ^ 2 =
      (‖P₁ (f p)‖ ^ 2 + ‖P₂ (f p)‖ ^ 2) + (‖P₃ (f p)‖ ^ 2 + ‖P₄ (f p)‖ ^ 2) := by
    rw [Quaternion.norm_sq_eq_norm_sq_eigPlus_add_eigMinus hμ hν]
    nth_rw 1 [← e.apply_symm_apply (Quaternion.eigPlus μ ν (f p)),
      ← e.apply_symm_apply (Quaternion.eigMinus μ ν (f p))]
    rw [Quaternion.norm_sliceSplitCLE, Real.sq_sqrt (by positivity),
      Quaternion.norm_sliceSplitCLE, Real.sq_sqrt (by positivity)]; rfl
  have i12 : Integrable (fun w ↦ ‖lct2D A₁ A₂ (fun p ↦ P₁ (f p)) w‖ ^ 2 +
      ‖lct2D A₁ A₂ (fun p ↦ P₂ (f p)) w‖ ^ 2) volume := (hL P₁ hb₂).add (hL P₂ hb₂)
  have i34 : Integrable (fun w ↦ ‖lct2D A₁ (offsetConj A₂) (fun p ↦ P₃ (f p)) w‖ ^ 2 +
      ‖lct2D A₁ (offsetConj A₂) (fun p ↦ P₄ (f p)) w‖ ^ 2) volume := (hL P₃ hbc₂).add (hL P₄ hbc₂)
  have j12 : Integrable (fun p ↦ ‖P₁ (f p)‖ ^ 2 + ‖P₂ (f p)‖ ^ 2) volume :=
    (hM P₁).norm.integrable_sq.add (hM P₂).norm.integrable_sq
  have j34 : Integrable (fun p ↦ ‖P₃ (f p)‖ ^ 2 + ‖P₄ (f p)‖ ^ 2) volume :=
    (hM P₃).norm.integrable_sq.add (hM P₄).norm.integrable_sq
  simp_rw [hsqL, hsqR]
  rw [integral_add i12 i34, integral_add (hL P₁ hb₂) (hL P₂ hb₂),
    integral_add (hL P₃ hbc₂) (hL P₄ hbc₂), integral_add j12 j34,
    integral_add (hM P₁).norm.integrable_sq (hM P₂).norm.integrable_sq,
    integral_add (hM P₃).norm.integrable_sq (hM P₄).norm.integrable_sq,
    integral_norm_sq_lct2D hb₁ hb₂ (hI P₁) (hM P₁), integral_norm_sq_lct2D hb₁ hb₂ (hI P₂) (hM P₂),
    integral_norm_sq_lct2D hb₁ hbc₂ (hI P₃) (hM P₃),
    integral_norm_sq_lct2D hb₁ hbc₂ (hI P₄) (hM P₄)]

/-- **Plancherel's theorem on `L¹ ∩ L²` for the 2D two-sided QLCT**:
`eLpNorm (qlct2D μ ν A₁ A₂ f) 2 = eLpNorm f 2`. -/
theorem eLpNorm_qlct2D_two {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (qlct2D μ ν A₁ A₂ f) 2 volume = eLpNorm f 2 volume := by
  have hF₂ := memLp_qlct2D_two hμ hν hb₁ hb₂ hf₁ hf₂
  have hsq (g : ℝ × ℝ → ℍ) (hg : MemLp g 2 volume) : ‖hg.toLp g‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun p hp ↦ by
      dsimp only; rw [hp, real_inner_self_eq_norm_sq])
  have hnorm : ‖hF₂.toLp (qlct2D μ ν A₁ A₂ f)‖ = ‖hf₂.toLp f‖ := by
    have h := (hsq _ hF₂).trans ((integral_norm_sq_qlct2D hμ hν hb₁ hb₂ hf₁ hf₂).trans
      (hsq f hf₂).symm)
    nlinarith [norm_nonneg (hF₂.toLp (qlct2D μ ν A₁ A₂ f)), norm_nonneg (hf₂.toLp f)]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hF₂.coeFn_toLp,
    eLpNorm_congr_ae hf₂.coeFn_toLp] at hnorm
  exact (ENNReal.toReal_eq_toReal_iff' hF₂.eLpNorm_ne_top hf₂.eLpNorm_ne_top).mp hnorm

/-- The 2D two-sided QLCT extended to `Lp ℍ 2 (volume : Measure (ℝ × ℝ))` as an `ℝ`-linear
isometry equivalence when `μ, ν ∈ 𝕊` and `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`. -/
def qlct2DL2 (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℝ] Lp ℍ 2 (volume : Measure (ℝ × ℝ)) :=
  (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℝ (E := ℝ × ℝ) ℍ 2 volume)
    (SchwartzMap.toLpCLM ℝ (E := ℝ × ℝ) ℍ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (fun f ↦ by
      change ‖(qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂ f).toLp 2 volume‖ = ‖f.toLp 2 volume‖
      rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp,
        show (⇑(qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂ f) : ℝ × ℝ → ℍ) =
          qlct2D μ ν A₁ A₂ f from funext (qlct2DSchwartz_apply_of_ne_zero hμ hν hb₁ hb₂ f),
        eLpNorm_qlct2D_two hμ hν hb₁ hb₂ f.integrable (f.memLp 2)])

/-- Definitional unfolding of `MeasureTheory.qlct2DL2`. -/
theorem qlct2DL2_def (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ =
      (qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).toLinearEquiv.extendOfIsometry
        (SchwartzMap.toLpCLM ℝ (E := ℝ × ℝ) ℍ 2 volume)
        (SchwartzMap.toLpCLM ℝ (E := ℝ × ℝ) ℍ 2 volume)
        (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
        (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
        (fun f ↦ by
          change ‖(qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂ f).toLp 2 volume‖ =
            ‖f.toLp 2 volume‖
          rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp,
            show (⇑(qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂ f) : ℝ × ℝ → ℍ) =
              qlct2D μ ν A₁ A₂ f from funext (qlct2DSchwartz_apply_of_ne_zero hμ hν hb₁ hb₂ f),
            eLpNorm_qlct2D_two hμ hν hb₁ hb₂ f.integrable (f.memLp 2)]) := by rfl

/-- Evaluation of `qlct2DL2` on embedded Schwartz functions. -/
@[simp]
theorem qlct2DL2_toLp {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f : 𝓢(ℝ × ℝ, ℍ)) :
    qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ (f.toLp 2) =
      (qlct2DSchwartz μ ν A₁ A₂ hμ hν hb₁ hb₂ f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- Evaluation of `(qlct2DL2 ...).symm` on embedded Schwartz functions. -/
@[simp]
theorem qlct2DL2_symm_toLp {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f : 𝓢(ℝ × ℝ, ℍ)) :
    (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂).symm (f.toLp 2) =
      ((qlct2DSchwartzEquiv μ ν A₁ A₂ hμ hν hb₁ hb₂).symm f).toLp 2 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ f

/-- Norm preservation of `qlct2DL2` on `Lp ℍ 2 volume`. -/
theorem norm_qlct2DL2 {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f : Lp ℍ 2 (volume : Measure (ℝ × ℝ))) :
    ‖qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ f‖ = ‖f‖ :=
  (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂).norm_map f

/-- Real inner-product preservation of `qlct2DL2` on `Lp ℍ 2 volume`. -/
theorem inner_qlct2DL2 {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f g : Lp ℍ 2 (volume : Measure (ℝ × ℝ))) :
    ⟪qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ f, qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ g⟫ = ⟪f, g⟫ :=
  (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂).inner_map_map f g

private def liftLp2 (P : ℍ →L[ℝ] ℂ) (E : ℂ →L[ℝ] ℍ)
    (T : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Lp ℍ 2 (volume : Measure (ℝ × ℝ)) →L[ℝ] Lp ℍ 2 (volume : Measure (ℝ × ℝ)) :=
  (E.compLpL (2 : ℝ≥0∞) volume).comp
    ((T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (P.compLpL (2 : ℝ≥0∞) volume))

private def qlct2DL2Model (μ ν : ℍ) (A₁ A₂ : SL(2, ℝ))
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (ℝ × ℝ)) →L[ℝ] Lp ℍ 2 (volume : Measure (ℝ × ℝ)) :=
  let hJ := orthUnit_mem μ; let hμJ := orthUnit_inner μ
  let T₁ := lct2DLIE A₁ A₂ hb₁ hb₂
  let T₂ := lct2DLIE A₁ (offsetConj A₂) hb₁ (offsetConj_ne hb₂)
  (liftLp2 ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)) (splitEmb₁ hμ hJ hμJ) T₁ +
    liftLp2 ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν)) (splitEmb₂ hμ hJ hμJ) T₁) +
  (liftLp2 ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)) (splitEmb₁ hμ hJ hμJ) T₂ +
    liftLp2 ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν)) (splitEmb₂ hμ hJ hμJ) T₂)

private lemma coeFn_qlct2DL2Model_toLp {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ}
    (g : Lp ℍ 2 (volume : Measure (ℝ × ℝ))) (hg : ⇑g =ᵐ[volume] f) (hf₁ : Integrable f volume) :
    ⇑(qlct2DL2Model μ ν A₁ A₂ hμ hb₁ hb₂ g) =ᵐ[volume] qlct2D μ ν A₁ A₂ f := by
  let hJ := orthUnit_mem μ; let hμJ := orthUnit_inner μ
  have hbc₂ := offsetConj_ne hb₂
  have hl (P : ℍ →L[ℝ] ℂ) (E : ℂ →L[ℝ] ℍ) {B : SL(2, ℝ)} (hB : B 0 1 ≠ 0) :
      ⇑(liftLp2 P E (lct2DLIE A₁ B hb₁ hB) g) =ᵐ[volume]
        fun w ↦ E (lct2D A₁ B (fun p ↦ P (f p)) w) := by
    have hPf₁ := P.integrable_comp hf₁
    have hPf₂ : MemLp (fun p ↦ P (f p)) 2 volume := P.comp_memLp' ((Lp.memLp g).ae_eq hg)
    have hPg : P.compLpL (2 : ℝ≥0∞) volume g = hPf₂.toLp (fun p ↦ P (f p)) := by
      ext1; filter_upwards [P.coeFn_compLpL g, hg, hPf₂.coeFn_toLp] with p h1 h2 h3; rw [h1, h2, h3]
    have hT : ⇑((lct2DLIE A₁ B hb₁ hB) (P.compLpL (2 : ℝ≥0∞) volume g)) =ᵐ[volume]
        lct2D A₁ B (fun p ↦ P (f p)) := by rw [hPg]; exact coeFn_lct2DLIE_toLp hb₁ hB hPf₁ hPf₂
    filter_upwards [E.coeFn_compLpL
      (((lct2DLIE A₁ B hb₁ hB).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
        (P.compLpL (2 : ℝ≥0∞) volume g)), hT] with w h1 h2
    exact h1.trans (congrArg E h2)
  let a := liftLp2 ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν))
    (splitEmb₁ hμ hJ hμJ) (lct2DLIE A₁ A₂ hb₁ hb₂) g
  let b := liftLp2 ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigPlusCLM μ ν))
    (splitEmb₂ hμ hJ hμJ) (lct2DLIE A₁ A₂ hb₁ hb₂) g
  let c := liftLp2 ((splitProj₁ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν))
    (splitEmb₁ hμ hJ hμJ) (lct2DLIE A₁ (offsetConj A₂) hb₁ hbc₂) g
  let d := liftLp2 ((splitProj₂ hμ hJ hμJ).comp (Quaternion.eigMinusCLM μ ν))
    (splitEmb₂ hμ hJ hμJ) (lct2DLIE A₁ (offsetConj A₂) hb₁ hbc₂) g
  filter_upwards [Lp.coeFn_add (a + b) (c + d), Lp.coeFn_add a b, Lp.coeFn_add c d,
    hl _ (splitEmb₁ hμ hJ hμJ) hb₂, hl _ (splitEmb₂ hμ hJ hμJ) hb₂,
    hl _ (splitEmb₁ hμ hJ hμJ) hbc₂, hl _ (splitEmb₂ hμ hJ hμJ) hbc₂] with
    w ha1 ha2 ha3 k1 k2 k3 k4
  rw [qlct2D_split_eq hμ hν hJ hμJ hb₁ hb₂ hf₁ w]
  change (⇑((a + b) + (c + d))) w = _
  rw [ha1]; dsimp only [Pi.add_apply] at ha2 ha3 ⊢
  rw [ha2, ha3, k1, k2, k3, k4, splitEmb_add, splitEmb_add]; rfl

private lemma qlct2DL2_eq_model {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    ⇑(qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂) = qlct2DL2Model μ ν A₁ A₂ hμ hb₁ hb₂ := by
  funext g
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ × ℝ) (F := ℍ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on g
    (isClosed_eq (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂).continuous
      (qlct2DL2Model μ ν A₁ A₂ hμ hb₁ hb₂).continuous) fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply, qlct2DL2_toLp]; apply Lp.ext
  filter_upwards [(qlct2DSchwartz μ ν A₁ A₂ hμ hν hb₁ hb₂ φ).coeFn_toLp 2 volume,
    coeFn_qlct2DL2Model_toLp hμ hν hb₁ hb₂ (φ.toLp 2) (φ.coeFn_toLp 2 volume) φ.integrable] with
    w h1 h2
  rw [h1, h2, qlct2DSchwartz_apply_of_ne_zero]

/-- On `L¹(ℝ × ℝ, ℍ) ∩ L²(ℝ × ℝ, ℍ)`, `qlct2DL2` agrees almost everywhere with `qlct2D`. -/
theorem coeFn_qlct2DL2_toLp {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) {f : ℝ × ℝ → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ (hf₂.toLp f)) =ᵐ[volume] qlct2D μ ν A₁ A₂ f := by
  rw [qlct2DL2_eq_model hμ hν hb₁ hb₂]
  exact coeFn_qlct2DL2Model_toLp hμ hν hb₁ hb₂ (hf₂.toLp f) hf₂.coeFn_toLp hf₁

/-- **Parseval's identity on `L¹ ∩ L²` for `qlct2D`**:
`∫ w, ⟪qlct2D μ ν A₁ A₂ f w, qlct2D μ ν A₁ A₂ g w⟫ = ∫ p, ⟪f p, g p⟫`. -/
theorem integral_inner_qlct2D {μ ν : ℍ} (hμ : μ ∈ Quaternion.imaginaryUnitSphere)
    (hν : ν ∈ Quaternion.imaginaryUnitSphere) {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) {f g : ℝ × ℝ → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ w : ℝ × ℝ, ⟪qlct2D μ ν A₁ A₂ f w, qlct2D μ ν A₁ A₂ g w⟫ = ∫ p : ℝ × ℝ, ⟪f p, g p⟫ := by
  have hinner := inner_qlct2DL2 hμ hν hb₁ hb₂ (hf₂.toLp f) (hg₂.toLp g)
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : ∫ w, ⟪(qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ (hf₂.toLp f)) w,
        (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂ (hg₂.toLp g)) w⟫ =
      ∫ w, ⟪qlct2D μ ν A₁ A₂ f w, qlct2D μ ν A₁ A₂ g w⟫ :=
    integral_congr_ae <| (coeFn_qlct2DL2_toLp hμ hν hb₁ hb₂ hf₁ hf₂).mp <|
      (coeFn_qlct2DL2_toLp hμ hν hb₁ hb₂ hg₁ hg₂).mono fun w h2 h1 ↦ by dsimp only; rw [h1, h2]
  have hR : ∫ p, ⟪(hf₂.toLp f) p, (hg₂.toLp g) p⟫ = ∫ p, ⟪f p, g p⟫ :=
    integral_congr_ae <| hf₂.coeFn_toLp.mp <|
      hg₂.coeFn_toLp.mono fun p h2 h1 ↦ by dsimp only; rw [h1, h2]
  rwa [hL, hR] at hinner

/-- On `Lp ℍ 2 volume`, `(qlct2DL2 μ ν A₁ A₂ _).symm` equals `qlct2DL2 μ ν A₁⁻¹ A₂⁻¹ _`. -/
theorem qlct2DL2_symm_eq_inv_of_ne_zero {μ ν : ℍ} {A₁ A₂ : SL(2, ℝ)}
    (hμ : μ ∈ Quaternion.imaginaryUnitSphere) (hν : ν ∈ Quaternion.imaginaryUnitSphere)
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      simpa [SpecialLinearGroup.SL2_inv_expl] using neg_ne_zero.mpr hb₁)
    (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      simpa [SpecialLinearGroup.SL2_inv_expl] using neg_ne_zero.mpr hb₂) :
    (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂).symm = qlct2DL2 μ ν A₁⁻¹ A₂⁻¹ hμ hν hb₁' hb₂' := by
  refine LinearIsometryEquiv.ext fun f ↦
    (SchwartzMap.denseRange_toLpCLM (E := ℝ × ℝ) (F := ℍ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on f
      (isClosed_eq (qlct2DL2 μ ν A₁ A₂ hμ hν hb₁ hb₂).symm.continuous
        (qlct2DL2 μ ν A₁⁻¹ A₂⁻¹ hμ hν hb₁' hb₂').continuous) fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply, qlct2DL2_symm_toLp,
    qlct2DSchwartzEquiv_symm_apply_of_ne_zero hμ hν hb₁ hb₂ hb₁' hb₂', qlct2DL2_toLp]

end SchwartzAndPlancherel

section QuaternionicYoung

/-- **Quaternionic Young's convolution inequality**: for `1 ≤ p ≤ ⊤`,
`eLpNorm (f ⋆[ContinuousLinearMap.mul ℝ ℍ, volume] g) p ≤ eLpNorm f p * eLpNorm g 1`. -/
theorem eLpNorm_quatConvolution_le {f g : ℝ × ℝ → ℍ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℝ ℍ, volume] g) p volume ≤
      eLpNorm f p volume * eLpNorm g 1 volume := by
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := ⟨fun c ↦ by
    rw [Measure.volume_eq_prod]; exact map_add_left_eq_self (volume.prod volume) c⟩
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := ⟨by
    rw [Measure.neg_def, Measure.volume_eq_prod,
      show (Neg.neg : ℝ × ℝ → ℝ × ℝ) = Prod.map Neg.neg Neg.neg from rfl,
      ← Measure.map_prod_map volume volume measurable_neg measurable_neg,
      Measure.map_neg_eq_self (volume : Measure ℝ)]⟩
  rw [← convolution_flip]
  have hnorm : ‖(ContinuousLinearMap.mul ℝ ℍ).flip‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg a)) fun b ↦ ?_
    simp [ContinuousLinearMap.mul_apply', norm_mul, mul_comm, one_mul]
  calc eLpNorm (g ⋆[(ContinuousLinearMap.mul ℝ ℍ).flip, volume] f) p volume
      ≤ ‖(ContinuousLinearMap.mul ℝ ℍ).flip‖ₑ * eLpNorm g 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℍ).flip hg hf hp
    _ ≤ 1 * eLpNorm g 1 volume * eLpNorm f p volume := by gcongr
    _ = eLpNorm f p volume * eLpNorm g 1 volume := by rw [one_mul, mul_comm]

/-- Quaternionic convolution preserves `Lp` when `f ∈ L^p` and `g ∈ L¹`. -/
theorem memLp_quatConvolution {f g : ℝ × ℝ → ℍ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p volume) (hg : Integrable g volume) :
    MemLp (f ⋆[ContinuousLinearMap.mul ℝ ℍ, volume] g) p volume :=
  (eLpNorm_quatConvolution_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
    (ENNReal.mul_lt_top hf.eLpNorm_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top)

/-- Quaternionic convolution of two `L¹(ℝ × ℝ, ℍ)` functions is integrable. -/
theorem integrable_quatConvolution {f g : ℝ × ℝ → ℍ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (f ⋆[ContinuousLinearMap.mul ℝ ℍ, volume] g) volume :=
  memLp_one_iff_integrable.mp (memLp_quatConvolution le_rfl (memLp_one_iff_integrable.mpr hf) hg)

end QuaternionicYoung

section Witnesses

/-- Non-vacuity witness for `qlct2D_inv_of_continuous` and `memLp_qlct2D_two`: there exist
`μ, ν ∈ 𝕊`, nondegenerate `A₁, A₂ : SL(2, ℝ)`, and a continuous
`f ∈ L¹(ℝ × ℝ, ℍ) ∩ L²(ℝ × ℝ, ℍ)` with `f (0, 0) ≠ 0`,
`qlct2D μ ν A₁ A₂ f ∈ L¹(ℝ × ℝ, ℍ) ∩ L²(ℝ × ℝ, ℍ)`, and
`qlct2D μ ν A₁⁻¹ A₂⁻¹ (qlct2D μ ν A₁ A₂ f) (0, 0) = f (0, 0)`. -/
theorem exists_nonzero_qlct2D_inv :
    ∃ (μ ν : ℍ) (_ : μ ∈ Quaternion.imaginaryUnitSphere)
      (_ : ν ∈ Quaternion.imaginaryUnitSphere) (A₁ A₂ : SL(2, ℝ))
      (_ : A₁ 0 1 ≠ 0) (_ : A₂ 0 1 ≠ 0) (f : ℝ × ℝ → ℍ),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ f (0, 0) ≠ 0 ∧
        Integrable (qlct2D μ ν A₁ A₂ f) volume ∧
        qlct2D μ ν A₁⁻¹ A₂⁻¹ (qlct2D μ ν A₁ A₂ f) (0, 0) = f (0, 0) := by
  obtain ⟨A₁, A₂, hb₁, hb₂, g, hg_cont, hg_int, hg_mem, hg0, hG_int, _⟩ :=
    exists_nonzero_lct2D_inv
  let μ : ℍ := ⟨0, 1, 0, 0⟩
  have hμ : μ ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  let f : ℝ × ℝ → ℍ := fun p ↦ Quaternion.sliceEmbed μ (g p)
  have hf_cont : Continuous f := (Quaternion.continuous_sliceEmbed μ).comp hg_cont
  have hf_int : Integrable f volume :=
    ((Quaternion.sliceEmbedCLM μ).integrable_comp hg_int).congr (.of_forall fun p ↦
      Quaternion.sliceEmbedCLM_apply μ (g p))
  have hf_mem : MemLp f 2 volume :=
    ((Quaternion.sliceEmbedCLM μ).comp_memLp' hg_mem).ae_eq (.of_forall fun p ↦
      Quaternion.sliceEmbedCLM_apply μ (g p))
  have hf0 : f (0, 0) ≠ 0 := fun h ↦
    hg0 ((Quaternion.sliceEmbed_injective hμ) (by simpa [f] using h))
  have hF_eq : qlct2D μ μ A₁ A₂ f = fun w ↦ Quaternion.sliceEmbed μ (lct2D A₁ A₂ g w) :=
    funext (qlct2D_sliceEmbed_eq hμ A₁ A₂ g)
  have hF_int : Integrable (qlct2D μ μ A₁ A₂ f) volume := by
    rw [hF_eq]
    exact ((Quaternion.sliceEmbedCLM μ).integrable_comp hG_int).congr (.of_forall fun w ↦
      Quaternion.sliceEmbedCLM_apply μ (lct2D A₁ A₂ g w))
  exact ⟨μ, μ, hμ, hμ, A₁, A₂, hb₁, hb₂, f, hf_cont, hf_int, hf_mem, hf0, hF_int,
    qlct2D_inv_of_continuous hμ hμ hb₁ hb₂ hf_cont hf_int hF_int (0, 0)⟩

end Witnesses

end MeasureTheory

end

end
