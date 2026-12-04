/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Relative Entropy of Additive Gaussian Convolutions

This module establishes the data-processing Kullback–Leibler upper bound for convolving an
arbitrary square-integrable probability measure $p$ on `EuclideanSpace ℝ ι` with a centered
nondegenerate multivariate Gaussian law $\mathcal{N}(0, S)$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
$$D_{\mathrm{KL}}\bigl(p \ast \mathcal{N}(0, S) \mathbin{\Vert} \mathcal{N}(0, S)\bigr)
  \le \frac{1}{2} \int \langle x, S^{-1} x \rangle \, dp(x).$$

In the isotropic specialization $S = \sigma^2 I$ ($\sigma \ne 0$), this yields the forward
Gaussian smoothing convergence bound
$$D_{\mathrm{KL}}\bigl(p \ast \mathcal{N}(0, \sigma^2 I) \mathbin{\Vert}
    \mathcal{N}(0, \sigma^2 I)\bigr)
  \le \frac{1}{2 \sigma^2} \int \|x\|_2^2 \, dp(x)
  \le \frac{m_2^2}{2 \sigma^2}$$
whenever $\int \|x\|_2^2 \, dp(x) \le m_2^2$. We also record exact equality when $p = \delta_{x_0}$
and strict inequality when $p = \mathcal{N}(0, I)$ on `EuclideanSpace ℝ (Fin 1)`.

## Main results

* `InformationTheory.klDiv_conv_centeredMultivariateGaussian_le`: general quadratic-form
  relative entropy bound for `p ∗ multivariateGaussian 0 S` against `multivariateGaussian 0 S`.
* `InformationTheory.klDiv_conv_centeredMultivariateGaussian_ne_top`: finiteness under
  `MemLp id 2 p`.
* `InformationTheory.klDiv_conv_isoMultivariateGaussian_le`: isotropic covariance `σ ^ 2 • 1`
  specialization in terms of `∫ x, ‖x‖ ^ 2 ∂p`.
* `InformationTheory.klDiv_conv_isoMultivariateGaussian_le_of_integral_norm_sq_le`: isotropic
  second-moment bound `m₂ ^ 2 / (2 * σ ^ 2)`.
* `InformationTheory.klDiv_dirac_conv_multivariateGaussian`: exact equality for Dirac priors.
* `InformationTheory.klDiv_multivariateGaussian_conv_lt`: strict inequality witness for the
  standard Gaussian prior on `EuclideanSpace ℝ (Fin 1)`.

## References

* Y. Polyanskiy and Y. Wu, *Wasserstein Continuity of Entropy and Outer Bounds for Interference
  Channels*, IEEE Trans. Inform. Theory (2016), doi:10.1109/tit.2016.2562630, arXiv:1504.04419.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften, vol. 348, Springer, Cham, 2014,
  doi:10.1007/978-3-319-00227-9, ISBN 978-3-319-00226-2.

## Tags

Kullback-Leibler divergence, Gaussian convolution, relative entropy, multivariate Gaussian,
data processing
-/

public section

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

section GeneralConvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

private lemma dirac_conv_multivariateGaussian (x : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Measure.dirac x ∗ multivariateGaussian 0 S = multivariateGaussian x S := by
  rw [Measure.dirac_conv,
    show (fun y : EuclideanSpace ℝ ι ↦ x + y) = fun y ↦ x + (1 : ℝ) • y by
      ext y
      simp only [one_smul],
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS.posSemidef x 1]
  simp only [smul_zero, add_zero, one_pow, one_smul]

private lemma klDiv_multivariateGaussian_zero_right (x : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (multivariateGaussian x S) (multivariateGaussian 0 S) =
      ENNReal.ofReal (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫) := by
  have hquad : ⟪0 - x, S⁻¹.toEuclideanLin (0 - x)⟫ = ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    simp only [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  simpa only [hquad] using klDiv_multivariateGaussian_same_cov x 0 hS

private lemma conv_multivariateGaussian_eq_comp (p : Measure (EuclideanSpace ℝ ι))
    (S : Matrix ι ι ℝ) :
    p ∗ multivariateGaussian 0 S =
      ((Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 S)).map
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 + z.2)) ∘ₘ p := by
  have hmap : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 + z.2) :=
    (continuous_fst.add continuous_snd).measurable
  ext s hs
  rw [Measure.conv, Measure.map_apply hmap hs, Measure.prod_apply (hmap hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply' _ hmap _ hs, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.prod_apply (hmap hs), lintegral_dirac]

/-- **Gaussian convolution KL bound (general positive-definite covariance)**: for any Borel
probability measure `p` on `EuclideanSpace ℝ ι` with finite second moment (`MemLp id 2 p`) and
any positive-definite covariance matrix `S : Matrix ι ι ℝ`,
`klDiv (p ∗ multivariateGaussian 0 S) (multivariateGaussian 0 S) ≤
  ENNReal.ofReal (2⁻¹ * ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂p)`. -/
theorem klDiv_conv_centeredMultivariateGaussian_le {p : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p] (hp : MemLp id 2 p) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (p ∗ multivariateGaussian 0 S) (multivariateGaussian 0 S) ≤
      ENNReal.ofReal (2⁻¹ * ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂p) := by
  -- Step 1: Realize both `p ∗ ν` and `ν` as compositions of Markov kernels against `p`.
  let ν : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S
  let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) ν).map
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 + z.2)
  let η : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    Kernel.const (EuclideanSpace ℝ ι) ν
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hconv : p ∗ ν = κ ∘ₘ p := conv_multivariateGaussian_eq_comp p S
  have hconst : ν = η ∘ₘ p := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp only [η, Kernel.const_apply, lintegral_const, measure_univ, mul_one]
  -- Step 2: Evaluate the pointwise kernel divergence `klDiv (κ x) (η x)`.
  have hκ_eq (x : EuclideanSpace ℝ ι) : κ x = multivariateGaussian x S := by
    have hmap : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 + z.2) :=
      by fun_prop
    rw [Kernel.map_apply _ hmap, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    exact dirac_conv_multivariateGaussian x hS
  have hkl_x (x : EuclideanSpace ℝ ι) :
      klDiv (κ x) (η x) = ENNReal.ofReal (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫) := by
    rw [hκ_eq x, Kernel.const_apply]
    exact klDiv_multivariateGaussian_zero_right x hS
  -- Step 3: Convert the Lebesgue integral of the nonnegative quadratic form to a Bochner integral.
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ 2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫) p := by
    simpa only [sub_zero] using
      (integrable_inner_toEuclideanLin_sub_of_memLp_two hp S⁻¹ 0).const_mul (2⁻¹ : ℝ)
  have hnn : 0 ≤ᵐ[p] fun x : EuclideanSpace ℝ ι ↦ 2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    filter_upwards with x
    have h0 : 0 ≤ ⟪x, S⁻¹.toEuclideanLin x⟫ := by
      rw [real_inner_comm]
      exact Matrix.PosSemidef.dotProduct_mulVec_nonneg hS.inv.posSemidef x.ofLp
    exact mul_nonneg (by positivity) h0
  have hlint : ∫⁻ x, ENNReal.ofReal (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫) ∂p =
      ENNReal.ofReal (2⁻¹ * ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul]
  -- Step 4: Apply Markov-kernel contraction of `klDiv`.
  calc klDiv (p ∗ ν) ν
      = klDiv (κ ∘ₘ p) (η ∘ₘ p) := by rw [hconv, ← hconst]
    _ ≤ ∫⁻ x, klDiv (κ x) (η x) ∂p := klDiv_comp_same_le_lintegral
    _ = ∫⁻ x, ENNReal.ofReal (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫) ∂p :=
        lintegral_congr hkl_x
    _ = ENNReal.ofReal (2⁻¹ * ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂p) := hlint

/-- Relative entropy `klDiv (p ∗ multivariateGaussian 0 S) (multivariateGaussian 0 S)` is finite
whenever `p` has finite second moment (`MemLp id 2 p`) and `S.PosDef`. -/
theorem klDiv_conv_centeredMultivariateGaussian_ne_top {p : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p] (hp : MemLp id 2 p) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (p ∗ multivariateGaussian 0 S) (multivariateGaussian 0 S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_conv_centeredMultivariateGaussian_le hp hS)

/-- **Isotropic Gaussian convolution KL bound**: for `S = σ ^ 2 • 1` (`σ ≠ 0`) and a Borel
probability measure `p` on `EuclideanSpace ℝ ι` with `MemLp id 2 p`,
`klDiv (p ∗ multivariateGaussian 0 (σ ^ 2 • 1)) (multivariateGaussian 0 (σ ^ 2 • 1)) ≤
  ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂p) / (2 * σ ^ 2))`. -/
theorem klDiv_conv_isoMultivariateGaussian_le {p : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p] (hp : MemLp id 2 p) {σ : ℝ} (hσ : σ ≠ 0) :
    klDiv (p ∗ multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) ≤
      ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂p) / (2 * σ ^ 2)) := by
  have hS : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  have hinv : (σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    have h := Matrix.inv_smul' (1 : Matrix ι ι ℝ)
      (Units.mk0 (σ ^ 2) (sq_pos_of_ne_zero hσ).ne')
      (by simp only [Matrix.det_one, isUnit_one] : IsUnit (1 : Matrix ι ι ℝ).det)
    simpa [Units.smul_def] using h
  have hle := klDiv_conv_centeredMultivariateGaussian_le hp hS
  have hpt : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, (σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin x⟫) =
      fun x : EuclideanSpace ℝ ι ↦ (σ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    ext x
    rw [hinv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [hpt, integral_const_mul] at hle
  refine hle.trans_eq ?_
  congr 1
  ring

/-- **Isotropic second-moment Gaussian convolution bound**: if `∫ x, ‖x‖ ^ 2 ∂p ≤ m₂ ^ 2`, then
`klDiv (p ∗ multivariateGaussian 0 (σ ^ 2 • 1)) (multivariateGaussian 0 (σ ^ 2 • 1)) ≤
  ENNReal.ofReal (m₂ ^ 2 / (2 * σ ^ 2))`. -/
theorem klDiv_conv_isoMultivariateGaussian_le_of_integral_norm_sq_le
    {p : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p] (hp : MemLp id 2 p)
    {σ m₂ : ℝ} (hσ : σ ≠ 0) (hm₂ : ∫ x, ‖x‖ ^ 2 ∂p ≤ m₂ ^ 2) :
    klDiv (p ∗ multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) ≤
      ENNReal.ofReal (m₂ ^ 2 / (2 * σ ^ 2)) := by
  refine (klDiv_conv_isoMultivariateGaussian_le hp hσ).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hm₂ (by positivity)

end GeneralConvolution

section Witnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Dirac sharpness witness**: when `p = Measure.dirac x₀`, the data-processing Gaussian
convolution KL bound holds with exact equality. -/
theorem klDiv_dirac_conv_multivariateGaussian (x₀ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (Measure.dirac x₀ ∗ multivariateGaussian 0 S) (multivariateGaussian 0 S) =
      ENNReal.ofReal (2⁻¹ * ⟪x₀, S⁻¹.toEuclideanLin x₀⟫) := by
  rw [dirac_conv_multivariateGaussian x₀ hS]
  exact klDiv_multivariateGaussian_zero_right x₀ hS

/-- **Standard Gaussian strict-inequality witness**: on `EuclideanSpace ℝ (Fin 1)`, convolving
`p = multivariateGaussian 0 1` with `multivariateGaussian 0 1` gives strict inequality
`klDiv (p ∗ multivariateGaussian 0 1) (multivariateGaussian 0 1) <
  ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂p) / 2)`. -/
theorem klDiv_multivariateGaussian_conv_lt :
    let p : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    klDiv (p ∗ multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) <
      ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂p) / 2) := by
  intro p
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS₁ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hS₂ : S₂.PosDef := hS₁.smul zero_lt_two
  have hS₂_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 = S₂ :=
    (two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)).symm
  have hconv : p ∗ multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      multivariateGaussian 0 S₂ := by
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      hS₁.posSemidef hS₁.posSemidef, add_zero, hS₂_eq]
  have hdet₂ : S₂.det = 2 := by
    simp only [S₂, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  have htr₂ : ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * S₂).trace = 2 := by
    simp only [S₂, inv_one, one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
  have hkl : klDiv (p ∗ multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ENNReal.ofReal (2⁻¹ * (1 - Real.log 2)) := by
    rw [hconv, klDiv_multivariateGaussian_same_mean 0 hS₂ hS₁, hdet₂, htr₂]
    simp only [Matrix.det_one, Fintype.card_fin, Nat.cast_one, one_div, Real.log_inv]
    congr 1
    ring
  have hmom : ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 ∂p = 1 := by
    have hq := integral_inner_toEuclideanLin_sub_eq_trace_add
      (P := p) IsGaussian.memLp_two_id hS₁.isHermitian 0
    have hpt : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ⟪x - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0)⟫) =
        fun x ↦ ‖x‖ ^ 2 := by
      ext x
      rw [sub_zero, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    rw [hpt, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef] at hq
    simpa only [mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, sub_zero, map_zero,
      inner_zero_right, add_zero] using hq
  rw [hkl, hmom]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  linarith [Real.log_pos one_lt_two]

end Witnesses

end InformationTheory
