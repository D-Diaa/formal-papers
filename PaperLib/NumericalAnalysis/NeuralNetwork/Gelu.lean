module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Gaussian Error Linear Unit (GELU) and Bounded-Derivative Neural Network Calculus

This module develops the smooth-calculus and approximation-theoretic properties of the canonical
Gaussian Error Linear Unit (`Real.gelu` from
`PaperLib.Analysis.Approximation.ActivationLipschitz`), together with general first- and
second-order Fréchet derivative propagation for feedforward artificial neural networks
(`NeuralNetwork.ANN`), proved under standard Lean axioms.

## Main declarations

- `Real.standardNormalCDF_eq_cdf`, `Real.gelu_eq_mul_cdf`: identification of
  `Real.standardNormalCDF` and `Real.gelu` with `ProbabilityTheory.cdf (gaussianReal 0 1)`.
- `Real.gelu_sub_gelu_neg`: exact odd-part identity `Real.gelu x - Real.gelu (-x) = x`.
- `Real.gelu_add_gelu_neg_nonneg`, `Real.abs_gelu_add_gelu_neg_sub_abs_le`: even-part
  nonnegativity and global `|x|` approximation bound `|Real.gelu x + Real.gelu (-x) - |x|| ≤ 2`.
- `Real.deriv_gelu`, `Real.hasDerivAt_deriv_gelu`, `Real.deriv_deriv_gelu`, `Real.contDiff_gelu`,
  `Real.abs_deriv_gelu_le`, `Real.abs_deriv_deriv_gelu_le`: smoothness, explicit first/second
  derivative formulas, and global first/second derivative bounds.
- `Real.tendsto_deriv_gelu_atBot`, `Real.tendsto_deriv_gelu_atTop`: asymptotic limits `0` at `-∞`
  and `1` at `+∞` of `deriv Real.gelu`.
- `NeuralNetwork.geluDiff`, `NeuralNetwork.abs_geluDiff_le`,
  `NeuralNetwork.abs_deriv_geluDiff_le`, `NeuralNetwork.geluDiff_not_polynomial`,
  `NeuralNetwork.iteratedDeriv_geluDiff_ne_zero`: the bounded smooth difference activation
  `Real.gelu (x + 1) - Real.gelu (x - 1)` and proof that it is non-polynomial with non-vanishing
  iterated derivatives of every order.
- `NeuralNetwork.ANN.realize_idRelu_of_sub_neg`,
  `NeuralNetwork.ANN.realizeAt_extendDepth_of_sub_neg`,
  `NeuralNetwork.ANN.realizeAt_linearCombRelu_of_sub_neg` (and their `Real.gelu` specializations
  `realize_idRelu_gelu`, `realizeAt_extendDepth_gelu`, `realizeAt_linearCombRelu_gelu`),
  `NeuralNetwork.ANN.singleHiddenGeluDiff`: exact identity realization, depth extension, and
  heterogeneous-depth linear combinations for any activation satisfying `a x - a (-x) = x`,
  and rewriting a single-hidden-layer `geluDiff` network as a single-hidden-layer `Real.gelu`
  network.
- `NeuralNetwork.ANN.exists_fderiv_norm_le`, `NeuralNetwork.ANN.exists_second_fderiv_norm_le`,
  `NeuralNetwork.ANN.contDiff_realize_gelu`, `NeuralNetwork.ANN.exists_fderiv_norm_le_gelu`,
  `NeuralNetwork.ANN.exists_second_fderiv_norm_le_gelu`: smoothness and global boundedness of
  first and second Fréchet derivatives of `Φ.realize a` for activations with bounded derivatives.
-/

public section

namespace Real

open Filter Topology ProbabilityTheory
open scoped ContDiff

/-! ### Standard Gaussian CDF and PDF Auxiliary Bounds -/

private lemma inv_sqrt_two_pi_le_half : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (2 : ℝ) = Real.sqrt (2 * 2) := (Real.sqrt_mul_self (by positivity)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  rw [one_div]
  exact inv_anti₀ (by positivity) hsqrt

private lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
  inv_sqrt_two_pi_le_half.trans (by norm_num)

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hfun : gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (by convert hsq.div_const 2 using 1; ring : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x).neg
  rw [hfun]
  simpa [TauCeti.Probability.gaussianPDFReal_zero_one] using
    (by convert (hd.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring :
      HasDerivAt (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
        (-x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))) x)

private lemma abs_mul_exp_neg_half_sq_le_one (x : ℝ) :
    |x| * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h1 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  have h2 : |x| ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  exact h2.trans h1

private lemma abs_mul_gaussianPDFReal_le_one (x : ℝ) :
    |x * gaussianPDFReal 0 1 x| ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]
  calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ 1 * 1 := mul_le_mul inv_sqrt_two_pi_le_one (abs_mul_exp_neg_half_sq_le_one x)
        (mul_nonneg (abs_nonneg x) (Real.exp_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

private lemma sq_mul_exp_neg_half_sq_le_two (x : ℝ) :
    x ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤ 2 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (x ^ 2 / 2)]

private lemma tendsto_stdGaussianCdf_atTop :
    Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
  have hfun : cdf (gaussianReal 0 1) =
      fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 :=
    funext TauCeti.Probability.cdf_gaussianReal_zero_one
  rw [hfun]
  have hdiv : Tendsto (fun x : ℝ ↦ x / Real.sqrt 2) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (TauCeti.Real.tendsto_erf_atTop.comp hdiv)).div_const 2

private lemma tendsto_stdGaussianCdf_atBot :
    Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
  have hfun : cdf (gaussianReal 0 1) =
      fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 :=
    funext TauCeti.Probability.cdf_gaussianReal_zero_one
  rw [hfun]
  have hdiv : Tendsto (fun x : ℝ ↦ x / Real.sqrt 2) atBot atBot :=
    tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (TauCeti.Real.tendsto_erf_atBot.comp hdiv)).div_const 2

private lemma tendsto_mul_gaussianPDFReal_atTop :
    Tendsto (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun x : ℝ ↦ (2 : ℝ) / x) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.norm_eq_abs, TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_of_pos hx_pos,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]
  have hexp : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    have h4 : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by linarith [Real.add_one_le_exp (x ^ 2 / 4)]
    have hsq : (1 + x ^ 2 / 4) * (1 + x ^ 2 / 4) ≤ Real.exp (x ^ 2 / 2) := by
      calc (1 + x ^ 2 / 4) * (1 + x ^ 2 / 4)
          ≤ Real.exp (x ^ 2 / 4) * Real.exp (x ^ 2 / 4) := mul_self_le_mul_self (by positivity) h4
        _ = Real.exp (x ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (x ^ 2)]
  have hbound : x * Real.exp (-(x ^ 2 / 2)) ≤ (2 : ℝ) / x := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hx_pos]
    nlinarith
  calc x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ 1 * (2 / x) := mul_le_mul inv_sqrt_two_pi_le_one hbound
        (mul_nonneg hx_pos.le (Real.exp_nonneg _)) zero_le_one
    _ = 2 / x := one_mul _

private lemma tendsto_mul_gaussianPDFReal_atBot :
    Tendsto (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  have hcomp : (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ -((-x) * gaussianPDFReal 0 1 (-x)) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    ring_nf
  rw [hcomp]
  simpa using (tendsto_mul_gaussianPDFReal_atTop.comp Filter.tendsto_neg_atBot_atTop).neg

private lemma one_sub_stdGaussianCdf_le_exp {x : ℝ} (hx : 1 ≤ x) :
    1 - cdf (gaussianReal 0 1) x ≤ Real.exp (-(x ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2)) - (1 - cdf (gaussianReal 0 1) t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((gaussianPDFReal 0 1 t) - t * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
        (-t * Real.exp (-(t ^ 2 / 2))) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t :=
        (by convert hsq.div_const 2 using 1; ring : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t).neg
      convert hq.exp using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - cdf (gaussianReal 0 1) s)
        (-gaussianPDFReal 0 1 t) t := by
      have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal
        0 (by norm_num : (1 : NNReal) ≠ 0) t
      convert (hasDerivAt_const t (1 : ℝ)).sub hcdf using 1; ring
    convert hd1.sub hd2 using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv, TauCeti.Probability.gaussianPDFReal_zero_one]
    nlinarith [inv_sqrt_two_pi_le_one.trans ht.le, Real.exp_pos (-(t ^ 2 / 2))]
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const zero_lt_two))
    have hcdf : Tendsto (fun t : ℝ ↦ 1 - cdf (gaussianReal 0 1) t) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_stdGaussianCdf_atTop
    simpa [g] using hexp.sub hcdf
  by_contra hlt
  push Not at hlt
  have hlim_le : (0 : ℝ) ≤ g x := le_of_tendsto hg_tendsto (by
    filter_upwards [eventually_ge_atTop x] with y hy; exact hg_anti hx (hx.trans hy) hy)
  dsimp [g] at hlim_le; linarith

private lemma one_sub_stdGaussianCdf_mul_le_one {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - cdf (gaussianReal 0 1) x) ≤ 1 := by
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) x :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 (by norm_num : (1 : NNReal) ≠ 0) x
  have hcdf_lt : cdf (gaussianReal 0 1) x < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 (by norm_num : (1 : NNReal) ≠ 0) x
  rcases le_or_gt x 1 with hx1 | hx1
  · nlinarith
  · calc x * (1 - cdf (gaussianReal 0 1) x)
        ≤ x * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (one_sub_stdGaussianCdf_le_exp hx1.le) hx
      _ = |x| * Real.exp (-(x ^ 2 / 2)) := by rw [abs_of_nonneg hx]
      _ ≤ 1 := abs_mul_exp_neg_half_sq_le_one x

/-! ### Canonical `Real.gelu` Identities and Analytic Properties -/

/-- Identification of `Real.standardNormalCDF` with `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem standardNormalCDF_eq_cdf (x : ℝ) :
    standardNormalCDF x = cdf (gaussianReal 0 1) x := by
  rw [standardNormalCDF_def,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 (by norm_num : (1 : NNReal) ≠ 0) x,
    TauCeti.Probability.cdf_gaussianReal_eq 0 (by norm_num : (1 : NNReal) ≠ 0) x]

/-- Expression of `Real.gelu` in terms of `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem gelu_eq_mul_cdf (x : ℝ) :
    gelu x = x * cdf (gaussianReal 0 1) x := by
  rw [gelu_def, standardNormalCDF_eq_cdf]

/-- Odd-part identity for `Real.gelu`: `gelu x - gelu (-x) = x` for every `x : ℝ`. -/
@[simp, grind =]
theorem gelu_sub_gelu_neg (x : ℝ) : gelu x - gelu (-x) = x := by
  rw [gelu_eq_mul_cdf, gelu_eq_mul_cdf, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Nonnegativity of the symmetrized GELU sum `Real.gelu x + Real.gelu (-x)`. -/
theorem gelu_add_gelu_neg_nonneg (x : ℝ) : 0 ≤ gelu x + gelu (-x) := by
  have hsymm : gelu x + gelu (-x) = x * (2 * cdf (gaussianReal 0 1) x - 1) := by
    rw [gelu_eq_mul_cdf, gelu_eq_mul_cdf, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring
  rw [hsymm]
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 (by norm_num : (1 : NNReal) ≠ 0)
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (by norm_num : (1 : NNReal) ≠ 0)
  rcases le_or_gt 0 x with hx | hx
  · exact mul_nonneg hx (by linarith [h0 ▸ hmono.monotone hx])
  · exact mul_nonneg_of_nonpos_of_nonpos hx.le (by linarith [h0 ▸ hmono.monotone hx.le])

/-- Global uniform bound between `Real.gelu x + Real.gelu (-x)` and `|x|`:
`|gelu x + gelu (-x) - |x|| ≤ 2` for every `x : ℝ`. -/
theorem abs_gelu_add_gelu_neg_sub_abs_le (x : ℝ) :
    |gelu x + gelu (-x) - (|x|)| ≤ 2 := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → |gelu t + gelu (-t) - (|t|)| ≤ 2 by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · simpa [add_comm, neg_neg, abs_neg] using hnonneg (-x) (neg_nonneg.mpr hx)
  intro t ht
  have hcdf_lt : cdf (gaussianReal 0 1) t < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 (by norm_num : (1 : NNReal) ≠ 0) t
  have hid : gelu t + gelu (-t) - |t| = -(2 * (t * (1 - cdf (gaussianReal 0 1) t))) := by
    rw [abs_of_nonneg ht, gelu_eq_mul_cdf, gelu_eq_mul_cdf,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  rw [hid, abs_neg, abs_of_nonneg (by nlinarith)]
  linarith [one_sub_stdGaussianCdf_mul_le_one ht]

/-- Ordinary derivative of `Real.gelu`: `deriv gelu x = Φ(x) + x φ(x)`. -/
theorem deriv_gelu (x : ℝ) :
    deriv gelu x = standardNormalCDF x + x * gaussianPDFReal 0 1 x :=
  (hasDerivAt_gelu x).deriv

/-- Smoothness of `Real.gelu`: `gelu` is `C^n` for every order `n : ℕ∞` (including `n = ∞`). -/
private theorem contDiff_gelu {n : ℕ∞} : ContDiff ℝ n gelu := by
  have hfun : gelu = fun t : ℝ ↦ t * cdf (gaussianReal 0 1) t := funext gelu_eq_mul_cdf
  rw [hfun]
  exact contDiff_id.mul
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (by norm_num : (1 : NNReal) ≠ 0))

/-- Global first-derivative bound `|deriv Real.gelu x| ≤ 2` for all `x : ℝ`. -/
theorem abs_deriv_gelu_le (x : ℝ) : |deriv gelu x| ≤ 2 := by
  rw [deriv_gelu]
  calc |standardNormalCDF x + x * gaussianPDFReal 0 1 x|
      ≤ |standardNormalCDF x| + |x * gaussianPDFReal 0 1 x| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add
        (by rw [abs_of_nonneg (standardNormalCDF_nonneg x)]; exact standardNormalCDF_le_one x)
        (abs_mul_gaussianPDFReal_le_one x)
    _ = 2 := by norm_num

/-- Derivative formula `HasDerivAt` for `deriv Real.gelu`:
`deriv (deriv Real.gelu) x = (2 - x ^ 2) * gaussianPDFReal 0 1 x`. -/
theorem hasDerivAt_deriv_gelu (x : ℝ) :
    HasDerivAt (deriv gelu) ((2 - x ^ 2) * gaussianPDFReal 0 1 x) x := by
  have hfun : deriv gelu = fun t : ℝ ↦ standardNormalCDF t + t * gaussianPDFReal 0 1 t :=
    funext deriv_gelu
  rw [hfun]
  have hprod : HasDerivAt (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t)
      (1 * gaussianPDFReal 0 1 x + x * (-x * gaussianPDFReal 0 1 x)) x :=
    (hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal_zero_one x)
  convert (hasDerivAt_standardNormalCDF x).add hprod using 1; ring

/-- Explicit second derivative of `Real.gelu`:
`deriv (deriv Real.gelu) x = (2 - x ^ 2) * gaussianPDFReal 0 1 x`. -/
theorem deriv_deriv_gelu (x : ℝ) :
    deriv (deriv gelu) x = (2 - x ^ 2) * gaussianPDFReal 0 1 x :=
  (hasDerivAt_deriv_gelu x).deriv

/-- Global second-derivative bound `|deriv (deriv Real.gelu) x| ≤ 2` for all `x : ℝ`. -/
theorem abs_deriv_deriv_gelu_le (x : ℝ) : |deriv (deriv gelu) x| ≤ 2 := by
  rw [deriv_deriv_gelu x, TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]
  have h2 : |2 - x ^ 2| * Real.exp (-(x ^ 2 / 2)) ≤ 4 := by
    have habs : |2 - x ^ 2| ≤ 2 + x ^ 2 := by
      calc |2 - x ^ 2| = |2 + (-x ^ 2)| := by ring_nf
        _ ≤ |(2 : ℝ)| + |-x ^ 2| := abs_add_le _ _
        _ = 2 + x ^ 2 := by simp [abs_of_nonneg (sq_nonneg x)]
    have hexp_le : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg x) zero_le_two))
    calc |2 - x ^ 2| * Real.exp (-(x ^ 2 / 2))
        ≤ (2 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(x ^ 2 / 2)) + x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by ring
      _ ≤ 2 * 1 + 2 := add_le_add (by linarith) (sq_mul_exp_neg_half_sq_le_two x)
      _ = 4 := by norm_num
  calc |2 - x ^ 2| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|2 - x ^ 2| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ (1 / 2) * 4 := mul_le_mul inv_sqrt_two_pi_le_half h2
        (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (by positivity)
    _ = 2 := by norm_num

/-- Asymptotic limit `lim_{x → +∞} (deriv Real.gelu x) = 1`. -/
theorem tendsto_deriv_gelu_atTop : Tendsto (deriv gelu) atTop (𝓝 1) := by
  have hfun : deriv gelu = fun x : ℝ ↦ cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x := by
    ext x; rw [deriv_gelu, standardNormalCDF_eq_cdf]
  rw [hfun]
  simpa using tendsto_stdGaussianCdf_atTop.add tendsto_mul_gaussianPDFReal_atTop

/-- Asymptotic limit `lim_{x → -∞} (deriv Real.gelu x) = 0`. -/
theorem tendsto_deriv_gelu_atBot : Tendsto (deriv gelu) atBot (𝓝 0) := by
  have hfun : deriv gelu = fun x : ℝ ↦ cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x := by
    ext x; rw [deriv_gelu, standardNormalCDF_eq_cdf]
  rw [hfun]
  simpa using tendsto_stdGaussianCdf_atBot.add tendsto_mul_gaussianPDFReal_atBot

end Real

namespace NeuralNetwork

open Filter Topology ProbabilityTheory
open scoped ContDiff

/-! ### Shifted GELU Difference Activation `geluDiff` -/

/-- Bounded smooth activation `x ↦ Real.gelu (x + 1) - Real.gelu (x - 1)` formed by a unit
symmetric shift difference of `Real.gelu`. -/
noncomputable def geluDiff (x : ℝ) : ℝ :=
  Real.gelu (x + 1) - Real.gelu (x - 1)

/-- Definitional expansion of `NeuralNetwork.geluDiff`. -/
lemma geluDiff_def (x : ℝ) : geluDiff x = Real.gelu (x + 1) - Real.gelu (x - 1) := by
  unfold geluDiff; rfl

/-- Evaluation of `geluDiff` at `0`: `geluDiff 0 = 1`. -/
@[simp, grind =]
lemma geluDiff_zero : geluDiff 0 = 1 := by
  rw [geluDiff_def, zero_add, zero_sub]
  exact Real.gelu_sub_gelu_neg 1

/-- Smoothness of `geluDiff`: `geluDiff` is `C^n` for every order `n : ℕ∞` (including `n = ∞`). -/
theorem contDiff_geluDiff {n : ℕ∞} : ContDiff ℝ n geluDiff := by
  have hfun : geluDiff = fun t : ℝ ↦ Real.gelu (t + 1) - Real.gelu (t - 1) := funext geluDiff_def
  rw [hfun]
  exact (Real.contDiff_gelu.comp (contDiff_id.add contDiff_const)).sub
    (Real.contDiff_gelu.comp (contDiff_id.sub contDiff_const))

/-- Global sup-norm bound `|geluDiff x| ≤ 4` for all `x : ℝ`. -/
theorem abs_geluDiff_le (x : ℝ) : |geluDiff x| ≤ 4 := by
  rw [geluDiff_def, ← Real.norm_eq_abs]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
    (fun t _ ↦ (Real.hasDerivAt_gelu t).differentiableAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_deriv_gelu_le t)
    convex_univ (Set.mem_univ (x - 1)) (Set.mem_univ (x + 1))
  have hnorm : ‖(x + 1) - (x - 1)‖ = 2 := by rw [Real.norm_eq_abs]; norm_num
  linarith

private lemma hasDerivAt_geluDiff (x : ℝ) :
    HasDerivAt geluDiff (deriv Real.gelu (x + 1) - deriv Real.gelu (x - 1)) x := by
  have hfun : geluDiff = fun t : ℝ ↦ Real.gelu (t + 1) - Real.gelu (t - 1) := funext geluDiff_def
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.gelu (t + 1)) (deriv Real.gelu (x + 1)) x := by
    have hc := (Real.hasDerivAt_gelu (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
    change HasDerivAt (fun t : ℝ ↦ Real.gelu (t + 1))
      ((Real.standardNormalCDF (x + 1) + (x + 1) * gaussianPDFReal 0 1 (x + 1)) * 1) x at hc
    rw [Real.deriv_gelu]; simpa using hc
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.gelu (t - 1)) (deriv Real.gelu (x - 1)) x := by
    have hc := (Real.hasDerivAt_gelu (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
    change HasDerivAt (fun t : ℝ ↦ Real.gelu (t - 1))
      ((Real.standardNormalCDF (x - 1) + (x - 1) * gaussianPDFReal 0 1 (x - 1)) * 1) x at hc
    rw [Real.deriv_gelu]; simpa using hc
  exact h1.sub h2

/-- Global first-derivative bound `|deriv geluDiff x| ≤ 4` for all `x : ℝ`. -/
theorem abs_deriv_geluDiff_le (x : ℝ) : |deriv geluDiff x| ≤ 4 := by
  rw [(hasDerivAt_geluDiff x).deriv]
  calc |deriv Real.gelu (x + 1) - deriv Real.gelu (x - 1)|
      ≤ |deriv Real.gelu (x + 1)| + |deriv Real.gelu (x - 1)| := abs_sub _ _
    _ ≤ 2 + 2 := add_le_add (Real.abs_deriv_gelu_le (x + 1)) (Real.abs_deriv_gelu_le (x - 1))
    _ = 4 := by norm_num

private lemma deriv_geluDiff_zero_pos : 0 < deriv geluDiff 0 := by
  rw [(hasDerivAt_geluDiff 0).deriv, zero_add, zero_sub, Real.deriv_gelu, Real.deriv_gelu,
    Real.standardNormalCDF_eq_cdf, Real.standardNormalCDF_eq_cdf,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hpdf_even : gaussianPDFReal 0 1 (-1) = gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 (by norm_num : (1 : NNReal) ≠ 0)
  have hcdf1 : 1 / 2 < cdf (gaussianReal 0 1) 1 := by
    rw [← h0]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0
      (by norm_num : (1 : NNReal) ≠ 0) zero_lt_one
  linarith [ProbabilityTheory.gaussianPDFReal_nonneg 0 1 1]

/-- `geluDiff` is not equal to any real polynomial on `ℝ`. -/
theorem geluDiff_not_polynomial (P : Polynomial ℝ) : ∃ x : ℝ, geluDiff x ≠ P.eval x := by
  by_contra hEq
  push Not at hEq
  have hbnd : ∀ x : ℝ, ‖P.eval x‖ ≤ 4 := fun x ↦ by
    rw [Real.norm_eq_abs, ← hEq x]; exact abs_geluDiff_le x
  have hdeg : P.degree ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨x, hx⟩ := (P.tendsto_norm_atTop hpos tendsto_norm_atTop_atTop).eventually
      (eventually_gt_atTop (4 : ℝ)) |>.exists
    linarith [hbnd x]
  have hfun : geluDiff = fun _ : ℝ ↦ P.coeff 0 := by
    ext x; rw [hEq x]; conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hdeg]
    exact Polynomial.eval_C
  have hderiv0 : deriv geluDiff 0 = 0 := by rw [hfun]; simp
  linarith [deriv_geluDiff_zero_pos]

/-- No iterated derivative `iteratedDeriv n geluDiff` vanishes identically on `ℝ`. -/
theorem iteratedDeriv_geluDiff_ne_zero (n : ℕ) : iteratedDeriv n geluDiff ≠ 0 := by
  intro h0
  have hpoly : IsPolynomialFun geluDiff :=
    isPolynomialFun_of_iteratedDeriv_eq_zero contDiff_geluDiff fun x ↦ congrFun h0 x
  obtain ⟨P, hP⟩ := (isPolynomialFun_iff geluDiff).mp hpoly
  obtain ⟨x, hx⟩ := geluDiff_not_polynomial P
  exact hx (hP x).symm

/-! ### Exact `Real.gelu` Realizations of Identity, Depth-Extension, and `geluDiff` Networks -/

namespace ANN

/-- Realization of `ANN.idRelu₁` under `Real.gelu` is the identity map on `Fin 1 → ℝ`. -/
@[simp, grind =]
theorem realize_idRelu₁_gelu (x : Fin 1 → ℝ) : idRelu₁.realize Real.gelu x = x := by
  ext i; fin_cases i
  have h0 : idRelu₁.realize Real.gelu x =
      idRelu₁Layer₂.eval (multidimAct Real.gelu (idRelu₁Layer₁.eval x)) := rfl
  have h1 : (idRelu₁Layer₁.eval x) 0 = x 0 := by
    change ∑ j : Fin 1, (if (0 : Fin 2) = 0 then (1 : ℝ) else (-1 : ℝ)) * x j + 0 = x 0
    simp
  have h2 : (idRelu₁Layer₁.eval x) 1 = -x 0 := by
    change ∑ j : Fin 1, (if (1 : Fin 2) = 0 then (1 : ℝ) else (-1 : ℝ)) * x j + 0 = -x 0
    simp
  rw [h0]
  change ∑ j : Fin 2, (if j = 0 then (1 : ℝ) else (-1 : ℝ)) *
      Real.gelu (idRelu₁Layer₁.eval x j) + 0 = x 0
  rw [Fin.sum_univ_two, h1, h2]
  simp [← sub_eq_add_neg]

/-- Realization of `ANN.idRelu d` under `Real.gelu` is the identity map on `Fin d → ℝ`. -/
@[simp, grind =]
theorem realize_idRelu_gelu (d : ℕ) (x : Fin d → ℝ) :
    (idRelu d).realizeAt Real.gelu (inDim_idRelu d) (outDim_idRelu d) x = x := by
  have hcast : castVec (Nat.mul_one d) x = concatVec (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k) := by
    ext idx
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx; fin_cases i
    rw [castVec_apply, concatVec_apply]
    congr 1; exact Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hpar := realize_parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idRelu₁)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) Real.gelu (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k)
  ext k
  have hidx : k.cast (Nat.mul_one d).symm = finProdFinEquiv (k, (0 : Fin 1)) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hstep : (idRelu d).realizeAt Real.gelu (inDim_idRelu d) (outDim_idRelu d) x k =
      concatVec (fun j : Fin d ↦ idRelu₁.realizeAt Real.gelu rfl rfl (fun _ : Fin 1 ↦ x j))
        (finProdFinEquiv (k, (0 : Fin 1))) :=
    (congrFun ((congrArg ((parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idRelu₁)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).realize Real.gelu) hcast).trans hpar)
      (k.cast (Nat.mul_one d).symm)).trans
      (congrArg (concatVec fun j : Fin d ↦
        idRelu₁.realizeAt Real.gelu inDim_idRelu₁ outDim_idRelu₁ (fun _ : Fin 1 ↦ x j)) hidx)
  exact hstep.trans ((concatVec_apply _ k (0 : Fin 1)).trans
    (congrFun (realize_idRelu₁_gelu (fun _ : Fin 1 ↦ x k)) (0 : Fin 1)))

/-- Realization of `ANN.idReluIter d k` under `Real.gelu` is the identity on `Fin d → ℝ`. -/
@[simp, grind =]
theorem realize_idReluIter_gelu (d : ℕ) :
    ∀ (k : ℕ) (x : Fin d → ℝ), (idReluIter d k).realize Real.gelu x = x
  | 0, x => by
    change (matrixANN (1 : Matrix (Fin d) (Fin d) ℝ)).realize Real.gelu x = x
    rw [realize_matrixANN, Matrix.one_mulVec]
  | k + 1, x => by
    have ih : (idReluIterChain d k).realize Real.gelu x = x := realize_idReluIter_gelu d k x
    change (((idRelu d).chain.cast (inDim_idRelu d) (outDim_idRelu d)).comp
      (idReluIterChain d k)).realize Real.gelu x = x
    rw [ANNChain.realize_comp, ih, ANNChain.realize_cast]
    exact realize_idRelu_gelu d x

/-- Postcomposing `Φ` with `ANN.idReluIter` via `ANN.extendDepth Φ L'` preserves its `Real.gelu`
realization identically. -/
@[simp, grind =]
theorem realizeAt_extendDepth_gelu (Φ : ANN) (L' : ℕ) (x : Fin Φ.inDim → ℝ) :
    (extendDepth Φ L').realizeAt Real.gelu (inDim_extendDepth Φ L') (outDim_extendDepth Φ L') x =
      Φ.realize Real.gelu x := by
  rw [realizeAt_def]
  have h1 : ((extendDepth Φ L').realize Real.gelu (castVec (inDim_extendDepth Φ L') x)) =
      castVec (outDim_extendDepth Φ L') (Φ.realize Real.gelu x) := by
    change ((idReluIter Φ.outDim (L' - Φ.length)).comp Φ
      (inDim_idReluIter Φ.outDim (L' - Φ.length))).realize Real.gelu x = Φ.realize Real.gelu x
    rw [realize_comp]
    exact realize_idReluIter_gelu Φ.outDim (L' - Φ.length) (Φ.realize Real.gelu x)
  rw [h1, castVec_castVec, castVec_rfl]

/-- Under `Real.gelu`, `ANN.linearCombRelu` realizes the exact weighted sum of arbitrary-depth
networks sharing input dimension `d` and output dimension `m`. -/
@[simp, grind =]
theorem realizeAt_linearCombRelu_gelu {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) (x : Fin d → ℝ) :
    (linearCombRelu m d c Φ hin hout).realizeAt Real.gelu
      (inDim_linearCombRelu m d c Φ hin hout)
      (outDim_linearCombRelu m d c Φ hin hout) x =
      ∑ k : Fin n, c k • (Φ k).realizeAt Real.gelu (hin k) (hout k) x := by
  rw [realizeAt_def]
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  have hL_ge : ∀ k : Fin n, (Φ k).length ≤ L := fun k ↦
    le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
      (le_max_right _ _)
  let Φ' : Fin n → ANN := fun k ↦ extendDepth (Φ k) L
  have hL' : ∀ k, (Φ' k).length = L := fun k ↦ length_extendDepth (Φ k) (hL_ge k)
  have hin' : ∀ k, (Φ' k).inDim = d := fun k ↦ by rw [inDim_extendDepth, hin k]
  have hout' : ∀ k, (Φ' k).outDim = m := fun k ↦ by rw [outDim_extendDepth, hout k]
  have h1 := realize_linearCombSameLength L m d Φ' hL' hin' hout' c Real.gelu x
  have h2 : castVec (outDim_linearCombRelu m d c Φ hin hout).symm
      ((linearCombRelu m d c Φ hin hout).realize Real.gelu
        (castVec (inDim_linearCombRelu m d c Φ hin hout) x)) =
      ∑ k : Fin n, c k • (Φ' k).realizeAt Real.gelu (hin' k) (hout' k) x := by
    change (linearCombSameLength L m d Φ' hL' hin' hout' c).realize Real.gelu x = _; exact h1
  rw [h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg := realizeAt_extendDepth_gelu (Φ k) L (castVec (hin k) x)
  rw [realizeAt_def] at harg ⊢
  exact congrArg (c k • ·) (congrArg (castVec (hout k).symm) harg)

/-- Single-hidden-layer (`hiddenLength = 1`) `Real.gelu` network of hidden width `k + k` realizing
the same map `x ↦ W₂ *ᵥ multidimAct geluDiff (W₁ *ᵥ x + b₁) + b₂` as a single-hidden-layer
`geluDiff` network of width `k`. -/
def singleHiddenGeluDiff {m k n : ℕ}
    (W₁ : Matrix (Fin k) (Fin m) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (b₂ : Fin n → ℝ) : ANN :=
  let L₁ : AffineLayer m (k + k) :=
    { weight := Matrix.of fun i col ↦
        match finSumFinEquiv.symm i with | Sum.inl j => W₁ j col | Sum.inr j => W₁ j col
      bias := fun i ↦
        match finSumFinEquiv.symm i with | Sum.inl j => b₁ j + 1 | Sum.inr j => b₁ j - 1 }
  let L₂ : AffineLayer (k + k) n :=
    { weight := Matrix.of fun row i ↦
        match finSumFinEquiv.symm i with | Sum.inl j => W₂ row j | Sum.inr j => -W₂ row j
      bias := b₂ }
  ANN.mk m n (ANNChain.cons L₁ (ANNChain.single L₂))

@[simp, grind =]
lemma inDim_singleHiddenGeluDiff {m k n : ℕ}
    (W₁ : Matrix (Fin k) (Fin m) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenGeluDiff W₁ b₁ W₂ b₂).inDim = m := by
  unfold singleHiddenGeluDiff; rfl

@[simp, grind =]
lemma outDim_singleHiddenGeluDiff {m k n : ℕ}
    (W₁ : Matrix (Fin k) (Fin m) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenGeluDiff W₁ b₁ W₂ b₂).outDim = n := by
  unfold singleHiddenGeluDiff; rfl

@[simp, grind =]
lemma length_singleHiddenGeluDiff {m k n : ℕ}
    (W₁ : Matrix (Fin k) (Fin m) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenGeluDiff W₁ b₁ W₂ b₂).length = 2 := by
  unfold singleHiddenGeluDiff; rfl

@[simp, grind =]
lemma hiddenLength_singleHiddenGeluDiff {m k n : ℕ}
    (W₁ : Matrix (Fin k) (Fin m) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenGeluDiff W₁ b₁ W₂ b₂).hiddenLength = 1 := by
  unfold singleHiddenGeluDiff; rfl

/-- Realization of `ANN.singleHiddenGeluDiff` under `Real.gelu` equals the single-hidden-layer
`geluDiff` expansion `W₂ *ᵥ multidimAct geluDiff (W₁ *ᵥ x + b₁) + b₂`. -/
@[simp, grind =]
theorem realizeAt_singleHiddenGeluDiff_gelu {m k n : ℕ}
    (W₁ : Matrix (Fin k) (Fin m) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (b₂ : Fin n → ℝ) (x : Fin m → ℝ) :
    (singleHiddenGeluDiff W₁ b₁ W₂ b₂).realizeAt Real.gelu
      (inDim_singleHiddenGeluDiff W₁ b₁ W₂ b₂)
      (outDim_singleHiddenGeluDiff W₁ b₁ W₂ b₂) x =
      W₂.mulVec (multidimAct geluDiff (W₁.mulVec x + b₁)) + b₂ := by
  ext row
  simp only [realizeAt_apply, singleHiddenGeluDiff, realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, AffineLayer.eval_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    multidimAct_apply, Matrix.of_apply, castVec_apply, Fin.cast_refl, id_eq]
  congr 1; rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [geluDiff_def]
  simp only [sub_eq_add_neg, add_assoc]
  ring

end ANN

/-! ### Global Bounded-Derivative Propagation Along Feedforward Neural Networks -/

private noncomputable def affineLayerLinear {m n : ℕ} (L : AffineLayer m n) :
    (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ L.weight.mulVec v
      map_add' := fun u v ↦ Matrix.mulVec_add L.weight u v
      map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
    (∑ j : Fin m, ‖fun i : Fin n ↦ L.weight i j‖)
    (fun v ↦ by
      refine pi_norm_le_iff_of_nonneg
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg v)) |>.mpr
        fun i ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
      calc |∑ j : Fin m, L.weight i j * v j|
          ≤ ∑ j : Fin m, |L.weight i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |L.weight i j| * |v j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin m, ‖fun r : Fin n ↦ L.weight r j‖ * ‖v‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun r ↦ L.weight r j) i)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)
        _ = (∑ j : Fin m, ‖fun r : Fin n ↦ L.weight r j‖) * ‖v‖ :=
          (Finset.sum_mul _ _ _).symm)

private lemma affineLayer_exists_fderiv_bounds {m n : ℕ} (L : AffineLayer m n) :
    ∃ M ≥ 0, (∀ x, ‖fderiv ℝ L.eval x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ L.eval) x‖ ≤ M) := by
  let A := affineLayerLinear L
  have hconst : fderiv ℝ L.eval = Function.const (Fin m → ℝ) A := by
    ext x v i
    have hf : HasFDerivAt L.eval A x := by
      have hfun : L.eval = fun y : Fin m → ℝ ↦ A y + L.bias := rfl
      rw [hfun]; simpa using A.hasFDerivAt.add_const L.bias
    rw [hf.fderiv]; rfl
  refine ⟨‖A‖, norm_nonneg A, fun x ↦ by rw [hconst, Function.const_apply], fun x ↦ ?_⟩
  rw [hconst, fderiv_const, Pi.zero_apply, norm_zero]; exact norm_nonneg A

private lemma multidimAct_hasFDerivAt {a : ℝ → ℝ} (ha : Differentiable ℝ a) {d : ℕ}
    (x : Fin d → ℝ) :
    HasFDerivAt (multidimAct a (d := d))
      (ContinuousLinearMap.pi fun i : Fin d ↦
        deriv a (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := by
  rw [hasFDerivAt_pi]; intro i
  change HasFDerivAt (fun y : Fin d → ℝ ↦ a (y i)) _ x
  convert (ha (x i)).hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt using 1
  ext v; simp

private lemma multidimAct_fderiv_norm_le {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hb₁ : ∀ t, |deriv a t| ≤ C₁) {d : ℕ} (x : Fin d → ℝ) :
    ‖fderiv ℝ (multidimAct a (d := d)) x‖ ≤ C₁ := by
  rw [(multidimAct_hasFDerivAt ha x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hC₁ fun v ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC₁ (norm_nonneg v))).mpr fun i ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb₁ (x i)) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
    (abs_nonneg _) hC₁

private lemma multidimAct_second_fderiv_norm_le {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hb₂ : ∀ t, |deriv (deriv a) t| ≤ C₂) {d : ℕ} (x : Fin d → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (multidimAct a (d := d))) x‖ ≤ C₂ := by
  have ha1 : Differentiable ℝ a := ha.differentiable (by decide)
  have ha2 : Differentiable ℝ (deriv a) :=
    (contDiff_succ_iff_deriv.mp (by norm_num; exact ha : ContDiff ℝ (1 + 1) a)).2.2.differentiable
      (by decide)
  have hf1 : fderiv ℝ (multidimAct a (d := d)) = fun y : Fin d → ℝ ↦
      ContinuousLinearMap.pi fun i : Fin d ↦
        deriv a (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i :=
    funext fun y ↦ (multidimAct_hasFDerivAt ha1 y).fderiv
  let piCLM : (∀ _ : Fin d, (Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.pi
        map_add' := fun u v ↦ by ext w j; simp
        map_smul' := fun c u ↦ by ext w j; simp } 1
      (fun u ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun w ↦
          (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg w))).mpr fun j ↦ ?_
        exact (u j).le_opNorm w |>.trans
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm u j) (norm_nonneg w)))
  let D_pi : (Fin d → ℝ) →L[ℝ] (Fin d → ((Fin d → ℝ) →L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi fun i : Fin d ↦
      (deriv (deriv a) (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
  have hpi : HasFDerivAt (fun y i ↦ deriv a (y i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) D_pi x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hsc : HasFDerivAt (fun y : Fin d → ℝ ↦ deriv a (y i))
        (deriv (deriv a) (x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := by
      convert (ha2 (x i)).hasDerivAt.comp_hasFDerivAt x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt using 1
      ext v; simp
    exact hsc.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
  have hD₂ : HasFDerivAt (fderiv ℝ (multidimAct a (d := d))) (piCLM.comp D_pi) x := by
    change HasFDerivAt (fderiv ℝ (multidimAct a (d := d))) _ x
    rw [hf1]; exact piCLM.hasFDerivAt.comp x hpi
  rw [hD₂.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hC₂ fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₂ (norm_nonneg w)) fun v ↦
      (pi_norm_le_iff_of_nonneg
        (mul_nonneg (mul_nonneg hC₂ (norm_nonneg w)) (norm_nonneg v))).mpr fun i ↦ ?_
  have hval : (piCLM.comp D_pi) w v i = deriv (deriv a) (x i) * w i * v i := by simp [piCLM, D_pi]
  rw [hval, Real.norm_eq_abs, abs_mul, abs_mul]
  have hw : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
  have hv : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  calc |deriv (deriv a) (x i)| * |w i| * |v i|
      ≤ (C₂ * ‖w‖) * ‖v‖ := mul_le_mul (mul_le_mul (hb₂ (x i)) hw (abs_nonneg _) hC₂) hv
        (abs_nonneg _) (mul_nonneg hC₂ (norm_nonneg w))

private lemma comp_fderiv_norm_bounds {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {g : E → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {Nf₁ Nf₂ Ng₁ Ng₂ : ℝ} (hNf₁ : 0 ≤ Nf₁) (hNf₂ : 0 ≤ Nf₂) (hNg₁ : 0 ≤ Ng₁) (hNg₂ : 0 ≤ Ng₂)
    (hbf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ Nf₁) (hbf₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ Nf₂)
    (hbg₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ Ng₁) (hbg₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Ng₂) :
    (∀ x, ‖fderiv ℝ (f ∘ g) x‖ ≤ Nf₁ * Ng₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (f ∘ g)) x‖ ≤ Nf₁ * Ng₂ + Nf₂ * (Ng₁ * Ng₁)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (by norm_num; exact hf : ContDiff ℝ (1 + 1) f)).2.2.differentiable
      (by decide)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (contDiff_succ_iff_fderiv.mp (by norm_num; exact hg : ContDiff ℝ (1 + 1) g)).2.2.differentiable
      (by decide)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [fderiv_comp x (hf1 (g x)) (hg1 x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hbf₁ (g x)) (hbg₁ x) (norm_nonneg _) hNf₁)
  · rw [show fderiv ℝ (f ∘ g) = fun y ↦ (fderiv ℝ f (g y)).comp (fderiv ℝ g y) from
      funext fun y ↦ fderiv_comp y (hf1 (g y)) (hg1 y)]
    change ‖fderiv ℝ (fun y ↦ (fderiv ℝ f ∘ g) y ∘SL fderiv ℝ g y) x‖ ≤ _
    rw [fderiv_clm_comp ((hf2 (g x)).comp x (hg1 x)) (hg2 x),
      fderiv_comp x (hf2 (g x)) (hg1 x)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    have hterm1 : ‖(fderiv ℝ f (g x)).comp (fderiv ℝ (fderiv ℝ g) x w)‖ ≤ (Nf₁ * Ng₂) * ‖w‖ := by
      calc ‖(fderiv ℝ f (g x)).comp (fderiv ℝ (fderiv ℝ g) x w)‖
          ≤ ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ (fderiv ℝ g) x w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Nf₁ * (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖w‖) :=
            mul_le_mul (hbf₁ (g x)) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hNf₁
        _ ≤ Nf₁ * (Ng₂ * ‖w‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbg₂ x) (norm_nonneg w)) hNf₁
        _ = (Nf₁ * Ng₂) * ‖w‖ := by ring
    have hterm2 : ‖(fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w)).comp (fderiv ℝ g x)‖ ≤
        (Nf₂ * (Ng₁ * Ng₁)) * ‖w‖ := by
      calc ‖(fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w)).comp (fderiv ℝ g x)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w)‖ * ‖fderiv ℝ g x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) (g x)‖ * ‖fderiv ℝ g x w‖) * Ng₁ :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hbg₁ x) (norm_nonneg _) (by positivity)
        _ ≤ (Nf₂ * (Ng₁ * ‖w‖)) * Ng₁ := mul_le_mul_of_nonneg_right
            (mul_le_mul (hbf₂ (g x)) ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hbg₁ x) (norm_nonneg w))) (norm_nonneg _) hNf₂) hNg₁
        _ = (Nf₂ * (Ng₁ * Ng₁)) * ‖w‖ := by ring
    calc ‖(fderiv ℝ f (g x)).comp (fderiv ℝ (fderiv ℝ g) x w) +
            (fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w)).comp (fderiv ℝ g x)‖
        ≤ _ := norm_add_le _ _
      _ ≤ (Nf₁ * Ng₂) * ‖w‖ + (Nf₂ * (Ng₁ * Ng₁)) * ‖w‖ := add_le_add hterm1 hterm2
      _ = (Nf₁ * Ng₂ + Nf₂ * (Ng₁ * Ng₁)) * ‖w‖ := by ring

namespace ANNChain

/-- Every `ANNChain` realization under a `C^1` activation `a` with globally bounded derivative has
globally bounded first Fréchet derivative. -/
theorem exists_fderiv_norm_le {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ∃ C ≥ 0, ∀ t, |deriv a t| ≤ C) :
    ∃ M ≥ 0, ∀ x, ‖fderiv ℝ (c.realize a) x‖ ≤ M := by
  obtain ⟨C, hC, hbC⟩ := hb
  have ha_diff : Differentiable ℝ a := ha.differentiable one_ne_zero
  induction c with
  | single L => obtain ⟨M, hM, h1, _⟩ := affineLayer_exists_fderiv_bounds L; exact ⟨M, hM, h1⟩
  | cons head tail ih =>
    obtain ⟨M_t, hMt, hbt⟩ := ih
    obtain ⟨M_h, hMh, hbh, _⟩ := affineLayer_exists_fderiv_bounds head
    refine ⟨M_t * (C * M_h), by positivity, fun x ↦ ?_⟩
    have hd_tail : DifferentiableAt ℝ (tail.realize a) ((multidimAct a ∘ head.eval) x) :=
      (tail.contDiff_realize ha).differentiable one_ne_zero _
    have hd_act : DifferentiableAt ℝ (multidimAct a) (head.eval x) :=
      (contDiff_multidimAct ha).differentiable one_ne_zero _
    have hd_head : DifferentiableAt ℝ head.eval x :=
      head.contDiff_eval (k := 1) |>.differentiable one_ne_zero _
    change ‖fderiv ℝ (tail.realize a ∘ (multidimAct a ∘ head.eval)) x‖ ≤ _
    rw [fderiv_comp x hd_tail (hd_act.comp x hd_head), fderiv_comp x hd_act hd_head]
    calc ‖(fderiv ℝ (tail.realize a) (multidimAct a (head.eval x))).comp
            ((fderiv ℝ (multidimAct a) (head.eval x)).comp (fderiv ℝ head.eval x))‖
        ≤ ‖fderiv ℝ (tail.realize a) (multidimAct a (head.eval x))‖ *
            ‖(fderiv ℝ (multidimAct a) (head.eval x)).comp (fderiv ℝ head.eval x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_t * (‖fderiv ℝ (multidimAct a) (head.eval x)‖ * ‖fderiv ℝ head.eval x‖) :=
          mul_le_mul (hbt _) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) hMt
      _ ≤ M_t * (C * M_h) := mul_le_mul_of_nonneg_left
          (mul_le_mul (multidimAct_fderiv_norm_le ha_diff hC hbC _) (hbh x) (norm_nonneg _) hC) hMt

/-- Every `ANNChain` realization under a `C^2` activation `a` with globally bounded first and
second derivatives has globally bounded first and second Fréchet derivatives. -/
theorem exists_second_fderiv_norm_le {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb₁ : ∃ C₁ ≥ 0, ∀ t, |deriv a t| ≤ C₁)
    (hb₂ : ∃ C₂ ≥ 0, ∀ t, |deriv (deriv a) t| ≤ C₂) :
    ∃ M ≥ 0, (∀ x, ‖fderiv ℝ (c.realize a) x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (c.realize a)) x‖ ≤ M) := by
  obtain ⟨C₁, hC₁, hbC₁⟩ := hb₁
  obtain ⟨C₂, hC₂, hbC₂⟩ := hb₂
  have ha_diff : Differentiable ℝ a := ha.differentiable (by decide)
  induction c with
  | single L => exact affineLayer_exists_fderiv_bounds L
  | cons head tail ih =>
    obtain ⟨M_t, hMt, hbt₁, hbt₂⟩ := ih
    obtain ⟨M_h, hMh, hbh₁, hbh₂⟩ := affineLayer_exists_fderiv_bounds head
    have hstep1 := comp_fderiv_norm_bounds (contDiff_multidimAct ha) (head.contDiff_eval (k := 2))
      hC₁ hC₂ hMh hMh (multidimAct_fderiv_norm_le ha_diff hC₁ hbC₁)
      (multidimAct_second_fderiv_norm_le ha hC₂ hbC₂) hbh₁ hbh₂
    have hstep2 := comp_fderiv_norm_bounds (tail.contDiff_realize ha)
      ((contDiff_multidimAct ha).comp (head.contDiff_eval (k := 2)))
      hMt hMt (by positivity) (by positivity) hbt₁ hbt₂ hstep1.1 hstep1.2
    let M := max (M_t * (C₁ * M_h))
      (M_t * (C₁ * M_h + C₂ * (M_h * M_h)) + M_t * ((C₁ * M_h) * (C₁ * M_h)))
    exact ⟨M, le_trans (by positivity) (le_max_left _ _),
      fun x ↦ (hstep2.1 x).trans (le_max_left _ _),
      fun x ↦ (hstep2.2 x).trans (le_max_right _ _)⟩

end ANNChain

namespace ANN

/-- Every `ANN` realization `Φ.realize a` under a `C^1` activation `a` with globally bounded
derivative has globally bounded first Fréchet derivative. -/
theorem exists_fderiv_norm_le (Φ : ANN) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ∃ C ≥ 0, ∀ t, |deriv a t| ≤ C) :
    ∃ M ≥ 0, ∀ x, ‖fderiv ℝ (Φ.realize a) x‖ ≤ M :=
  Φ.chain.exists_fderiv_norm_le ha hb

/-- Every `ANN` realization `Φ.realize a` under a `C^2` activation `a` with globally bounded first
and second derivatives has globally bounded first and second Fréchet derivatives. -/
theorem exists_second_fderiv_norm_le (Φ : ANN) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb₁ : ∃ C₁ ≥ 0, ∀ t, |deriv a t| ≤ C₁)
    (hb₂ : ∃ C₂ ≥ 0, ∀ t, |deriv (deriv a) t| ≤ C₂) :
    ∃ M ≥ 0, (∀ x, ‖fderiv ℝ (Φ.realize a) x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (Φ.realize a)) x‖ ≤ M) :=
  Φ.chain.exists_second_fderiv_norm_le ha hb₁ hb₂

/-- Every `Real.gelu` network `Φ.realize Real.gelu` is `C^n` for every `n : ℕ∞`, including `∞`. -/
theorem contDiff_realize_gelu (Φ : ANN) {n : ℕ∞} :
    ContDiff ℝ n (Φ.realize Real.gelu) :=
  Φ.contDiff_realize Real.contDiff_gelu

/-- Every `Real.gelu` network `Φ.realize Real.gelu` has globally bounded first Fréchet derivative
on `Fin Φ.inDim → ℝ`. -/
theorem exists_fderiv_norm_le_gelu (Φ : ANN) :
    ∃ M ≥ 0, ∀ x, ‖fderiv ℝ (Φ.realize Real.gelu) x‖ ≤ M :=
  Φ.exists_fderiv_norm_le (Real.contDiff_gelu (n := 1)) ⟨2, by positivity, Real.abs_deriv_gelu_le⟩

/-- Every `Real.gelu` network `Φ.realize Real.gelu` has globally bounded first and second Fréchet
derivatives on `Fin Φ.inDim → ℝ`. -/
theorem exists_second_fderiv_norm_le_gelu (Φ : ANN) :
    ∃ M ≥ 0, (∀ x, ‖fderiv ℝ (Φ.realize Real.gelu) x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (Φ.realize Real.gelu)) x‖ ≤ M) :=
  Φ.exists_second_fderiv_norm_le (Real.contDiff_gelu (n := 2))
    ⟨2, by positivity, Real.abs_deriv_gelu_le⟩
    ⟨2, by positivity, Real.abs_deriv_deriv_gelu_le⟩

end ANN

end NeuralNetwork
