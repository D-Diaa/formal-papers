module

public import PaperLib.Probability.Concentration.LindebergComparison.Quintic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.CDF
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Slepian's Inequality and Harper's Normal Comparison Result

This module proves Slepian's comparison inequality for centered multivariate Gaussian lower
orthants, establishes the one-dimensional Gaussian mixture representation for equicorrelated
Gaussian lower orthants, and deduces Harper's quantitative normal comparison upper bound for the
maximum of weakly correlated standard normal random variables.

## Main declarations

- `ProbabilityTheory.integral_quinticProduct_multivariateGaussian_le_of_cov_le`:
  smooth Gaussian covariance monotonicity for `ProbabilityTheory.quinticProduct` along the
  square-root interpolation `Y(u) = √(1 - u) * S₁^{1/2} G₁ + √u * S₂^{1/2} G₂`.
- `ProbabilityTheory.probReal_forall_le_multivariateGaussian_le`,
  `ProbabilityTheory.probReal_forall_le_multivariateGaussian_le_of_fintype`,
  `ProbabilityTheory.probReal_forall_le_hasLaw_multivariateGaussian_le`,
  `ProbabilityTheory.probReal_forall_le_hasLaw_multivariateGaussian_le_of_fintype`:
  **Slepian's inequality for lower orthants** on `Fin n` and general finite index types `ι`.
- `ProbabilityTheory.equicorrMatrix`, `ProbabilityTheory.equicorrMatrix_def`,
  `ProbabilityTheory.equicorrMatrix_apply`, `ProbabilityTheory.posSemidef_equicorrMatrix`,
  `ProbabilityTheory.probReal_forall_le_equicorrMatrix_eq`:
  the `n × n` equicorrelated matrix `(1 - ε) • I + ε • J`, its positive semidefiniteness for
  `0 ≤ ε ≤ 1`, and the Gaussian mixture identity for lower-orthant probabilities.
- `ProbabilityTheory.harper_normal_comparison_multivariateGaussian`,
  `ProbabilityTheory.harper_normal_comparison`,
  `ProbabilityTheory.harper_normal_comparison_of_fintype`:
  **Harper's Normal Comparison Result**: for `2 ≤ n`, `0 < ε`, `100 * ε ≤ δ`, `δ ≤ 1 / 100`,
  and a centered multivariate Gaussian vector `X` with unit diagonal and off-diagonal covariances
  at most `ε`,
  `P(∀ i, X i ≤ √((2 - δ) * log n)) ≤
    exp (-(1 / 12) * n ^ (δ / 20) / √(log n)) + n ^ (-(δ ^ 2 / (50 * ε)))`.
- `ProbabilityTheory.harper_normal_comparison_fin_two_witness`: concrete non-vacuity witness on
  `Fin 2` verifying joint satisfiability of all hypotheses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Slepian's Inequality for Smooth Product Bumps and Lower Orthants -/

section Slepian

private lemma antitone_quinticStepScaled {η : ℝ} (hη : 0 < η) (t : ℝ) :
    Antitone (quinticStepScaled η t) := fun x y hxy ↦ by
  rw [quinticStepScaled_def, quinticStepScaled_def]
  exact monotone_quinticStep (div_le_div_of_nonneg_right (sub_le_sub_left hxy t) hη.le)

private lemma deriv_quinticStepScaled_nonpos {η : ℝ} (hη : 0 < η) (t x : ℝ) :
    deriv (quinticStepScaled η t) x ≤ 0 :=
  (antitone_quinticStepScaled hη t).deriv_nonpos

private lemma quinticProductPartial2_nonneg_of_ne {k : ℕ} {η : ℝ} (hη : 0 < η)
    (t : Fin k → ℝ) {r q : Fin k} (hrq : r ≠ q) (x : Fin k → ℝ) :
    0 ≤ quinticProductPartial2 η t r q x := by
  rw [quinticProductPartial2_def, ite_eq_right hrq]
  have h1 : deriv (quinticStepScaled η (t r)) (x r) ≤ 0 := deriv_quinticStepScaled_nonpos hη _ _
  have h2 : deriv (quinticStepScaled η (t q)) (x q) ≤ 0 := deriv_quinticStepScaled_nonpos hη _ _
  have hprod : 0 ≤ ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a) :=
    Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) hprod

private lemma continuous_mulVec_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) :
    Continuous (fun g : Fin k → ℝ ↦ (M.mulVec g) a) := by
  have hrew : (fun g : Fin k → ℝ ↦ (M.mulVec g) a) = fun g ↦ ∑ j : Fin k, M a j * g j :=
    funext fun _ ↦ rfl
  rw [hrew]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- One-coordinate Gaussian integration by parts for `quinticProductPartial` applied to an affine
map of a standard Gaussian product `Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)`. -/
private lemma integral_coord_mul_quinticProductPartial_pi {k : ℕ} {η : ℝ}
    (hη : 0 < η) (t : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ)
    (r m : Fin k) :
    ∫ g : Fin k → ℝ, g m * quinticProductPartial η t r (fun a ↦ c a + (A.mulVec g) a)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) =
      ∑ q : Fin k, A q m *
        ∫ g : Fin k → ℝ, quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec g) a)
          ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
  let γ := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
  have hcoord_int (i : Fin k) : Integrable (fun g : Fin k → ℝ ↦ |g i|) γ :=
    (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_abs_gaussianReal 0 1)
  have hlin_cont : Continuous (fun g : Fin k → ℝ ↦ fun a ↦ c a + (A.mulVec g) a) :=
    continuous_pi fun a ↦ continuous_const.add (continuous_mulVec_apply A a)
  have hlhs_int : Integrable (fun g : Fin k → ℝ ↦
      g m * quinticProductPartial η t r (fun a ↦ c a + (A.mulVec g) a)) γ := by
    refine ((hcoord_int m).const_mul (2 * η⁻¹)).mono'
      ((continuous_apply m).mul
        ((continuous_quinticProductPartial η t r).comp hlin_cont)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial_le hη t r _) (abs_nonneg _)
  have hpart2_int (q : Fin k) : Integrable (fun g : Fin k → ℝ ↦
      quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec g) a)) γ :=
    (integrable_const (6 * η⁻¹ ^ 2)).mono'
      ((continuous_quinticProductPartial2 η t r q).comp hlin_cont).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]; exact abs_quinticProductPartial2_le hη t r q _)
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin k ↦ gaussianReal 0 1) m hlhs_int]
  have hinner (g : Fin k → ℝ) :
      ∫ y, Function.update g m y m *
          quinticProductPartial η t r (fun a ↦ c a + (A.mulVec (Function.update g m y)) a)
          ∂gaussianReal 0 1 =
        ∫ y, (∑ q : Fin k, A q m *
          quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec (Function.update g m y)) a))
          ∂gaussianReal 0 1 := by
    let ψ : ℝ → ℝ := fun y ↦
      quinticProductPartial η t r (fun a ↦ c a + (A.mulVec (Function.update g m y)) a)
    let ψ' : ℝ → ℝ := fun y ↦
      ∑ q : Fin k, A q m *
        quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec (Function.update g m y)) a)
    have hupd_eq (a : Fin k) :
        (fun u : ℝ ↦ c a + (A.mulVec (Function.update g m u)) a) =
          fun u ↦ (c a + ∑ j ∈ Finset.univ.erase m, A a j * g j) + A a m * u := by
      funext u
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase m, A a j * Function.update g m u j =
          ∑ j ∈ Finset.univ.erase m, A a j * g j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hrest]; ring
    have hψ_deriv (y : ℝ) : HasDerivAt ψ (ψ' y) y := by
      have hcurve (a : Fin k) :
          HasDerivAt (fun u : ℝ ↦ c a + (A.mulVec (Function.update g m u)) a) (A a m) y := by
        rw [hupd_eq a]
        simpa using ((hasDerivAt_id y).const_mul (A a m)).const_add
          (c a + ∑ j ∈ Finset.univ.erase m, A a j * g j)
      refine (hasDerivAt_quinticProductPartial_comp η t r
        (γ := fun u a ↦ c a + (A.mulVec (Function.update g m u)) a)
        (γ' := fun _ a ↦ A a m) hcurve).congr_deriv ?_
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    have hψ_diff : Differentiable ℝ ψ := fun y ↦ (hψ_deriv y).differentiableAt
    have hψ_deriv_eq : deriv ψ = ψ' := funext fun y ↦ (hψ_deriv y).deriv
    have hyψ_int : Integrable (fun y ↦ y * ψ y) (gaussianReal 0 1) := by
      refine ((integrable_abs_gaussianReal 0 1).const_mul (2 * η⁻¹)).mono'
        (continuous_id.mul hψ_diff.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
      exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial_le hη t r _) (abs_nonneg _)
    have hψ'_cont : Continuous ψ' :=
      continuous_finsetSum _ fun q _ ↦ continuous_const.mul <|
        (continuous_quinticProductPartial2 η t r q).comp (continuous_pi fun a ↦ by
          rw [hupd_eq a]; fun_prop)
    have hψ'_int : Integrable (deriv ψ) (gaussianReal 0 1) := by
      rw [hψ_deriv_eq]
      refine (integrable_const (∑ q : Fin k, |A q m| * (6 * η⁻¹ ^ 2))).mono'
        hψ'_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial2_le hη t r q _) (abs_nonneg _)
    simpa only [Function.update_self, hψ_deriv_eq] using
      integral_mul_eq_integral_deriv_gaussianReal ψ hψ_diff hyψ_int hψ'_int
  simp_rw [hinner]
  have hsum_int : Integrable (fun g : Fin k → ℝ ↦
      ∑ q : Fin k, A q m * quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec g) a)) γ :=
    integrable_finsetSum _ fun q _ ↦ (hpart2_int q).const_mul _
  rw [TauCeti.integral_integral_update_pi (fun _ : Fin k ↦ gaussianReal 0 1) m hsum_int,
    integral_finsetSum _ fun q _ ↦ (hpart2_int q).const_mul _]
  exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _

private lemma integral_quinticProduct_multivariateGaussian_eq_pi {k : ℕ} (η : ℝ) (t : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) :
    ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S =
      ∫ g, quinticProduct η t ((CFC.sqrt S).mulVec g)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
  have hΦ_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
      quinticProduct η t (fun r ↦ z r)) :=
    ((continuous_quinticProduct η t).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).measurable
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt S, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g ↦ congrArg (quinticProduct η t) (funext fun r ↦ ?_))
  exact Matrix.toEuclideanCLM_apply_apply (CFC.sqrt S) (WithLp.toLp 2 g) r

private lemma double_sum_mul_cancel {k : ℕ} (s : ℝ) (hs : s ≠ 0)
    (A S : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) (hA : A * A.transpose = S)
    (w : Fin k → ℝ) :
    (2 * s)⁻¹ * ∑ m : Fin k, A r m * (s * ∑ q : Fin k, A q m * w q) =
      (1 / 2 : ℝ) * ∑ q : Fin k, S r q * w q := by
  have hsum (q : Fin k) : ∑ m : Fin k, A r m * A q m = S r q := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hA r) q
  have hpull : ∑ m : Fin k, A r m * (s * ∑ q : Fin k, A q m * w q) =
      s * ∑ q : Fin k, (∑ m : Fin k, A r m * A q m) * w q := by
    rw [Finset.mul_sum]
    calc ∑ m : Fin k, A r m * (s * ∑ q : Fin k, A q m * w q)
        = ∑ m : Fin k, ∑ q : Fin k, s * (A r m * A q m * w q) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ q : Fin k, ∑ m : Fin k, s * (A r m * A q m * w q) := Finset.sum_comm
      _ = ∑ q : Fin k, s * ((∑ m : Fin k, A r m * A q m) * w q) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum, Finset.sum_mul]
  rw [hpull]
  simp_rw [hsum]
  field_simp [hs]

/-- **Smooth Slepian inequality for `quinticProduct`**: if `S₁, S₂` are positive semidefinite
matrices with identical diagonal entries `S₁ r r = S₂ r r` and dominated off-diagonal entries
`S₁ r q ≤ S₂ r q` (`r ≠ q`), then for every `η > 0` and threshold vector `t : Fin k → ℝ`,
`∫ x, quinticProduct η t x ∂N(0, S₁) ≤ ∫ x, quinticProduct η t x ∂N(0, S₂)`. -/
theorem integral_quinticProduct_multivariateGaussian_le_of_cov_le {k : ℕ}
    {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ r : Fin k, S₁ r r = S₂ r r) (hoff : ∀ r q : Fin k, r ≠ q → S₁ r q ≤ S₂ r q)
    {η : ℝ} (hη : 0 < η) (t : Fin k → ℝ) :
    ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S₁ ≤
      ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S₂ := by
  let A₁ : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S₁
  let A₂ : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S₂
  have hA₁ : A₁ * A₁.transpose = S₁ := hS₁.sqrt_mul_transpose_sqrt
  have hA₂ : A₂ * A₂.transpose = S₂ := hS₂.sqrt_mul_transpose_sqrt
  let γ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
  let Γ : Measure ((Fin k → ℝ) × (Fin k → ℝ)) := γ.prod γ
  let Y : ℝ → (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ :=
    fun u p a ↦ √(1 - u) * (A₁.mulVec p.1) a + √u * (A₂.mulVec p.2) a
  let F : ℝ → ℝ := fun u ↦ ∫ p, quinticProduct η t (Y u p) ∂Γ
  have hF0 : F 0 = ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S₁ := by
    rw [integral_quinticProduct_multivariateGaussian_eq_pi η t S₁]
    dsimp only [F, Y, A₁, A₂]
    have harg (p : (Fin k → ℝ) × (Fin k → ℝ)) :
        (fun a ↦ √(1 - 0) * ((CFC.sqrt S₁).mulVec p.1) a +
          √0 * ((CFC.sqrt S₂).mulVec p.2) a) = (CFC.sqrt S₁).mulVec p.1 := by
      funext a; simp only [sub_zero, Real.sqrt_one, one_mul, Real.sqrt_zero, zero_mul, add_zero]
    simp_rw [harg]
    have hint : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        quinticProduct η t ((CFC.sqrt S₁).mulVec p.1)) Γ :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_quinticProduct η t).comp
          ((continuous_pi (continuous_mulVec_apply (CFC.sqrt S₁))).comp
            continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _)
    rw [integral_prod _ hint]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hF1 : F 1 = ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S₂ := by
    rw [integral_quinticProduct_multivariateGaussian_eq_pi η t S₂]
    dsimp only [F, Y, A₁, A₂]
    have harg (p : (Fin k → ℝ) × (Fin k → ℝ)) :
        (fun a ↦ √(1 - 1) * ((CFC.sqrt S₁).mulVec p.1) a +
          √1 * ((CFC.sqrt S₂).mulVec p.2) a) = (CFC.sqrt S₂).mulVec p.2 := by
      funext a; simp only [sub_self, Real.sqrt_zero, zero_mul, Real.sqrt_one, one_mul, zero_add]
    simp_rw [harg]
    have hint : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        quinticProduct η t ((CFC.sqrt S₂).mulVec p.2)) Γ :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_quinticProduct η t).comp
          ((continuous_pi (continuous_mulVec_apply (CFC.sqrt S₂))).comp
            continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _)
    rw [integral_prod_symm _ hint]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hY_cont : Continuous (Function.uncurry Y) :=
    continuous_pi fun a ↦
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).mul
        ((continuous_mulVec_apply A₁ a).comp (continuous_fst.comp continuous_snd))).add
        ((Real.continuous_sqrt.comp continuous_fst).mul
          ((continuous_mulVec_apply A₂ a).comp (continuous_snd.comp continuous_snd)))
  have hF_cont : Continuous F :=
    continuous_of_dominated
      (bound := fun _ : (Fin k → ℝ) × (Fin k → ℝ) ↦ (1 : ℝ))
      (fun u ↦ ((continuous_quinticProduct η t).comp
        (hY_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
        exact quinticProduct_le_one _ _ _)
      (integrable_const 1)
      (ae_of_all _ fun p ↦ (continuous_quinticProduct η t).comp
        (hY_cont.comp (continuous_id.prodMk continuous_const)))
  have hcoord1_int (m : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |p.1 m|) Γ :=
    ((measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) m).comp
      measurePreserving_fst).integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  have hcoord2_int (m : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |p.2 m|) Γ :=
    ((measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) m).comp
      measurePreserving_snd).integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  have hmulVec1_int (r : Fin k) :
      Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |(A₁.mulVec p.1) r|) Γ := by
    refine (integrable_finsetSum Finset.univ fun m _ ↦ (hcoord1_int m).const_mul |A₁ r m|).mono'
      (continuous_abs.comp
        ((continuous_mulVec_apply A₁ r).comp continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |∑ m : Fin k, A₁ r m * p.1 m| ≤ ∑ m : Fin k, |A₁ r m| * |p.1 m|
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ by rw [abs_mul])
  have hmulVec2_int (r : Fin k) :
      Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |(A₂.mulVec p.2) r|) Γ := by
    refine (integrable_finsetSum Finset.univ fun m _ ↦ (hcoord2_int m).const_mul |A₂ r m|).mono'
      (continuous_abs.comp
        ((continuous_mulVec_apply A₂ r).comp continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |∑ m : Fin k, A₂ r m * p.2 m| ≤ ∑ m : Fin k, |A₂ r m| * |p.2 m|
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ by rw [abs_mul])
  have hF_deriv (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F ((1 / 2 : ℝ) * ∑ r : Fin k, ∑ q : Fin k,
        (S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) u := by
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    let ε : ℝ := min u (1 - u) / 2
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let s : Set ℝ := Ioo (u - ε) (u + ε)
    have hs_nhds : s ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_sub (x : ℝ) (hx : x ∈ s) : ε ≤ x ∧ ε ≤ 1 - x := by
      have h1 : ε ≤ u / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : ε ≤ (1 - u) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    let F' : ℝ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun x p ↦
      ∑ r : Fin k, quinticProductPartial η t r (Y x p) *
        (-(A₁.mulVec p.1) r / (2 * √(1 - x)) + (A₂.mulVec p.2) r / (2 * √x))
    have hpt_deriv (p : (Fin k → ℝ) × (Fin k → ℝ)) (x : ℝ) (hx : x ∈ s) :
        HasDerivAt (fun v ↦ quinticProduct η t (Y v p)) (F' x p) x := by
      have hx0 : 0 < x := hε.trans_le (hs_sub x hx).1
      have hx1 : 0 < 1 - x := hε.trans_le (hs_sub x hx).2
      have hY_d (r : Fin k) :
          HasDerivAt (fun v ↦ Y v p r)
            (-(A₁.mulVec p.1) r / (2 * √(1 - x)) + (A₂.mulVec p.2) r / (2 * √x)) x := by
        have hd1 : HasDerivAt (fun v : ℝ ↦ √(1 - v)) (-1 / (2 * √(1 - x))) x :=
          ((Real.hasDerivAt_sqrt hx1.ne').comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv
            (by ring)
        have hd2 : HasDerivAt (fun v : ℝ ↦ √v) (1 / (2 * √x)) x := Real.hasDerivAt_sqrt hx0.ne'
        exact ((hd1.mul_const _).add (hd2.mul_const _)).congr_deriv (by ring)
      exact hasDerivAt_quinticProduct_comp η t (γ := fun v ↦ Y v p)
        (γ' := fun v r ↦ -(A₁.mulVec p.1) r / (2 * √(1 - v)) + (A₂.mulVec p.2) r / (2 * √v)) hY_d
    let bound : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun p ↦
      ∑ r : Fin k, (2 * η⁻¹) * (|(A₁.mulVec p.1) r| / (2 * √ε) + |(A₂.mulVec p.2) r| / (2 * √ε))
    have hbound_int : Integrable bound Γ :=
      integrable_finsetSum _ fun r _ ↦
        (((hmulVec1_int r).div_const _).add ((hmulVec2_int r).div_const _)).const_mul _
    have hF'_bound (p : (Fin k → ℝ) × (Fin k → ℝ)) (x : ℝ) (hx : x ∈ s) :
        ‖F' x p‖ ≤ bound p := by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul]
      have hx0 : ε ≤ x := (hs_sub x hx).1
      have hx1 : ε ≤ 1 - x := (hs_sub x hx).2
      have hx0_pos : 0 < x := hε.trans_le hx0
      have hx1_pos : 0 < 1 - x := hε.trans_le hx1
      have hterm2 : |-(A₁.mulVec p.1) r / (2 * √(1 - x)) + (A₂.mulVec p.2) r / (2 * √x)| ≤
          |(A₁.mulVec p.1) r| / (2 * √ε) + |(A₂.mulVec p.2) r| / (2 * √ε) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * √(1 - x))]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx1) zero_le_two)
        · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √x)]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx0) zero_le_two)
      exact mul_le_mul (abs_quinticProductPartial_le hη t r _) hterm2 (abs_nonneg _) (by positivity)
    have hF'_meas : AEStronglyMeasurable (F' u) Γ := by
      dsimp only [F']
      refine (continuous_finsetSum _ fun r _ ↦ ?_).aestronglyMeasurable
      exact ((continuous_quinticProductPartial η t r).comp
        (hY_cont.comp (continuous_const.prodMk continuous_id))).mul
        (((continuous_neg.comp
          ((continuous_mulVec_apply A₁ r).comp continuous_fst)).div_const _).add
          (((continuous_mulVec_apply A₂ r).comp continuous_snd).div_const _))
    have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x p ↦
        quinticProduct η t (Y x p)) hs_nhds
      (Filter.Eventually.of_forall fun x ↦ ((continuous_quinticProduct η t).comp
        (hY_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).mono' ((continuous_quinticProduct η t).comp
        (hY_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _))
      hF'_meas (ae_of_all _ hF'_bound) hbound_int (ae_of_all _ hpt_deriv)).2
    refine hdiff_int.congr_deriv ?_
    have hterm1_int (r m : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        p.1 m * quinticProductPartial η t r (Y u p)) Γ := by
      refine ((hcoord1_int m).const_mul (2 * η⁻¹)).mono'
        (((continuous_apply m).comp continuous_fst).mul
          ((continuous_quinticProductPartial η t r).comp
            (hY_cont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
      exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial_le hη t r _) (abs_nonneg _)
    have hterm2_int (r m : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        p.2 m * quinticProductPartial η t r (Y u p)) Γ := by
      refine ((hcoord2_int m).const_mul (2 * η⁻¹)).mono'
        (((continuous_apply m).comp continuous_snd).mul
          ((continuous_quinticProductPartial η t r).comp
            (hY_cont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
      exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial_le hη t r _) (abs_nonneg _)
    have hpart2_int (r q : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        quinticProductPartial2 η t r q (Y u p)) Γ :=
      (integrable_const (6 * η⁻¹ ^ 2)).mono'
        ((continuous_quinticProductPartial2 η t r q).comp
          (hY_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs]; exact abs_quinticProductPartial2_le hη t r q _)
    have hibp1 (r m : Fin k) :
        ∫ p, p.1 m * quinticProductPartial η t r (Y u p) ∂Γ =
          √(1 - u) * ∑ q : Fin k, A₁ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ := by
      rw [integral_prod_symm _ (hterm1_int r m)]
      have hslice (g₂ : Fin k → ℝ) :
          ∫ g₁, g₁ m * quinticProductPartial η t r (Y u (g₁, g₂)) ∂γ =
            ∑ q : Fin k, (√(1 - u) * A₁ q m) *
              ∫ g₁, quinticProductPartial2 η t r q (Y u (g₁, g₂)) ∂γ := by
        have hY_eq (g₁ : Fin k → ℝ) :
            Y u (g₁, g₂) = fun a ↦ √u * (A₂.mulVec g₂) a + ((√(1 - u) • A₁).mulVec g₁) a := by
          funext a; simp only [Y, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hY_eq]
        simpa [Matrix.smul_apply, smul_eq_mul] using
          integral_coord_mul_quinticProductPartial_pi hη t (√(1 - u) • A₁)
            (fun a ↦ √u * (A₂.mulVec g₂) a) r m
      simp_rw [hslice]
      rw [integral_finsetSum _ fun q _ ↦
        ((hpart2_int r q).integral_prod_right.const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, ← integral_prod_symm _ (hpart2_int r q)]
      ring
    have hibp2 (r m : Fin k) :
        ∫ p, p.2 m * quinticProductPartial η t r (Y u p) ∂Γ =
          √u * ∑ q : Fin k, A₂ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ := by
      rw [integral_prod _ (hterm2_int r m)]
      have hslice (g₁ : Fin k → ℝ) :
          ∫ g₂, g₂ m * quinticProductPartial η t r (Y u (g₁, g₂)) ∂γ =
            ∑ q : Fin k, (√u * A₂ q m) *
              ∫ g₂, quinticProductPartial2 η t r q (Y u (g₁, g₂)) ∂γ := by
        have hY_eq (g₂ : Fin k → ℝ) :
            Y u (g₁, g₂) = fun a ↦ √(1 - u) * (A₁.mulVec g₁) a + ((√u • A₂).mulVec g₂) a := by
          funext a; simp only [Y, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        simp_rw [hY_eq]
        simpa [Matrix.smul_apply, smul_eq_mul] using
          integral_coord_mul_quinticProductPartial_pi hη t (√u • A₂)
            (fun a ↦ √(1 - u) * (A₁.mulVec g₁) a) r m
      simp_rw [hslice]
      rw [integral_finsetSum _ fun q _ ↦
        ((hpart2_int r q).integral_prod_left.const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, ← integral_prod _ (hpart2_int r q)]
      ring
    let T1 : Fin k → (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun r p ↦
      -(2 * √(1 - u))⁻¹ * ∑ m : Fin k, A₁ r m * (p.1 m * quinticProductPartial η t r (Y u p))
    let T2 : Fin k → (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun r p ↦
      (2 * √u)⁻¹ * ∑ m : Fin k, A₂ r m * (p.2 m * quinticProductPartial η t r (Y u p))
    have hT1_int (r : Fin k) : Integrable (T1 r) Γ :=
      (integrable_finsetSum _ fun m _ ↦ (hterm1_int r m).const_mul _).const_mul _
    have hT2_int (r : Fin k) : Integrable (T2 r) Γ :=
      (integrable_finsetSum _ fun m _ ↦ (hterm2_int r m).const_mul _).const_mul _
    have hF'_eq (p : (Fin k → ℝ) × (Fin k → ℝ)) :
        F' u p = ∑ r : Fin k, (T1 r p + T2 r p) := by
      dsimp only [F', T1, T2]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      rw [mul_add]
      congr 1
      · rw [show quinticProductPartial η t r (Y u p) * (-(∑ x, A₁ r x * p.1 x) / (2 * √(1 - u))) =
            -(2 * √(1 - u))⁻¹ * ((∑ x, A₁ r x * p.1 x) * quinticProductPartial η t r (Y u p)) by
              ring,
          Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      · rw [show quinticProductPartial η t r (Y u p) * ((∑ x, A₂ r x * p.2 x) / (2 * √u)) =
            (2 * √u)⁻¹ * ((∑ x, A₂ r x * p.2 x) * quinticProductPartial η t r (Y u p)) by ring,
          Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hF'_eq]
    rw [integral_finsetSum (f := fun r p ↦ T1 r p + T2 r p) _ fun r _ ↦
      (hT1_int r).add (hT2_int r), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_add (hT1_int r) (hT2_int r)]
    dsimp only [T1, T2]
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun m _ ↦ (hterm1_int r m).const_mul _,
      integral_finsetSum _ fun m _ ↦ (hterm2_int r m).const_mul _]
    simp_rw [integral_const_mul, hibp1, hibp2]
    have hsq1 : √(1 - u) ≠ 0 := (Real.sqrt_pos.mpr hu1).ne'
    have hsq2 : √u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    have hpart1 := congrArg Neg.neg (double_sum_mul_cancel (√(1 - u)) hsq1 A₁ S₁ r hA₁
      (fun q ↦ ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ))
    have hpart2 := double_sum_mul_cancel (√u) hsq2 A₂ S₂ r hA₂
      (fun q ↦ ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ)
    simp only [← neg_mul] at hpart1
    rw [hpart1, hpart2,
      show -(1 / 2 : ℝ) * ∑ q : Fin k, S₁ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ +
        1 / 2 * ∑ q : Fin k, S₂ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ =
        1 / 2 * ((∑ q : Fin k, S₂ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) -
          (∑ q : Fin k, S₁ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ)) by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun u ↦ (1 / 2 : ℝ) * ∑ r : Fin k, ∑ q : Fin k,
      (S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ)
    zero_lt_one hF_cont.continuousOn hF_deriv
  have hdiff_eq : F 1 - F 0 = (1 / 2 : ℝ) * ∑ r : Fin k, ∑ q : Fin k,
      (S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ := by
    simpa using hslope.symm
  have hdiff_nonneg : 0 ≤ F 1 - F 0 := by
    rw [hdiff_eq]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
    by_cases hrq : r = q
    · subst hrq
      rw [hdiag r, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.mpr (hoff r q hrq))
        (integral_nonneg fun p ↦ quinticProductPartial2_nonneg_of_ne hη t hrq (Y c p))
  linarith [hF0, hF1]

private lemma measurableSet_forall_le {ι : Type*} [Countable ι] (t : ι → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} := by
  have hset : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} =
      ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Iic (t i) := by
    ext x; simp
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (by fun_prop)

private lemma integral_quinticProduct_ge_probReal {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    {η : ℝ} (hη : 0 < η) (t : Fin k → ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i} ≤
      ∫ x, quinticProduct η (fun i ↦ t i + η) (fun i ↦ x i) ∂multivariateGaussian 0 S := by
  let A : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ i, x i ≤ t i}
  have hA : MeasurableSet A := measurableSet_forall_le t
  have hind : ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂multivariateGaussian 0 S =
      (multivariateGaussian 0 S).real A := by
    simp [integral_indicator_const _ hA]
  rw [← hind]
  refine integral_mono ?_ ?_ fun x ↦ ?_
  · exact (integrable_const (1 : ℝ)).indicator hA
  · refine (integrable_const (1 : ℝ)).mono'
      (((continuous_quinticProduct η (fun i ↦ t i + η)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
    exact quinticProduct_le_one _ _ _
  · by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, quinticProduct_def]
      have hall : ∀ r : Fin k, quinticStepScaled η (t r + η) (x r) = 1 := fun r ↦
        quinticStepScaled_of_le_sub hη (by linarith [hx r])
      simp [hall]
    · rw [Set.indicator_of_notMem hx]
      exact quinticProduct_nonneg _ _ _

private lemma integral_quinticProduct_le_probReal {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    {η : ℝ} (hη : 0 < η) (t : Fin k → ℝ) :
    ∫ x, quinticProduct η (fun i ↦ t i + η) (fun i ↦ x i) ∂multivariateGaussian 0 S ≤
      (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i + η} := by
  let B : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ i, x i ≤ t i + η}
  have hB : MeasurableSet B := measurableSet_forall_le (fun i ↦ t i + η)
  have hind : ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ∂multivariateGaussian 0 S =
      (multivariateGaussian 0 S).real B := by
    simp [integral_indicator_const _ hB]
  rw [← hind]
  refine integral_mono ?_ ?_ fun x ↦ ?_
  · refine (integrable_const (1 : ℝ)).mono'
      (((continuous_quinticProduct η (fun i ↦ t i + η)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
    exact quinticProduct_le_one _ _ _
  · exact (integrable_const (1 : ℝ)).indicator hB
  · by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact quinticProduct_le_one _ _ _
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i : Fin k, t i + η < x i := by
        simpa [B] using hx
      obtain ⟨i₀, hi₀⟩ := hex
      rw [quinticProduct_def,
        Finset.prod_eq_zero (Finset.mem_univ i₀) (quinticStepScaled_of_ge hη hi₀.le)]

/-- **Slepian's inequality for lower orthants**: if `S₁, S₂ : Matrix (Fin n) (Fin n) ℝ` are
positive semidefinite with `∀ i, S₁ i i = S₂ i i` and `∀ i j, i ≠ j → S₁ i j ≤ S₂ i j`, then for
every threshold vector `t : Fin n → ℝ`,
`(multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
  (multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i}`. -/
theorem probReal_forall_le_multivariateGaussian_le {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i : Fin n, S₁ i i = S₂ i i) (hoff : ∀ i j : Fin n, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : Fin n → ℝ) :
    (multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i} := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    {x | ∀ i, x i ≤ t i + 1 / ((m : ℝ) + 1)}
  have hB_meas (m : ℕ) : MeasurableSet (B m) :=
    measurableSet_forall_le (fun i ↦ t i + 1 / ((m : ℝ) + 1))
  have hB_anti : Antitone B := fun m₁ m₂ hm x hx i ↦ by
    have hden : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith [hx i]
  have hB_iInter : (⋂ m : ℕ, B m) = {x | ∀ i, x i ≤ t i} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, B]
    constructor
    · intro h i
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      linarith [h m i]
    · intro h m i
      have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith [h i]
  have hbound (m : ℕ) :
      (multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
        (multivariateGaussian 0 S₂).real (B m) := by
    have hη : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    calc
      (multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i}
          ≤ ∫ x, quinticProduct (1 / ((m : ℝ) + 1)) (fun i ↦ t i + 1 / ((m : ℝ) + 1))
              (fun i ↦ x i) ∂multivariateGaussian 0 S₁ :=
            integral_quinticProduct_ge_probReal S₁ hη t
      _ ≤ ∫ x, quinticProduct (1 / ((m : ℝ) + 1)) (fun i ↦ t i + 1 / ((m : ℝ) + 1))
              (fun i ↦ x i) ∂multivariateGaussian 0 S₂ :=
            integral_quinticProduct_multivariateGaussian_le_of_cov_le hS₁ hS₂ hdiag hoff hη _
      _ ≤ (multivariateGaussian 0 S₂).real (B m) :=
            integral_quinticProduct_le_probReal S₂ hη t
  have htend_enn :
      Tendsto (fun m : ℕ ↦ multivariateGaussian 0 S₂ (B m)) atTop
        (𝓝 (multivariateGaussian 0 S₂ (⋂ m : ℕ, B m))) :=
    tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top _ _⟩
  have htend_real :
      Tendsto (fun m : ℕ ↦ (multivariateGaussian 0 S₂).real (B m)) atTop
        (𝓝 ((multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i})) := by
    rw [← hB_iInter]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  exact ge_of_tendsto htend_real (Eventually.of_forall hbound)

/-- **Slepian's inequality for lower orthants on an arbitrary finite index type `ι`**. -/
theorem probReal_forall_le_multivariateGaussian_le_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i : ι, S₁ i i = S₂ i i) (hoff : ∀ i j : ι, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : ι → ℝ) :
    (multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i} := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
  have hf_meas : Measurable f := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    exact Measurable.of_eval fun k ↦ by fun_prop
  have hset (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
      (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i} =
        (multivariateGaussian 0 (S.submatrix e e)).real {y | ∀ k, y k ≤ t (e k)} := by
    have hmap : (multivariateGaussian 0 S).map f =
        multivariateGaussian 0 (S.submatrix e e) := by
      have h0 : (WithLp.toLp 2 fun _ : Fin (Fintype.card ι) ↦ (0 : ℝ)) = 0 := by ext k; simp
      simpa only [f, PiLp.zero_apply, h0] using
        map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS e
    have hpre : f ⁻¹' {y | ∀ k, y k ≤ t (e k)} = {x | ∀ i, x i ≤ t i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, f]
      exact ⟨fun h i ↦ by simpa [e.apply_symm_apply] using h (e.symm i), fun h k ↦ h (e k)⟩
    rw [← hmap, Measure.real, Measure.real,
      Measure.map_apply hf_meas (measurableSet_forall_le fun k ↦ t (e k)), hpre]
  rw [hset S₁ hS₁, hset S₂ hS₂]
  exact probReal_forall_le_multivariateGaussian_le (hS₁.submatrix e) (hS₂.submatrix e)
    (fun k ↦ hdiag (e k)) (fun k₁ k₂ hk ↦ hoff (e k₁) (e k₂) (e.injective.ne hk)) (t ∘ e)

private lemma probReal_forall_le_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ ι)} {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X μ P) (t : ι → ℝ) :
    P.real {ω | ∀ i, X ω i ≤ t i} = μ.real {x | ∀ i, x i ≤ t i} := by
  rw [← hX.map_eq, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_forall_le t)]
  rfl

/-- **`HasLaw` form of Slepian's inequality for lower orthants on `Fin n`**. -/
theorem probReal_forall_le_hasLaw_multivariateGaussian_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {X₁ : Ω₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Ω₂ → EuclideanSpace ℝ (Fin n)}
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 S₁) P₁)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 S₂) P₂)
    (hdiag : ∀ i : Fin n, S₁ i i = S₂ i i) (hoff : ∀ i j : Fin n, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : Fin n → ℝ) :
    P₁.real {ω | ∀ i, X₁ ω i ≤ t i} ≤ P₂.real {ω | ∀ i, X₂ ω i ≤ t i} := by
  rw [probReal_forall_le_of_hasLaw hX₁ t, probReal_forall_le_of_hasLaw hX₂ t]
  exact probReal_forall_le_multivariateGaussian_le hS₁ hS₂ hdiag hoff t

/-- **`HasLaw` form of Slepian's inequality for lower orthants on an arbitrary finite type `ι`**. -/
theorem probReal_forall_le_hasLaw_multivariateGaussian_le_of_fintype {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {X₁ : Ω₁ → EuclideanSpace ℝ ι} {X₂ : Ω₂ → EuclideanSpace ℝ ι}
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 S₁) P₁)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 S₂) P₂)
    (hdiag : ∀ i : ι, S₁ i i = S₂ i i) (hoff : ∀ i j : ι, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : ι → ℝ) :
    P₁.real {ω | ∀ i, X₁ ω i ≤ t i} ≤ P₂.real {ω | ∀ i, X₂ ω i ≤ t i} := by
  rw [probReal_forall_le_of_hasLaw hX₁ t, probReal_forall_le_of_hasLaw hX₂ t]
  exact probReal_forall_le_multivariateGaussian_le_of_fintype hS₁ hS₂ hdiag hoff t

end Slepian

/-! ### 2. Equicorrelated Gaussian Matrix and Mixture Representation -/

section Equicorrelated

/-- The `n × n` equicorrelated covariance matrix with `1` on the diagonal and `ε` off the
diagonal. -/
def equicorrMatrix (n : ℕ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ε

/-- Definitional formula for `ProbabilityTheory.equicorrMatrix`. -/
theorem equicorrMatrix_def (n : ℕ) (ε : ℝ) :
    equicorrMatrix n ε = Matrix.of fun i j ↦ if i = j then 1 else ε := rfl

/-- Entry evaluation of `ProbabilityTheory.equicorrMatrix`. -/
@[simp, grind =]
theorem equicorrMatrix_apply (n : ℕ) (ε : ℝ) (i j : Fin n) :
    equicorrMatrix n ε i j = if i = j then 1 else ε := rfl

/-- `equicorrMatrix n ε` is positive semidefinite whenever `0 ≤ ε ≤ 1`. -/
theorem posSemidef_equicorrMatrix {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (equicorrMatrix n ε).PosSemidef := by
  have hsym : (equicorrMatrix n ε).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [equicorrMatrix_apply, h, eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  have hquad : star x ⬝ᵥ (equicorrMatrix n ε).mulVec x =
      (1 - ε) * (∑ i : Fin n, x i ^ 2) + ε * (∑ i : Fin n, x i) ^ 2 := by
    have hdecomp : equicorrMatrix n ε =
        (1 - ε) • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
      ext i j
      by_cases h : i = j <;> simp [equicorrMatrix_apply, h]
    have hof : Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ x = fun _ ↦ ∑ j : Fin n, x j := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hof, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [star_trivial, dotProduct, sq, ← Finset.sum_mul]
  rw [hquad]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hε0 (sq_nonneg _))

/-- **Gaussian mixture formula for equicorrelated lower orthants**: for `0 ≤ ε < 1` and `u : ℝ`,
`(multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} =
  ∫ g, (cdf (gaussianReal 0 1) ((u - √ε * g) / √(1 - ε))) ^ n ∂gaussianReal 0 1`. -/
theorem probReal_forall_le_equicorrMatrix_eq (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u : ℝ) :
    (multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} =
      ∫ g, (cdf (gaussianReal 0 1) ((u - Real.sqrt ε * g) / Real.sqrt (1 - ε))) ^ n
        ∂gaussianReal 0 1 := by
  let L : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (Real.sqrt ε) (fun k ↦ if i = k then Real.sqrt (1 - ε) else 0) j
  have hLLt :
      L * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * L.transpose = equicorrMatrix n ε := by
    rw [Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [L, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      equicorrMatrix_apply]
    have hsq1 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
    have hsq2 : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε :=
      Real.mul_self_sqrt (sub_nonneg.mpr hε1.le)
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp [hsq1, hsq2]
      · intro k _ hki
        rw [ite_eq_right hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij, Finset.sum_eq_zero, add_zero, hsq1]
      intro k _
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_right (Ne.symm hij), mul_zero]
      · rw [ite_eq_right hik, zero_mul]
  let ν₀ : Measure ℝ := gaussianReal 0 1
  let νₙ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let ν : Measure (ℝ × (Fin n → ℝ)) := ν₀.prod νₙ
  let ψ : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦
    WithLp.toLp 2 fun i ↦ Real.sqrt ε * p.1 + Real.sqrt (1 - ε) * p.2 i
  have hψ_meas : Measurable ψ := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_const.mul measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hlaw : ν.map ψ = multivariateGaussian 0 (equicorrMatrix n ε) := by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + 1)))
      Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero, hLLt] at haff
    rw [← haff, multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
    have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
        ν.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm := by
      have hsym := hmp.symm.map_eq
      simpa [ν, ν₀, νₙ] using hsym.symm
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    ext i
    simp only [Function.comp_apply, ψ]
    have hLapply : (L.toEuclideanLin
        (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))).ofLp
        i = (L.mulVec ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p)) i := by
      have h := Matrix.ofLp_toLpLin (p := 2) (q := 2) L
        (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))
      exact congrFun h i
    rw [hLapply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ]
    have h0 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) 0 = p.1 := by
      simp [MeasurableEquiv.piFinSuccAbove]
    have hs (k : Fin n) :
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) k.succ = p.2 k := by
      simp [MeasurableEquiv.piFinSuccAbove]
    rw [h0]
    simp_rw [hs]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [ite_eq_right hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let S : Set (ℝ × (Fin n → ℝ)) := ψ ⁻¹' {x | ∀ i, x i ≤ u}
  have hS_meas : MeasurableSet S := (measurableSet_forall_le (fun _ ↦ u)).preimage hψ_meas
  have hprob_eq : (multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} =
      ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂ν := by
    rw [← hlaw, Measure.real, Measure.map_apply hψ_meas (measurableSet_forall_le (fun _ ↦ u)),
      ← Measure.real, integral_indicator_const _ hS_meas]
    simp [S]
  rw [hprob_eq, integral_prod _ ((integrable_const (1 : ℝ)).indicator hS_meas)]
  refine integral_congr_ae (ae_of_all _ fun g₀ ↦ ?_)
  dsimp only
  have hpos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (sub_pos.mpr hε1)
  let c : ℝ := (u - Real.sqrt ε * g₀) / Real.sqrt (1 - ε)
  have hslice : (fun g : Fin n → ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (g₀, g)) =
      (Set.univ.pi fun _ : Fin n ↦ Iic c).indicator (fun _ ↦ (1 : ℝ)) := by
    funext g
    have hiff : (g₀, g) ∈ S ↔ g ∈ Set.univ.pi (fun _ : Fin n ↦ Iic c) := by
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, ψ, Set.mem_univ_pi, Set.mem_Iic, c]
      refine forall_congr' fun i ↦ ?_
      rw [le_div_iff₀ hpos]
      constructor <;> intro h <;> linarith
    by_cases hg : (g₀, g) ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hiff.mp hg)]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hiff.mpr hg)]
  rw [hslice]
  have hpi_meas : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Iic c) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [integral_indicator_const _ hpi_meas, smul_eq_mul, mul_one, Measure.real,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← Measure.real, ← cdf_eq_real]

end Equicorrelated

/-! ### 3. Harper's Normal Comparison Result -/

section HarperNormalComparison

private lemma one_sub_pow_le_exp_neg_mul {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    (1 - a) ^ n ≤ Real.exp (-(n : ℝ) * a) := by
  have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  calc
    (1 - a) ^ n ≤ (Real.exp (-a)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr ha1) h1 n
    _ = Real.exp (-(n : ℝ) * a) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

private lemma harper_cutoff_tail_lower {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100) :
    (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt (Real.log n) ≤
      gaussianQ ((Real.sqrt ((2 - δ) * Real.log n) +
        (δ / (5 * Real.sqrt ε)) * Real.sqrt ε * Real.sqrt (Real.log n)) / Real.sqrt (1 - ε)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hε_lt_one : ε < 1 := by linarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  have hsqε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  set L : ℝ := Real.log n
  set A : ℝ := (Real.sqrt (2 - δ) + δ / 5) / Real.sqrt (1 - ε)
  set x : ℝ := A * Real.sqrt L
  have hx_eq :
      (Real.sqrt ((2 - δ) * L) +
        (δ / (5 * Real.sqrt ε)) * Real.sqrt ε * Real.sqrt L) / Real.sqrt (1 - ε) = x := by
    have hsqrt_mul : Real.sqrt ((2 - δ) * L) = Real.sqrt (2 - δ) * Real.sqrt L :=
      Real.sqrt_mul (by linarith) L
    have hcancel : (δ / (5 * Real.sqrt ε)) * Real.sqrt ε = δ / 5 := by
      field_simp [hsqε_ne]
    rw [hsqrt_mul, hcancel]
    dsimp only [x, A]
    ring
  rw [hx_eq]
  have hA_lo : (1 : ℝ) ≤ A := by
    dsimp only [A]
    rw [one_le_div (Real.sqrt_pos.mpr h1mε_pos)]
    have h1 : Real.sqrt (1 - ε) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ Real.sqrt (2 - δ) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]
      linarith
    linarith
  have hA_hi : A ≤ 3 / 2 := by
    dsimp only [A]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1mε_pos)]
    have h2mδ : Real.sqrt (2 - δ) ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have h1mε : (99 / 100 : ℝ) ≤ Real.sqrt (1 - ε) := by
      rw [Real.le_sqrt (by norm_num) h1mε_pos.le]
      linarith
    linarith
  have hA_sq : A ^ 2 ≤ 2 - δ / 10 := by
    have hnum_sq : (Real.sqrt (2 - δ) + δ / 5) ^ 2 ≤ 2 - 2 / 5 * δ := by
      have hsq : Real.sqrt (2 - δ) ^ 2 = 2 - δ := Real.sq_sqrt (by linarith)
      have hrt : Real.sqrt (2 - δ) ≤ 142 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      nlinarith [hδ, hε, hεδ]
    dsimp only [A]
    rw [div_pow, Real.sq_sqrt h1mε_pos.le, div_le_iff₀ h1mε_pos]
    nlinarith [hδ, hε, hεδ]
  have hlog2 : (69 / 100 : ℝ) < L := by
    have h2 := Real.log_two_gt_d9
    have hle : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn2
    linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hlog_pos
  have hmills : 2 / (9 * Real.sqrt L) ≤ millsRatio x := by
    have hgordon : x / (x ^ 2 + 1) < millsRatio x := div_add_one_lt_millsRatio x
    have hstep : 2 / (9 * Real.sqrt L) ≤ x / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : x ^ 2 = A ^ 2 * L := by
        dsimp only [x]
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      have hpoly : 2 * A ^ 2 + 2 / L ≤ 9 * A := by
        have hinv : 2 / L < 3 := by
          rw [div_lt_iff₀ hlog_pos]
          linarith
        nlinarith [hA_lo, hA_hi]
      have hmul : 2 * (A ^ 2 * L + 1) ≤ 9 * A * L := by
        have h := mul_le_mul_of_nonneg_right hpoly hlog_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne'] at h
        linarith
      have hlhs : x * (9 * Real.sqrt L) = 9 * A * L := by
        dsimp only [x]
        rw [show A * Real.sqrt L * (9 * Real.sqrt L) = 9 * A * (Real.sqrt L * Real.sqrt L) by ring,
          Real.mul_self_sqrt hlog_pos.le]
      linarith
    exact hstep.trans hgordon.le
  have hpdf_lb : (3 / 8 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) ≤ gaussianPDFReal 0 1 x := by
    have hinv_pi : (3 / 8 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
        Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    have hexp_ge : (n : ℝ) ^ (δ / 20 - 1) ≤ Real.exp (-(x ^ 2 / 2)) := by
      have hn_pos : (0 : ℝ) < n := by linarith
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hsq : x ^ 2 = A ^ 2 * L := by
        dsimp only [x]
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      rw [hsq]
      nlinarith [hA_sq, hlog_pos]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_mul hinv_pi hexp_ge (Real.rpow_nonneg (by linarith) _) (by positivity)
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  have hprod : (2 / (9 * Real.sqrt L)) * ((3 / 8 : ℝ) * (n : ℝ) ^ (δ / 20 - 1)) ≤
      millsRatio x * gaussianPDFReal 0 1 x :=
    mul_le_mul hmills hpdf_lb (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (millsRatio_nonneg x)
  have hsimp : (2 / (9 * Real.sqrt L)) * ((3 / 8 : ℝ) * (n : ℝ) ^ (δ / 20 - 1)) =
      (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt L := by
    ring
  linarith

/-- **Harper's Normal Comparison Result (measure form)**: let `2 ≤ n`, `0 < ε`, `100 * ε ≤ δ`,
`δ ≤ 1 / 100`, and let `S : Matrix (Fin n) (Fin n) ℝ` be positive semidefinite with unit diagonal
`S i i = 1` and off-diagonal entries `S i j ≤ ε` (`i ≠ j`). Then
`(multivariateGaussian 0 S).real {x | ∀ i, x i ≤ √((2 - δ) * log n)} ≤
  exp (-(1 / 12) * n ^ (δ / 20) / √(log n)) + n ^ (-(δ ^ 2 / (50 * ε)))`. -/
theorem harper_normal_comparison_multivariateGaussian {n : ℕ} (hn : 2 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin n, S i i = 1) (hoff : ∀ i j : Fin n, i ≠ j → S i j ≤ ε) :
    (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ Real.sqrt ((2 - δ) * Real.log n)} ≤
      Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) +
        (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hε_lt_one : ε < 1 := by linarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  let u : ℝ := Real.sqrt ((2 - δ) * Real.log n)
  let c : ℝ := (δ / (5 * Real.sqrt ε)) * Real.sqrt (Real.log n)
  have hδ_pos : 0 < δ := by linarith
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  -- Step 1: Slepian comparison against the equicorrelated covariance matrix `equicorrMatrix n ε`.
  have hslepian :
      (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ u} ≤
        (multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} := by
    refine probReal_forall_le_multivariateGaussian_le hS
      (posSemidef_equicorrMatrix hε.le hε_lt_one.le) ?_ ?_ (fun _ ↦ u)
    · intro i
      simp [hdiag i]
    · intro i j hij
      simp [hij, hoff i j hij]
  -- Step 2: Equicorrelated mixture formula and split at `g ≥ -c` vs `g < -c`.
  rw [probReal_forall_le_equicorrMatrix_eq n hε.le hε_lt_one u] at hslepian
  let f : ℝ → ℝ := fun g ↦ (cdf (gaussianReal 0 1) ((u - Real.sqrt ε * g) / Real.sqrt (1 - ε))) ^ n
  let a : ℝ := gaussianQ ((u + Real.sqrt ε * c) / Real.sqrt (1 - ε))
  have hf_bound (g : ℝ) :
      f g ≤ Real.exp (-(n : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g := by
    by_cases hg : g < -c
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hg)]
      have hf1 : f g ≤ 1 := by
        dsimp only [f]
        exact pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
      linarith [Real.exp_pos (-(n : ℝ) * a)]
    · push Not at hg
      rw [Set.indicator_of_notMem (by simp [not_lt.mpr hg]), add_zero]
      have harg : (u - Real.sqrt ε * g) / Real.sqrt (1 - ε) ≤
          (u + Real.sqrt ε * c) / Real.sqrt (1 - ε) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        nlinarith [Real.sqrt_nonneg ε]
      have hcdf : cdf (gaussianReal 0 1) ((u - Real.sqrt ε * g) / Real.sqrt (1 - ε)) ≤ 1 - a := by
        have hmono := monotone_cdf (gaussianReal 0 1) harg
        have hq : a = 1 - cdf (gaussianReal 0 1) ((u + Real.sqrt ε * c) / Real.sqrt (1 - ε)) :=
          gaussianQ_eq_one_sub_cdf _
        linarith
      calc
        f g ≤ (1 - a) ^ n := pow_le_pow_left₀ (cdf_nonneg _ _) hcdf n
        _ ≤ Real.exp (-(n : ℝ) * a) :=
          one_sub_pow_le_exp_neg_mul (gaussianQ_lt_one _).le n
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun g ↦ ?_)
    · have hmeas : Measurable f :=
        (((monotone_cdf (gaussianReal 0 1)).measurable.comp
          ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _)).pow_const n)
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cdf_nonneg _ _) _)]
      exact pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
  have hrhs_int : Integrable
      (fun g ↦ Real.exp (-(n : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g)
      (gaussianReal 0 1) :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hint_le :
      ∫ g, f g ∂gaussianReal 0 1 ≤
        Real.exp (-(n : ℝ) * a) + (gaussianReal 0 1).real (Set.Iio (-c)) := by
    calc
      ∫ g, f g ∂gaussianReal 0 1
          ≤ ∫ g, (Real.exp (-(n : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g)
              ∂gaussianReal 0 1 := integral_mono hf_int hrhs_int hf_bound
      _ = (∫ _, Real.exp (-(n : ℝ) * a) ∂gaussianReal 0 1) +
            ∫ g, (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g ∂gaussianReal 0 1 :=
          integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
      _ = Real.exp (-(n : ℝ) * a) + (gaussianReal 0 1).real (Set.Iio (-c)) := by
          simp [integral_indicator_const _ measurableSet_Iio]
  -- Step 3: Bound the first term via `harper_cutoff_tail_lower`.
  have hterm1 :
      Real.exp (-(n : ℝ) * a) ≤
        Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) := by
    refine Real.exp_le_exp.mpr ?_
    have ha_lb : (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt (Real.log n) ≤ a := by
      have h := harper_cutoff_tail_lower hn hε hεδ hδ
      simpa [a, u, c, mul_assoc, mul_comm, mul_left_comm] using h
    have hmul := mul_le_mul_of_nonneg_left ha_lb hn_pos.le
    have hpow : (n : ℝ) * (n : ℝ) ^ (δ / 20 - 1) = (n : ℝ) ^ (δ / 20) := by
      calc
        (n : ℝ) * (n : ℝ) ^ (δ / 20 - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (δ / 20 - 1)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (δ / 20) := by ring_nf
    have hrew : (n : ℝ) * ((1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt (Real.log n)) =
        (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n) := by
      rw [mul_div_assoc', ← mul_assoc, mul_comm (n : ℝ) (1 / 12 : ℝ), mul_assoc, hpow]
    have hneg : -(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n) =
        -((1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) := by ring
    linarith
  -- Step 4: Bound the second term via Chernoff's Gaussian tail bound.
  have hterm2 :
      (gaussianReal 0 1).real (Set.Iio (-c)) ≤ (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
    have hle_iic :
        (gaussianReal 0 1).real (Set.Iio (-c)) ≤ (gaussianReal 0 1).real (Set.Iic (-c)) :=
      measureReal_mono Set.Iio_subset_Iic_self
    have hiic_eq : (gaussianReal 0 1).real (Set.Iic (-c)) = gaussianQ c := by
      rw [← cdf_eq_real, ← gaussianQ_eq_cdf_neg]
    have hchern : gaussianQ c ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) :=
      gaussianQ_le_half_mul_exp_neg_sq_div_two hc_nonneg
    have hcsq : -c ^ 2 / 2 = -(δ ^ 2 / (50 * ε)) * Real.log n := by
      dsimp only [c]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hlog_pos.le]
      field_simp [hε.ne']
      ring
    have hexp_eq : Real.exp (-c ^ 2 / 2) = (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
      rw [hcsq, Real.rpow_def_of_pos hn_pos, mul_comm]
    have hexp_pos : 0 < Real.exp (-c ^ 2 / 2) := Real.exp_pos _
    linarith
  exact hslepian.trans (hint_le.trans (add_le_add hterm1 hterm2))

/-- **Harper's Normal Comparison Result (`HasLaw` form on `Fin n`)**:
if `2 ≤ n`, `0 < ε`, `100 * ε ≤ δ`, `δ ≤ 1 / 100`, `S` is PSD with unit diagonal and
off-diagonal entries `≤ ε`, and `HasLaw X (multivariateGaussian 0 S) P`, then
`P.real {ω | ∀ i, X ω i ≤ √((2 - δ) * log n)} ≤
  exp (-(1 / 12) * n ^ (δ / 20) / √(log n)) + n ^ (-(δ ^ 2 / (50 * ε)))`. -/
theorem harper_normal_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin n, S i i = 1) (hoff : ∀ i j : Fin n, i ≠ j → S i j ≤ ε)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P.real {ω | ∀ i : Fin n, X ω i ≤ Real.sqrt ((2 - δ) * Real.log n)} ≤
      Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) +
        (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
  rw [probReal_forall_le_of_hasLaw hX (fun _ ↦ Real.sqrt ((2 - δ) * Real.log n))]
  exact harper_normal_comparison_multivariateGaussian hn hε hεδ hδ hS hdiag hoff

/-- **Harper's Normal Comparison Result (`HasLaw` form on an arbitrary finite index type `ι`)**. -/
theorem harper_normal_comparison_of_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} (hcard : 2 ≤ Fintype.card ι)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : ι, S i i = 1) (hoff : ∀ i j : ι, i ≠ j → S i j ≤ ε)
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P.real {ω | ∀ i : ι, X ω i ≤ Real.sqrt ((2 - δ) * Real.log (Fintype.card ι))} ≤
      Real.exp (-(1 / 12 : ℝ) * (Fintype.card ι : ℝ) ^ (δ / 20) /
          Real.sqrt (Real.log (Fintype.card ι))) +
        (Fintype.card ι : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
  have hf_meas : Measurable f := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    exact Measurable.of_eval fun k ↦ by fun_prop
  have hY : HasLaw (f ∘ X) (multivariateGaussian 0 (S.submatrix e e)) P := by
    refine ⟨hf_meas.aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hcomp : P.map (f ∘ X) = (P.map X).map f :=
      (AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX.aemeasurable).symm
    have h0 : (WithLp.toLp 2 fun _ : Fin (Fintype.card ι) ↦ (0 : ℝ)) = 0 := by ext k; simp
    rw [hcomp, hX.map_eq]
    simpa only [f, PiLp.zero_apply, h0] using
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS e
  have hset : {ω | ∀ i : ι, X ω i ≤ Real.sqrt ((2 - δ) * Real.log (Fintype.card ι))} =
      {ω | ∀ k : Fin (Fintype.card ι), (f ∘ X) ω k ≤
        Real.sqrt ((2 - δ) * Real.log (Fintype.card ι))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply, f, WithLp.ofLp_toLp]
    exact ⟨fun h k ↦ h (e k), fun h i ↦ by simpa [e.apply_symm_apply] using h (e.symm i)⟩
  rw [hset]
  exact harper_normal_comparison hcard hε hεδ hδ (hS.submatrix e)
    (fun k ↦ hdiag (e k)) (fun k₁ k₂ hk ↦ hoff (e k₁) (e k₂) (e.injective.ne hk)) hY

/-- Concrete non-vacuity witness on `Fin 2` (`ε = 1 / 20000`, `δ = 1 / 100`, equicorrelated
covariance `equicorrMatrix 2 (1 / 20000)`), verifying that all hypotheses of
`harper_normal_comparison` are jointly inhabited on a genuine correlated bivariate Gaussian. -/
theorem harper_normal_comparison_fin_two_witness :
    (multivariateGaussian 0 (equicorrMatrix 2 (1 / 20000))).real
        {x | ∀ i : Fin 2, x i ≤ Real.sqrt ((2 - (1 / 100 : ℝ)) * Real.log 2)} ≤
      Real.exp (-(1 / 12 : ℝ) * (2 : ℝ) ^ ((1 / 100 : ℝ) / 20) / Real.sqrt (Real.log 2)) +
        (2 : ℝ) ^ (-((1 / 100 : ℝ) ^ 2 / (50 * (1 / 20000)))) := by
  have hX : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (equicorrMatrix 2 (1 / 20000)))
      (multivariateGaussian 0 (equicorrMatrix 2 (1 / 20000))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa using harper_normal_comparison (n := 2) (by decide)
    (ε := 1 / 20000) (δ := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
    (posSemidef_equicorrMatrix (by norm_num) (by norm_num))
    (fun i ↦ by simp) (fun i j hij ↦ by simp [hij]) hX

end HarperNormalComparison

end ProbabilityTheory

end
