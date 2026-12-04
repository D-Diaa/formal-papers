module

public import PaperLib.Probability.Concentration.LindebergComparison.Quintic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Gaussian Covariance Interpolation

This module proves quantitative covariance interpolation between centered multivariate Gaussian
laws on `Fin k → ℝ` under the smooth product bump `ProbabilityTheory.quinticProduct`, using
differentiation under the expectation along the square-root coupling
`Y(u) = √(1 - u) * Σ₁^{1/2} G₁ + √u * Σ₂^{1/2} G₂` and one-dimensional Gaussian integration by
parts.

## Main declarations

- `ProbabilityTheory.abs_integral_quinticProduct_multivariateGaussian_sub_le`: compares two
  centered multivariate Gaussian vectors on `Fin k → ℝ` with positive semidefinite covariances
  `S₁, S₂` satisfying `|S₁ r q - S₂ r q| ≤ δ` under `quinticProduct η t` by
  `3 * (k : ℝ) ^ 2 * η⁻¹ ^ 2 * δ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section GaussianInterpolation

/-- One-coordinate Gaussian integration by parts for `quinticProductPartial` applied to an affine
map of a standard Gaussian product `Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)`. -/
private lemma integral_coord_mul_quinticProductPartial_pi_gaussianReal {k : ℕ} {η : ℝ}
    (hη : 0 < η) (t : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ)
    (r m : Fin k) :
    ∫ g : Fin k → ℝ, g m * quinticProductPartial η t r (fun a ↦ c a + (A.mulVec g) a)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) =
      ∑ q : Fin k, A q m *
        ∫ g : Fin k → ℝ, quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec g) a)
          ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
  let γ := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
  have hcoord_int (i : Fin k) : Integrable (fun g : Fin k → ℝ ↦ |g i|) γ := by
    have hmp : MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i
    exact hmp.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  have hmulVec_cont (a : Fin k) : Continuous (fun g : Fin k → ℝ ↦ (A.mulVec g) a) := by
    have hrew : (fun g : Fin k → ℝ ↦ (A.mulVec g) a) = fun g ↦ ∑ j : Fin k, A a j * g j :=
      funext fun g ↦ rfl
    rw [hrew]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hlin_cont : Continuous (fun g : Fin k → ℝ ↦ fun a ↦ c a + (A.mulVec g) a) :=
    continuous_pi fun a ↦ continuous_const.add (hmulVec_cont a)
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
    have hψ_deriv (y : ℝ) : HasDerivAt ψ (ψ' y) y := by
      have hcurve (a : Fin k) :
          HasDerivAt (fun u : ℝ ↦ c a + (A.mulVec (Function.update g m u)) a) (A a m) y := by
        have hrew : (fun u : ℝ ↦ c a + (A.mulVec (Function.update g m u)) a) =
            fun u ↦ (c a + ∑ j ∈ Finset.univ.erase m, A a j * g j) + A a m * u := by
          funext u
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase m, A a j * Function.update g m u j =
              ∑ j ∈ Finset.univ.erase m, A a j * g j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest]; ring
        rw [hrew]
        simpa using ((hasDerivAt_id y).const_mul (A a m)).const_add
          (c a + ∑ j ∈ Finset.univ.erase m, A a j * g j)
      refine (hasDerivAt_quinticProductPartial_comp η t r
        (γ := fun u a ↦ c a + (A.mulVec (Function.update g m u)) a)
        (γ' := fun _ a ↦ A a m) hcurve).congr_deriv ?_
      dsimp only [ψ']
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    have hψ_diff : Differentiable ℝ ψ := fun y ↦ (hψ_deriv y).differentiableAt
    have hψ_deriv_eq : deriv ψ = ψ' := funext fun y ↦ (hψ_deriv y).deriv
    have hyψ_int : Integrable (fun y ↦ y * ψ y) (gaussianReal 0 1) := by
      refine ((integrable_abs_gaussianReal 0 1).const_mul (2 * η⁻¹)).mono'
        (continuous_id.mul hψ_diff.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
      exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial_le hη t r _) (abs_nonneg _)
    have hψ'_cont : Continuous ψ' := by
      dsimp only [ψ']
      refine continuous_finsetSum _ fun q _ ↦ continuous_const.mul ?_
      refine (continuous_quinticProductPartial2 η t r q).comp (continuous_pi fun a ↦ ?_)
      have hupd_cont : Continuous (fun y : ℝ ↦ (A.mulVec (Function.update g m y)) a) := by
        have hrew : (fun y : ℝ ↦ (A.mulVec (Function.update g m y)) a) =
            fun y ↦ ∑ j : Fin k, A a j * Function.update g m y j := funext fun y ↦ rfl
        rw [hrew]
        refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
        by_cases hj : j = m
        · subst hj
          have hupd : (fun y : ℝ ↦ Function.update g j y j) = id := funext fun y ↦ by simp
          rw [hupd]; exact continuous_id
        · simpa [Function.update_of_ne hj] using continuous_const
      exact continuous_const.add hupd_cont
    have hψ'_int : Integrable (deriv ψ) (gaussianReal 0 1) := by
      rw [hψ_deriv_eq]
      refine (integrable_const (∑ q : Fin k, |A q m| * (6 * η⁻¹ ^ 2))).mono'
        hψ'_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_quinticProductPartial2_le hη t r q _) (abs_nonneg _)
    have hibp := integral_mul_eq_integral_deriv_gaussianReal ψ hψ_diff hyψ_int hψ'_int
    simpa only [Function.update_self, hψ_deriv_eq] using hibp
  simp_rw [hinner]
  have hsum_int : Integrable (fun g : Fin k → ℝ ↦
      ∑ q : Fin k, A q m * quinticProductPartial2 η t r q (fun a ↦ c a + (A.mulVec g) a)) γ :=
    integrable_finsetSum _ fun q _ ↦ (hpart2_int q).const_mul _
  rw [TauCeti.integral_integral_update_pi (fun _ : Fin k ↦ gaussianReal 0 1) m hsum_int,
    integral_finsetSum _ fun q _ ↦ (hpart2_int q).const_mul _]
  exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _

/-- Representation of `∫ ω, quinticProduct η t (fun r ↦ Z ω r) ∂P` as an integral over standard
Gaussian coordinates `Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)` via `CFC.sqrt S`. -/
private lemma integral_quinticProduct_of_hasLaw_multivariateGaussian {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {k : ℕ} (η : ℝ) (t : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} {Z₀ : Ω₀ → EuclideanSpace ℝ (Fin k)}
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P₀) :
    ∫ ω, quinticProduct η t (fun r ↦ Z₀ ω r) ∂P₀ =
      ∫ g, quinticProduct η t ((CFC.sqrt S).mulVec g)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
  have hΦ_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
      quinticProduct η t (fun r ↦ z r)) :=
    ((continuous_quinticProduct η t).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).measurable
  change ∫ ω, ((fun z : EuclideanSpace ℝ (Fin k) ↦ quinticProduct η t (fun r ↦ z r)) ∘ Z₀) ω ∂P₀ = _
  rw [hZ₀.integral_comp hΦ_meas.aestronglyMeasurable,
    multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g ↦ congrArg (quinticProduct η t) (funext fun r ↦ ?_))
  exact Matrix.toEuclideanCLM_apply_apply (CFC.sqrt S) (WithLp.toLp 2 g) r

/-- **Multivariate Gaussian covariance interpolation**: let `S₁, S₂ : Matrix (Fin k) (Fin k) ℝ`
be positive semidefinite matrices with `|S₁ r q - S₂ r q| ≤ δ` for all `r, q : Fin k` (`0 ≤ δ`),
and let `Z₁, Z₂` be centered multivariate Gaussian vectors with covariances `S₁, S₂`. Then for
every `η > 0` and `t : Fin k → ℝ`,
`|E[Φ_{η, t}(Z₁)] - E[Φ_{η, t}(Z₂)]| ≤ 3 * (k : ℝ) ^ 2 * η⁻¹ ^ 2 * δ`. -/
theorem abs_integral_quinticProduct_multivariateGaussian_sub_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {k : ℕ}
    {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {Z₁ : Ω₁ → EuclideanSpace ℝ (Fin k)} {Z₂ : Ω₂ → EuclideanSpace ℝ (Fin k)}
    (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 S₁) P₁)
    (hZ₂ : HasLaw Z₂ (multivariateGaussian 0 S₂) P₂)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hdiff : ∀ r q : Fin k, |S₁ r q - S₂ r q| ≤ δ)
    (t : Fin k → ℝ) :
    |(∫ ω, quinticProduct η t (fun r ↦ Z₁ ω r) ∂P₁) -
        (∫ ω, quinticProduct η t (fun r ↦ Z₂ ω r) ∂P₂)| ≤
      3 * (k : ℝ) ^ 2 * η⁻¹ ^ 2 * δ := by
  let A₁ : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S₁
  let A₂ : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S₂
  have hA₁ : A₁ * A₁.transpose = S₁ := hS₁.sqrt_mul_transpose_sqrt
  have hA₂ : A₂ * A₂.transpose = S₂ := hS₂.sqrt_mul_transpose_sqrt
  let γ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
  let Γ : Measure ((Fin k → ℝ) × (Fin k → ℝ)) := γ.prod γ
  let Y : ℝ → (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ :=
    fun u p a ↦ √(1 - u) * (A₁.mulVec p.1) a + √u * (A₂.mulVec p.2) a
  let F : ℝ → ℝ := fun u ↦ ∫ p, quinticProduct η t (Y u p) ∂Γ
  have hmulVec_cont (M : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) :
      Continuous (fun g : Fin k → ℝ ↦ (M.mulVec g) a) := by
    have hrew : (fun g : Fin k → ℝ ↦ (M.mulVec g) a) = fun g ↦ ∑ j : Fin k, M a j * g j :=
      funext fun g ↦ rfl
    rw [hrew]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hF0 : F 0 = ∫ ω, quinticProduct η t (fun r ↦ Z₁ ω r) ∂P₁ := by
    rw [integral_quinticProduct_of_hasLaw_multivariateGaussian η t hZ₁]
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
          ((continuous_pi (hmulVec_cont (CFC.sqrt S₁))).comp continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _)
    rw [integral_prod _ hint]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hF1 : F 1 = ∫ ω, quinticProduct η t (fun r ↦ Z₂ ω r) ∂P₂ := by
    rw [integral_quinticProduct_of_hasLaw_multivariateGaussian η t hZ₂]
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
          ((continuous_pi (hmulVec_cont (CFC.sqrt S₂))).comp continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _)
    rw [integral_prod_symm _ hint]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hY_cont : Continuous (Function.uncurry Y) := by
    refine continuous_pi fun a ↦ ?_
    have h1 : Continuous (fun q : ℝ × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
        √(1 - q.1) * (A₁.mulVec q.2.1) a) :=
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).mul
        ((hmulVec_cont A₁ a).comp (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun q : ℝ × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
        √q.1 * (A₂.mulVec q.2.2) a) :=
      (Real.continuous_sqrt.comp continuous_fst).mul
        ((hmulVec_cont A₂ a).comp (continuous_snd.comp continuous_snd))
    exact h1.add h2
  have hF_cont : Continuous F := by
    refine continuous_of_dominated
      (bound := fun _ : (Fin k → ℝ) × (Fin k → ℝ) ↦ (1 : ℝ))
      (fun u ↦ ((continuous_quinticProduct η t).comp
        (hY_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
        exact quinticProduct_le_one _ _ _)
      (integrable_const 1)
      (ae_of_all _ fun p ↦ (continuous_quinticProduct η t).comp
        (hY_cont.comp (continuous_id.prodMk continuous_const)))
  have hcoord1_int (m : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |p.1 m|) Γ := by
    have hmp : MeasurePreserving (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.1 m) Γ (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) m).comp measurePreserving_fst
    exact hmp.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  have hcoord2_int (m : Fin k) : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |p.2 m|) Γ := by
    have hmp : MeasurePreserving (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.2 m) Γ (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) m).comp measurePreserving_snd
    exact hmp.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  have hmulVec1_int (r : Fin k) :
      Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |(A₁.mulVec p.1) r|) Γ := by
    refine (integrable_finsetSum Finset.univ fun m _ ↦ (hcoord1_int m).const_mul |A₁ r m|).mono'
      (continuous_abs.comp ((hmulVec_cont A₁ r).comp continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |∑ m : Fin k, A₁ r m * p.1 m| ≤ ∑ m : Fin k, |A₁ r m| * |p.1 m|
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
  have hmulVec2_int (r : Fin k) :
      Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ |(A₂.mulVec p.2) r|) Γ := by
    refine (integrable_finsetSum Finset.univ fun m _ ↦ (hcoord2_int m).const_mul |A₂ r m|).mono'
      (continuous_abs.comp ((hmulVec_cont A₂ r).comp continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |∑ m : Fin k, A₂ r m * p.2 m| ≤ ∑ m : Fin k, |A₂ r m| * |p.2 m|
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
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
        have hd1 : HasDerivAt (fun v : ℝ ↦ √(1 - v)) (-1 / (2 * √(1 - x))) x := by
          have hsub : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) x := (hasDerivAt_id x).const_sub 1
          exact ((Real.hasDerivAt_sqrt hx1.ne').comp x hsub).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun v : ℝ ↦ √v) (1 / (2 * √x)) x :=
          Real.hasDerivAt_sqrt hx0.ne'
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
      have hsq0 : 0 < √ε := Real.sqrt_pos.mpr hε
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
      refine ((continuous_quinticProductPartial η t r).comp
        (hY_cont.comp (continuous_const.prodMk continuous_id))).mul ?_
      exact ((continuous_neg.comp ((hmulVec_cont A₁ r).comp continuous_fst)).div_const _).add
        (((hmulVec_cont A₂ r).comp continuous_snd).div_const _)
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
          integral_coord_mul_quinticProductPartial_pi_gaussianReal hη t (√(1 - u) • A₁)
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
          integral_coord_mul_quinticProductPartial_pi_gaussianReal hη t (√u • A₂)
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
    have hA1_sum (q : Fin k) : ∑ m : Fin k, A₁ r m * A₁ q m = S₁ r q := by
      have h := congrFun (congrFun hA₁ r) q
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    have hA2_sum (q : Fin k) : ∑ m : Fin k, A₂ r m * A₂ q m = S₂ r q := by
      have h := congrFun (congrFun hA₂ r) q
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    have hpart1 :
        -(2 * √(1 - u))⁻¹ * ∑ m : Fin k, A₁ r m * (√(1 - u) *
            ∑ q : Fin k, A₁ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) =
          -(1 / 2 : ℝ) * ∑ q : Fin k, S₁ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ := by
      have hpull : ∑ m : Fin k, A₁ r m * (√(1 - u) *
          ∑ q : Fin k, A₁ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) =
          √(1 - u) * ∑ q : Fin k, (∑ m : Fin k, A₁ r m * A₁ q m) *
            ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ := by
        rw [Finset.mul_sum]
        calc ∑ m : Fin k, A₁ r m * (√(1 - u) *
                ∑ q : Fin k, A₁ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ)
            = ∑ m : Fin k, ∑ q : Fin k, √(1 - u) * (A₁ r m * A₁ q m *
                ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun q _ ↦ by ring
          _ = ∑ q : Fin k, ∑ m : Fin k, √(1 - u) * (A₁ r m * A₁ q m *
                ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) := Finset.sum_comm
          _ = ∑ q : Fin k, √(1 - u) * ((∑ m : Fin k, A₁ r m * A₁ q m) *
                ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) :=
              Finset.sum_congr rfl fun q _ ↦ by
                rw [← Finset.mul_sum, Finset.sum_mul]
      rw [hpull]
      simp_rw [hA1_sum]
      field_simp [hsq1]
    have hpart2 :
        (2 * √u)⁻¹ * ∑ m : Fin k, A₂ r m * (√u *
            ∑ q : Fin k, A₂ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) =
          (1 / 2 : ℝ) * ∑ q : Fin k, S₂ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ := by
      have hpull : ∑ m : Fin k, A₂ r m * (√u *
          ∑ q : Fin k, A₂ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) =
          √u * ∑ q : Fin k, (∑ m : Fin k, A₂ r m * A₂ q m) *
            ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ := by
        rw [Finset.mul_sum]
        calc ∑ m : Fin k, A₂ r m * (√u *
                ∑ q : Fin k, A₂ q m * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ)
            = ∑ m : Fin k, ∑ q : Fin k, √u * (A₂ r m * A₂ q m *
                ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun q _ ↦ by ring
          _ = ∑ q : Fin k, ∑ m : Fin k, √u * (A₂ r m * A₂ q m *
                ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) := Finset.sum_comm
          _ = ∑ q : Fin k, √u * ((∑ m : Fin k, A₂ r m * A₂ q m) *
                ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ) :=
              Finset.sum_congr rfl fun q _ ↦ by
                rw [← Finset.mul_sum, Finset.sum_mul]
      rw [hpull]
      simp_rw [hA2_sum]
      field_simp [hsq2]
    rw [hpart1, hpart2]
    rw [show -(1 / 2 : ℝ) * ∑ q : Fin k, S₁ r q * ∫ p, quinticProductPartial2 η t r q (Y u p) ∂Γ +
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
  rw [← hF0, ← hF1, abs_sub_comm]
  have hdiff_eq : F 1 - F 0 = (1 / 2 : ℝ) * ∑ r : Fin k, ∑ q : Fin k,
      (S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ := by
    simpa using hslope.symm
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_le : |∑ r : Fin k, ∑ q : Fin k,
      (S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ| ≤
      6 * (k : ℝ) ^ 2 * η⁻¹ ^ 2 * δ := by
    calc |∑ r : Fin k, ∑ q : Fin k,
            (S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ|
        ≤ ∑ r : Fin k, ∑ q : Fin k,
            |(S₂ r q - S₁ r q) * ∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _r : Fin k, ∑ _q : Fin k, δ * (6 * η⁻¹ ^ 2) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          have hint_bd : |∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ| ≤ 6 * η⁻¹ ^ 2 := by
            calc |∫ p, quinticProductPartial2 η t r q (Y c p) ∂Γ|
                ≤ ∫ p, |quinticProductPartial2 η t r q (Y c p)| ∂Γ := abs_integral_le_integral_abs
              _ ≤ ∫ _, (6 * η⁻¹ ^ 2) ∂Γ := by
                  refine integral_mono ?_ (integrable_const _) fun p ↦
                    abs_quinticProductPartial2_le hη t r q _
                  exact (integrable_const (6 * η⁻¹ ^ 2)).mono'
                    (continuous_abs.comp ((continuous_quinticProductPartial2 η t r q).comp
                      (hY_cont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
                    (ae_of_all _ fun p ↦ by
                      rw [Real.norm_eq_abs, abs_abs]
                      exact abs_quinticProductPartial2_le hη t r q _)
              _ = 6 * η⁻¹ ^ 2 := by simp
          exact mul_le_mul (hdiff r q) hint_bd (abs_nonneg _) hδ
      _ = 6 * (k : ℝ) ^ 2 * η⁻¹ ^ 2 * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

end GaussianInterpolation

end ProbabilityTheory
