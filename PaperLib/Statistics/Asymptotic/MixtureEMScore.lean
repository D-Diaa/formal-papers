module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Sub-Gaussian Score Concentration for Symmetric Two-Component Gaussian Mixture EM

This module proves sub-Gaussian concentration of the finite-sample Expectation-Maximization (EM)
update evaluated at the true parameter for a symmetric two-component isotropic Gaussian mixture
on `EuclideanSpace ℝ (Fin d)`, under standard Lean axioms.

## Main results

- `PaperLib.Statistics.hasSubgaussianMGF_comp_gaussianReal_of_lipschitz`: Lipschitz functions of a
  standard normal variable have sub-Gaussian moment generating functions.
- `PaperLib.Statistics.map_inner_prod_multivariateGaussian_one`: orthonormal pair projections of a
  standard multivariate Gaussian are independent standard normals.
- `PaperLib.Statistics.integral_tanh_mul_add_gaussianReal` and
  `PaperLib.Statistics.integral_tanh_inner_smul_multivariateGaussian_one`: one-dimensional and
  multivariate population EM fixed-point identities at the true parameter.
- `PaperLib.Statistics.hasSubgaussianMGF_inner_tanh_sub_multivariateGaussian_one`: unit projections
  of the centered EM score are sub-Gaussian with variance proxy `8`.
- `PaperLib.Statistics.symTwoGmmEmStep_at_true_concentration`: finite-sample high-probability
  concentration of the EM update evaluated at the true parameter.

## References

- S. Balakrishnan, M. J. Wainwright, and B. Yu, *Statistical guarantees for the EM algorithm:
  From population to sample-based analysis*, Ann. Statist. **45** (2017), no. 1, 77–120,
  doi:10.1214/16-AOS1435.
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, ISBN 978-1-108-49802-9.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace PaperLib.Statistics

/-! ### 1. Elementary Helpers -/
private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  simpa [abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos (-x))] using
    abs_sub (Real.exp x) (Real.exp (-x))

private lemma abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  have h2 : (|x| / 2 + 1) ^ 2 ≤ Real.exp |x| :=
    (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (|x| / 2))
      2).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  rw [show Real.cosh x = Real.cosh |x| by
      rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx],
    Real.cosh_eq]
  nlinarith [sq_nonneg (|x| / 2 - 1), Real.exp_pos (-|x|)]

private lemma exp_mul_abs_le (a x : ℝ) :
    Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp (-a * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-a * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (a * x)]

private lemma norm_inv_smul_eq_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma exists_ortho_decomp {d : ℕ} {e₁ : EuclideanSpace ℝ (Fin d)} (he₁ : ‖e₁‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ (a : ℝ) (w : EuclideanSpace ℝ (Fin d)),
      inner ℝ e₁ w = 0 ∧ inner ℝ w e₁ = 0 ∧ u = a • e₁ + w ∧ a ^ 2 + ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
  have horth : inner ℝ e₁ (u - inner ℝ e₁ u • e₁) = 0 := by
    simp [inner_sub_right, inner_smul_right, he₁]
  have horth' : inner ℝ (u - inner ℝ e₁ u • e₁) e₁ = 0 := by rw [real_inner_comm, horth]
  refine ⟨inner ℝ e₁ u, u - inner ℝ e₁ u • e₁, horth, horth', by simp, ?_⟩
  have h1 : ‖u‖ ^ 2 = inner ℝ (inner ℝ e₁ u • e₁ + (u - inner ℝ e₁ u • e₁))
      (inner ℝ e₁ u • e₁ + (u - inner ℝ e₁ u • e₁)) := by
    rw [add_sub_cancel, real_inner_self_eq_norm_sq]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, inner_smul_right,
    real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, he₁, horth, horth'] at h1
  linarith

private lemma inner_param_decomp {d : ℕ} {θStar e₁ u w : EuclideanSpace ℝ (Fin d)} {η a : ℝ}
    (he₁ : ‖e₁‖ = 1) (hθ : θStar = η • e₁) (hu : u = a • e₁ + w) (hw' : inner ℝ w e₁ = 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    inner ℝ θStar (θStar + z) = η * (η + inner ℝ e₁ z) ∧
      inner ℝ u (θStar + z) = a * (η + inner ℝ e₁ z) + inner ℝ w z ∧ inner ℝ u θStar = a * η :=
  ⟨by rw [hθ, inner_add_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he₁]; ring,
   by rw [hu, hθ, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      he₁, hw']; ring,
   by rw [hu, hθ, inner_add_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he₁, hw']; ring⟩

private lemma hasSubgaussianMGF_comp_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    {f : β → ℝ} {c : ℝ≥0} (hφ : AEMeasurable φ μ) (hmap : μ.map φ = ν) (hf : Continuous f)
    (hsg : HasSubgaussianMGF f c ν) : HasSubgaussianMGF (f ∘ φ) c μ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hi := hsg.integrable_exp_mul t; rw [← hmap] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hφ).mp hi
  · have hm : mgf (f ∘ φ) μ t = mgf f ν t := by
      rw [mgf, mgf, ← hmap]
      exact (integral_map (μ := μ) (φ := φ) (f := fun y ↦ Real.exp (t * f y)) hφ
        (Real.continuous_exp.comp (continuous_const.mul hf)).aestronglyMeasurable).symm
    rw [hm]; exact hsg.mgf_le t

private lemma abs_le_of_lipschitz {h : ℝ → ℝ} {L : ℝ}
    (hh : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) (x : ℝ) : |h x| ≤ |h 0| + L * |x| := by
  linarith [show |h x - h 0| ≤ L * |x| by simpa using hh x 0,
    show |h x| ≤ |h x - h 0| + |h 0| by simpa using abs_add_le (h x - h 0) (h 0)]

private lemma continuous_of_lipschitz_abs {h : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) : Continuous h :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hh x y).continuous

private lemma integrable_exp_mul_of_lipschitz_gaussianReal {h : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * h x)) (gaussianReal 0 1) := by
  refine (((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (|t| * L)).add
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(|t| * L)))).const_mul
      (Real.exp (|t| * |h 0|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_of_lipschitz_abs hL hh))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hle : t * h x ≤ |t| * |h 0| + (|t| * L) * |x| := by
    have := mul_le_mul_of_nonneg_left (abs_le_of_lipschitz hh x) (abs_nonneg t)
    linarith [le_abs_self (t * h x), abs_mul t (h x)]
  exact ((Real.exp_le_exp.mpr hle).trans_eq (Real.exp_add _ _)).trans
    (mul_le_mul_of_nonneg_left (exp_mul_abs_le (|t| * L) x) (Real.exp_pos _).le)

private lemma integrable_exp_sub_prod_gaussianReal (a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * (p.1 - p.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ((integrable_exp_mul_gaussianReal a).mul_prod (integrable_exp_mul_gaussianReal (-a))).congr
    (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)

private lemma integral_exp_sub_prod_gaussianReal (a : ℝ) :
    ∫ p : ℝ × ℝ, Real.exp (a * (p.1 - p.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Real.exp (a ^ 2) := by
  rw [show (fun p : ℝ × ℝ ↦ Real.exp (a * (p.1 - p.2))) =
      fun p : ℝ × ℝ ↦ Real.exp (a * p.1) * Real.exp (-a * p.2) by
      ext p; rw [← Real.exp_add]; congr 1; ring,
    integral_prod_mul (fun x ↦ Real.exp (a * x)) (fun y ↦ Real.exp (-a * y)),
    TauCeti.Probability.gaussian_exp_integral, TauCeti.Probability.gaussian_exp_integral,
    ← Real.exp_add]; congr 1; ring

/-! ### 2. Sub-Gaussian MGF of Lipschitz Functions of a Standard Real Gaussian -/
/-- A centered `L`-Lipschitz function of a standard real Gaussian random variable has a
sub-Gaussian moment generating function with variance proxy `2 * L ^ 2`. -/
theorem hasSubgaussianMGF_comp_gaussianReal_of_lipschitz {h : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) :
    HasSubgaussianMGF (fun x : ℝ ↦ h x - ∫ y, h y ∂gaussianReal 0 1)
      ⟨2 * L ^ 2, by positivity⟩ (gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1
  set μ : ℝ := ∫ y, h y ∂γ
  have hint_h : Integrable h γ :=
    ((integrable_const |h 0|).add ((IsGaussian.integrable_id (μ := γ)).norm.const_mul L)).mono'
      (continuous_of_lipschitz_abs hL hh).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦
        by dsimp only [Pi.add_apply, id_eq]; rw [Real.norm_eq_abs]; exact abs_le_of_lipschitz hh x)
  have hint_exp := integrable_exp_mul_of_lipschitz_gaussianReal hL hh
  refine ⟨fun t ↦ ((hint_exp t).const_mul (Real.exp (-t * μ))).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring),
    fun t ↦ ?_⟩
  rw [mgf]
  have hfactor : ∫ x, Real.exp (t * (h x - μ)) ∂γ =
      Real.exp (-t * μ) * ∫ x, Real.exp (t * h x) ∂γ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hjensen : Real.exp (-t * μ) ≤ ∫ y, Real.exp (-t * h y) ∂γ := by
    simpa only [integral_const_mul, μ] using convexOn_exp.map_integral_le (μ := γ)
      (f := fun y ↦ -t * h y) Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (hint_h.const_mul (-t)) (by simpa only [Function.comp_def] using hint_exp (-t))
  have hprod_eq : (∫ x, Real.exp (t * h x) ∂γ) * (∫ y, Real.exp (-t * h y) ∂γ) =
      ∫ p : ℝ × ℝ, Real.exp (t * (h p.1 - h p.2)) ∂(γ.prod γ) := by
    rw [← integral_prod_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hswap : ∫ p : ℝ × ℝ, Real.exp (t * (h p.1 - h p.2)) ∂(γ.prod γ) =
      ∫ p : ℝ × ℝ, Real.exp (-(t * (h p.1 - h p.2))) ∂(γ.prod γ) := by
    conv_lhs => rw [← Measure.prod_swap (μ := γ) (ν := γ)]
    rw [integral_map (φ := Prod.swap) (f := fun p : ℝ × ℝ ↦ Real.exp (t * (h p.1 - h p.2)))
      measurable_swap.aemeasurable (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_of_lipschitz_abs hL hh).comp continuous_fst).sub
          ((continuous_of_lipschitz_abs hL hh).comp continuous_snd)))).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [Prod.swap]; congr 1; ring)
  have hint_p : ∀ s : ℝ, Integrable (fun p : ℝ × ℝ ↦ Real.exp (s * (h p.1 - h p.2))) (γ.prod γ) :=
    fun s ↦ ((hint_exp s).mul_prod (hint_exp (-s))).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hint_p2 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(t * (h p.1 - h p.2)))) (γ.prod γ) :=
    (hint_p (-t)).congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; congr 1; ring)
  have hcosh_g_eq : (fun p : ℝ × ℝ ↦ Real.cosh (t * L * (p.1 - p.2))) = fun p : ℝ × ℝ ↦
      (Real.exp ((t * L) * (p.1 - p.2)) + Real.exp (-(t * L) * (p.1 - p.2))) / 2 := by
    ext p; rw [Real.cosh_eq]; congr 2; ring
  calc ∫ x, Real.exp (t * (h x - μ)) ∂γ
      = Real.exp (-t * μ) * ∫ x, Real.exp (t * h x) ∂γ := hfactor
    _ ≤ (∫ x, Real.exp (t * h x) ∂γ) * ∫ y, Real.exp (-t * h y) ∂γ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hjensen (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    _ = ∫ p : ℝ × ℝ, Real.cosh (t * (h p.1 - h p.2)) ∂(γ.prod γ) := by
        rw [hprod_eq, show ∫ p : ℝ × ℝ, Real.exp (t * (h p.1 - h p.2)) ∂(γ.prod γ) =
          (∫ p : ℝ × ℝ, Real.exp (t * (h p.1 - h p.2)) ∂(γ.prod γ) +
            ∫ p : ℝ × ℝ, Real.exp (-(t * (h p.1 - h p.2))) ∂(γ.prod γ)) / 2 by linarith [hswap],
          ← integral_add (hint_p t) hint_p2, ← integral_div]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
          dsimp only; rw [Real.cosh_eq])
    _ ≤ ∫ p : ℝ × ℝ, Real.cosh (t * L * (p.1 - p.2)) ∂(γ.prod γ) :=
        integral_mono
          ((((hint_p t).add hint_p2).div_const 2).congr (Filter.Eventually.of_forall fun p ↦ by
            dsimp only [Pi.add_apply]; rw [Real.cosh_eq]))
          (by rw [hcosh_g_eq]; exact ((integrable_exp_sub_prod_gaussianReal (t * L)).add
            (integrable_exp_sub_prod_gaussianReal (-(t * L)))).div_const 2) fun p ↦ by
          rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hh p.1 p.2) (abs_nonneg t)
    _ = Real.exp ((⟨2 * L ^ 2, by positivity⟩ : ℝ≥0) * t ^ 2 / 2) := by
        rw [hcosh_g_eq, integral_div, integral_add (integrable_exp_sub_prod_gaussianReal (t * L))
          (integrable_exp_sub_prod_gaussianReal (-(t * L))), integral_exp_sub_prod_gaussianReal,
          integral_exp_sub_prod_gaussianReal, neg_sq]; push_cast
        rw [show (2 * L ^ 2 : ℝ) * t ^ 2 / 2 = (t * L) ^ 2 by ring]; ring

/-! ### 3. Orthonormal Pair Projections of a Standard Multivariate Gaussian -/
/-- For orthonormal vectors `e₁, e₂ ∈ EuclideanSpace ℝ (Fin d)`, the pair of inner products
`(⟪e₁, z⟫, ⟪e₂, z⟫)` under the standard multivariate Gaussian `N(0, I_d)` has the product
distribution `N(0, 1) × N(0, 1)`. -/
theorem map_inner_prod_multivariateGaussian_one {d : ℕ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin d)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : inner ℝ e₁ e₂ = 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ (inner ℝ e₁ z, inner ℝ e₂ z)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let L : Matrix (Fin 2) (Fin d) ℝ := Matrix.of fun i j ↦ if i = 0 then e₁ j else e₂ j
  have hL_cov : L * (1 : Matrix (Fin d) (Fin d) ℝ) * Lᵀ = 1 := by
    rw [Matrix.mul_one]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff]
    · have h1 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
      rw [PiLp.inner_apply] at h1; simpa [sq] using h1
    · have h0 := horth; rw [PiLp.inner_apply] at h0; simpa [mul_comm] using h0
    · have h0 := horth; rw [PiLp.inner_apply] at h0; simpa using h0
    · have h2 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
      rw [PiLp.inner_apply] at h2; simpa [sq] using h2
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ (Fin 2))
  simp only [map_zero, add_zero, hL_cov] at haff
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  have hψ_meas : Measurable ψ :=
    (PiLp.continuous_apply 2 _ 0).measurable.prodMk (PiLp.continuous_apply 2 _ 1).measurable
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ e₁ z, inner ℝ e₂ z)) =
      ψ ∘ fun z ↦ L.toEuclideanLin z by
      ext z <;> simp [ψ, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm],
    ← Measure.map_map hψ_meas L.toEuclideanLin.continuous_of_finiteDimensional.measurable, haff,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2)),
    Measure.map_map hψ_meas (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable]
  simp only [PiLp.zero_apply]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq

/-! ### 4. One-Dimensional and Multivariate EM Fixed-Point Identities -/
private lemma tanh_mul_gaussianPDFReal_add (η y : ℝ) :
    Real.tanh (η * y) * (gaussianPDFReal η 1 y + gaussianPDFReal (-η) 1 y) =
      gaussianPDFReal η 1 y - gaussianPDFReal (-η) 1 y := by
  have hpdf : ∀ m : ℝ, gaussianPDFReal m 1 y = (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
      Real.exp (-(y ^ 2 + m ^ 2) / 2) * Real.exp (m * y) := fun m ↦ by
    rw [gaussianPDFReal_def]; dsimp only
    rw [mul_assoc (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹, ← Real.exp_add]; congr 2; push_cast; ring
  have hneg : gaussianPDFReal (-η) 1 y = (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
      Real.exp (-(y ^ 2 + η ^ 2) / 2) * Real.exp (-(η * y)) := by
    simpa [neg_sq, neg_mul] using hpdf (-η)
  rw [hpdf η, hneg, ← mul_add, ← mul_sub, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hden : Real.exp (η * y) + Real.exp (-(η * y)) ≠ 0 := by positivity
  field_simp [hden]

private lemma integrable_gaussianPDFReal_mul_id (m : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal m 1 y * y) volume := by
  have hid : Integrable (fun y : ℝ ↦ y) (gaussianReal m 1) := IsGaussian.integrable_id
  rw [gaussianReal_of_var_ne_zero m one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
    (measurable_gaussianPDF m 1).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hid
  exact hid.congr (Filter.Eventually.of_forall fun y ↦ by
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m 1 y)])

private lemma integrable_gaussianPDFReal_mul_tanh_id (m η : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal m 1 y * (Real.tanh (η * y) * y)) volume :=
  (integrable_gaussianPDFReal_mul_id m).norm.mono'
    ((measurable_gaussianPDFReal m 1).mul
      (((Real.continuous_tanh.comp (continuous_const.mul continuous_id)).measurable).mul
        measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 y)]
      have h1 : |Real.tanh (η * y)| * |y| ≤ |y| := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right (abs_tanh_le_one (η * y)) (abs_nonneg y)
      exact mul_le_mul_of_nonneg_left h1 (gaussianPDFReal_nonneg m 1 y))

/-- One-dimensional population EM fixed-point identity: for every `η : ℝ`,
`∫ z, Real.tanh (η * (η + z)) * (η + z) ∂gaussianReal 0 1 = η`. -/
theorem integral_tanh_mul_add_gaussianReal (η : ℝ) :
    ∫ z : ℝ, Real.tanh (η * (η + z)) * (η + z) ∂gaussianReal 0 1 = η := by
  have hsub : ∫ z : ℝ, Real.tanh (η * (η + z)) * (η + z) ∂gaussianReal 0 1 =
      ∫ y : ℝ, Real.tanh (η * y) * y ∂gaussianReal η 1 := by
    rw [← show (gaussianReal 0 1).map (fun z : ℝ ↦ η + z) = gaussianReal η 1 by
      simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 η 1]
    exact (integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ ↦ η + z)
      (f := fun y : ℝ ↦ Real.tanh (η * y) * y) (by fun_prop) (by fun_prop)).symm
  rw [hsub, integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]
  have hneg : ∫ y : ℝ, gaussianPDFReal η 1 y * (Real.tanh (η * y) * y) =
      ∫ y : ℝ, gaussianPDFReal (-η) 1 y * (Real.tanh (η * y) * y) := by
    have hmul := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ gaussianPDFReal η 1 y * (Real.tanh (η * y) * y)) (-1)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hmul
    rw [← hmul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [show gaussianPDFReal η 1 (-y) = gaussianPDFReal (-η) 1 y by
          simp only [gaussianPDFReal_def]; congr 2; ring,
        show Real.tanh (η * -y) * -y = Real.tanh (η * y) * y by
          rw [mul_neg η y, Real.tanh_neg]; ring])
  have h2 : 2 * ∫ y : ℝ, gaussianPDFReal η 1 y * (Real.tanh (η * y) * y) = 2 * η := by
    calc 2 * ∫ y : ℝ, gaussianPDFReal η 1 y * (Real.tanh (η * y) * y)
        = ∫ y : ℝ, (gaussianPDFReal η 1 y * (Real.tanh (η * y) * y) +
            gaussianPDFReal (-η) 1 y * (Real.tanh (η * y) * y)) := by
          rw [integral_add (integrable_gaussianPDFReal_mul_tanh_id η η)
            (integrable_gaussianPDFReal_mul_tanh_id (-η) η)]; linarith [hneg]
      _ = ∫ y : ℝ, (gaussianPDFReal η 1 y * y - gaussianPDFReal (-η) 1 y * y) :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; linarith [congrArg (· * y) (tanh_mul_gaussianPDFReal_add η y)])
      _ = (∫ y : ℝ, y ∂gaussianReal η 1) - ∫ y : ℝ, y ∂gaussianReal (-η) 1 := by
          rw [integral_sub (integrable_gaussianPDFReal_mul_id η)
            (integrable_gaussianPDFReal_mul_id (-η)),
            integral_gaussianReal_eq_integral_smul one_ne_zero,
            integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]
      _ = 2 * η := by rw [integral_id_gaussianReal, integral_id_gaussianReal]; ring
  linarith

private lemma map_inner_unit_multivariateGaussian_one {d : ℕ}
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ inner ℝ e z) = gaussianReal 0 1 := by
  rw [TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) e Matrix.PosSemidef.one]; simp [he]

/-- Multivariate population EM fixed-point identity: for every `θStar ∈ EuclideanSpace ℝ (Fin d)`,
`∫ z, Real.tanh ⟪θStar, θStar + z⟫ • (θStar + z) ∂N(0, I_d) = θStar`. -/
theorem integral_tanh_inner_smul_multivariateGaussian_one {d : ℕ}
    (θStar : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z)
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) =
      θStar := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  by_cases hθ : θStar = 0
  · subst hθ; simp
  have hη : 0 < ‖θStar‖ := norm_pos_iff.mpr hθ
  set η : ℝ := ‖θStar‖
  obtain ⟨e₁, he₁, hθ_eq⟩ : ∃ e₁ : EuclideanSpace ℝ (Fin d), ‖e₁‖ = 1 ∧ θStar = η • e₁ :=
    ⟨η⁻¹ • θStar, norm_inv_smul_eq_one hθ, by simp [η, smul_smul, mul_inv_cancel₀ hη.ne']⟩
  have hint_vec : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z)) γ :=
    ((integrable_const ‖θStar‖).add (IsGaussian.integrable_id (μ := γ)).norm).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_right (abs_tanh_le_one _) (norm_nonneg _)).trans_eq
          (one_mul _)).trans (norm_add_le _ _))
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [show inner ℝ u (∫ z, Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z) ∂γ) =
      ∫ z, Real.tanh (inner ℝ θStar (θStar + z)) * inner ℝ u (θStar + z) ∂γ by
    change (innerSL ℝ u) _ = _; rw [← (innerSL ℝ u).integral_comp_comm hint_vec]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [innerSL_apply_apply, inner_smul_right])]
  obtain ⟨a, w, horth_w, horth_w', hu_eq, _⟩ := exists_ortho_decomp he₁ u
  have hd := inner_param_decomp he₁ hθ_eq hu_eq horth_w'
  rw [show ∫ z, Real.tanh (inner ℝ θStar (θStar + z)) * inner ℝ u (θStar + z) ∂γ =
      (∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * (a * (η + inner ℝ e₁ z)) ∂γ) +
        ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * inner ℝ w z ∂γ by
    rw [← integral_add
      ((((integrable_const η).add (IsGaussian.integrable_id (μ := γ)).norm).const_mul |a|).mono'
        (by fun_prop) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |η + inner ℝ e₁ z| ≤ η + ‖z‖ := by
            have h2 := abs_add_le η (inner ℝ e₁ z); have h3 := abs_real_inner_le_norm e₁ z
            rw [abs_of_pos hη] at h2; rw [he₁, one_mul] at h3; linarith
          exact (mul_le_mul (abs_tanh_le_one _) (mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
            (by positivity) zero_le_one).trans_eq (one_mul _)))
      (((IsGaussian.integrable_id (μ := γ)).norm.const_mul ‖w‖).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (abs_tanh_le_one _) (abs_real_inner_le_norm w z) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [(hd z).1, (hd z).2.1]; ring)]
  rw [show ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * (a * (η + inner ℝ e₁ z)) ∂γ =
      inner ℝ u θStar by
    rw [show ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * (a * (η + inner ℝ e₁ z)) ∂γ =
        a * ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * (η + inner ℝ e₁ z) ∂γ by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring),
      show ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * (η + inner ℝ e₁ z) ∂γ =
        ∫ t, Real.tanh (η * (η + t)) * (η + t) ∂gaussianReal 0 1 by
      rw [← map_inner_unit_multivariateGaussian_one he₁]
      exact (integral_map (μ := γ) (φ := fun z ↦ inner ℝ e₁ z)
        (f := fun t ↦ Real.tanh (η * (η + t)) * (η + t)) (by fun_prop) (by fun_prop)).symm,
      integral_tanh_mul_add_gaussianReal η, (hd 0).2.2],
    show ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * inner ℝ w z ∂γ = 0 by
      by_cases hw : w = 0
      · simp [hw]
      have hb : 0 < ‖w‖ := norm_pos_iff.mpr hw
      obtain ⟨e₂, he₂, horth12, hw_eq⟩ : ∃ e₂ : EuclideanSpace ℝ (Fin d),
          ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ w = ‖w‖ • e₂ :=
        ⟨‖w‖⁻¹ • w, norm_inv_smul_eq_one hw, by simp [inner_smul_right, horth_w],
          by simp [smul_smul, mul_inv_cancel₀ hb.ne']⟩
      rw [show ∫ z, Real.tanh (η * (η + inner ℝ e₁ z)) * inner ℝ w z ∂γ =
          ‖w‖ * ∫ p : ℝ × ℝ, Real.tanh (η * (η + p.1)) * p.2
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) by
        rw [← map_inner_prod_multivariateGaussian_one he₁ he₂ horth12,
          integral_map (μ := γ) (φ := fun z ↦ (inner ℝ e₁ z, inner ℝ e₂ z))
            (f := fun p : ℝ × ℝ ↦ Real.tanh (η * (η + p.1)) * p.2) (by fun_prop) (by fun_prop),
          ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only; conv_lhs => rw [hw_eq, real_inner_smul_left]
          ring),
        integral_prod_mul (fun x ↦ Real.tanh (η * (η + x))) (fun y ↦ y), integral_id_gaussianReal]
      ring, add_zero]

/-! ### 5. Sub-Gaussian MGF of Unit Projections of the Centered EM Score -/
private lemma tanh_mul_add_lipschitz (η x y : ℝ) :
    |Real.tanh (η * (η + x)) * (η + x) - Real.tanh (η * (η + y)) * (η + y)| ≤ 2 * |x - y| := by
  let h : ℝ → ℝ := fun z ↦ Real.tanh (η * (η + z)) * (η + z)
  have hderiv : ∀ z : ℝ, HasDerivAt h
      (Real.tanh (η * (η + z)) + (η * (η + z)) * (1 / Real.cosh (η * (η + z)) ^ 2)) z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ ↦ η + t) 1 z := (hasDerivAt_id z).const_add η
    have hmul : HasDerivAt (fun t : ℝ ↦ η * (η + t)) η z := by simpa using hlin.const_mul η
    have htanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (η * (η + t)))
        ((1 / Real.cosh (η * (η + z)) ^ 2) * η) z :=
      show HasDerivAt (Real.tanh ∘ fun t : ℝ ↦ η * (η + t)) _ z from
        (Real.hasDerivAt_tanh (η * (η + z))).comp z hmul
    convert htanh.mul hlin using 1; ring
  have hlip : LipschitzWith 2 h :=
    lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hderiv z).differentiableAt) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv z).deriv, Real.norm_eq_abs]
      set u : ℝ := η * (η + z)
      have h2 : |u * (1 / Real.cosh u ^ 2)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.cosh u ^ 2), mul_one_div,
          div_le_one (pow_pos (Real.cosh_pos u) 2), sq]
        exact (abs_le_cosh u).trans
          (le_mul_of_one_le_right (Real.cosh_pos u).le (Real.one_le_cosh u))
      have hadd := abs_add_le (Real.tanh u) (u * (1 / Real.cosh u ^ 2))
      norm_cast at *; linarith [abs_tanh_le_one u]
  simpa [Real.dist_eq, h] using hlip.dist_le_mul x y

/-- Every unit-vector projection of the centered single-sample EM update
`tanh ⟪θStar, θStar + z⟫ • (θStar + z) - θStar` under `z ~ N(0, I_d)` has a sub-Gaussian MGF
with variance proxy `8`. -/
theorem hasSubgaussianMGF_inner_tanh_sub_multivariateGaussian_one {d : ℕ}
    (θStar : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasSubgaussianMGF
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        inner ℝ u (Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z) - θStar))
      8 (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  by_cases hθ : θStar = 0
  · subst hθ
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u
        (Real.tanh (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (0 + z)) • (0 + z) - 0)) =
        fun _ ↦ (0 : ℝ) by ext z; simp]
    exact ⟨fun _ ↦ by simp, fun t ↦ by
      rw [mgf]; simp only [mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp (by positivity)⟩
  have hη : 0 < ‖θStar‖ := norm_pos_iff.mpr hθ
  set η : ℝ := ‖θStar‖
  obtain ⟨e₁, he₁, hθ_eq⟩ : ∃ e₁ : EuclideanSpace ℝ (Fin d), ‖e₁‖ = 1 ∧ θStar = η • e₁ :=
    ⟨η⁻¹ • θStar, norm_inv_smul_eq_one hθ, by simp [η, smul_smul, mul_inv_cancel₀ hη.ne']⟩
  obtain ⟨a, w, horth_w, horth_w', hu_eq, hpyth0⟩ := exists_ortho_decomp he₁ u
  have hpyth : a ^ 2 + ‖w‖ ^ 2 = 1 := by rw [hpyth0, hu, one_pow]
  let h : ℝ → ℝ := fun z₁ ↦ Real.tanh (η * (η + z₁)) * (η + z₁)
  have hsg_h : HasSubgaussianMGF (fun z₁ : ℝ ↦ h z₁ - η) 8 (gaussianReal 0 1) := by
    have hsg := hasSubgaussianMGF_comp_gaussianReal_of_lipschitz (h := h) (L := 2) (by norm_num)
      (tanh_mul_add_lipschitz η)
    rw [integral_tanh_mul_add_gaussianReal η,
      show (⟨2 * (2 : ℝ) ^ 2, by positivity⟩ : ℝ≥0) = 8 by
        apply Subtype.ext; change 2 * (2 : ℝ) ^ 2 = 8; norm_num] at hsg
    exact hsg
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin d),
      inner ℝ u (Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z) - θStar) =
        a * (h (inner ℝ e₁ z) - η) + Real.tanh (η * (η + inner ℝ e₁ z)) * inner ℝ w z := fun z ↦ by
    obtain ⟨h1, h2, h3⟩ := inner_param_decomp he₁ hθ_eq hu_eq horth_w' z
    rw [inner_sub_right, inner_smul_right, h1, h2, h3]; dsimp [h]; ring
  by_cases hw : w = 0
  · have ha2 : a ^ 2 = 1 := by
      rw [hw, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth; exact hpyth
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u
        (Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z) - θStar)) =
        (fun z₁ : ℝ ↦ a * (h z₁ - η)) ∘ fun z ↦ inner ℝ e₁ z by
      ext z; dsimp only [Function.comp_apply]
      rw [hdecomp z, hw, inner_zero_left, mul_zero, add_zero]]
    have hsg_a : HasSubgaussianMGF (fun z₁ : ℝ ↦ a * (h z₁ - η)) 8 (gaussianReal 0 1) := by
      convert hsg_h.const_mul a using 1
      apply Subtype.ext; change (8 : ℝ) = a ^ 2 * 8; rw [ha2, one_mul]
    exact hasSubgaussianMGF_comp_map (by fun_prop)
      (map_inner_unit_multivariateGaussian_one he₁) (by dsimp [h]; fun_prop) hsg_a
  · have hb : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set b : ℝ := ‖w‖
    obtain ⟨e₂, he₂, horth12, hw_eq⟩ : ∃ e₂ : EuclideanSpace ℝ (Fin d),
        ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ w = b • e₂ :=
      ⟨b⁻¹ • w, norm_inv_smul_eq_one hw, by simp [inner_smul_right, horth_w],
        by simp [b, smul_smul, mul_inv_cancel₀ hb.ne']⟩
    let g : ℝ × ℝ → ℝ := fun p ↦ a * (h p.1 - η) + b * Real.tanh (η * (η + p.1)) * p.2
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u
        (Real.tanh (inner ℝ θStar (θStar + z)) • (θStar + z) - θStar)) =
        g ∘ fun z ↦ (inner ℝ e₁ z, inner ℝ e₂ z) by
      ext z; dsimp only [Function.comp_apply, g]
      rw [hdecomp z, hw_eq, real_inner_smul_left]; ring]
    set γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    have hcont_g : Continuous g := by dsimp [g, h]; fun_prop
    refine hasSubgaussianMGF_comp_map (by fun_prop)
      (map_inner_prod_multivariateGaussian_one he₁ he₂ horth12) hcont_g ?_
    have hint_g : ∀ t : ℝ, Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * g p)) γ₂ := fun t ↦ by
      refine ((hsg_h.integrable_exp_mul (t * a)).mul_prod
        ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) |t * b|).add
          (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-|t * b|)))).mono'
        (Real.continuous_exp.comp (continuous_const.mul hcont_g)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show Real.exp (t * g p) = Real.exp ((t * a) * (h p.1 - η)) *
          Real.exp ((t * b * Real.tanh (η * (η + p.1))) * p.2) by
          rw [← Real.exp_add]; congr 1; dsimp [g]; ring]
      refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ?_).trans
        (exp_mul_abs_le |t * b| p.2)) (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_tanh_le_one (η * (η + p.1))) (abs_nonneg (t * b))) (abs_nonneg p.2)
      rw [mul_one] at h1; exact (le_abs_self _).trans (by rwa [abs_mul, abs_mul])
    refine ⟨hint_g, fun t ↦ ?_⟩
    rw [mgf, integral_prod _ (hint_g t)]
    simp_rw [show ∀ z₁ : ℝ, ∫ z₂ : ℝ, Real.exp (t * g (z₁, z₂)) ∂gaussianReal 0 1 =
        Real.exp ((t * a) * (h z₁ - η)) * Real.exp ((t * b * Real.tanh (η * (η + z₁))) ^ 2 / 2)
      from fun z₁ ↦ by
        rw [show (fun z₂ : ℝ ↦ Real.exp (t * g (z₁, z₂))) = fun z₂ : ℝ ↦
            Real.exp ((t * a) * (h z₁ - η)) * Real.exp ((t * b * Real.tanh (η * (η + z₁))) * z₂)
            by ext z₂; rw [← Real.exp_add]; congr 1; dsimp [g]; ring,
          integral_const_mul, TauCeti.Probability.gaussian_exp_integral]]
    have hpt : ∀ z₁ : ℝ, Real.exp ((t * a) * (h z₁ - η)) *
          Real.exp ((t * b * Real.tanh (η * (η + z₁))) ^ 2 / 2) ≤
        Real.exp ((t * a) * (h z₁ - η)) * Real.exp (b ^ 2 * t ^ 2 / 2) := fun z₁ ↦ by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      rw [show (t * b * Real.tanh (η * (η + z₁))) ^ 2 =
          (b ^ 2 * t ^ 2) * Real.tanh (η * (η + z₁)) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        ((sq_le_one_iff_abs_le_one _).mpr (abs_tanh_le_one _))) zero_le_two
    have hint_rhs := (hsg_h.integrable_exp_mul (t * a)).mul_const (Real.exp (b ^ 2 * t ^ 2 / 2))
    calc ∫ z₁ : ℝ, Real.exp ((t * a) * (h z₁ - η)) *
            Real.exp ((t * b * Real.tanh (η * (η + z₁))) ^ 2 / 2) ∂gaussianReal 0 1
        ≤ (∫ z₁ : ℝ, Real.exp ((t * a) * (h z₁ - η)) ∂gaussianReal 0 1) *
            Real.exp (b ^ 2 * t ^ 2 / 2) :=
          (integral_mono (hint_rhs.mono' (by dsimp [h]; fun_prop)
            (Filter.Eventually.of_forall fun z₁ ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
              exact hpt z₁)) hint_rhs hpt).trans_eq (integral_mul_const _ _)
      _ ≤ Real.exp (((8 : ℝ≥0) : ℝ) * (t * a) ^ 2 / 2) * Real.exp (b ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hsg_h.mgf_le (t * a)) (Real.exp_pos _).le
      _ ≤ Real.exp (((8 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast
          nlinarith [hpyth, sq_nonneg b, sq_nonneg t]

/-! ### 6. Finite-Sample Euclidean Concentration at the True Parameter -/
private lemma norm_le_of_sphere_quarter_cover {d : ℕ} {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere 0 1) (N : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM0 : 0 ≤ M)
    (hbd : ∀ v ∈ N, |inner ℝ v w| ≤ M) : ‖w‖ ≤ (4 / 3 : ℝ) * M := by
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    obtain ⟨v, hvN, hdist⟩ := hcov (show ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      by rw [Metric.mem_sphere, dist_zero_right]; exact norm_inv_smul_eq_one hw)
    have hnorm_sub : ‖‖w‖⁻¹ • w - v‖ ≤ (1 / 4 : ℝ) := by
      have h1 : edist (‖w‖⁻¹ • w) v ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := hdist
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h1; rw [← dist_eq_norm]
      simpa using (ENNReal.ofReal_le_ofReal_iff (1 / 4 : ℝ≥0).coe_nonneg).mp h1
    have h1 : inner ℝ (‖w‖⁻¹ • w) w = ‖w‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
    have h2 : |‖w‖ - inner ℝ v w| ≤ (1 / 4 : ℝ) * ‖w‖ := by
      conv_lhs => rw [← h1, ← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_sub hnorm_pos.le)
    linarith [(abs_le.mp h2).2, (le_abs_self _).trans (hbd v hvN)]

private lemma measureReal_abs_mean_score_gt_le {d n : ℕ} (hn : 1 ≤ n)
    (θStar : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z : Fin n → EuclideanSpace ℝ (Fin d) | t < |inner ℝ u ((n : ℝ)⁻¹ • (∑ i : Fin n,
          Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar)|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 16) := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  set γn := Measure.pi fun _ : Fin n ↦ γ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    inner ℝ u (Real.tanh (inner ℝ θStar (θStar + x)) • (θStar + x) - θStar)
  let Y : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun i ↦ f ∘ Function.eval i
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hind : iIndepFun Y γn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ γ) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ f) (fun _ ↦ hf_cont.measurable)
  have hsg : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) 8 γn := fun i _ ↦
    hasSubgaussianMGF_comp_map (μ := γn) (ν := γ) (φ := Function.eval i) (f := f)
      (continuous_apply i).measurable.aemeasurable
      (measurePreserving_eval (fun _ : Fin n ↦ γ) i).map_eq hf_cont
      (hasSubgaussianMGF_inner_tanh_sub_multivariateGaussian_one θStar hu)
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hind (s := Finset.univ) (c := fun _ ↦ (8 : ℝ≥0)) hsg (mul_nonneg hn_pos.le ht)
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (s := Finset.univ)
    (c := fun _ ↦ (8 : ℝ≥0)) (fun i hi ↦ (hsg i hi).neg) (mul_nonneg hn_pos.le ht)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] at hpos hneg
  rw [show -((n : ℝ) * t) ^ 2 / (2 * ((n : ℝ) * 8)) = -(n : ℝ) * t ^ 2 / 16 by
    field_simp [hn_pos.ne']; ring] at hpos hneg
  have hsub : {z : Fin n → EuclideanSpace ℝ (Fin d) | t < |inner ℝ u ((n : ℝ)⁻¹ • (∑ i : Fin n,
          Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar)|} ⊆
      {z | (n : ℝ) * t ≤ ∑ i : Fin n, Y i z} ∪ {z | (n : ℝ) * t ≤ ∑ i : Fin n, (-Y i) z} := by
    intro z hz; dsimp only [Set.mem_ofPred_eq] at hz
    rw [show (n : ℝ)⁻¹ • (∑ i : Fin n, Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) -
        θStar = (n : ℝ)⁻¹ • ∑ i : Fin n,
          (Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i) - θStar) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul],
      inner_smul_right, inner_sum, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hz
    have hz' : (n : ℝ) * t < |∑ i : Fin n, Y i z| := by
      have := mul_lt_mul_of_pos_left hz hn_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    rcases lt_abs.mp hz' with h1 | h2
    · exact Or.inl h1.le
    · refine Or.inr ?_; change (n : ℝ) * t ≤ ∑ i : Fin n, -Y i z
      rw [Finset.sum_neg_distrib]; linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hpos (by simpa only [Function.comp_apply, Pi.neg_apply] using hneg)).trans_eq
      (by ring)))

/-- Finite-sample concentration of the symmetric two-component Gaussian mixture EM update at the
true parameter `θStar`: with probability at least `1 - δ / 4`, the empirical EM step deviates
from `θStar` by at most `16 * √(d * log (8 / δ) / n)` in Euclidean norm. -/
theorem symTwoGmmEmStep_at_true_concentration {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (θStar : EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z : Fin n → EuclideanSpace ℝ (Fin d) |
        16 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) <
          ‖(n : ℝ)⁻¹ • (∑ i : Fin n,
            Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar‖} ≤
      δ / 4 := by
  set γn := Measure.pi fun _ : Fin n ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h8δ_gt : (8 : ℝ) < 8 / δ := by rw [lt_div_iff₀ hδ₀]; linarith
  have hpos8 : (0 : ℝ) < 8 / δ := by positivity
  have hlog_pos : 0 < Real.log (8 / δ) := Real.log_pos (by linarith)
  set L : ℝ := (d : ℝ) * Real.log (8 / δ)
  set r : ℝ := Real.sqrt (L / (n : ℝ))
  have hr12 : 0 ≤ 12 * r := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ := TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin d)) (η := (1 / 4 : ℝ≥0)) (by norm_num)
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d by simp] at hN₁_card
  let W : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun z ↦
    (n : ℝ)⁻¹ • (∑ i : Fin n, Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar
  have hsub : {z | 16 * r < ‖W z‖} ⊆ ⋃ u ∈ N₁, {z | 12 * r < |inner ℝ u (W z)|} := by
    intro z hz; dsimp only [Set.mem_ofPred_eq] at hz; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    linarith [norm_le_of_sphere_quarter_cover hN₁_cov (W z) hr12 hnot]
  have hterm : ∀ u ∈ N₁, γn.real {z | 12 * r < |inner ℝ u (W z)|} ≤
      2 * ((8 / δ) ^ (9 * d))⁻¹ := fun u hu ↦ by
    have h := measureReal_abs_mean_score_gt_le hn θStar
      (by simpa [Metric.mem_sphere] using hN₁_sub hu) hr12
    rwa [show -(n : ℝ) * (12 * r) ^ 2 / 16 = -(((9 * d : ℕ) : ℝ) * Real.log (8 / δ)) by
        dsimp [r, L]; rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast
        field_simp [hn_pos.ne']; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos8] at h
  calc γn.real {z | 16 * r < ‖W z‖}
      ≤ ∑ u ∈ N₁, γn.real {z | 12 * r < |inner ℝ u (W z)|} :=
        (measureReal_mono hsub (measure_ne_top γn _)).trans (measureReal_biUnion_finset_le N₁ _)
    _ ≤ (9 : ℝ) ^ d * (2 * ((8 / δ) ^ (9 * d))⁻¹) := (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hN₁_card.trans_eq (by congr 1; norm_num)) (by positivity))
    _ ≤ (8 / δ) ^ (2 * d) * (2 * ((8 / δ) ^ (9 * d))⁻¹) := mul_le_mul_of_nonneg_right (by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num)
          (by linarith [pow_le_pow_left₀ (by norm_num) h8δ_gt.le 2]) d) (by positivity)
    _ = 2 * ((8 / δ) ^ (7 * d))⁻¹ := by
        rw [show 9 * d = 2 * d + 7 * d by omega, pow_add]; field_simp [hpos8.ne']
    _ ≤ δ / 4 := (mul_le_mul_of_nonneg_left (inv_anti₀ hpos8 (by
        simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 8 / δ) (show 1 ≤ 7 * d by omega)))
        zero_le_two).trans_eq (by rw [inv_div]; ring)

end PaperLib.Statistics
