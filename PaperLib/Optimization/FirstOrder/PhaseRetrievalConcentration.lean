module

public import PaperLib.Optimization.FirstOrder.PhaseRetrievalGeometry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Non-Convex Phase Retrieval: Wirtinger Flow Iterates and Landscape Concentration

Probabilistic concentration bounds, volumetric net arguments, Wirtinger flow iterates, and
non-convex quartic landscape theorems on complex Euclidean spaces, building on
`PaperLib.Optimization.FirstOrder.PhaseRetrievalGeometry`:

1. **Wirtinger flow iterates (`wirtingerFlowIter`)**: gradient descent updates along
   `phaseQuarticGrad`, positive homogeneous scaling, and odd sign equivariance.
2. **Complex Gaussian moments, Chernoff/Chebyshev concentration, and `(1/4)`-net bounds**:
   Wick fourth-moment formula, sub-exponential Laplace transform bounds, uniform covering-net
   bounds for linear and symmetric real-bilinear forms, and `ℓ²` operator-norm Rayleigh bounds.
3. **Single-point Wirtinger local curvature (`wirtingerQuadTerm_chebyshev_lower_bound`)**:
   high-probability local directional curvature lower bound near `x_s`.

## Main declarations

* `Optimization.wirtingerFlowIter`, `Optimization.wirtingerFlowIter_def`,
  `Optimization.wirtingerFlowIter_zero`, `Optimization.wirtingerFlowIter_succ`,
  `Optimization.wirtingerFlowIter_smul_pos`, `Optimization.wirtingerFlowIter_neg`.
* `Optimization.four_inner_properComplexGaussianMeasure`,
  `Optimization.norm_inner_even_pow_gaussian`, `Optimization.measureReal_norm_inner_sq_gt`,
  `Optimization.chebyshev_avg_pi`, `Optimization.chernoff_abs_sum_pi`,
  `Optimization.exists_quarter_net_complex_submodule`,
  `Optimization.abs_linear_le_two_mul_of_quarter_net`,
  `Optimization.abs_symmBilin_le_two_mul_of_quarter_net`, `Optimization.pow4_net_concentration_pi`,
  `Optimization.l2_opNorm_le_of_isHermitian`.
* `Optimization.wirtingerQuadTerm_chebyshev_lower_bound`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Optimization

private lemma real_smul_euclidean {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

private lemma measureReal_univ_sub_le_of_union {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {A B : Set α} {p : ℝ} (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hB : P.real B ≤ p) : 1 - p ≤ P.real A := by
  have h1 : (1 : ℝ) ≤ P.real A + P.real B := probReal_univ.symm.trans_le
    ((measureReal_mono fun x _ ↦ hcov x).trans (measureReal_union_le _ _))
  linarith

private lemma prod_sq_le_pow4_add {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (a * b) ^ 2 ≤ a ^ 4 + b ^ 4 ∧ a ^ 3 * b ≤ a ^ 4 + b ^ 4 := by
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
  · nlinarith [sq_nonneg (a ^ 2 - b ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg (a - b)),
      sq_nonneg a, sq_nonneg b]

private lemma abs_re_star_mul_le {n : ℕ} (w y u : EuclideanSpace ℂ (Fin n)) :
    |(star ⟪w, y⟫_ℂ * ⟪w, u⟫_ℂ).re| ≤ ‖⟪y, w⟫_ℂ‖ * ‖⟪u, w⟫_ℂ‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul, norm_star, norm_inner_symm w y, norm_inner_symm w u])

/-! ### 1. Wirtinger Flow Iterates -/

section WirtingerFlow

/-- Wirtinger gradient-descent iterates `x_{t+1} = x_t - μ • ∇f(x_t)` for `phaseQuarticLoss`. -/
def wirtingerFlowIter {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) : ℕ → EuclideanSpace ℂ (Fin n)
  | 0 => x₀
  | t + 1 =>
    wirtingerFlowIter v b μ x₀ t - μ • phaseQuarticGrad v b (wirtingerFlowIter v b μ x₀ t)

/-- Definitional unfolding of `Optimization.wirtingerFlowIter` via `Nat.iterate`. -/
theorem wirtingerFlowIter_def {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) (t : ℕ) :
    wirtingerFlowIter v b μ x₀ t = (fun x ↦ x - μ • phaseQuarticGrad v b x)^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wirtingerFlowIter, Function.iterate_succ_apply', ih]

@[simp, grind =]
theorem wirtingerFlowIter_zero {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) : wirtingerFlowIter v b μ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem wirtingerFlowIter_succ {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) (t : ℕ) :
    wirtingerFlowIter v b μ x₀ (t + 1) =
      wirtingerFlowIter v b μ x₀ t - μ • phaseQuarticGrad v b (wirtingerFlowIter v b μ x₀ t) := rfl

private lemma phaseQuarticGrad_smul {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (R : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    phaseQuarticGrad v (fun k ↦ R * b k) (R • x) = (R ^ 3) • phaseQuarticGrad v b x := by
  rw [phaseQuarticGrad_def, phaseQuarticGrad_def, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_smul_euclidean R x, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_pow, ← mul_sub, real_smul_euclidean (1 / (m : ℝ)),
    real_smul_euclidean (R ^ 3), real_smul_euclidean (1 / (m : ℝ)),
    real_smul_euclidean, real_smul_euclidean]
  simp only [smul_smul]; congr 1; push_cast; ring

/-- Homogeneous scaling equivariance of `wirtingerFlowIter` under `b ↦ R * b`, `μ ↦ μ / R²`, and
`x₀ ↦ R • x₀` for `0 < R`. -/
theorem wirtingerFlowIter_smul_pos {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) {R : ℝ} (hR : 0 < R) (t : ℕ) :
    wirtingerFlowIter v (fun k ↦ R * b k) (μ / R ^ 2) (R • x₀) t =
      R • wirtingerFlowIter v b μ x₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [wirtingerFlowIter_succ, wirtingerFlowIter_succ, ih, phaseQuarticGrad_smul, smul_smul,
      show (μ / R ^ 2) * R ^ 3 = R * μ by field_simp [hR.ne'], ← smul_smul, ← smul_sub]

private lemma phaseQuarticGrad_neg {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) : phaseQuarticGrad v b (-x) = -phaseQuarticGrad v b x := by
  rw [phaseQuarticGrad_def, phaseQuarticGrad_def, ← smul_neg, ← Finset.sum_neg_distrib]
  refine congrArg ((1 / (m : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [inner_neg_right, norm_neg, neg_smul, smul_neg]

/-- Odd sign equivariance of `wirtingerFlowIter` under `x₀ ↦ -x₀`. -/
theorem wirtingerFlowIter_neg {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) (t : ℕ) :
    wirtingerFlowIter v b μ (-x₀) t = -wirtingerFlowIter v b μ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wirtingerFlowIter_succ, wirtingerFlowIter_succ, ih, phaseQuarticGrad_neg, smul_neg]
    abel

end WirtingerFlow

/-! ### 2. Complex Gaussian Moments, Concentration, and Volumetric Net Bounds -/

section ConcentrationHelpers

/-- Integrability and Wick fourth-moment expectation for four inner products under
`properComplexGaussianMeasure 0 1`. -/
theorem four_inner_properComplexGaussianMeasure {n : ℕ}
    (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦ ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      ⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ := by
  let U : Fin 4 → EuclideanSpace ℂ (Fin n) := ![u₀, u₁, u₂, u₃]
  let L : Matrix (Fin 4) (Fin n) ℂ := Matrix.of fun a j ↦ star ((U a) j)
  have hL (a : Fin 4) (z : Fin n → ℂ) : (L *ᵥ z) a = ⟪U a, WithLp.toLp 2 z⟫_ℂ := by
    simp [L, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hG : (L * Lᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hE (a c : Fin 4) : (L * Lᴴ) a c = ⟪U a, U c⟫_ℂ := by
    simp [L, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ) Matrix.PosSemidef.one L 0
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mul_one] at hmap
  let f : Fin 2 → Fin 4 := ![0, 2]
  let g : Fin 2 → Fin 4 := ![1, 3]
  have hrew (w : Fin 4 → ℂ) :
      (∏ i : Fin 2, (w (f i) - 0)) * ∏ j : Fin 2, star (w (g j) - 0) =
      w 0 * star (w 1) * w 2 * star (w 3) := by
    simp only [Fin.prod_univ_two, sub_zero, f, g,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hInt : Integrable (fun w : Fin 4 → ℂ ↦ w 0 * star (w 1) * w 2 * star (w 3))
      (properComplexGaussianMeasure (0 : Fin 4 → ℂ) (L * Lᴴ)) := by
    simpa only [Pi.zero_apply, hrew] using
      integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
        (0 : Fin 4 → ℂ) (L * Lᴴ) Finset.univ Finset.univ f g 0 0
  have hIntVal : ∫ w : Fin 4 → ℂ, w 0 * star (w 1) * w 2 * star (w 3)
      ∂properComplexGaussianMeasure (0 : Fin 4 → ℂ) (L * Lᴴ) =
      ⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ := by
    have hperm := integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
      (0 : Fin 4 → ℂ) hG f g
    simp only [Pi.zero_apply, hrew] at hperm
    rw [hperm, Matrix.permanent_succ_column _ 0, Fin.sum_univ_two,
      Matrix.permanent_unique, Matrix.permanent_unique]
    change (L * Lᴴ) 0 1 * (L * Lᴴ) 2 3 + (L * Lᴴ) 2 1 * (L * Lᴴ) 0 3 = _
    rw [hE, hE, hE, hE]
    have hU : U 0 = u₀ ∧ U 1 = u₁ ∧ U 2 = u₂ ∧ U 3 = u₃ := ⟨rfl, rfl, rfl, rfl⟩
    rw [hU.1, hU.2.1, hU.2.2.1, hU.2.2.2]
    ring
  rw [← hmap] at hInt
  have hU : U 0 = u₀ ∧ U 1 = u₁ ∧ U 2 = u₂ ∧ U 3 = u₃ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · have hInt' := (integrable_map_measure hInt.aestronglyMeasurable (by fun_prop)).mp hInt
    simpa only [Function.comp_def, hL, hU.1, hU.2.1, hU.2.2.1, hU.2.2.2] using hInt'
  · calc ∫ z : Fin n → ℂ, ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
          ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ
          ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1
        = ∫ z : Fin n → ℂ, (L *ᵥ z) 0 * star ((L *ᵥ z) 1) * (L *ᵥ z) 2 * star ((L *ᵥ z) 3)
            ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 := by simp_rw [hL]; rfl
      _ = ∫ w : Fin 4 → ℂ, w 0 * star (w 1) * w 2 * star (w 3)
            ∂Measure.map (fun z ↦ L *ᵥ z) (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) :=
          (integral_map (by fun_prop) hInt.aestronglyMeasurable).symm
      _ = ∫ w : Fin 4 → ℂ, w 0 * star (w 1) * w 2 * star (w 3)
            ∂properComplexGaussianMeasure (0 : Fin 4 → ℂ) (L * Lᴴ) := by rw [hmap]
      _ = ⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ := hIntVal

private lemma integrable_re_four_inner {n : ℕ} (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦ (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) := by
  simpa only [RCLike.re_eq_complex_re] using
    (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).1.re

private lemma integral_re_four_inner {n : ℕ} (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    ∫ z : Fin n → ℂ, (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      (⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ).re := by
  simpa only [RCLike.re_eq_complex_re, (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).2]
    using integral_re (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).1

/-- Expectation of an i.i.d. `Fin m` coordinate sum under `Measure.pi (fun _ ↦ μ)`. -/
theorem integral_sum_pi_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ}
    {g : α → E} (hg : Integrable g μ) :
    ∫ v : Fin m → α, (∑ k : Fin m, g (v k)) ∂Measure.pi (fun _ : Fin m ↦ μ) =
      (m : ℝ) • ∫ z, g z ∂μ := by
  have hk (k : Fin m) : MeasurePreserving (fun v : Fin m → α ↦ v k)
      (Measure.pi fun _ : Fin m ↦ μ) μ := measurePreserving_eval _ k
  have hint (k : Fin m) : Integrable (fun v : Fin m → α ↦ g (v k))
      (Measure.pi fun _ : Fin m ↦ μ) := (hk k).integrable_comp_of_integrable hg
  have hcomp (k : Fin m) : ∫ v : Fin m → α, g (v k) ∂Measure.pi (fun _ : Fin m ↦ μ) =
      ∫ z, g z ∂μ := by
    have hmap := (hk k).map_eq
    have h1 := integral_map (hk k).measurable.aemeasurable (hmap ▸ hg.aestronglyMeasurable)
    rw [hmap] at h1; exact h1.symm
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma map_norm_inner_sq_unit {n : ℕ} {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) :
    (properComplexGaussianMeasure (0 : Fin n → ℂ) 1).map
      (fun z ↦ ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) = expMeasure 1 := by
  let L : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j ↦ star (u j)
  have hLL : L * (1 : Matrix (Fin n) (Fin n) ℂ) * Lᴴ = 1 := by
    ext a c; fin_cases a; fin_cases c
    have h1 : ∑ j : Fin n, star (u j) * u j = 1 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, mul_comm] using
        (by rw [inner_self_eq_norm_sq_to_K, hu]; simp : ⟪u, u⟫_ℂ = 1)
    simpa [L, Matrix.mul_one, Matrix.mul_apply, Complex.star_def] using h1
  have h1 := map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ) Matrix.PosSemidef.one L 0
  rw [Matrix.mulVec_zero, add_zero, hLL] at h1
  have h2 := map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
    Measure.map_id'] at h2
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  convert h2 using 2; ext z; simp [L, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- Integrability and `k!`-moment identity for `(‖⟪u, z⟫_ℂ‖²)^k` when `‖u‖ = 1` under
`properComplexGaussianMeasure 0 1`. -/
theorem norm_inner_even_pow_gaussian {n : ℕ} {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1)
    (k : ℕ) :
    Integrable (fun z : Fin n → ℂ ↦ (‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ k)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, (‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ k
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 = (Nat.factorial k : ℝ) := by
  have hi := integrable_pow_expMeasure one_pos k; have hm := integral_pow_expMeasure one_pos k
  rw [one_pow, div_one] at hm; rw [← map_norm_inner_sq_unit hu] at hi hm
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable (by fun_prop)).mp hi,
    (integral_map (by fun_prop) hi.aestronglyMeasurable).symm.trans hm⟩

private lemma exists_unit_norm_inner_sq {n : ℕ} {y : EuclideanSpace ℂ (Fin n)} (hy0 : y ≠ 0) :
    ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧
      ∀ z : Fin n → ℂ, ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 = ‖y‖ ^ 2 * ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨(‖y‖⁻¹ : ℝ) • y, by
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne'],
    fun z ↦ ?_⟩
  conv_lhs => rw [show y = ‖y‖ • ((‖y‖⁻¹ : ℝ) • y) by simp [smul_smul, mul_inv_cancel₀ hyn.ne'],
    real_smul_euclidean, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hyn.le, mul_pow]

private lemma norm_inner_even_pow_le {n : ℕ} {y : EuclideanSpace ℂ (Fin n)} (hy : ‖y‖ ≤ 1)
    (k : ℕ) :
    Integrable (fun z : Fin n → ℂ ↦ (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ k)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ k
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 ≤ (Nat.factorial k : ℝ) := by
  by_cases hy0 : y = 0
  · subst hy0; refine ⟨by simp, ?_⟩; rcases k with _ | k <;> simp
  · obtain ⟨u, hu, hpt⟩ := exists_unit_norm_inner_sq hy0
    have hm := norm_inner_even_pow_gaussian hu k; simp_rw [hpt, mul_pow]
    refine ⟨hm.1.const_mul _, ?_⟩
    rw [integral_const_mul, hm.2]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (by nlinarith [norm_nonneg y]))

/-- Integrability and closed-form MGF `(1 - t)⁻¹` of `‖⟪u, z⟫_ℂ‖²` (`t < 1`) for unit `u`. -/
theorem exp_mul_norm_inner_sq_gaussian {n : ℕ} {u : EuclideanSpace ℂ (Fin n)}
    (hu : ‖u‖ = 1) {t : ℝ} (ht : t < 1) :
    Integrable (fun z : Fin n → ℂ ↦ Real.exp (t * ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2))
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, Real.exp (t * ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 = 1 / (1 - t) := by
  have hi := (integrable_exp_mul_expMeasure_iff one_pos).mpr ht
  have hm : ∫ x : ℝ, Real.exp (t * x) ∂expMeasure 1 = 1 / (1 - t) := by
    simpa only [mgf, id] using mgf_id_expMeasure one_pos ht
  rw [← map_norm_inner_sq_unit hu] at hi hm
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable (by fun_prop)).mp hi,
    (integral_map (by fun_prop) hi.aestronglyMeasurable).symm.trans hm⟩

private lemma exp_quarter_norm_inner_sq_le {n : ℕ} {y : EuclideanSpace ℂ (Fin n)} (hy : ‖y‖ ≤ 1) :
    Integrable (fun z : Fin n → ℂ ↦ Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4))
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4)
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 ≤ 4 / 3 := by
  by_cases hy0 : y = 0
  · subst hy0; simp; norm_num
  · obtain ⟨u, hu, hpt⟩ := exists_unit_norm_inner_sq hy0
    have hm := exp_mul_norm_inner_sq_gaussian hu (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 / 4 < 1)
    have hpt' (z : Fin n → ℂ) : ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4 =
        (‖y‖ ^ 2 / 4) * ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by rw [hpt]; ring
    simp_rw [hpt']; refine ⟨hm.1, hm.2.le.trans ?_⟩
    rw [div_le_div_iff₀ (by nlinarith [norm_nonneg y]) (by norm_num)]; nlinarith [norm_nonneg y]

/-- Exact exponential tail `ℙ(‖⟪u, z⟫_ℂ‖² > τ) = exp(-τ)` for unit `u` and `0 ≤ τ` under
`properComplexGaussianMeasure 0 1`. -/
theorem measureReal_norm_inner_sq_gt {n : ℕ} {u : EuclideanSpace ℂ (Fin n)}
    (hu : ‖u‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
      {z | τ < ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2} = Real.exp (-τ) := by
  have h := congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi τ)) (map_norm_inner_sq_unit hu)
  rwa [map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    measureReal_Ioi_expMeasure one_pos τ, ite_eq_left hτ, one_mul] at h

private lemma exp_le_one_add_add_sq_mul_exp_max (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp (max u 0) := by
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have hb := Complex.norm_exp_sub_one_sub_id_le (show ‖(u : ℂ)‖ ≤ 1 by simpa using hu1)
    have hc : Complex.exp (u : ℂ) - 1 - (u : ℂ) = ((Real.exp u - 1 - u : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs] at hb
    rw [show ‖(u : ℂ)‖ ^ 2 = u ^ 2 by simp [sq_abs]] at hb
    have hmul : u ^ 2 ≤ u ^ 2 * Real.exp (max u 0) :=
      le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp (le_max_right u 0))
    linarith [(abs_le.mp hb).2]
  · rcases lt_abs.mp hu1 with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith [Real.exp_pos u, mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ u ^ 2)
        (Real.exp_pos u).le]
    · rw [max_eq_right (by linarith), Real.exp_zero, mul_one]
      nlinarith [Real.exp_le_one_iff.mpr (by linarith : u ≤ 0)]

/-- Chebyshev concentration for the empirical average of `m` i.i.d. square-integrable variables
under `Measure.pi (fun _ ↦ μ)`. -/
theorem chebyshev_avg_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf2 : Integrable (fun a ↦ (f a) ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin m ↦ μ)).real
      {v : Fin m → α | ε ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, f (v k)) - ∫ a, f a ∂μ|} ≤
      (∫ a, (f a) ^ 2 ∂μ) / ((m : ℝ) * ε ^ 2) := by
  have hf_mem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_meas).mpr hf2
  let X (k : Fin m) (v : Fin m → α) : ℝ := f (v k)
  let S (v : Fin m → α) : ℝ := (1 / (m : ℝ)) * ∑ k : Fin m, X k v
  have hX_mp (k : Fin m) := measurePreserving_eval (fun _ : Fin m ↦ μ) k
  have hX_mem (k : Fin m) := hf_mem.comp_measurePreserving (hX_mp k)
  have hsum_mem : ∀ s : Finset (Fin m), MemLp (∑ k ∈ s, X k) 2 (Measure.pi fun _ : Fin m ↦ μ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hX_mem a).add ih
  have hS_eq : S = fun v ↦ (1 / (m : ℝ)) * (∑ k : Fin m, X k) v := by ext v; simp [S]
  have hS_mem : MemLp S 2 (Measure.pi fun _ : Fin m ↦ μ) := by
    rw [hS_eq]; exact (hsum_mem Finset.univ).const_mul _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_mean : ∫ v, S v ∂Measure.pi (fun _ : Fin m ↦ μ) = ∫ a, f a ∂μ := by
    dsimp only [S, X]
    rw [integral_const_mul, integral_sum_pi_const μ (memLp_one_iff_integrable.mp
      (hf_mem.mono_exponent one_le_two)), smul_eq_mul]
    field_simp [hm_pos.ne']
  have hind := iIndepFun_pi (fun _ : Fin m ↦ hf_meas.aemeasurable)
  have hvar_S : variance S (Measure.pi fun _ : Fin m ↦ μ) ≤ (∫ a, (f a) ^ 2 ∂μ) / (m : ℝ) := by
    rw [hS_eq, variance_const_mul,
      IndepFun.variance_sum (s := Finset.univ) (X := X) (fun k _ ↦ hX_mem k)
        (fun i _ j _ hij ↦ hind.indepFun hij)]
    have hvk (k : Fin m) : variance (X k) (Measure.pi fun _ : Fin m ↦ μ) ≤ ∫ a, (f a) ^ 2 ∂μ := by
      have hveq := variance_map (by rw [(hX_mp k).map_eq]; exact hf_meas.aemeasurable)
        (hX_mp k).measurable.aemeasurable
      rw [(hX_mp k).map_eq] at hveq
      exact hveq.symm.trans_le (variance_le_expectation_sq hf_meas)
    calc (1 / (m : ℝ)) ^ 2 * ∑ k : Fin m, variance (X k) (Measure.pi fun _ : Fin m ↦ μ)
        ≤ (1 / (m : ℝ)) ^ 2 * ∑ _k : Fin m, ∫ a, (f a) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hvk k) (sq_nonneg _)
      _ = (∫ a, (f a) ^ 2 ∂μ) / (m : ℝ) := by simp; field_simp [hm_pos.ne']
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hS_mem hε)
  rw [← measureReal_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    hS_mean] at hreal
  exact hreal.trans ((div_le_div_of_nonneg_right hvar_S (sq_nonneg ε)).trans_eq (div_div _ _ _))

/-- Two-sided Chernoff tail bound for sums of independent random variables under `Measure.pi`. -/
theorem chernoff_abs_sum_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} {W : Fin m → α → ℝ} {v : Fin m → ℝ} {t R : ℝ} (ht : 0 < t)
    (hpos : ∀ k : Fin m, Integrable (fun a ↦ Real.exp (t * W k a)) μ ∧
      ∫ a, Real.exp (t * W k a) ∂μ ≤ Real.exp (v k * t ^ 2))
    (hneg : ∀ k : Fin m, Integrable (fun a ↦ Real.exp (-t * W k a)) μ ∧
      ∫ a, Real.exp (-t * W k a) ∂μ ≤ Real.exp (v k * t ^ 2)) :
    (Measure.pi (fun _ : Fin m ↦ μ)).real {x : Fin m → α | R ≤ |∑ k : Fin m, W k (x k)|} ≤
      2 * Real.exp ((∑ k : Fin m, v k) * t ^ 2 - t * R) := by
  have hone {W' : Fin m → α → ℝ}
      (hW' : ∀ k : Fin m, Integrable (fun a ↦ Real.exp (t * W' k a)) μ ∧
        ∫ a, Real.exp (t * W' k a) ∂μ ≤ Real.exp (v k * t ^ 2)) :
      (Measure.pi (fun _ : Fin m ↦ μ)).real {x : Fin m → α | R ≤ ∑ k : Fin m, W' k (x k)} ≤
        Real.exp ((∑ k : Fin m, v k) * t ^ 2 - t * R) := by
    have hmean : ∫ x : Fin m → α, (∏ k : Fin m, Real.exp (t * W' k (x k)))
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ Real.exp ((∑ k : Fin m, v k) * t ^ 2) := by
      rw [integral_fintype_prod_eq_prod (E := fun _ : Fin m ↦ α)
        (fun k a ↦ Real.exp (t * W' k a))]
      calc ∏ k : Fin m, ∫ a, Real.exp (t * W' k a) ∂μ
          ≤ ∏ k : Fin m, Real.exp (v k * t ^ 2) := by
            gcongr with k _
            exact (hW' k).2
        _ = Real.exp ((∑ k : Fin m, v k) * t ^ 2) := by rw [← Real.exp_sum, Finset.sum_mul]
    have hset : {x : Fin m → α | R ≤ ∑ k : Fin m, W' k (x k)} ⊆
        {x : Fin m → α | Real.exp (t * R) ≤ ∏ k : Fin m, Real.exp (t * W' k (x k))} := by
      intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [← Real.exp_sum, ← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by gcongr)
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Integrable.fintype_prod_dep fun k ↦ (hW' k).1) (Real.exp (t * R))
    have hexp := mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_left (measureReal_mono hset) (Real.exp_pos _).le).trans hmk).trans
        hmean) (Real.exp_pos (-(t * R))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add, show -(t * R) + (∑ k, v k) * t ^ 2 = (∑ k, v k) * t ^ 2 - t * R by ring]
      at hexp
  have hsub : {x : Fin m → α | R ≤ |∑ k : Fin m, W k (x k)|} ⊆
      {x : Fin m → α | R ≤ ∑ k : Fin m, W k (x k)} ∪
        {x : Fin m → α | R ≤ ∑ k : Fin m, (-W k (x k))} := by
    intro x hx; rw [Set.mem_union]; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib] at hx ⊢
    exact le_abs.mp hx
  have hneg' (k : Fin m) : Integrable (fun a ↦ Real.exp (t * -W k a)) μ ∧
      ∫ a, Real.exp (t * -W k a) ∂μ ≤ Real.exp (v k * t ^ 2) := by
    simpa only [mul_neg, neg_mul] using hneg k
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith [hone hpos, hone hneg'])

private lemma mgf_of_sub_exp_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {W E : α → ℝ} {τ V₀ s : ℝ} (hτ : 1 ≤ τ)
    (hW_int : Integrable W μ) (hW_zero : ∫ a, W a ∂μ = 0)
    (hE_nn : ∀ a, 0 ≤ E a) (hW_bd : ∀ a, |W a| ≤ τ * (1 + E a))
    (hdom_exp : Integrable (fun a ↦ Real.exp (E a / 4)) μ)
    (hV_int : Integrable (fun a ↦ (W a) ^ 2 * Real.exp (E a / 8)) μ)
    (hV_le : ∫ a, (W a) ^ 2 * Real.exp (E a / 8) ∂μ ≤ V₀) (hs : |s| ≤ 1 / (8 * τ)) :
    Integrable (fun a ↦ Real.exp (s * W a)) μ ∧
      ∫ a, Real.exp (s * W a) ∂μ ≤ Real.exp (3 * V₀ * s ^ 2) := by
  have hmax (a : α) : max (s * W a) 0 ≤ 1 / 8 + E a / 8 := by
    refine max_le ?_ (by linarith [hE_nn a])
    have hs_tau : |s| * τ ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ τ)).trans_eq (by field_simp)
    calc s * W a ≤ |s| * |W a| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |s| * (τ * (1 + E a)) := mul_le_mul_of_nonneg_left (hW_bd a) (abs_nonneg s)
      _ = (|s| * τ) * (1 + E a) := by ring
      _ ≤ (1 / 8) * (1 + E a) := mul_le_mul_of_nonneg_right hs_tau (by linarith [hE_nn a])
      _ = 1 / 8 + E a / 8 := by ring
  have hint : Integrable (fun a ↦ Real.exp (s * W a)) μ :=
    (hdom_exp.const_mul (Real.exp (1 / 8))).mono'
      (hW_int.aestronglyMeasurable.const_mul s).aemeasurable.exp.aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.mpr ((le_max_left _ 0).trans
          ((hmax a).trans (by linarith [hE_nn a]))))
  refine ⟨hint, ?_⟩
  have he8 : Real.exp (1 / 8 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans Real.exp_one_lt_three.le
  have hpt (a : α) : Real.exp (s * W a) ≤
      1 + (s * W a + (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8))) := by
    have h2 : Real.exp (max (s * W a) 0) ≤ 3 * Real.exp (E a / 8) :=
      (Real.exp_le_exp.mpr (hmax a)).trans
        ((Real.exp_add _ _).trans_le (mul_le_mul_of_nonneg_right he8 (Real.exp_pos _).le))
    have h3 := (mul_le_mul_of_nonneg_left h2 (sq_nonneg (s * W a))).trans_eq
      (by ring : (s * W a) ^ 2 * (3 * Real.exp (E a / 8)) =
        (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))
    linarith [exp_le_one_add_add_sq_mul_exp_max (s * W a), h3]
  have h1_int : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const 1
  have hsW_int : Integrable (fun a ↦ s * W a) μ := hW_int.const_mul s
  have h3V_int : Integrable (fun a ↦ (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8))) μ :=
    hV_int.const_mul (3 * s ^ 2)
  calc ∫ a, Real.exp (s * W a) ∂μ
      ≤ ∫ a, (1 + (s * W a + (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))) ∂μ :=
        integral_mono hint (h1_int.add (hsW_int.add h3V_int)) hpt
    _ = 1 + (3 * s ^ 2) * ∫ a, (W a) ^ 2 * Real.exp (E a / 8) ∂μ := by
        rw [integral_add (f := fun _ ↦ (1 : ℝ))
            (g := fun a ↦ s * W a + (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))
            h1_int (hsW_int.add h3V_int),
          integral_add (f := fun a ↦ s * W a)
            (g := fun a ↦ (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))
            hsW_int h3V_int,
          integral_const, smul_eq_mul, probReal_univ, mul_one,
          integral_const_mul, hW_zero, mul_zero, zero_add, integral_const_mul]
    _ ≤ 1 + 3 * V₀ * s ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ 3 * s ^ 2)]
    _ ≤ Real.exp (3 * V₀ * s ^ 2) := by linarith [Real.add_one_le_exp (3 * V₀ * s ^ 2)]

private lemma finrank_real_complexEuclidean (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have h2 : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), h2, finrank_euclideanSpace_fin]

/-- Existence of a `(1/4)`-net of cardinality at most `9^(2n)` inside the closed unit ball of any
real submodule `W ≤ EuclideanSpace ℂ (Fin n)`. -/
theorem exists_quarter_net_complex_submodule {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℂ (Fin n))) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin n)), (∀ y ∈ N, y ∈ W ∧ ‖y‖ ≤ 1) ∧
      (∀ x ∈ W, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4) ∧ (N.card : ℝ) ≤ (9 : ℝ) ^ (2 * n) := by
  classical
  obtain ⟨N₀, hball₀, hcov₀, hcard₀⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := W) (x := (0 : W)) (r := 1) (ε := (1 / 4 : ℝ≥0)) (by norm_num) Set.Subset.rfl
  refine ⟨N₀.image Subtype.val, fun y hy ↦ ?_, fun x hxW hxn ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact ⟨z.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hball₀ hz⟩
  · obtain ⟨z, hzN₀, hzdist⟩ := hcov₀ (Metric.mem_closedBall.mpr (by
      simpa [dist_zero_right] using hxn : dist (⟨x, hxW⟩ : W) 0 ≤ 1))
    refine ⟨z.1, Finset.mem_image_of_mem _ hzN₀, ?_⟩
    have hd : edist (⟨x, hxW⟩ : W) z ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := hzdist
    rwa [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist, dist_eq_norm] at hd
  · rw [show (1 + 2 * ((1 : ℝ≥0) : ℝ) / ((1 / 4 : ℝ≥0) : ℝ) : ℝ) = 9 by norm_num] at hcard₀
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (hcard₀.trans (pow_le_pow_right₀
      (by norm_num) ((Submodule.finrank_le W).trans_eq (finrank_real_complexEuclidean n))))

/-- Uniform unit-ball bound `|L x| ≤ 2 B₀` for a continuous real-linear functional `L` bounded by
`B₀` on a `(1/4)`-net of `W ∩ B(0, 1)`. -/
theorem abs_linear_le_two_mul_of_quarter_net {n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℂ (Fin n))} {N : Finset (EuclideanSpace ℂ (Fin n))}
    (hmem : ∀ y ∈ N, y ∈ W ∧ ‖y‖ ≤ 1)
    (hcov : ∀ x ∈ W, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    (L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) {B₀ : ℝ} (hnet : ∀ y ∈ N, |L y| ≤ B₀) :
    ∀ x ∈ W, ‖x‖ ≤ 1 → |L x| ≤ 2 * B₀ := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := (W : Set _) ∩ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).inter_left
    W.isClosed_of_finiteDimensional
  obtain ⟨x_star, hxK, hmax⟩ := hK.exists_isMaxOn ⟨0, W.zero_mem, Metric.mem_closedBall_self
    zero_le_one⟩ (continuous_abs.comp L.continuous).continuousOn
  obtain ⟨y, hyN, hdist⟩ := hcov x_star hxK.1 (by simpa [Metric.mem_closedBall] using hxK.2)
  have hdK : (4 : ℝ) • (x_star - y) ∈ K := ⟨W.smul_mem _ (W.sub_mem hxK.1 (hmem y hyN).1),
    Metric.mem_closedBall.mpr (by rw [dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith)⟩
  have h4 : 4 * |L (x_star - y)| ≤ |L x_star| := by
    have hm : |L ((4 : ℝ) • (x_star - y))| ≤ |L x_star| := hmax hdK
    rwa [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hm
  have htri : |L x_star| ≤ |L y| + |L (x_star - y)| := by
    simpa only [← map_add, add_sub_cancel] using abs_add_le (L y) (L (x_star - y))
  have hle : |L x_star| ≤ 2 * B₀ := by linarith [hnet y hyN, abs_nonneg (L x_star)]
  exact fun x hxW hxn ↦ (hmax ⟨hxW, Metric.mem_closedBall.mpr (by simpa using hxn)⟩).trans hle

/-- Uniform unit-ball bound `|B x x| ≤ 2 B₀` for a continuous symmetric real-bilinear form `B`
bounded by `B₀` on a `(1/4)`-net of `W ∩ B(0, 1)`. -/
theorem abs_symmBilin_le_two_mul_of_quarter_net {n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℂ (Fin n))} {N : Finset (EuclideanSpace ℂ (Fin n))}
    (hmem : ∀ y ∈ N, y ∈ W ∧ ‖y‖ ≤ 1)
    (hcov : ∀ x ∈ W, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    {B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ}
    (hcont : Continuous fun x ↦ B x x) (hzero : B 0 0 = 0)
    (hsub : ∀ u d, B u u - B d d = B (u - d) u + B d (u - d))
    (hpol : ∀ a c, B a c = (B (a + c) (a + c) - B (a - c) (a - c)) / 4)
    (hsmul : ∀ (r : ℝ) u w, B (r • u) w = r * B u w ∧ B u (r • w) = r * B u w)
    {B₀ : ℝ} (hnet : ∀ y ∈ N, |B y y| ≤ B₀) :
    ∀ x ∈ W, ‖x‖ ≤ 1 → |B x x| ≤ 2 * B₀ := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := (W : Set _) ∩ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).inter_left
    W.isClosed_of_finiteDimensional
  obtain ⟨x_star, hxK, hmax⟩ := hK.exists_isMaxOn ⟨0, W.zero_mem, Metric.mem_closedBall_self
    zero_le_one⟩ (continuous_abs.comp hcont).continuousOn
  set M_star : ℝ := |B x_star x_star|
  obtain ⟨y, hyN, hdist⟩ := hcov x_star hxK.1 (by simpa [Metric.mem_closedBall] using hxK.2)
  have hbilin (a c : EuclideanSpace ℂ (Fin n)) (ha : a ∈ K) (hc : c ∈ K) : |B a c| ≤ M_star := by
    have hsq (z : EuclideanSpace ℂ (Fin n)) (hzW : z ∈ W) : |B z z| ≤ M_star * ‖z‖ ^ 2 := by
      by_cases hz0 : z = 0
      · simp [hz0, hzero]
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hm : |B ((‖z‖⁻¹ : ℝ) • z) ((‖z‖⁻¹ : ℝ) • z)| ≤ M_star :=
          hmax ⟨W.smul_mem _ hzW, Metric.mem_closedBall.mpr
            (by simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le),
              inv_mul_cancel₀ hzpos.ne'])⟩
        rw [(hsmul _ _ _).1, (hsmul _ _ _).2, ← mul_assoc, ← sq, inv_pow, abs_mul,
          abs_of_pos (by positivity : 0 < (‖z‖ ^ 2)⁻¹)] at hm
        exact ((by field_simp [hzpos.ne'] : |B z z| = ((‖z‖ ^ 2)⁻¹ * |B z z|) * ‖z‖ ^ 2).trans_le
          (mul_le_mul_of_nonneg_right hm (sq_nonneg _)))
    have hna : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall] using ha.2
    have hnc : ‖c‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hc.2
    have hpar : ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 ≤ 4 := by
      have hp := parallelogram_law_with_norm ℂ a c
      nlinarith [norm_nonneg a, norm_nonneg c, sq_nonneg (1 - ‖a‖), sq_nonneg (1 - ‖c‖)]
    have h1 := hsq (a + c) (W.add_mem ha.1 hc.1); have h2 := hsq (a - c) (W.sub_mem ha.1 hc.1)
    rw [hpol a c, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hab : |B (a + c) (a + c) - B (a - c) (a - c)| ≤ 4 * M_star := by
      calc |B (a + c) (a + c) - B (a - c) (a - c)|
          ≤ |B (a + c) (a + c)| + |B (a - c) (a - c)| := abs_sub _ _
        _ ≤ M_star * ‖a + c‖ ^ 2 + M_star * ‖a - c‖ ^ 2 := add_le_add h1 h2
        _ = M_star * (‖a + c‖ ^ 2 + ‖a - c‖ ^ 2) := by ring
        _ ≤ M_star * 4 := mul_le_mul_of_nonneg_left hpar (abs_nonneg _)
        _ = 4 * M_star := by ring
    linarith
  have hyK : y ∈ K := ⟨(hmem y hyN).1, Metric.mem_closedBall.mpr (by simpa using (hmem y hyN).2)⟩
  have hdK : (4 : ℝ) • (x_star - y) ∈ K := ⟨W.smul_mem _ (W.sub_mem hxK.1 (hmem y hyN).1),
    Metric.mem_closedBall.mpr (by rw [dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith)⟩
  have hb1 := hbilin ((4 : ℝ) • (x_star - y)) x_star hdK hxK
  have hb2 := hbilin y ((4 : ℝ) • (x_star - y)) hyK hdK
  rw [(hsmul 4 _ _).1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb1
  rw [(hsmul 4 _ _).2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb2
  have htri : M_star ≤ |B y y| + |B x_star x_star - B y y| := by
    simpa only [M_star, add_sub_cancel] using abs_add_le (B y y) (B x_star x_star - B y y)
  have hsub_le : |B x_star x_star - B y y| ≤ M_star / 2 := by
    rw [hsub x_star y]; exact (abs_add_le _ _).trans (by linarith)
  have hM : M_star ≤ 2 * B₀ := by linarith [hnet y hyN]
  exact fun x hxW hxn ↦ (hmax ⟨hxW, Metric.mem_closedBall.mpr (by simpa using hxn)⟩).trans hM

private lemma abs_sub_integral_truncated_le {n : ℕ} {u₀ : EuclideanSpace ℂ (Fin n)}
    (hu₀ : ‖u₀‖ = 1) {τ V₂ : ℝ} (hτ : 0 ≤ τ) {F : (Fin n → ℂ) → ℝ}
    (hF_int : Integrable F (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hF_sq : Integrable (fun z ↦ (F z) ^ 2) (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hV₂ : ∫ z, (F z) ^ 2 ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 ≤ V₂) :
    let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    let X : (Fin n → ℂ) → ℝ := fun z ↦ if ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ then F z else 0
    Integrable X μ ∧ |∫ z, F z ∂μ - ∫ z, X z ∂μ| ≤ ((V₂ + 1) / 2) * Real.exp (-τ / 2) := by
  intro μ X
  let A : Set (Fin n → ℂ) := {z | τ < ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2}
  have hA : MeasurableSet A := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hX_int : Integrable X μ := by
    rw [show X = Aᶜ.indicator F from funext fun z ↦ by simp [X, A, Set.indicator_apply, not_lt]]
    exact hF_int.indicator hA.compl
  refine ⟨hX_int, ?_⟩
  have hdiff : (fun z ↦ |F z - X z|) = A.indicator (fun z ↦ |F z|) := by
    ext z; simp only [X, A, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2 <;> [linarith; simp; simp; linarith]
  have hdom (z : Fin n → ℂ) : A.indicator (fun z ↦ |F z|) z ≤
      (Real.exp (-τ / 2) / 2) * (F z) ^ 2 +
        (Real.exp (τ / 2) / 2) * A.indicator (fun _ ↦ (1 : ℝ)) z := by
    by_cases hz : z ∈ A
    · simp only [Set.indicator_of_mem hz]
      have h2 := two_mul_le_add_sq (|F z| * Real.exp (-τ / 4)) (Real.exp (τ / 4))
      rw [mul_pow, sq_abs, show Real.exp (-τ / 4) ^ 2 = Real.exp (-τ / 2) by
          rw [sq, ← Real.exp_add]; congr 1; ring,
        show Real.exp (τ / 4) ^ 2 = Real.exp (τ / 2) by rw [sq, ← Real.exp_add]; congr 1; ring,
        mul_assoc, mul_assoc, show Real.exp (-τ / 4) * Real.exp (τ / 4) = 1 by
          rw [← Real.exp_add, show -τ / 4 + τ / 4 = 0 by ring, Real.exp_zero], mul_one] at h2
      linarith
    · simp only [Set.indicator_of_notMem hz, mul_zero, add_zero]
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le zero_le_two) (sq_nonneg _)
  have hint1 : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ := (integrable_const 1).indicator hA
  calc |∫ z, F z ∂μ - ∫ z, X z ∂μ|
      = |∫ z, (F z - X z) ∂μ| := by rw [integral_sub hF_int hX_int]
    _ ≤ ∫ z, |F z - X z| ∂μ := abs_integral_le_integral_abs
    _ = ∫ z, A.indicator (fun z ↦ |F z|) z ∂μ := by rw [hdiff]
    _ ≤ ∫ z, ((Real.exp (-τ / 2) / 2) * (F z) ^ 2 +
          (Real.exp (τ / 2) / 2) * A.indicator (fun _ ↦ (1 : ℝ)) z) ∂μ :=
        integral_mono (hF_int.abs.indicator hA) ((hF_sq.const_mul _).add (hint1.const_mul _)) hdom
    _ = (Real.exp (-τ / 2) / 2) * ∫ z, (F z) ^ 2 ∂μ + (Real.exp (τ / 2) / 2) * μ.real A := by
        rw [integral_add (hF_sq.const_mul _) (hint1.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ (Real.exp (-τ / 2) / 2) * V₂ + (Real.exp (τ / 2) / 2) * Real.exp (-τ) := by
        gcongr; exact (measureReal_norm_inner_sq_gt hu₀ hτ).le
    _ = ((V₂ + 1) / 2) * Real.exp (-τ / 2) := by
        have hmul : Real.exp (τ / 2) * Real.exp (-τ) = Real.exp (-τ / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith

private lemma half_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt zero_lt_two]
    have : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
  exact hlog2.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn))

private lemma five_lt_log_of_243_le {m : ℕ} (hm : (243 : ℝ) ≤ m) : (5 : ℝ) < Real.log m := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hexp5 : Real.exp 5 = (Real.exp 1) ^ 5 := by simp [← Real.exp_nat_mul]
  have h3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
  linarith [show (3 : ℝ) ^ 5 = 243 by norm_num]

private lemma log_ratio_split_bound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ C > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m →
      C * (n : ℝ) * (Real.log n) ^ (2 * k - 1) ≤ (m : ℝ) →
      (243 : ℝ) ≤ (m : ℝ) ∧ (n : ℝ) ≤ (m : ℝ) ∧
        A₀ * ((n : ℝ) + Real.log (m : ℝ)) ≤ (m : ℝ) / (Real.log (m : ℝ)) ^ k := by
  let B₀ : ℝ := max 1 (40 * A₀); let κ : ℝ := 4 * (2 * max (Real.log B₀) 0 + 1)
  refine ⟨max 972 (2 * κ ^ 2 * A₀ * (1 + κ)), by positivity, fun {n m} hn hm hC ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn := half_lt_log_of_two_le hn
  have hpow_n : (1 / 8 : ℝ) ≤ (Real.log n) ^ (2 * k - 1) := by
    have hp : (1 / 2 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ (2 * k - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at hp; exact hp.trans (pow_le_pow_left₀ (by norm_num) hlogn.le _)
  have hC1 : (972 : ℝ) ≤ max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) := le_max_left _ _
  have hm_ge_n : (n : ℝ) ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) * (1 / 8) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpow_n (by positivity :
      0 ≤ max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) * (n : ℝ))]
  have hm243 : (243 : ℝ) ≤ (m : ℝ) := by
    have h2 : max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) * (n : ℝ) * (1 / 8) ≤
        max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) * (n : ℝ) * (Real.log n) ^ (2 * k - 1) :=
      mul_le_mul_of_nonneg_left hpow_n (by positivity)
    nlinarith
  have hlogm5 := five_lt_log_of_243_le hm243
  refine ⟨hm243, hm_ge_n, ?_⟩
  have hB₀1 : 1 ≤ B₀ := le_max_left _ _; have hB₀40 : 40 * A₀ ≤ B₀ := le_max_right _ _
  by_cases hsplit : (m : ℝ) ≤ (B₀ * n) ^ 4
  · have hlogm_le : Real.log m ≤ κ * Real.log n := by
      have h1 : Real.log m ≤ 4 * (Real.log B₀ + Real.log n) :=
        (Real.log_le_log hm_pos hsplit).trans_eq (by
          rw [Real.log_pow, Real.log_mul (by positivity) hn_pos.ne']; norm_num)
      have h2 : Real.log B₀ ≤ 2 * max (Real.log B₀) 0 * Real.log n :=
        (le_max_left _ _).trans (by nlinarith [le_max_right (Real.log B₀) 0])
      linarith [show κ * Real.log n = 4 * (2 * max (Real.log B₀) 0 * Real.log n + Real.log n)
        by dsimp [κ]; ring]
    have hκ4 : 4 ≤ κ := by have := le_max_right (Real.log B₀) 0; dsimp [κ]; linarith
    have hlogm_pow : (Real.log m) ^ k ≤ κ ^ 2 * (Real.log n) ^ k :=
      (pow_le_pow_left₀ (by linarith) hlogm_le k).trans ((mul_pow _ _ _).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk2) (by positivity)))
    have hlogn_le_n : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hsum_le : (n : ℝ) + Real.log m ≤ (1 + κ) * n := by nlinarith
    have hlog_sub : (1 / 2 : ℝ) ≤ (Real.log n) ^ (k - 1) := by
      rcases eq_or_lt_of_le hk1 with rfl | _
      · norm_num
      · have : k = 2 := by omega
        subst this; simpa using hlogn.le
    have hC2 : 2 * κ ^ 2 * A₀ * (1 + κ) ≤ max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) := le_max_right _ _
    have hpow_split : (Real.log n) ^ (2 * k - 1) = (Real.log n) ^ k * (Real.log n) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [le_div_iff₀ (pow_pos (by linarith) k)]
    calc A₀ * ((n : ℝ) + Real.log m) * (Real.log m) ^ k
        ≤ (A₀ * ((1 + κ) * n)) * (κ ^ 2 * (Real.log n) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hA₀.le) hlogm_pow (by positivity)
            (by positivity)
      _ = (2 * κ ^ 2 * A₀ * (1 + κ)) * n * ((Real.log n) ^ k * (1 / 2)) := by ring
      _ ≤ max 972 (2 * κ ^ 2 * A₀ * (1 + κ)) * n * ((Real.log n) ^ k * (Real.log n) ^ (k - 1)) := by
          gcongr
      _ ≤ m := by rwa [← hpow_split]
  · push Not at hsplit
    let u := Real.sqrt (Real.sqrt m)
    have hu4 : u ^ 4 = m := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hm_pos.le]
    have hu_gt : B₀ * n < u := by
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 4; linarith
    have hu2 : 2 < u := by nlinarith only [hB₀1, hn2, hu_gt]
    have hlogm_lt : Real.log m < 4 * u := by
      have hlu := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
      rw [← hu4, Real.log_pow]; norm_num; linarith
    have hlogm_pow : (Real.log m) ^ k ≤ 16 * u ^ 2 :=
      (pow_le_pow_left₀ (by linarith) hlogm_lt.le k).trans ((mul_pow _ _ _).trans_le (mul_le_mul
        ((pow_le_pow_right₀ (by norm_num) hk2).trans_eq (by norm_num))
        (pow_le_pow_right₀ (by linarith) hk2) (by positivity) (by norm_num)))
    have hsum_le : (n : ℝ) + Real.log m ≤ 5 * u := by
      have : (n : ℝ) ≤ u := by nlinarith
      linarith
    have h80 : 80 * A₀ ≤ u :=
      (by ring : 80 * A₀ = (40 * A₀) * 2).symm ▸
        (mul_le_mul hB₀40 hn2 zero_le_two (by positivity)).trans hu_gt.le
    rw [le_div_iff₀ (pow_pos (by linarith) k)]
    calc A₀ * ((n : ℝ) + Real.log m) * (Real.log m) ^ k
        ≤ (A₀ * (5 * u)) * (16 * u ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hA₀.le) hlogm_pow (by positivity)
            (by positivity)
      _ = (80 * A₀) * u * u ^ 2 := by ring
      _ ≤ u * u * u ^ 2 := by gcongr
      _ = m := by rw [← hu4]; ring

/-- Union tail bound `ℙ(∃ r, ‖⟪u₀, w_r⟫_ℂ‖² > τ) ≤ m exp(-τ)` for `‖u₀‖ = 1` and `0 ≤ τ`. -/
theorem measureReal_exists_norm_inner_sq_gt_le {n m : ℕ}
    {u₀ : EuclideanSpace ℂ (Fin n)} (hu₀ : ‖u₀‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
      {w : Fin m → Fin n → ℂ | ¬ ∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ} ≤
      (m : ℝ) * Real.exp (-τ) := by
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  let A : Set (Fin n → ℂ) := {z | τ < ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2}
  have hA : MeasurableSet A := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hsub : {w : Fin m → Fin n → ℂ | ¬ ∀ r, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ} ⊆
      ⋃ r ∈ (Finset.univ : Finset (Fin m)), (fun w : Fin m → Fin n → ℂ ↦ w r) ⁻¹' A := by
    intro w hw; push Not at hw; rcases hw with ⟨r, hr⟩
    exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_univ r, hr⟩
  have hterm (r : Fin m) : P.real ((fun w : Fin m → Fin n → ℂ ↦ w r) ⁻¹' A) = Real.exp (-τ) := by
    rw [← map_measureReal_apply (measurable_pi_apply r) hA,
      (measurePreserving_eval (fun _ : Fin m ↦ μ) r).map_eq]
    exact measureReal_norm_inner_sq_gt hu₀ hτ
  have hm_le := measure_biUnion_finset_le (Finset.univ : Finset (Fin m)) (μ := P)
    (fun r ↦ (fun w : Fin m → Fin n → ℂ ↦ w r) ⁻¹' A)
  have hsum : P.real (⋃ r ∈ (Finset.univ : Finset (Fin m)),
      (fun w : Fin m → Fin n → ℂ ↦ w r) ⁻¹' A) ≤ ∑ r : Fin m, Real.exp (-τ) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      hm_le).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact Finset.sum_congr rfl fun r _ ↦ hterm r
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans hsum).trans_eq (by simp)

private lemma pow4_add_mul_exp_eighth_le {n : ℕ} {u₀ y : EuclideanSpace ℂ (Fin n)}
    (hu₀ : ‖u₀‖ = 1) (hy : ‖y‖ ≤ 1) {G : (Fin n → ℂ) → ℝ}
    (hG_meas : AEStronglyMeasurable G (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hbd : ∀ z, (G z) ^ 2 ≤
      c₀ * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) + c₁) :
    let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    Integrable (fun z ↦ (G z) ^ 2 * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 8)) μ ∧
    ∫ z, (G z) ^ 2 * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 8) ∂μ ≤
      (8 / 3 : ℝ) * c₀ * 32 ^ 4 + (4 / 3 : ℝ) * c₁ := by
  intro μ
  have hexp_u := exp_quarter_norm_inner_sq_le hu₀.le; have hexp_y := exp_quarter_norm_inner_sq_le hy
  let C₁ : ℝ := c₀ * 32 ^ 4 / 2; let C₂ : ℝ := c₀ * 32 ^ 4 * (3 / 2) + c₁
  have hpow4 (t : ℝ) (ht : 0 ≤ t) : t ^ 4 ≤ 32 ^ 4 * Real.exp (t / 8) := by
    have h4 := pow_le_pow_left₀ (by positivity)
      (by linarith only [Real.add_one_le_exp (t / 32)] : t / 32 ≤ Real.exp (t / 32)) 4
    have he : (Real.exp (t / 32)) ^ 4 = Real.exp (t / 8) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [div_pow, he, div_le_iff₀ (by positivity)] at h4; linarith only [h4]
  have hdom (z : Fin n → ℂ) : (G z) ^ 2 * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 8) ≤
      C₁ * Real.exp (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4) +
        C₂ * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4) := by
    set t₁ : ℝ := ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2; set t₂ : ℝ := ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
    have h1 := hpow4 t₁ (sq_nonneg _); have h2 := hpow4 t₂ (sq_nonneg _)
    have hcross : Real.exp (t₁ / 8) * Real.exp (t₂ / 8) ≤
        (Real.exp (t₁ / 4) + Real.exp (t₂ / 4)) / 2 := by
      have hm := two_mul_le_add_sq (Real.exp (t₁ / 8)) (Real.exp (t₂ / 8))
      rw [show Real.exp (t₁ / 8) ^ 2 = Real.exp (t₁ / 4) by
          rw [sq, ← Real.exp_add]; congr 1; ring,
        show Real.exp (t₂ / 8) ^ 2 = Real.exp (t₂ / 4) by
          rw [sq, ← Real.exp_add]; congr 1; ring] at hm
      linarith only [hm]
    have he2sq : Real.exp (t₂ / 8) * Real.exp (t₂ / 8) = Real.exp (t₂ / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2le : Real.exp (t₂ / 8) ≤ Real.exp (t₂ / 4) :=
      Real.exp_le_exp.mpr (by linarith only [sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖])
    calc (G z) ^ 2 * Real.exp (t₂ / 8)
        ≤ (c₀ * (t₁ ^ 4 + t₂ ^ 4) + c₁) * Real.exp (t₂ / 8) :=
          mul_le_mul_of_nonneg_right (hbd z) (Real.exp_pos _).le
      _ ≤ (c₀ * (32 ^ 4 * Real.exp (t₁ / 8) + 32 ^ 4 * Real.exp (t₂ / 8)) + c₁) *
            Real.exp (t₂ / 8) := by gcongr
      _ = c₀ * 32 ^ 4 * (Real.exp (t₁ / 8) * Real.exp (t₂ / 8)) +
            c₀ * 32 ^ 4 * (Real.exp (t₂ / 8) * Real.exp (t₂ / 8)) + c₁ * Real.exp (t₂ / 8) := by
          ring
      _ ≤ c₀ * 32 ^ 4 * ((Real.exp (t₁ / 4) + Real.exp (t₂ / 4)) / 2) +
            c₀ * 32 ^ 4 * Real.exp (t₂ / 4) + c₁ * Real.exp (t₂ / 4) := by rw [he2sq]; gcongr
      _ = C₁ * Real.exp (t₁ / 4) + C₂ * Real.exp (t₂ / 4) := by dsimp [C₁, C₂]; ring
  have hint_rhs := (hexp_u.1.const_mul C₁).add (hexp_y.1.const_mul C₂)
  have hint_lhs : Integrable (fun z ↦ (G z) ^ 2 * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 8)) μ :=
    hint_rhs.mono' ((hG_meas.pow 2).mul (by fun_prop)) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hdom z)
  refine ⟨hint_lhs, ?_⟩
  calc ∫ z, (G z) ^ 2 * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 8) ∂μ
      ≤ ∫ z, (C₁ * Real.exp (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4) +
          C₂ * Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4)) ∂μ :=
        integral_mono hint_lhs hint_rhs hdom
    _ = C₁ * ∫ z, Real.exp (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4) ∂μ +
          C₂ * ∫ z, Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 4) ∂μ := by
        rw [integral_add (hexp_u.1.const_mul C₁) (hexp_y.1.const_mul C₂),
          integral_const_mul, integral_const_mul]
    _ ≤ C₁ * (4 / 3) + C₂ * (4 / 3) := by gcongr <;> [exact hexp_u.2; exact hexp_y.2]
    _ = (8 / 3 : ℝ) * c₀ * 32 ^ 4 + (4 / 3 : ℝ) * c₁ := by dsimp [C₁, C₂]; ring

private lemma pow4_single_point_chernoff_pi {k_log : ℕ} (hk_log1 : 1 ≤ k_log)
    {n m : ℕ} (hm : 1 ≤ m) {u₀ y : EuclideanSpace ℂ (Fin n)} (hu₀ : ‖u₀‖ = 1) (hy : ‖y‖ ≤ 1)
    {a₀ ε τ s : ℝ} (ha₀ : 0 ≤ a₀) (hε : 0 < ε) (hε2 : ε ≤ 2) (hτ : 10 ≤ τ)
    (hs_pos : 0 < s) (hs_tau : |s| ≤ 1 / (8 * τ ^ k_log))
    (hs_eps : s ≤ ε / (12 * ((8 / 3 : ℝ) * (2 * a₀) * 32 ^ 4 + (4 / 3 : ℝ) * 50 + 1)))
    (hm_v2 : (48 * a₀ + 1) / ε ≤ m) (hexp_half : Real.exp (-τ / 2) ≤ 1 / (m : ℝ))
    (F : (Fin n → ℂ) → ℝ) (mean : ℝ)
    (hF_int : Integrable F (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hF_mean : ∫ z, F z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 = mean)
    (hmean_bd : |mean| ≤ 4)
    (hF_sq : ∀ z, (F z) ^ 2 ≤
      a₀ * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4))
    (hF_trunc : ∀ z, ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ →
      |F z| ≤ τ ^ k_log * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2))
    {L_exp : ℝ} (hs_big : L_exp ≤ (m : ℝ) * s * ε / 4) :
    (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
      {w : Fin m → Fin n → ℂ | (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
        ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F (w r) - mean|} ≤ 2 * Real.exp (-L_exp) := by
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let V₂ : ℝ := 48 * a₀
  let V₀ : ℝ := (8 / 3 : ℝ) * (2 * a₀) * 32 ^ 4 + (4 / 3 : ℝ) * 50 + 1
  have hV₀ : 0 < V₀ := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ'_ge1 : 1 ≤ τ ^ k_log := one_le_pow₀ (by linarith only [hτ])
  have hpow4_u := norm_inner_even_pow_gaussian hu₀ 4; have hpow4_y := norm_inner_even_pow_le hy 4
  have hF_sq_rhs : Integrable (fun z : Fin n → ℂ ↦
      a₀ * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4)) μ :=
    (hpow4_u.1.add hpow4_y.1).const_mul a₀
  have hF_sq_int : Integrable (fun z ↦ (F z) ^ 2) μ := hF_sq_rhs.mono'
    (hF_int.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hF_sq z)
  have hF_sq_le : ∫ z, (F z) ^ 2 ∂μ ≤ V₂ := by
    have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    calc ∫ z, (F z) ^ 2 ∂μ
        ≤ ∫ z, a₀ * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
            (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) ∂μ := integral_mono hF_sq_int hF_sq_rhs hF_sq
      _ = a₀ * (∫ z, (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 ∂μ +
            ∫ z, (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 ∂μ) := by
          rw [integral_const_mul, integral_add (f := fun z ↦ (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4)
            (g := fun z ↦ (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) hpow4_u.1 hpow4_y.1]
      _ ≤ a₀ * (24 + 24) := by gcongr <;> [rw [hpow4_u.2, h24]; exact hpow4_y.2.trans_eq h24]
      _ = V₂ := by dsimp [V₂]; ring
  let X : (Fin n → ℂ) → ℝ := fun z ↦ if ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ then F z else 0
  obtain ⟨hX_int, hbias_raw⟩ :=
    abs_sub_integral_truncated_le hu₀ (by linarith only [hτ]) hF_int hF_sq_int hF_sq_le
  have hbias : |mean - ∫ a, X a ∂μ| ≤ ε / 2 := by
    rw [← hF_mean]
    calc |∫ z, F z ∂μ - ∫ z, X z ∂μ|
        ≤ ((V₂ + 1) / 2) * Real.exp (-τ / 2) := hbias_raw
      _ ≤ ((V₂ + 1) / 2) * (1 / (m : ℝ)) := by gcongr
      _ ≤ ε / 2 := by
          rw [div_mul_div_comm, mul_one, mul_comm 2 (m : ℝ), div_le_div_iff₀ (by positivity)
            zero_lt_two]
          have := mul_le_mul_of_nonneg_left hm_v2 hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at this; linarith only [this]
  have hEX_bd : |∫ a, X a ∂μ| ≤ 5 := by
    have h1 : |∫ a, X a ∂μ| ≤ |mean| + |mean - ∫ a, X a ∂μ| := by
      simpa only [sub_sub_cancel] using abs_sub mean (mean - ∫ a, X a ∂μ)
    linarith only [h1, hmean_bd, hbias, hε2]
  have hEX_tau : |∫ a, X a ∂μ| ≤ τ ^ k_log / 2 := by
    have h10 : (10 : ℝ) ≤ τ ^ k_log := (by norm_num : (10 : ℝ) ≤ 10 ^ 1).trans
      ((pow_le_pow_left₀ (by norm_num) hτ 1).trans
        (pow_le_pow_right₀ (by linarith only [hτ]) hk_log1))
    linarith only [hEX_bd, h10]
  have hX_bd (z : Fin n → ℂ) :
      |X z - ∫ a, X a ∂μ| ≤ τ ^ k_log * (1 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
    have hXz : |X z| ≤ τ ^ k_log * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
      dsimp only [X]; split_ifs with hz
      · exact hF_trunc z hz
      · rw [abs_zero]; positivity
    linarith only [abs_sub (X z) (∫ a, X a ∂μ), hXz, hEX_tau]
  have hG_bd (z : Fin n → ℂ) : (X z - ∫ a, X a ∂μ) ^ 2 ≤
      (2 * a₀) * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) +
        50 := by
    have hsq2 := sq_nonneg (X z + ∫ a, X a ∂μ)
    have hXsq : (X z) ^ 2 ≤ (F z) ^ 2 := by
      dsimp only [X]; split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    have hEXsq : (∫ a, X a ∂μ) ^ 2 ≤ 25 := by nlinarith only [abs_le.mp hEX_bd]
    have hFz := hF_sq z; linarith only [hsq2, hXsq, hEXsq, hFz]
  obtain ⟨hV_int, hV_le⟩ := pow4_add_mul_exp_eighth_le hu₀ hy
    (hX_int.sub (integrable_const _)).aestronglyMeasurable (by positivity) (by norm_num) hG_bd
  let W : Fin m → (Fin n → ℂ) → ℝ := fun _ z ↦ X z - ∫ a, X a ∂μ
  have hW_int : Integrable (W ⟨0, hm⟩) μ := hX_int.sub (integrable_const _)
  have hW_zero : ∫ z, W ⟨0, hm⟩ z ∂μ = 0 := by
    rw [integral_sub hX_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul, sub_self]
  have hdom_exp := (exp_quarter_norm_inner_sq_le hy).1
  have hV_le' : ∫ z, (X z - ∫ a, X a ∂μ) ^ 2 *
      Real.exp (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / 8) ∂μ ≤ V₀ :=
    hV_le.trans (le_add_of_nonneg_right zero_le_one)
  have hpos_mgf := mgf_of_sub_exp_bound hτ'_ge1 hW_int hW_zero (fun _ ↦ sq_nonneg _)
    hX_bd hdom_exp hV_int hV_le' hs_tau
  have hneg_mgf := mgf_of_sub_exp_bound hτ'_ge1 hW_int hW_zero (fun _ ↦ sq_nonneg _)
    hX_bd hdom_exp hV_int hV_le' (by rwa [abs_neg])
  have hchernoff := chernoff_abs_sum_pi μ (W := W) (v := fun _ ↦ 3 * V₀)
    (t := s) (R := (m : ℝ) * (ε / 2)) hs_pos (fun _ ↦ hpos_mgf)
    (fun _ ↦ ⟨hneg_mgf.1, by simpa only [neg_sq] using hneg_mgf.2⟩)
  have hsub : {w : Fin m → Fin n → ℂ | (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
      ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F (w r) - mean|} ⊆
      {w : Fin m → Fin n → ℂ | (m : ℝ) * (ε / 2) ≤ |∑ r : Fin m, W r (w r)|} := by
    rintro w ⟨hw_trunc, hw_eps⟩
    have hsum_eq : ∑ r : Fin m, F (w r) = ∑ r : Fin m, X (w r) :=
      Finset.sum_congr rfl fun r _ ↦ by simp [X, hw_trunc r]
    have hW_sum : (1 / (m : ℝ)) * ∑ r : Fin m, W r (w r) =
        (1 / (m : ℝ)) * ∑ r : Fin m, X (w r) - ∫ a, X a ∂μ := by
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]; congr 1; field_simp [hm_pos.ne']
    have htri : ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, W r (w r)| + |∫ a, X a ∂μ - mean| := by
      calc ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F (w r) - mean| := hw_eps
        _ = |((1 / (m : ℝ)) * ∑ r : Fin m, X (w r) - ∫ a, X a ∂μ) +
              (∫ a, X a ∂μ - mean)| := by rw [hsum_eq]; congr 1; ring
        _ ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, W r (w r)| + |∫ a, X a ∂μ - mean| := by
            rw [hW_sum]; exact abs_add_le _ _
    have h_avg : ε / 2 ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, W r (w r)| := by
      rw [abs_sub_comm] at htri; linarith only [htri, hbias]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (m : ℝ))] at h_avg
    change (m : ℝ) * (ε / 2) ≤ |∑ r : Fin m, W r (w r)|
    calc (m : ℝ) * (ε / 2) ≤ (m : ℝ) * ((1 / (m : ℝ)) * |∑ r : Fin m, W r (w r)|) :=
          mul_le_mul_of_nonneg_left h_avg hm_pos.le
      _ = |∑ r : Fin m, W r (w r)| := by field_simp [hm_pos.ne']
  have hexp_le : (∑ _r : Fin m, 3 * V₀) * s ^ 2 - s * ((m : ℝ) * (ε / 2)) ≤ -L_exp := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3v : 3 * V₀ * s ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hs_eps (by positivity)).trans_eq (by
        field_simp [hV₀.ne']; dsimp [V₀]; ring)
    calc (m : ℝ) * (3 * V₀) * s ^ 2 - s * ((m : ℝ) * (ε / 2))
        = (m : ℝ) * s * (3 * V₀ * s - ε / 2) := by ring
      _ ≤ (m : ℝ) * s * (ε / 4 - ε / 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3v]) (mul_nonneg hm_pos.le hs_pos.le)
      _ = -((m : ℝ) * s * ε / 4) := by ring
      _ ≤ -L_exp := by linarith only [hs_big]
  exact (measureReal_mono hsub).trans (hchernoff.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))

/-- Uniform union-bound concentration over a net `N` of cardinality `≤ 9^(2n)` for quartic-moment-
bounded functionals truncated at `τ = max ((k_net + 1) * log m) 10` (`1 ≤ k_log, k_net ≤ 2`). -/
theorem pow4_net_concentration_pi {k_log k_net : ℕ} (hk_log1 : 1 ≤ k_log)
    (hk_log2 : k_log ≤ 2) (hk_net1 : 1 ≤ k_net) (hk_net2 : k_net ≤ 2)
    {a₀ ε : ℝ} (ha₀ : 0 ≤ a₀) (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ C > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m →
      C * (n : ℝ) * (Real.log n) ^ (2 * k_log - 1) ≤ (m : ℝ) →
      ∀ {u₀ : EuclideanSpace ℂ (Fin n)}, ‖u₀‖ = 1 →
      ∀ {N : Finset (EuclideanSpace ℂ (Fin n))}, (∀ y ∈ N, ‖y‖ ≤ 1) →
      (N.card : ℝ) ≤ (9 : ℝ) ^ (2 * n) →
      ∀ (F : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ)
        (mean : EuclideanSpace ℂ (Fin n) → ℝ),
        (∀ y ∈ N, Integrable (F y) (properComplexGaussianMeasure (0 : Fin n → ℂ) 1)) →
        (∀ y ∈ N, ∫ z, F y z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 = mean y) →
        (∀ y ∈ N, |mean y| ≤ 4) →
        (∀ y ∈ N, ∀ z : Fin n → ℂ, (F y z) ^ 2 ≤
          a₀ * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4)) →
        (∀ (τ : ℝ), 10 ≤ τ → ∀ y ∈ N, ∀ z : Fin n → ℂ,
          ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ →
          |F y z| ≤ τ ^ k_log * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)) →
        (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
          {w : Fin m → Fin n → ℂ | (∀ r : Fin m,
              ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ max (((k_net : ℝ) + 1) * Real.log m) 10) ∧
            ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} ≤
          2 / (m : ℝ) ^ k_net := by
  classical
  let V₂ : ℝ := 48 * a₀
  let V₀ : ℝ := (8 / 3 : ℝ) * (2 * a₀) * 32 ^ 4 + (4 / 3 : ℝ) * 50 + 1
  let L : ℝ := max (2 * Real.log 9) 2
  let A₀ : ℝ := max (4 * 8 * 9 * L / ε) (4 * 12 * V₀ * L / ε ^ 2)
  have hV₀ : 0 < V₀ := by positivity
  have hL : 0 < L := by positivity
  have hA₀ : 0 < A₀ := by positivity
  obtain ⟨C_s, hCs_pos, hCs⟩ := log_ratio_split_bound hk_log1 hk_log2 hA₀
  let C := max C_s (4 * (V₂ + 1) / ε)
  refine ⟨C, by positivity,
    fun {n m} hn hm hC u₀ hu₀ N hN_mem hN_card F mean hF_int hF_mean hmean_bd hF_sq hF_trunc ↦ ?_⟩
  let P := Measure.pi (fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1)
  let τ : ℝ := max (((k_net : ℝ) + 1) * Real.log m) 10
  have hCs_m : C_s * (n : ℝ) * (Real.log n) ^ (2 * k_log - 1) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Nat.cast_nonneg _)) (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        _)).trans hC
  obtain ⟨hm243, _, hsplit⟩ := hCs hn hm hCs_m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlogm5 := five_lt_log_of_243_le hm243
  have hk_net_r1 : (1 : ℝ) ≤ k_net := by exact_mod_cast hk_net1
  have hk_net_r2 : (k_net : ℝ) ≤ 2 := by exact_mod_cast hk_net2
  have hτ_eq : τ = ((k_net : ℝ) + 1) * Real.log m := max_eq_left (by nlinarith)
  have hτ_ge10 : 10 ≤ τ := le_max_right _ _
  have hm_v2 : (V₂ + 1) / ε ≤ m := by
    have hlogn := half_lt_log_of_two_le hn
    have hpow_n : (1 / 8 : ℝ) ≤ (Real.log n) ^ (2 * k_log - 1) := by
      have hp : (1 / 2 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ (2 * k_log - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hp; exact hp.trans (pow_le_pow_left₀ (by norm_num) hlogn.le _)
    have hC2 : 4 * (V₂ + 1) / ε ≤ C := le_max_right _ _
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (V₂ + 1) / ε ≤ (4 * (V₂ + 1) / ε) * 2 * (1 / 8) := by ring_nf; rfl
    have h2 : (4 * (V₂ + 1) / ε) * 2 * (1 / 8) ≤
        C * (n : ℝ) * (Real.log n) ^ (2 * k_log - 1) := by gcongr
    linarith only [h1, h2, hC]
  let s : ℝ := min (1 / (8 * τ ^ k_log)) (ε / (12 * V₀))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_tau : |s| ≤ 1 / (8 * τ ^ k_log) := by rw [abs_of_pos hs_pos]; exact min_le_left _ _
  have hs_eps : s ≤ ε / (12 * V₀) := min_le_right _ _
  have hs_big : 2 * (n : ℝ) * Real.log 9 + (k_net : ℝ) * Real.log m ≤ (m : ℝ) * s * ε / 4 := by
    have hτ_le3 : τ ≤ 3 * Real.log m := by
      rw [hτ_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [hk_net_r2])
        (by linarith only [hlogm5])
    have hτ'_le : τ ^ k_log ≤ 9 * (Real.log m) ^ k_log :=
      (pow_le_pow_left₀ (by linarith only [hτ_ge10]) hτ_le3 k_log).trans ((mul_pow _ _ _).trans_le
        (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hk_log2).trans_eq
          (by norm_num)) (by positivity)))
    have hL_lhs : 2 * (n : ℝ) * Real.log 9 + (k_net : ℝ) * Real.log m ≤
        L * ((n : ℝ) + Real.log m) := by
      have hL1 : 2 * Real.log 9 ≤ L := le_max_left _ _
      have hL2 : (k_net : ℝ) ≤ L := hk_net_r2.trans (le_max_right _ _)
      nlinarith only [hL1, hL2, Nat.cast_nonneg (α := ℝ) n, hlogm5]
    have hA1 : 4 * 8 * 9 * L / ε ≤ A₀ := le_max_left _ _
    have hA2 : 4 * 12 * V₀ * L / ε ^ 2 ≤ A₀ := le_max_right _ _
    have hlog_pow1 : (1 : ℝ) ≤ (Real.log m) ^ k_log := one_le_pow₀ (by linarith only [hlogm5])
    have hbr1 : L * ((n : ℝ) + Real.log m) ≤ (m : ℝ) * (1 / (8 * τ ^ k_log)) * ε / 4 := by
      have hdiv : L * ((n : ℝ) + Real.log m) ≤
          (m : ℝ) / (Real.log m) ^ k_log * (ε / (4 * 8 * 9)) :=
        calc L * ((n : ℝ) + Real.log m)
            = (4 * 8 * 9 * L / ε) * ((n : ℝ) + Real.log m) * (ε / (4 * 8 * 9)) := by
              field_simp [hε.ne']
          _ ≤ A₀ * ((n : ℝ) + Real.log m) * (ε / (4 * 8 * 9)) := by gcongr
          _ ≤ (m : ℝ) / (Real.log m) ^ k_log * (ε / (4 * 8 * 9)) := by gcongr
      have hinv := one_div_le_one_div_of_le (by positivity : 0 < τ ^ k_log) hτ'_le
      calc L * ((n : ℝ) + Real.log m) ≤ (m : ℝ) / (Real.log m) ^ k_log * (ε / (4 * 8 * 9)) := hdiv
        _ = ((m : ℝ) * ε / 32) * (1 / (9 * (Real.log m) ^ k_log)) := by ring
        _ ≤ ((m : ℝ) * ε / 32) * (1 / τ ^ k_log) := by gcongr
        _ = (m : ℝ) * (1 / (8 * τ ^ k_log)) * ε / 4 := by ring
    have hbr2 : L * ((n : ℝ) + Real.log m) ≤ (m : ℝ) * (ε / (12 * V₀)) * ε / 4 := by
      have hdiv : L * ((n : ℝ) + Real.log m) ≤
          (m : ℝ) / (Real.log m) ^ k_log * (ε ^ 2 / (4 * 12 * V₀)) :=
        calc L * ((n : ℝ) + Real.log m)
            = (4 * 12 * V₀ * L / ε ^ 2) * ((n : ℝ) + Real.log m) * (ε ^ 2 / (4 * 12 * V₀)) := by
              field_simp [hε.ne', hV₀.ne']
          _ ≤ A₀ * ((n : ℝ) + Real.log m) * (ε ^ 2 / (4 * 12 * V₀)) := by gcongr
          _ ≤ (m : ℝ) / (Real.log m) ^ k_log * (ε ^ 2 / (4 * 12 * V₀)) := by gcongr
      calc L * ((n : ℝ) + Real.log m)
          ≤ (m : ℝ) / (Real.log m) ^ k_log * (ε ^ 2 / (4 * 12 * V₀)) := hdiv
        _ ≤ (m : ℝ) / 1 * (ε ^ 2 / (4 * 12 * V₀)) := by gcongr
        _ = (m : ℝ) * (ε / (12 * V₀)) * ε / 4 := by field_simp
    refine hL_lhs.trans ((le_min hbr1 hbr2).trans_eq ?_)
    rw [min_div_div_right (by norm_num : (0 : ℝ) ≤ 4),
      ← min_mul_of_nonneg _ _ hε.le, ← mul_min_of_nonneg _ _ hm_pos.le]
  have hexp_half : Real.exp (-τ / 2) ≤ 1 / (m : ℝ) := by
    have hτ_2log : 2 * Real.log m ≤ τ := by
      rw [hτ_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [hk_net_r1])
        (by linarith only [hlogm5])
    exact (Real.exp_le_exp.mpr (by linarith only [hτ_2log] : -τ / 2 ≤ -Real.log m)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log hm_pos, one_div])
  have hy_bd (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) :=
    pow4_single_point_chernoff_pi hk_log1 hm hu₀ (hN_mem y hy) ha₀ hε hε2 hτ_ge10 hs_pos
      hs_tau hs_eps hm_v2 hexp_half (F y) (mean y) (hF_int y hy) (hF_mean y hy) (hmean_bd y hy)
      (hF_sq y hy) (fun z hz ↦ hF_trunc τ hτ_ge10 y hy z hz) hs_big
  have hunion : {w : Fin m → Fin n → ℂ | (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
      ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} ⊆
      ⋃ y ∈ N, {w : Fin m → Fin n → ℂ | (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
        ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} := by
    rintro w ⟨hw, y, hy, h⟩; exact Set.mem_iUnion₂.mpr ⟨y, hy, hw, h⟩
  have hsum_le : P.real (⋃ y ∈ N, {w : Fin m → Fin n → ℂ |
      (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
      ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|}) ≤
      ∑ y ∈ N, P.real {w : Fin m → Fin n → ℂ |
        (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
        ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} := by
    have hm_le := measure_biUnion_finset_le N (μ := P) (fun y ↦
      {w : Fin m → Fin n → ℂ | (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
        ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|})
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      hm_le).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]; rfl
  have h9 : (9 : ℝ) ^ (2 * n) = Real.exp (2 * (n : ℝ) * Real.log 9) := by
    rw [show (2 * (n : ℝ) * Real.log 9) = ((2 * n : ℕ) : ℝ) * Real.log 9 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hmk : Real.exp (-((k_net : ℝ) * Real.log m)) = 1 / (m : ℝ) ^ k_net := by
    rw [neg_mul_eq_mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hm_pos, inv_pow, one_div]
  have hcancel : Real.exp (2 * (n : ℝ) * Real.log 9) *
      Real.exp (-(2 * (n : ℝ) * Real.log 9)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc P.real {w : Fin m → Fin n → ℂ | (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
        ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|}
      ≤ ∑ y ∈ N, P.real {w : Fin m → Fin n → ℂ |
          (∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ) ∧
          ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} :=
        (measureReal_mono hunion (measure_ne_top P _)).trans hsum_le
    _ ≤ ∑ _y ∈ N, 2 * Real.exp (-(2 * (n : ℝ) * Real.log 9 + (k_net : ℝ) * Real.log m)) :=
        Finset.sum_le_sum fun y hy ↦ hy_bd y hy
    _ = (N.card : ℝ) * (2 * Real.exp (-(2 * (n : ℝ) * Real.log 9)) *
          Real.exp (-((k_net : ℝ) * Real.log m))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, neg_add, Real.exp_add]; ring
    _ ≤ (9 : ℝ) ^ (2 * n) * (2 * Real.exp (-(2 * (n : ℝ) * Real.log 9)) *
          Real.exp (-((k_net : ℝ) * Real.log m))) := by gcongr
    _ = 2 / (m : ℝ) ^ k_net := by
        rw [h9, hmk]; linear_combination 2 * (1 / (m : ℝ) ^ k_net) * hcancel

section
open scoped Matrix.Norms.L2Operator

/-- `ℓ²` operator norm bound on a complex Hermitian matrix `D` from its unit-ball Rayleigh
quotient. -/
theorem l2_opNorm_le_of_isHermitian {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hD : D.IsHermitian) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hle : ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ 1 →
      |(star x.ofLp ⬝ᵥ (D *ᵥ x.ofLp)).re| ≤ B₀) : ‖D‖ ≤ B₀ := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D
  have hT_symm : (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D,
    ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT_symm]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simpa [hx] using hB₀
  · have hxn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    let u := (‖x‖⁻¹ : ℂ) • x
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hinner : T.reApplyInnerSelf u = (star u.ofLp ⬝ᵥ (D *ᵥ u.ofLp)).re := by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
        show ⟪T u, u⟫_ℂ = ⟪u, T u⟫_ℂ from hT_symm u u]
      congr 1; simp only [T, Matrix.ofLp_toEuclideanCLM, PiLp.inner_apply, RCLike.inner_apply,
        dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [(T.rayleigh_smul x (inv_ne_zero hxn)).symm, ContinuousLinearMap.rayleighQuotient,
      hu_norm, one_pow, div_one, hinner]
    exact hle u hu_norm.le

end

end ConcentrationHelpers

/-! ### 3. Single-Point Local Curvature and Sun--Qu--Wright Region `Z₁` -/

section LandscapeConcentration

/-- Single-point Wirtinger local curvature concentration: for `‖x_s‖ = 1`, `(⟪x_s, h⟫_ℂ).im = 0`,
and `‖h‖ ≤ 1 / 8`, the empirical directional curvature
`(⟪h, phaseQuarticGrad v b (x_s + h)⟫_ℂ).re` with `b_r = ‖⟪v_r, x_s⟫_ℂ‖` is at least `‖h‖² / 4`
with probability at least `1 - C_prob / m`. -/
theorem wirtingerQuadTerm_chebyshev_lower_bound :
    ∃ C_prob > 0, ∀ {n m : ℕ}, 1 ≤ m →
      ∀ {x_s h : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 → (⟪x_s, h⟫_ℂ).im = 0 → ‖h‖ ≤ 1 / 8 →
        1 - C_prob / (m : ℝ) ≤
          (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
            {w : Fin m → Fin n → ℂ | ‖h‖ ^ 2 / 4 ≤
              (⟪h, phaseQuarticGrad (fun r ↦ WithLp.toLp 2 (w r))
                (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) (x_s + h)⟫_ℂ).re} := by
  refine ⟨55296, by norm_num, fun {n m} hm {x_s h} hxs him hh ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hh0 : h = 0
  · subst hh0
    have huniv : {w : Fin m → Fin n → ℂ | ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2 / 4 ≤
        (⟪(0 : EuclideanSpace ℂ (Fin n)), phaseQuarticGrad (fun r ↦ WithLp.toLp 2 (w r))
          (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) (x_s + 0)⟫_ℂ).re} = Set.univ := by
      ext w; simp
    rw [huniv, probReal_univ]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 55296) hm_pos.le]
  · set d : ℝ := ‖h‖
    have hd_pos : 0 < d := norm_pos_iff.mpr hh0
    let y : EuclideanSpace ℂ (Fin n) := (d⁻¹ : ℝ) • h
    have hy_norm : ‖y‖ = 1 := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        inv_mul_cancel₀ hd_pos.ne']
    have hh_eq : h = d • y := by simp [y, smul_smul, mul_inv_cancel₀ hd_pos.ne']
    let G : (Fin n → ℂ) → ℝ := fun z ↦
      2 * ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 +
        3 * d * (⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re *
          ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2 + d ^ 2 * ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 4
    have hY_scale (z : Fin n → ℂ) :
        wirtingerQuadTerm (WithLp.toLp 2 z) x_s h = d ^ 2 * G z := by
      rw [hh_eq, wirtingerQuadTerm_def, real_smul_euclidean d y, inner_smul_right, star_mul,
        Complex.star_def, Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hd_pos.le]
      dsimp only [G]
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hG_meas : AEStronglyMeasurable G μ := by dsimp [G]; fun_prop
    have hG_sq_bd (z : Fin n → ℂ) : (G z) ^ 2 ≤
        72 * ((‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
      set t₁ : ℝ := ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
      set t₂ : ℝ := ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
      have hre_bd : |(⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re| ≤
          ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ := by
        rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star, mul_comm]
        exact abs_re_star_mul_le _ _ _
      have hre_sq : ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 ≤
          (t₁ + t₂) ^ 2 / 4 := by
        have h1 : ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 ≤ t₁ * t₂ := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) hre_bd 2).trans_eq (by dsimp [t₁, t₂]; ring)
        nlinarith [sq_nonneg (t₁ - t₂)]
      have hmid : |3 * d * (⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re *
          ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2| ≤ (3 / 2 : ℝ) * (t₁ + t₂) ^ 2 := by
        have ht₂_eq : ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2 = t₂ := by dsimp [t₂]; rw [norm_inner_symm]
        rw [ht₂_eq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * d),
          abs_of_nonneg (sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖)]
        change 3 * d * |(⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re| * t₂ ≤
          3 / 2 * (t₁ + t₂) ^ 2
        have h3d : 3 * d ≤ 3 := by dsimp [d] at hh; linarith
        have hprod : ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ≤ (t₁ + t₂) / 2 := by
          dsimp [t₁, t₂]
          nlinarith [sq_nonneg (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ - ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖)]
        have ht₂_le : t₂ ≤ t₁ + t₂ := by linarith [sq_nonneg ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖]
        have ht₂_nn : 0 ≤ t₂ := sq_nonneg _
        have h1 : 3 * d * |(⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re| ≤
            3 * ((t₁ + t₂) / 2) :=
          mul_le_mul h3d (hre_bd.trans hprod) (abs_nonneg _) zero_le_three
        exact (mul_le_mul h1 ht₂_le ht₂_nn (by positivity)).trans_eq (by ring)
      have hG_abs : |G z| ≤ 3 * (t₁ + t₂) ^ 2 := by
        have htri : |G z| ≤
            |2 * ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2| +
            |3 * d * (⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re *
              ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2| +
            |d ^ 2 * ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 4| := by
          dsimp only [G]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ((⟪WithLp.toLp 2 z, x_s⟫_ℂ *
              star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ d ^ 2 * ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 4)] at htri
        have hd1 : d ^ 2 ≤ 1 := by dsimp [d] at hh; nlinarith
        have ht₂_4 : ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 4 ≤ (t₁ + t₂) ^ 2 := by
          have : ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 4 = t₂ ^ 2 := by
            dsimp [t₂]; rw [norm_inner_symm]; ring
          rw [this]; nlinarith [sq_nonneg ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖,
            sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖]
        nlinarith
      have hsq4 : (t₁ + t₂) ^ 4 ≤ 8 * (t₁ ^ 4 + t₂ ^ 4) := by
        nlinarith [sq_nonneg (t₁ - t₂), sq_nonneg (t₁ ^ 2 - t₂ ^ 2), sq_nonneg (t₁ + t₂)]
      calc (G z) ^ 2 = |G z| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * (t₁ + t₂) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hG_abs 2
        _ = 9 * (t₁ + t₂) ^ 4 := by ring
        _ ≤ 9 * (8 * (t₁ ^ 4 + t₂ ^ 4)) := by gcongr
        _ = 72 * (t₁ ^ 4 + t₂ ^ 4) := by ring
    have hp4_x := norm_inner_even_pow_gaussian hxs 4
    have hp4_y := norm_inner_even_pow_gaussian hy_norm 4
    have hdom_int : Integrable (fun z : Fin n → ℂ ↦
        72 * ((‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4)) μ :=
      (hp4_x.1.add hp4_y.1).const_mul 72
    have hG2_int : Integrable (fun z ↦ (G z) ^ 2) μ := hdom_int.mono' (hG_meas.pow 2)
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hG_sq_bd z)
    have hG2_le : ∫ z, (G z) ^ 2 ∂μ ≤ 3456 := by
      have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      calc ∫ z, (G z) ^ 2 ∂μ
          ≤ ∫ z, 72 * ((‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
              (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) ∂μ := integral_mono hG2_int hdom_int hG_sq_bd
        _ = 72 * (∫ z, (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 ∂μ +
              ∫ z, (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 ∂μ) := by
            rw [integral_const_mul, integral_add (f := fun z ↦ (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4)
              (g := fun z ↦ (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) hp4_x.1 hp4_y.1]
        _ = 3456 := by rw [hp4_x.2, hp4_y.2, h24]; ring
    have hG_mean : 1 / 2 ≤ ∫ z, G z ∂μ := by
      have hY_int : ∫ z, wirtingerQuadTerm (WithLp.toLp 2 z) x_s h ∂μ = d ^ 2 * ∫ z, G z ∂μ := by
        simp_rw [hY_scale]; exact integral_const_mul (d ^ 2) G
      have hlb := half_norm_sq_le_integral_wirtingerQuadTerm hxs him hh
      rw [hY_int] at hlb
      exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hd_pos)).mp (by linarith)
    have hcheb := chebyshev_avg_pi μ hm hG_meas hG2_int (by norm_num : (0 : ℝ) < 1 / 4)
    have hfail : P.real {w : Fin m → Fin n → ℂ |
        1 / 4 ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, G (w r) - ∫ z, G z ∂μ|} ≤ 55296 / (m : ℝ) :=
      hcheb.trans ((div_le_div_of_nonneg_right hG2_le (by positivity)).trans_eq (by ring))
    refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hfail
    by_cases hgood : ‖h‖ ^ 2 / 4 ≤ (⟪h, phaseQuarticGrad (fun r ↦ WithLp.toLp 2 (w r))
        (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) (x_s + h)⟫_ℂ).re
    · exact Or.inl hgood
    · refine Or.inr ?_
      simp only [Set.mem_ofPred_eq, not_le] at hgood ⊢
      rw [re_inner_sub_wirtingerGrad_eq] at hgood
      have hsum_eq : (1 / (m : ℝ)) * ∑ r : Fin m, wirtingerQuadTerm (WithLp.toLp 2 (w r)) x_s h =
          d ^ 2 * ((1 / (m : ℝ)) * ∑ r : Fin m, G (w r)) := by
        simp_rw [hY_scale, ← Finset.mul_sum]; ring
      rw [hsum_eq] at hgood
      have havg_lt : (1 / (m : ℝ)) * ∑ r : Fin m, G (w r) < 1 / 4 :=
        (mul_lt_mul_iff_right₀ (sq_pos_of_pos hd_pos)).mp (by linarith)
      exact ((by linarith : 1 / 4 ≤ ∫ z, G z ∂μ - (1 / (m : ℝ)) * ∑ r : Fin m, G (w r)).trans
        (le_abs_self _)).trans_eq (abs_sub_comm _ _)

end LandscapeConcentration

end Optimization
