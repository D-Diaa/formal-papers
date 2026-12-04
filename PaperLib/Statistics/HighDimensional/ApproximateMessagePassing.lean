module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Statistics.HighDimensional.SoftThresholding

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Approximate Message Passing, State Evolution, and Coordinate Vector Calculus

This module develops coordinatewise vector calculus on finite-dimensional Euclidean spaces,
one-dimensional marginal reductions for standard multivariate Gaussian vectors, symmetric
approximate message passing (AMP) iterations with Onsager memory correction, asymptotic and
finite-sample state-evolution recursions, and canonical state-evolution maps for $\mathbb{Z}_2$
synchronization and sparse spiked-matrix estimation. All results are proved under standard Lean
axioms.

## Main declarations

- `EuclideanSpace.entrywise`, `EuclideanSpace.norm_entrywise_sub_le`,
  `EuclideanSpace.lipschitzWith_entrywise`, `EuclideanSpace.continuous_entrywise`,
  `EuclideanSpace.measurable_entrywise`, `EuclideanSpace.entrywise_softThreshold_eq`:
  coordinatewise application of scalar nonlinearities on `EuclideanSpace ℝ ι`, preserving
  Lipschitz constants, continuity, measurability, and matching `EuclideanSpace.softThreshold`.
- `EuclideanSpace.hadamard`, `EuclideanSpace.inner_hadamard_eq_sum`,
  `EuclideanSpace.norm_hadamard_le_sup_mul_norm`: entrywise (Hadamard) product on
  `EuclideanSpace ℝ ι`, its algebraic laws, trilinear inner-product identity, and $\ell_\infty$--
  $\ell_2$ norm bound.
- `EuclideanSpace.coordMean`, `EuclideanSpace.abs_coordMean_le_norm_div_sqrt`,
  `EuclideanSpace.coordMean_entrywise_sq`: empirical coordinate average
  $|\iota|^{-1} \sum_{i \in \iota} x_i$, Cauchy--Schwarz deviation bound, and quadratic-mean
  identity.
- `EuclideanSpace.posPart`, `EuclideanSpace.lipschitzWith_posPart`,
  `EuclideanSpace.entrywiseAbs`, `EuclideanSpace.norm_entrywiseAbs`: coordinatewise positive-part
  and absolute-value operators.
- `EuclideanSpace.l0Card`, `EuclideanSpace.l0Card_eq_zero_iff`,
  `EuclideanSpace.sum_abs_le_sqrt_l0Card_mul_norm`: $\ell_0$-support cardinality and the sharp
  $\ell_1$--$\ell_2$ sparsity inequality $\|x\|_1 \le \sqrt{\|x\|_0} \|x\|_2$.
- `ProbabilityTheory.integral_stdGaussian_comp_eval`,
  `ProbabilityTheory.integral_stdGaussian_affine_eval`: exact coordinate-marginal reduction of
  expectations under `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)` to
  `ProbabilityTheory.gaussianReal 0 1`.
- `Statistics.ampStep`, `Statistics.ampStep_add_rankOne`, `Statistics.ampStep_zero_prev`,
  `Statistics.ampIterateAdaptive`, `Statistics.ampIterate`, `Statistics.ampIterate_linear_id`:
  symmetric AMP step with Onsager correction, spiked rank-one decomposition, adaptive and
  non-adaptive AMP iterations, and linear-denoiser recurrence.
- `Statistics.ampStateEvolutionStep`, `Statistics.ampStateEvolution`,
  `Statistics.ampGaussianSmoothVec`, `Statistics.ampGaussianSmoothSqNorm`: asymptotic state
  evolution on $\mathbb{R} \times \mathbb{R}$ and finite-sample Gaussian smoothing operators.
- `Statistics.z2StateEvolution`, `Statistics.sparseStateEvolutionMap`: canonical $\mathbb{Z}_2$
  and sparse state-evolution maps.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-! ### 1. Coordinatewise vector operations on `EuclideanSpace ℝ ι` -/

namespace EuclideanSpace

section Pointwise

variable {ι : Type*}

/-- Coordinatewise application of a scalar function $f : \mathbb{R} \to \mathbb{R}$ to a vector
$x \in \mathbb{R}^\iota$, defined by `(entrywise f x) i = f (x i)`. -/
noncomputable def entrywise (f : ℝ → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ f (x i))

/-- Definitional equality for `EuclideanSpace.entrywise`. -/
lemma entrywise_def (f : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    entrywise f x = WithLp.toLp 2 (fun i ↦ f (x i)) := by rfl

/-- Coordinate evaluation of `EuclideanSpace.entrywise`. -/
@[simp, grind =]
lemma entrywise_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    entrywise f x i = f (x i) := by rfl

/-- Applying the identity function coordinatewise leaves a vector unchanged. -/
@[simp, grind =]
lemma entrywise_id (x : EuclideanSpace ℝ ι) : entrywise id x = x := by
  ext i
  rfl

/-- Coordinatewise application is functorial under composition. -/
lemma entrywise_comp (f g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    entrywise (f ∘ g) x = entrywise f (entrywise g x) := by
  ext i
  rfl

/-- Coordinatewise application commutes with scalar multiplication. -/
lemma entrywise_const_mul (c : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    entrywise (fun w ↦ c * f w) x = c • entrywise f x := by
  ext i
  simp

/-- Coordinatewise application distributes over pointwise addition of scalar functions. -/
lemma entrywise_add (f g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    entrywise (fun w ↦ f w + g w) x = entrywise f x + entrywise g x := by
  ext i
  simp

/-- Coordinatewise application distributes over pointwise subtraction of scalar functions. -/
lemma entrywise_sub (f g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    entrywise (fun w ↦ f w - g w) x = entrywise f x - entrywise g x := by
  ext i
  simp

/-- Coordinatewise application commutes with pointwise negation of scalar functions. -/
lemma entrywise_neg (f : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    entrywise (fun w ↦ -f w) x = -entrywise f x := by
  ext i
  simp

/-- Coordinatewise application of `Real.softThreshold lam` agrees with
`EuclideanSpace.softThreshold lam`. -/
theorem entrywise_softThreshold_eq (lam : ℝ) (y : EuclideanSpace ℝ ι) :
    entrywise (Real.softThreshold lam) y = EuclideanSpace.softThreshold lam y := by
  ext i
  simp

/-- Coordinatewise application preserves continuity. -/
@[continuity, fun_prop]
theorem continuous_entrywise {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (entrywise (ι := ι) f) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact hf.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)))

/-- Coordinatewise application preserves measurability. -/
@[fun_prop]
theorem measurable_entrywise {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (entrywise (ι := ι) f) := by
  refine (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  exact hf.comp ((measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable)

/-- Entrywise (Hadamard) product of two vectors in `EuclideanSpace ℝ ι`, defined by
`(hadamard x y) i = x i * y i`. -/
noncomputable def hadamard (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

/-- Definitional equality for `EuclideanSpace.hadamard`. -/
lemma hadamard_def (x y : EuclideanSpace ℝ ι) :
    hadamard x y = WithLp.toLp 2 (fun i ↦ x i * y i) := by rfl

/-- Coordinate evaluation of `EuclideanSpace.hadamard`. -/
@[simp, grind =]
lemma hadamard_apply (x y : EuclideanSpace ℝ ι) (i : ι) :
    hadamard x y i = x i * y i := by rfl

/-- The Hadamard product is commutative. -/
lemma hadamard_comm (x y : EuclideanSpace ℝ ι) : hadamard x y = hadamard y x := by
  ext i
  simp [mul_comm]

/-- The Hadamard product is associative. -/
lemma hadamard_assoc (x y z : EuclideanSpace ℝ ι) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext i
  simp [mul_assoc]

/-- Left distributivity of the Hadamard product over vector addition. -/
lemma hadamard_add_left (x y z : EuclideanSpace ℝ ι) :
    hadamard (x + y) z = hadamard x z + hadamard y z := by
  ext i
  simp [add_mul]

/-- Right distributivity of the Hadamard product over vector addition. -/
lemma hadamard_add_right (x y z : EuclideanSpace ℝ ι) :
    hadamard x (y + z) = hadamard x y + hadamard x z := by
  ext i
  simp [mul_add]

/-- Left homogeneity of the Hadamard product under scalar multiplication. -/
lemma hadamard_smul_left (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    hadamard (c • x) y = c • hadamard x y := by
  ext i
  simp [mul_assoc]

/-- Right homogeneity of the Hadamard product under scalar multiplication. -/
lemma hadamard_smul_right (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    hadamard x (c • y) = c • hadamard x y := by
  ext i
  simp [mul_left_comm]

/-- Left zero absorption for the Hadamard product. -/
@[simp, grind =]
lemma hadamard_zero_left (y : EuclideanSpace ℝ ι) : hadamard 0 y = 0 := by
  ext i
  simp

/-- Right zero absorption for the Hadamard product. -/
@[simp, grind =]
lemma hadamard_zero_right (x : EuclideanSpace ℝ ι) : hadamard x 0 = 0 := by
  ext i
  simp

/-- Coordinatewise positive part $x \mapsto (\max(x_i, 0))_{i \in \iota}$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def posPart (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  entrywise (fun w ↦ max w 0) x

/-- Definitional equality for `EuclideanSpace.posPart`. -/
lemma posPart_def (x : EuclideanSpace ℝ ι) :
    posPart x = entrywise (fun w ↦ max w 0) x := by rfl

/-- Coordinate evaluation of `EuclideanSpace.posPart`. -/
@[simp, grind =]
lemma posPart_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    posPart x i = max (x i) 0 := by rfl

/-- Coordinatewise absolute value $x \mapsto (|x_i|)_{i \in \iota}$ on `EuclideanSpace ℝ ι`. -/
noncomputable def entrywiseAbs (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  entrywise (fun w ↦ |w|) x

/-- Definitional equality for `EuclideanSpace.entrywiseAbs`. -/
lemma entrywiseAbs_def (x : EuclideanSpace ℝ ι) :
    entrywiseAbs x = entrywise (fun w ↦ |w|) x := by rfl

/-- Coordinate evaluation of `EuclideanSpace.entrywiseAbs`. -/
@[simp, grind =]
lemma entrywiseAbs_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    entrywiseAbs x i = |x i| := by rfl

end Pointwise

section FiniteDimensional

variable {ι : Type*} [Fintype ι]

/-- An $L$-Lipschitz scalar map $f : \mathbb{R} \to \mathbb{R}$ ($L \ge 0$) induces an
$L$-Lipschitz coordinatewise map in the Euclidean $\ell_2$ norm. -/
theorem norm_entrywise_sub_le {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (x y : EuclideanSpace ℝ ι) :
    ‖entrywise f x - entrywise f y‖ ≤ L * ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |f (x i) - f (y i)| ≤ L * |x i - y i| := hf (x i) (y i)
  have hsq : (f (x i) - f (y i)) ^ 2 ≤ (L * |x i - y i|) ^ 2 := by
    rw [← sq_abs (f (x i) - f (y i))]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, entrywise_apply, mul_pow, sq_abs] using hsq

/-- Coordinatewise application preserves the `LipschitzWith K` constant in the Euclidean $\ell_2$
metric. -/
theorem lipschitzWith_entrywise {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (entrywise (ι := ι) f) := by
  rw [lipschitzWith_iff_dist_le_mul] at hf ⊢
  intro x y
  have hscalar : ∀ a b : ℝ, |f a - f b| ≤ (K : ℝ) * |a - b| := by
    intro a b
    simpa only [Real.dist_eq] using hf a b
  simpa only [dist_eq_norm] using norm_entrywise_sub_le K.coe_nonneg hscalar x y

/-- Trilinear sum representation of the inner product with a Hadamard product:
$\langle x, y \odot z \rangle = \sum_{i \in \iota} x_i y_i z_i$. -/
theorem inner_hadamard_eq_sum (x y z : EuclideanSpace ℝ ι) :
    ⟪x, hadamard y z⟫_ℝ = ∑ i : ι, x i * y i * z i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hadamard_apply]
  ring

/-- $\ell_\infty$--$\ell_2$ bound for the Hadamard product: if $|x_i| \le M$ for all $i \in \iota$
with $0 \le M$, then $\|x \odot y\|_2 \le M \|y\|_2$. -/
theorem norm_hadamard_le_sup_mul_norm {x : EuclideanSpace ℝ ι} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i : ι, |x i| ≤ M) (y : EuclideanSpace ℝ ι) :
    ‖hadamard x y‖ ≤ M * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : (x i) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  simpa only [hadamard_apply, mul_pow] using mul_le_mul_of_nonneg_right hxi (sq_nonneg (y i))

/-- Empirical coordinate mean $|\iota|^{-1} \sum_{i \in \iota} x_i$ of a vector
$x \in \mathbb{R}^\iota$. -/
noncomputable def coordMean (x : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i

/-- Definitional equality for `EuclideanSpace.coordMean`. -/
lemma coordMean_def (x : EuclideanSpace ℝ ι) :
    coordMean x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i := by rfl

/-- The coordinate mean of the zero vector is $0$. -/
@[simp, grind =]
lemma coordMean_zero : coordMean (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [coordMean_def]

/-- Additivity of the coordinate mean. -/
lemma coordMean_add (x y : EuclideanSpace ℝ ι) :
    coordMean (x + y) = coordMean x + coordMean y := by
  simp [coordMean_def, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of the coordinate mean. -/
lemma coordMean_sub (x y : EuclideanSpace ℝ ι) :
    coordMean (x - y) = coordMean x - coordMean y := by
  simp [coordMean_def, Finset.sum_sub_distrib, mul_sub]

/-- Homogeneity of the coordinate mean under scalar multiplication. -/
lemma coordMean_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    coordMean (c • x) = c * coordMean x := by
  simp [coordMean_def, ← Finset.mul_sum, mul_left_comm]

/-- On a nonempty finite index type, the coordinate mean of a constant vector equals that
constant. -/
lemma coordMean_const [Nonempty ι] (c : ℝ) :
    coordMean (WithLp.toLp 2 (fun _ : ι ↦ c)) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [coordMean_def, hcard]

/-- Cauchy--Schwarz bound on the empirical coordinate mean:
$\left|\frac{1}{|\iota|} \sum_{i \in \iota} x_i\right| \le \frac{\|x\|_2}{\sqrt{|\iota|}}$. -/
theorem abs_coordMean_le_norm_div_sqrt (x : EuclideanSpace ℝ ι) :
    |coordMean x| ≤ ‖x‖ / Real.sqrt (Fintype.card ι) := by
  by_cases hcard : Fintype.card ι = 0
  · simp [coordMean_def, hcard]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr hpos
    have hcs : (∑ i : ι, x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
        (fun i ↦ x i)
      simpa [EuclideanSpace.real_norm_sq_eq] using h
    have habs_sum : |∑ i : ι, x i| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hsqrt_pos.le (norm_nonneg _)), sq_abs, mul_pow,
        Real.sq_sqrt hpos.le]
      exact hcs
    rw [coordMean_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      (Fintype.card ι : ℝ)⁻¹ * |∑ i : ι, x i|
          ≤ (Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (Fintype.card ι) * ‖x‖) :=
        mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hpos.le)
      _ = ‖x‖ / Real.sqrt (Fintype.card ι) := by
        have hsq : Real.sqrt (Fintype.card ι) ^ 2 = (Fintype.card ι : ℝ) :=
          Real.sq_sqrt hpos.le
        field_simp [hpos.ne', hsqrt_pos.ne']
        rw [hsq]

/-- Quadratic coordinate mean identity: the coordinate mean of entrywise squares equals
$|\iota|^{-1} \|x\|_2^2$. -/
theorem coordMean_entrywise_sq (x : EuclideanSpace ℝ ι) :
    coordMean (entrywise (· ^ 2) x) = (Fintype.card ι : ℝ)⁻¹ * ‖x‖ ^ 2 := by
  simp [coordMean_def, EuclideanSpace.real_norm_sq_eq]

/-- Coordinatewise positive part is $1$-Lipschitz in the Euclidean $\ell_2$ metric. -/
theorem lipschitzWith_posPart : LipschitzWith 1 (posPart (ι := ι)) := by
  have hscalar : LipschitzWith 1 (fun w : ℝ ↦ max w 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact (le_abs_self (b - a)).trans_eq (abs_sub_comm b a) |>.trans' (by linarith)
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
      exact (le_abs_self (a - b)).trans' (by linarith)
    · rw [max_eq_left ha, max_eq_left hb]
  exact lipschitzWith_entrywise hscalar

/-- Coordinatewise absolute value is an $\ell_2$-norm isometry. -/
theorem norm_entrywiseAbs (x : EuclideanSpace ℝ ι) : ‖entrywiseAbs x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq_abs]

/-- The $\ell_0$-cardinality (number of nonzero coordinates) of $x \in \mathbb{R}^\iota$. -/
noncomputable def l0Card (x : EuclideanSpace ℝ ι) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- Definitional equality for `EuclideanSpace.l0Card`. -/
lemma l0Card_def (x : EuclideanSpace ℝ ι) :
    l0Card x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by rfl

/-- The $\ell_0$-cardinality is bounded above by the ambient dimension $|\iota|$. -/
theorem l0Card_le_card (x : EuclideanSpace ℝ ι) : l0Card x ≤ Fintype.card ι := by
  classical
  rw [l0Card_def]
  exact Finset.card_filter_le Finset.univ (fun i ↦ x i ≠ 0)

/-- The zero vector has $\ell_0$-cardinality $0$. -/
@[simp, grind =]
lemma l0Card_zero : l0Card (0 : EuclideanSpace ℝ ι) = 0 := by
  classical
  simp [l0Card_def]

/-- A vector has $\ell_0$-cardinality $0$ if and only if it is the zero vector. -/
theorem l0Card_eq_zero_iff (x : EuclideanSpace ℝ ι) : l0Card x = 0 ↔ x = 0 := by
  classical
  rw [l0Card_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i
    have hi := h (Finset.mem_univ i)
    push Not at hi
    exact hi
  · rintro rfl i _
    simp

/-- Negation preserves $\ell_0$-cardinality. -/
@[simp, grind =]
lemma l0Card_neg (x : EuclideanSpace ℝ ι) : l0Card (-x) = l0Card x := by
  classical
  simp [l0Card_def]

/-- Scaling by a nonzero real scalar preserves $\ell_0$-cardinality. -/
theorem l0Card_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ ι) :
    l0Card (c • x) = l0Card x := by
  classical
  simp [l0Card_def, hc]

/-- Sharp $\ell_1$--$\ell_2$ sparsity inequality:
$\sum_{i \in \iota} |x_i| \le \sqrt{\|x\|_0} \|x\|_2$. -/
theorem sum_abs_le_sqrt_l0Card_mul_norm (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, |x i| ≤ Real.sqrt (l0Card x) * ‖x‖ := by
  classical
  set S : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hsum_eq : (∑ i : ι, |x i|) = ∑ i ∈ S, |x i| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
    simp [hiS]
  have hsum_sq_le : (∑ i ∈ S, (x i) ^ 2) ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)
  have hcs : (∑ i ∈ S, |x i|) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (x i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
    simpa [sq_abs] using h
  rw [hsum_eq, ← sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), l0Card_def]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _))

end FiniteDimensional

end EuclideanSpace

/-! ### 2. Coordinate marginal reduction for standard multivariate Gaussian -/

namespace ProbabilityTheory

private lemma measurePreserving_eval_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x i)
      (stdGaussian (EuclideanSpace ℝ ι)) (gaussianReal 0 1) := by
  classical
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (i := i)
  rw [multivariateGaussian_zero_one] at hmp
  simpa using hmp

private lemma aestronglyMeasurable_of_comp_eval_stdGaussian {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} {i : ι}
    (hf : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ f (x i))
      (stdGaussian (EuclideanSpace ℝ ι))) :
    AEStronglyMeasurable f (gaussianReal 0 1) := by
  classical
  have hpi : AEStronglyMeasurable (fun x : ι → ℝ ↦ f (x i))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    have hmap : Measure.map (MeasurableEquiv.toLp 2 (ι → ℝ))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) = stdGaussian (EuclideanSpace ℝ ι) := by
      simpa [MeasurableEquiv.coe_toLp] using
        (map_pi_eq_stdGaussian (ι := ι))
    rw [← hmap] at hf
    have hcomp := hf.comp_measurable (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
    simpa [Function.comp_def, MeasurableEquiv.toLp_apply] using hcomp
  let p : ι → Prop := fun j ↦ j = i
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ gaussianReal 0 1) p
  have hprod := hpi.comp_quasiMeasurePreserving hmp1.symm.quasiMeasurePreserving
  have hprod' := hprod.congr (g := fun q ↦ f (q.1 ⟨i, rfl⟩))
    (Filter.Eventually.of_forall fun q ↦ by
      change f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p).symm q i) =
        f (q.1 ⟨i, rfl⟩)
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p])
  have hswap :=
    hprod'.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hslice := hswap.prodMk_left
  obtain ⟨_, hsub⟩ := hslice.exists
  let e2 : (Subtype p → ℝ) ≃ᵐ ℝ :=
    { toFun := fun g ↦ g ⟨i, rfl⟩
      invFun := fun z _ ↦ z
      left_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ congrArg g (Subtype.ext hj.symm)
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply (⟨i, rfl⟩ : Subtype p)
      measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id }
  have hmp2 : MeasurePreserving e2
      (@Measure.pi (Subtype p) (fun _ ↦ ℝ) (Subtype.fintype p) _ fun _ ↦ gaussianReal 0 1)
      (gaussianReal 0 1) := by
    convert measurePreserving_eval (fun _ : Subtype p ↦ gaussianReal 0 1)
      (⟨i, rfl⟩ : Subtype p)
  exact hsub.comp_quasiMeasurePreserving hmp2.symm.quasiMeasurePreserving

/-- Coordinate-marginal expectation identity for the standard multivariate Gaussian: for any
scalar function $f : \mathbb{R} \to \mathbb{R}$ and coordinate $i \in \iota$,
$\mathbb{E}_{x \sim \mathcal{N}(0, I_\iota)}[f(x_i)] =
\mathbb{E}_{z \sim \mathcal{N}(0, 1)}[f(z)]$. -/
theorem integral_stdGaussian_comp_eval {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, f (x i) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ z : ℝ, f z ∂(gaussianReal 0 1) := by
  by_cases hf : AEStronglyMeasurable f (gaussianReal 0 1)
  · have hmp := measurePreserving_eval_stdGaussian (ι := ι) i
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]
  · have hnot : ¬ AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ f (x i))
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      fun h ↦ hf (aestronglyMeasurable_of_comp_eval_stdGaussian h)
    rw [integral_undef (fun hi ↦ hnot hi.1), integral_undef (fun hi ↦ hf hi.1)]

/-- Affine coordinate-marginal expectation identity for the standard multivariate Gaussian:
$\mathbb{E}_{x \sim \mathcal{N}(0, I_\iota)}[f(a + b x_i)] =
\mathbb{E}_{z \sim \mathcal{N}(0, 1)}[f(a + b z)]$. -/
theorem integral_stdGaussian_affine_eval {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (a b : ℝ) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, f (a + b * x i) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ z : ℝ, f (a + b * z) ∂(gaussianReal 0 1) :=
  integral_stdGaussian_comp_eval (fun z ↦ f (a + b * z)) i

end ProbabilityTheory

/-! ### 3. Symmetric approximate message passing (AMP) and state evolution -/

namespace Statistics

section AMPIteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step of symmetric approximate message passing (AMP) with Onsager memory correction:
$$x^{t+1} = M \eta_t(x^t) - \left(\frac{1}{|\iota|} \sum_{i \in \iota} \eta_t'(x^t_i)\right)
\eta_{t-1}(x^{t-1}).$$ -/
noncomputable def ampStep (M : Matrix ι ι ℝ) (ηPrev ηCurr : ℝ → ℝ)
    (xPrev xCurr : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  M.toEuclideanLin (EuclideanSpace.entrywise ηCurr xCurr) -
    EuclideanSpace.coordMean (EuclideanSpace.entrywise (deriv ηCurr) xCurr) •
      EuclideanSpace.entrywise ηPrev xPrev

/-- Definitional equality for `Statistics.ampStep`. -/
lemma ampStep_def (M : Matrix ι ι ℝ) (ηPrev ηCurr : ℝ → ℝ)
    (xPrev xCurr : EuclideanSpace ℝ ι) :
    ampStep M ηPrev ηCurr xPrev xCurr =
      M.toEuclideanLin (EuclideanSpace.entrywise ηCurr xCurr) -
        EuclideanSpace.coordMean (EuclideanSpace.entrywise (deriv ηCurr) xCurr) •
          EuclideanSpace.entrywise ηPrev xPrev := by rfl

/-- Spiked rank-one decomposition of a symmetric AMP step for
$M = \lambda v v^\top + W$. -/
theorem ampStep_add_rankOne (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ)
    (ηPrev ηCurr : ℝ → ℝ) (xPrev xCurr : EuclideanSpace ℝ ι) :
    ampStep (lam • Matrix.vecMulVec v.ofLp v.ofLp + W) ηPrev ηCurr xPrev xCurr =
      (lam * ⟪v, EuclideanSpace.entrywise ηCurr xCurr⟫_ℝ) • v +
        W.toEuclideanLin (EuclideanSpace.entrywise ηCurr xCurr) -
        EuclideanSpace.coordMean (EuclideanSpace.entrywise (deriv ηCurr) xCurr) •
          EuclideanSpace.entrywise ηPrev xPrev := by
  rw [ampStep_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  congr 2
  have hrank :
      (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin (EuclideanSpace.entrywise ηCurr xCurr) =
        ⟪v, EuclideanSpace.entrywise ηCurr xCurr⟫_ℝ • v := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrank, smul_smul]

/-- When the previous denoised iterate vanishes, the Onsager memory term vanishes and the AMP step
reduces to matrix-vector multiplication $M \eta_t(x^t)$. -/
theorem ampStep_zero_prev (M : Matrix ι ι ℝ) (ηPrev ηCurr : ℝ → ℝ)
    (xPrev xCurr : EuclideanSpace ℝ ι)
    (hprev : EuclideanSpace.entrywise ηPrev xPrev = 0) :
    ampStep M ηPrev ηCurr xPrev xCurr =
      M.toEuclideanLin (EuclideanSpace.entrywise ηCurr xCurr) := by
  rw [ampStep_def, hprev, smul_zero, sub_zero]

/-- Adaptive symmetric AMP iteration in which the scalar denoiser at step $t$ may depend on the
current iterate $x^t$. -/
noncomputable def ampIterateAdaptive (M : Matrix ι ι ℝ)
    (η : ℕ → EuclideanSpace ℝ ι → (ℝ → ℝ)) (x₀ x₁ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | 1 => x₁
  | t + 2 =>
    ampStep M
      (η t (ampIterateAdaptive M η x₀ x₁ t))
      (η (t + 1) (ampIterateAdaptive M η x₀ x₁ (t + 1)))
      (ampIterateAdaptive M η x₀ x₁ t)
      (ampIterateAdaptive M η x₀ x₁ (t + 1))

/-- Initial iterate $t = 0$ of `Statistics.ampIterateAdaptive`. -/
@[simp, grind =]
lemma ampIterateAdaptive_zero (M : Matrix ι ι ℝ)
    (η : ℕ → EuclideanSpace ℝ ι → (ℝ → ℝ)) (x₀ x₁ : EuclideanSpace ℝ ι) :
    ampIterateAdaptive M η x₀ x₁ 0 = x₀ := by rfl

/-- First iterate $t = 1$ of `Statistics.ampIterateAdaptive`. -/
@[simp, grind =]
lemma ampIterateAdaptive_one (M : Matrix ι ι ℝ)
    (η : ℕ → EuclideanSpace ℝ ι → (ℝ → ℝ)) (x₀ x₁ : EuclideanSpace ℝ ι) :
    ampIterateAdaptive M η x₀ x₁ 1 = x₁ := by rfl

/-- Two-step recurrence of `Statistics.ampIterateAdaptive`. -/
@[simp, grind =]
lemma ampIterateAdaptive_succ_succ (M : Matrix ι ι ℝ)
    (η : ℕ → EuclideanSpace ℝ ι → (ℝ → ℝ)) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    ampIterateAdaptive M η x₀ x₁ (t + 2) =
      ampStep M
        (η t (ampIterateAdaptive M η x₀ x₁ t))
        (η (t + 1) (ampIterateAdaptive M η x₀ x₁ (t + 1)))
        (ampIterateAdaptive M η x₀ x₁ t)
        (ampIterateAdaptive M η x₀ x₁ (t + 1)) := by rfl

/-- Non-adaptive symmetric AMP iteration with a deterministic sequence of scalar denoisers
$\eta_t : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def ampIterate (M : Matrix ι ι ℝ) (η : ℕ → ℝ → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι :=
  ampIterateAdaptive M (fun t _ ↦ η t) x₀ x₁

/-- Definitional equality for `Statistics.ampIterate`. -/
lemma ampIterate_def (M : Matrix ι ι ℝ) (η : ℕ → ℝ → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) :
    ampIterate M η x₀ x₁ = ampIterateAdaptive M (fun t _ ↦ η t) x₀ x₁ := by rfl

/-- Initial iterate $t = 0$ of `Statistics.ampIterate`. -/
@[simp, grind =]
lemma ampIterate_zero (M : Matrix ι ι ℝ) (η : ℕ → ℝ → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) :
    ampIterate M η x₀ x₁ 0 = x₀ := by rfl

/-- First iterate $t = 1$ of `Statistics.ampIterate`. -/
@[simp, grind =]
lemma ampIterate_one (M : Matrix ι ι ℝ) (η : ℕ → ℝ → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) :
    ampIterate M η x₀ x₁ 1 = x₁ := by rfl

/-- Two-step recurrence of `Statistics.ampIterate`. -/
@[simp, grind =]
lemma ampIterate_succ_succ (M : Matrix ι ι ℝ) (η : ℕ → ℝ → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    ampIterate M η x₀ x₁ (t + 2) =
      ampStep M (η t) (η (t + 1)) (ampIterate M η x₀ x₁ t)
        (ampIterate M η x₀ x₁ (t + 1)) := by rfl

/-- Under the identity denoiser $\eta_t = \mathrm{id}$ on a nonempty finite index type, symmetric
AMP reduces to the Chebyshev-type three-term linear recurrence
$x^{t+2} = M x^{t+1} - x^t$. -/
theorem ampIterate_linear_id [Nonempty ι] (M : Matrix ι ι ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    ampIterate M (fun _ ↦ id) x₀ x₁ (t + 2) =
      M.toEuclideanLin (ampIterate M (fun _ ↦ id) x₀ x₁ (t + 1)) -
        ampIterate M (fun _ ↦ id) x₀ x₁ t := by
  rw [ampIterate_succ_succ, ampStep_def, EuclideanSpace.entrywise_id, EuclideanSpace.entrywise_id]
  have hderiv : EuclideanSpace.entrywise (deriv (id : ℝ → ℝ))
      (ampIterate M (fun _ ↦ id) x₀ x₁ (t + 1)) = WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) := by
    ext i
    simp
  rw [hderiv, EuclideanSpace.coordMean_const, one_smul]

end AMPIteration

section StateEvolution

/-- One step of asymptotic symmetric AMP state evolution with signal-to-noise parameter $\lambda$,
prior law $\mu_V$ on $\mathbb{R}$, scalar denoiser $\eta : \mathbb{R} \to \mathbb{R}$, and current
state $p = (\alpha, \beta)$:
$$(\alpha, \beta) \mapsto \Bigl(\lambda \mathbb{E}[V \eta(\alpha V + \beta Z)],\;
\sqrt{\mathbb{E}[\eta(\alpha V + \beta Z)^2]}\Bigr), \quad (V, Z) \sim \mu_V \otimes
\mathcal{N}(0, 1).$$ -/
noncomputable def ampStateEvolutionStep (lam : ℝ) (μV : Measure ℝ) (η : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam * ∫ q : ℝ × ℝ, q.1 * η (p.1 * q.1 + p.2 * q.2)
      ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1)),
    Real.sqrt (∫ q : ℝ × ℝ, (η (p.1 * q.1 + p.2 * q.2)) ^ 2
      ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1))))

/-- Definitional equality for `Statistics.ampStateEvolutionStep`. -/
lemma ampStateEvolutionStep_def (lam : ℝ) (μV : Measure ℝ) (η : ℝ → ℝ) (p : ℝ × ℝ) :
    ampStateEvolutionStep lam μV η p =
      (lam * ∫ q : ℝ × ℝ, q.1 * η (p.1 * q.1 + p.2 * q.2)
          ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1)),
        Real.sqrt (∫ q : ℝ × ℝ, (η (p.1 * q.1 + p.2 * q.2)) ^ 2
          ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1)))) := by rfl

/-- First coordinate (signal overlap $\alpha_{t+1}$) of `Statistics.ampStateEvolutionStep`. -/
@[simp, grind =]
lemma ampStateEvolutionStep_fst (lam : ℝ) (μV : Measure ℝ) (η : ℝ → ℝ) (p : ℝ × ℝ) :
    (ampStateEvolutionStep lam μV η p).1 =
      lam * ∫ q : ℝ × ℝ, q.1 * η (p.1 * q.1 + p.2 * q.2)
        ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1)) := by rfl

/-- Second coordinate (noise scale $\beta_{t+1}$) of `Statistics.ampStateEvolutionStep`. -/
@[simp, grind =]
lemma ampStateEvolutionStep_snd (lam : ℝ) (μV : Measure ℝ) (η : ℝ → ℝ) (p : ℝ × ℝ) :
    (ampStateEvolutionStep lam μV η p).2 =
      Real.sqrt (∫ q : ℝ × ℝ, (η (p.1 * q.1 + p.2 * q.2)) ^ 2
        ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1))) := by rfl

/-- The noise-scale coordinate produced by `Statistics.ampStateEvolutionStep` is nonnegative. -/
theorem ampStateEvolutionStep_snd_nonneg (lam : ℝ) (μV : Measure ℝ) (η : ℝ → ℝ)
    (p : ℝ × ℝ) :
    0 ≤ (ampStateEvolutionStep lam μV η p).2 :=
  Real.sqrt_nonneg _

/-- Squared noise-scale identity for `Statistics.ampStateEvolutionStep`. -/
theorem ampStateEvolutionStep_snd_sq (lam : ℝ) (μV : Measure ℝ) (η : ℝ → ℝ)
    (p : ℝ × ℝ) :
    (ampStateEvolutionStep lam μV η p).2 ^ 2 =
      ∫ q : ℝ × ℝ, (η (p.1 * q.1 + p.2 * q.2)) ^ 2
        ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1)) := by
  rw [ampStateEvolutionStep_snd]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Iterated asymptotic state evolution starting from $(\alpha_1, \beta_1)$ with denoiser sequence
$\eta_t$. -/
noncomputable def ampStateEvolution (lam : ℝ) (μV : Measure ℝ) (η : ℕ → ℝ → ℝ)
    (α₁ β₁ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (α₁, β₁)
  | t + 1 => ampStateEvolutionStep lam μV (η t) (ampStateEvolution lam μV η α₁ β₁ t)

/-- Initial state $t = 0$ of `Statistics.ampStateEvolution`. -/
@[simp, grind =]
lemma ampStateEvolution_zero (lam : ℝ) (μV : Measure ℝ) (η : ℕ → ℝ → ℝ) (α₁ β₁ : ℝ) :
    ampStateEvolution lam μV η α₁ β₁ 0 = (α₁, β₁) := by rfl

/-- One-step recursion of `Statistics.ampStateEvolution`. -/
@[simp, grind =]
lemma ampStateEvolution_succ (lam : ℝ) (μV : Measure ℝ) (η : ℕ → ℝ → ℝ)
    (α₁ β₁ : ℝ) (t : ℕ) :
    ampStateEvolution lam μV η α₁ β₁ (t + 1) =
      ampStateEvolutionStep lam μV (η t) (ampStateEvolution lam μV η α₁ β₁ t) := by rfl

/-- After every state-evolution step, the noise-scale coordinate is nonnegative. -/
theorem ampStateEvolution_snd_nonneg_succ (lam : ℝ) (μV : Measure ℝ) (η : ℕ → ℝ → ℝ)
    (α₁ β₁ : ℝ) (t : ℕ) :
    0 ≤ (ampStateEvolution lam μV η α₁ β₁ (t + 1)).2 :=
  ampStateEvolutionStep_snd_nonneg lam μV (η t) _

/-- Squared noise-scale identity at step $t + 1$ of `Statistics.ampStateEvolution`. -/
theorem ampStateEvolution_snd_sq_succ (lam : ℝ) (μV : Measure ℝ) (η : ℕ → ℝ → ℝ)
    (α₁ β₁ : ℝ) (t : ℕ) :
    (ampStateEvolution lam μV η α₁ β₁ (t + 1)).2 ^ 2 =
      ∫ q : ℝ × ℝ,
        (η t ((ampStateEvolution lam μV η α₁ β₁ t).1 * q.1 +
          (ampStateEvolution lam μV η α₁ β₁ t).2 * q.2)) ^ 2
        ∂(μV.prod (ProbabilityTheory.gaussianReal 0 1)) :=
  ampStateEvolutionStep_snd_sq lam μV (η t) _

end StateEvolution

section GaussianSmoothing

variable {ι : Type*} [Fintype ι]

/-- Finite-sample Gaussian-smoothed coordinate vector
$i \mapsto \mathbb{E}_{x \sim \mathcal{N}(0, I_\iota)}[f(a_i + \sigma x_i)]$. -/
noncomputable def ampGaussianSmoothVec (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) (σ : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦
    ∫ x : EuclideanSpace ℝ ι, f (a i + σ * x i)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))

/-- Definitional equality for `Statistics.ampGaussianSmoothVec`. -/
lemma ampGaussianSmoothVec_def (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) (σ : ℝ) :
    ampGaussianSmoothVec f a σ =
      WithLp.toLp 2 (fun i ↦
        ∫ x : EuclideanSpace ℝ ι, f (a i + σ * x i)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))) := by rfl

/-- Coordinate evaluation of `Statistics.ampGaussianSmoothVec`. -/
@[simp, grind =]
lemma ampGaussianSmoothVec_apply (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) (σ : ℝ) (i : ι) :
    ampGaussianSmoothVec f a σ i =
      ∫ x : EuclideanSpace ℝ ι, f (a i + σ * x i)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by rfl

/-- One-dimensional Gaussian marginal representation of each coordinate of
`Statistics.ampGaussianSmoothVec`. -/
theorem ampGaussianSmoothVec_apply_eq_gaussianReal (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι)
    (σ : ℝ) (i : ι) :
    ampGaussianSmoothVec f a σ i =
      ∫ z : ℝ, f (a i + σ * z) ∂(ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.integral_stdGaussian_affine_eval f (a i) σ i

/-- At zero noise scale $\sigma = 0$, Gaussian smoothing reduces to coordinatewise evaluation
`EuclideanSpace.entrywise f a`. -/
theorem ampGaussianSmoothVec_zero_scale (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) :
    ampGaussianSmoothVec f a 0 = EuclideanSpace.entrywise f a := by
  ext i
  simp [ampGaussianSmoothVec_apply]

/-- Finite-sample Gaussian-smoothed squared Euclidean norm
$\mathbb{E}_{x \sim \mathcal{N}(0, I_\iota)}[\|f(a + \sigma x)\|_2^2]$. -/
noncomputable def ampGaussianSmoothSqNorm (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) (σ : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ ι, ‖EuclideanSpace.entrywise f (a + σ • x)‖ ^ 2
    ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))

/-- Definitional equality for `Statistics.ampGaussianSmoothSqNorm`. -/
lemma ampGaussianSmoothSqNorm_def (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) (σ : ℝ) :
    ampGaussianSmoothSqNorm f a σ =
      ∫ x : EuclideanSpace ℝ ι, ‖EuclideanSpace.entrywise f (a + σ • x)‖ ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by rfl

/-- `Statistics.ampGaussianSmoothSqNorm` is nonnegative. -/
theorem ampGaussianSmoothSqNorm_nonneg (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) (σ : ℝ) :
    0 ≤ ampGaussianSmoothSqNorm f a σ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Under per-coordinate square integrability against $\mathcal{N}(0, 1)$, the Gaussian-smoothed
squared norm decomposes as the sum of one-dimensional Gaussian second moments. -/
theorem ampGaussianSmoothSqNorm_eq_sum_gaussianReal (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι)
    (σ : ℝ)
    (hf : ∀ i : ι, Integrable (fun z : ℝ ↦ (f (a i + σ * z)) ^ 2)
      (ProbabilityTheory.gaussianReal 0 1)) :
    ampGaussianSmoothSqNorm f a σ =
      ∑ i : ι, ∫ z : ℝ, (f (a i + σ * z)) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) := by
  classical
  have hcoord : ∀ i : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ (f (a i + σ * x i)) ^ 2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
    intro i
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (i := i)
    rw [ProbabilityTheory.multivariateGaussian_zero_one] at hmp
    have hmp' : MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x i)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))
        (ProbabilityTheory.gaussianReal 0 1) := by
      simpa using hmp
    exact hmp'.integrable_comp_of_integrable (hf i)
  rw [ampGaussianSmoothSqNorm_def]
  have hnorm :
      (fun x : EuclideanSpace ℝ ι ↦ ‖EuclideanSpace.entrywise f (a + σ • x)‖ ^ 2) =
        fun x ↦ ∑ i : ι, (f (a i + σ * x i)) ^ 2 := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hnorm, integral_finsetSum Finset.univ (fun i _ ↦ hcoord i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ProbabilityTheory.integral_stdGaussian_affine_eval (fun w ↦ (f w) ^ 2) (a i) σ i

/-- At zero noise scale $\sigma = 0$, `Statistics.ampGaussianSmoothSqNorm` equals
$\|f(a)\|_2^2$. -/
theorem ampGaussianSmoothSqNorm_zero_scale (f : ℝ → ℝ) (a : EuclideanSpace ℝ ι) :
    ampGaussianSmoothSqNorm f a 0 = ‖EuclideanSpace.entrywise f a‖ ^ 2 := by
  simp [ampGaussianSmoothSqNorm_def]

end GaussianSmoothing

section CanonicalApplications

/-- One-indexed state-evolution recursion for $\mathbb{Z}_2$ synchronization:
$\tau_0 = 0$, $\tau_1 = \lambda^2 - 1$, and
$\tau_{t+2} = \lambda^2 \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[\tanh(\tau_{t+1} +
\sqrt{\tau_{t+1}} Z)]$. -/
noncomputable def z2StateEvolution (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => lam ^ 2 - 1
  | t + 2 =>
    let τ := z2StateEvolution lam (t + 1)
    lam ^ 2 * ∫ z : ℝ, Real.tanh (τ + Real.sqrt τ * z)
      ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Index $0$ convention for `Statistics.z2StateEvolution`. -/
@[simp, grind =]
lemma z2StateEvolution_zero (lam : ℝ) : z2StateEvolution lam 0 = 0 := by rfl

/-- Initial value $\tau_1 = \lambda^2 - 1$ for `Statistics.z2StateEvolution`. -/
@[simp, grind =]
lemma z2StateEvolution_one (lam : ℝ) : z2StateEvolution lam 1 = lam ^ 2 - 1 := by rfl

/-- Recursion step for `Statistics.z2StateEvolution`. -/
@[simp, grind =]
lemma z2StateEvolution_succ_succ (lam : ℝ) (t : ℕ) :
    z2StateEvolution lam (t + 2) =
      lam ^ 2 * ∫ z : ℝ,
        Real.tanh (z2StateEvolution lam (t + 1) +
          Real.sqrt (z2StateEvolution lam (t + 1)) * z)
        ∂(ProbabilityTheory.gaussianReal 0 1) := by rfl

/-- Finite-sample soft-thresholding state-evolution map for sparse rank-one estimation:
$$\alpha \mapsto \frac{\lambda \langle v, \mathbb{E}[S_\tau(\alpha v + |\iota|^{-1/2} Z)] \rangle}
{\sqrt{\mathbb{E}[\|S_\tau(\alpha v + |\iota|^{-1/2} Z)\|_2^2]}}.$$ -/
noncomputable def sparseStateEvolutionMap {ι : Type*} [Fintype ι]
    (lam : ℝ) (v : EuclideanSpace ℝ ι) (τ α : ℝ) : ℝ :=
  (lam * ⟪v, ampGaussianSmoothVec (Real.softThreshold τ) (α • v)
      ((Real.sqrt (Fintype.card ι))⁻¹)⟫_ℝ) /
    Real.sqrt (ampGaussianSmoothSqNorm (Real.softThreshold τ) (α • v)
      ((Real.sqrt (Fintype.card ι))⁻¹))

/-- Definitional equality for `Statistics.sparseStateEvolutionMap`. -/
lemma sparseStateEvolutionMap_def {ι : Type*} [Fintype ι]
    (lam : ℝ) (v : EuclideanSpace ℝ ι) (τ α : ℝ) :
    sparseStateEvolutionMap lam v τ α =
      (lam * ⟪v, ampGaussianSmoothVec (Real.softThreshold τ) (α • v)
          ((Real.sqrt (Fintype.card ι))⁻¹)⟫_ℝ) /
        Real.sqrt (ampGaussianSmoothSqNorm (Real.softThreshold τ) (α • v)
          ((Real.sqrt (Fintype.card ι))⁻¹)) := by rfl

end CanonicalApplications

end Statistics
