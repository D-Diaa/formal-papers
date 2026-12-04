module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Scalar Gaussian-Tilted Channel, Log-Partition Potential, and Posterior Overlap

This module formalizes the scalar Gaussian-tilted channel of a Borel prior $P_0$ on $\mathbb{R}$:
partition function $\mathcal{Z}_{P_0}(t, b)$, tilted posterior $Q_{P_0}(\cdot; t, b)$, posterior
mean $f_{P_0}(t, b)$, log-partition potential $\Psi_{P_0}(t)$, and overlap $\Lambda_{P_0}(t)$. It
proves polynomial-tilted integrability for $t > 0$, positivity, zero-SNR boundary values, Nishimori
normalization $\int \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)\,\mathrm{d}\mathcal{N}(0, 1)(\xi) = 1$,
second-moment bounds, centered Gaussian closed forms and derivatives, and the sub-Gaussian zero-SNR
right-derivative $\Lambda_{P_0}'(0^+) = (\int x^2\,\mathrm{d}P_0(x))^2$.

## Main declarations

- `ProbabilityTheory.tiltedPartitionZ`, `ProbabilityTheory.tiltedPosterior`,
  `ProbabilityTheory.tiltedPosteriorMean`, `ProbabilityTheory.scalarPotentialPsi`,
  `ProbabilityTheory.scalarOverlapLambda`: partition function, tilted posterior, posterior mean,
  log-partition potential, and overlap map.
- `ProbabilityTheory.integrable_pow_mul_exp_tilted`,
  `ProbabilityTheory.tiltedPartitionZ_pos_of_pos`,
  `ProbabilityTheory.isProbabilityMeasure_tiltedPosterior`,
  `ProbabilityTheory.integral_tiltedPartitionZ_gaussianReal`,
  `ProbabilityTheory.scalarOverlapLambda_le_integral_sq`: tilted integrability, positivity,
  Nishimori normalization, and second-moment overlap bound.
- `ProbabilityTheory.tiltedPartitionZ_gaussianReal`,
  `ProbabilityTheory.tiltedPosterior_gaussianReal`,
  `ProbabilityTheory.tiltedPosteriorMean_gaussianReal`,
  `ProbabilityTheory.scalarPotentialPsi_gaussianReal`,
  `ProbabilityTheory.scalarOverlapLambda_gaussianReal`,
  `ProbabilityTheory.hasDerivWithinAt_scalarPotentialPsi_gaussianReal`,
  `ProbabilityTheory.hasDerivAt_scalarPotentialPsi_gaussianReal`,
  `ProbabilityTheory.deriv_scalarPotentialPsi_gaussianReal`,
  `ProbabilityTheory.hasDerivWithinAt_scalarOverlapLambda_gaussianReal`,
  `ProbabilityTheory.hasDerivAt_scalarOverlapLambda_gaussianReal`,
  `ProbabilityTheory.deriv_scalarOverlapLambda_gaussianReal`: centered Gaussian closed forms.
- `ProbabilityTheory.hasSubgaussianMGF_id_gaussianReal`,
  `ProbabilityTheory.abs_exp_sub_one_le_mul_exp_max`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_abs`,
  `ProbabilityTheory.HasSubgaussianMGF.memLp_two_exp_mul_abs`,
  `ProbabilityTheory.HasSubgaussianMGF.memLp_two_abs_pow`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_abs_le`,
  `ProbabilityTheory.hasDerivWithinAt_scalarOverlapLambda_zero_of_hasSubgaussianMGF`: sub-Gaussian
  witness, exponential and $L^2$ envelope bounds, and zero-SNR right-derivative.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Definitions, integrability, positivity, and Nishimori normalization -/

section TiltedChannelDefsAndNishimori

/-- Scalar Gaussian-tilted partition function
$\mathcal{Z}_{P_0}(t, b) = \int_{\mathbb{R}} \exp(b x - t x^2 / 2)\,\mathrm{d}P_0(x)$ of a Borel
measure $P_0$ on $\mathbb{R}$. -/
noncomputable def tiltedPartitionZ (P₀ : Measure ℝ) (t b : ℝ) : ℝ :=
  ∫ x, Real.exp (b * x - t * x ^ 2 / 2) ∂P₀

/-- Unfolding equation for `ProbabilityTheory.tiltedPartitionZ`. -/
@[grind =] lemma tiltedPartitionZ_def (P₀ : Measure ℝ) (t b : ℝ) :
    tiltedPartitionZ P₀ t b = ∫ x, Real.exp (b * x - t * x ^ 2 / 2) ∂P₀ := rfl

/-- The tilted partition function vanishes under the zero measure. -/
@[simp, grind =] lemma tiltedPartitionZ_zero_measure (t b : ℝ) :
    tiltedPartitionZ (0 : Measure ℝ) t b = 0 := by simp [tiltedPartitionZ_def]

/-- Normalized scalar Gaussian-tilted posterior measure
$\mathrm{d}Q_{P_0}(x; t, b) = \mathcal{Z}_{P_0}(t, b)^{-1} \exp(b x - t x^2 / 2)\,\mathrm{d}P_0(x)$
associated with a Borel measure $P_0$ on $\mathbb{R}$. -/
noncomputable def tiltedPosterior (P₀ : Measure ℝ) (t b : ℝ) : Measure ℝ :=
  P₀.tilted (fun x ↦ b * x - t * x ^ 2 / 2)

/-- Unfolding equation for `ProbabilityTheory.tiltedPosterior`. -/
@[grind =] lemma tiltedPosterior_def (P₀ : Measure ℝ) (t b : ℝ) :
    tiltedPosterior P₀ t b = P₀.tilted (fun x ↦ b * x - t * x ^ 2 / 2) := rfl

/-- The tilted posterior under the zero measure is zero. -/
@[simp, grind =] lemma tiltedPosterior_zero_measure (t b : ℝ) :
    tiltedPosterior (0 : Measure ℝ) t b = 0 := by simp [tiltedPosterior_def]

/-- Posterior mean
$f_{P_0}(t, b) = \mathcal{Z}_{P_0}(t, b)^{-1} \int_{\mathbb{R}} x \exp(b x - t x^2 / 2)\,
\mathrm{d}P_0(x)$ of the scalar Gaussian-tilted channel with prior $P_0$. -/
noncomputable def tiltedPosteriorMean (P₀ : Measure ℝ) (t b : ℝ) : ℝ :=
  (∫ x, x * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀) / tiltedPartitionZ P₀ t b

/-- Unfolding equation for `ProbabilityTheory.tiltedPosteriorMean`. -/
@[grind =] lemma tiltedPosteriorMean_def (P₀ : Measure ℝ) (t b : ℝ) :
    tiltedPosteriorMean P₀ t b =
      (∫ x, x * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀) / tiltedPartitionZ P₀ t b := rfl

/-- The tilted posterior mean vanishes under the zero measure. -/
@[simp, grind =] lemma tiltedPosteriorMean_zero_measure (t b : ℝ) :
    tiltedPosteriorMean (0 : Measure ℝ) t b = 0 := by simp [tiltedPosteriorMean_def]

/-- Scalar log-partition potential
$\Psi_{P_0}(t) = \int_{\mathbb{R}} \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)
\log \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)\,\mathrm{d}\mathcal{N}(0, 1)(\xi)$ of a Borel measure
$P_0$ on $\mathbb{R}$. -/
noncomputable def scalarPotentialPsi (P₀ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
    Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) ∂gaussianReal 0 1

/-- Unfolding equation for `ProbabilityTheory.scalarPotentialPsi`. -/
@[grind =] lemma scalarPotentialPsi_def (P₀ : Measure ℝ) (t : ℝ) :
    scalarPotentialPsi P₀ t =
      ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
        Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) ∂gaussianReal 0 1 := rfl

/-- The scalar log-partition potential vanishes under the zero measure. -/
@[simp, grind =] lemma scalarPotentialPsi_zero_measure (t : ℝ) :
    scalarPotentialPsi (0 : Measure ℝ) t = 0 := by simp [scalarPotentialPsi_def]

/-- Scalar posterior overlap map
$\Lambda_{P_0}(t) = \int_{\mathbb{R}} \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)
f_{P_0}(t, \sqrt{t}\,\xi)^2\,\mathrm{d}\mathcal{N}(0, 1)(\xi)$ of a Borel measure $P_0$ on
$\mathbb{R}$. -/
noncomputable def scalarOverlapLambda (P₀ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
    tiltedPosteriorMean P₀ t (Real.sqrt t * ξ) ^ 2 ∂gaussianReal 0 1

/-- Unfolding equation for `ProbabilityTheory.scalarOverlapLambda`. -/
@[grind =] lemma scalarOverlapLambda_def (P₀ : Measure ℝ) (t : ℝ) :
    scalarOverlapLambda P₀ t =
      ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
        tiltedPosteriorMean P₀ t (Real.sqrt t * ξ) ^ 2 ∂gaussianReal 0 1 := rfl

/-- The scalar posterior overlap vanishes under the zero measure. -/
@[simp, grind =] lemma scalarOverlapLambda_zero_measure (t : ℝ) :
    scalarOverlapLambda (0 : Measure ℝ) t = 0 := by simp [scalarOverlapLambda_def]

private lemma abs_pow_mul_exp_tilted_le {t : ℝ} (ht : 0 < t) (b : ℝ) (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (b * x - t * x ^ 2 / 2) ≤
      Real.exp (b ^ 2 / t) * (1 + (k.factorial : ℝ) / (t / 4) ^ k) := by
  have h_quad : b * x - t * x ^ 2 / 4 ≤ b ^ 2 / t := by
    have h_id : b ^ 2 / t - (b * x - t * x ^ 2 / 4) = t / 4 * (x - 2 * b / t) ^ 2 := by
      field_simp [ht.ne']; ring
    linarith [show 0 ≤ t / 4 * (x - 2 * b / t) ^ 2 by positivity]
  have h_abs : |x| ^ k ≤ 1 + (x ^ 2) ^ k := by
    rcases le_or_gt |x| 1 with hx | hx
    · linarith [pow_le_one₀ (n := k) (abs_nonneg x) hx, pow_nonneg (sq_nonneg x) k]
    · linarith [pow_le_pow_left₀ (abs_nonneg x) (by nlinarith [sq_abs x] : |x| ≤ x ^ 2) k]
  have h_pow : (x ^ 2) ^ k * Real.exp (-(t * x ^ 2 / 4)) ≤ (k.factorial : ℝ) / (t / 4) ^ k := by
    have hfac := Real.pow_div_factorial_le_exp (t * x ^ 2 / 4) (by positivity) k
    rw [show (t * x ^ 2 / 4) ^ k = (t / 4) ^ k * (x ^ 2) ^ k by ring,
      div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hfac
    rw [le_div_iff₀ (by positivity), Real.exp_neg,
      show (x ^ 2) ^ k * (Real.exp (t * x ^ 2 / 4))⁻¹ * (t / 4) ^ k =
        (t / 4) ^ k * (x ^ 2) ^ k * (Real.exp (t * x ^ 2 / 4))⁻¹ by ring]
    exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq
      (by field_simp [(Real.exp_pos _).ne'])
  have h_one : Real.exp (-(t * x ^ 2 / 4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  rw [show b * x - t * x ^ 2 / 2 = (b * x - t * x ^ 2 / 4) + -(t * x ^ 2 / 4) by ring, Real.exp_add]
  calc |x| ^ k * (Real.exp (b * x - t * x ^ 2 / 4) * Real.exp (-(t * x ^ 2 / 4)))
      ≤ (1 + (x ^ 2) ^ k) * (Real.exp (b ^ 2 / t) * Real.exp (-(t * x ^ 2 / 4))) := by gcongr
    _ = Real.exp (b ^ 2 / t) *
          (Real.exp (-(t * x ^ 2 / 4)) + (x ^ 2) ^ k * Real.exp (-(t * x ^ 2 / 4))) := by ring
    _ ≤ Real.exp (b ^ 2 / t) * (1 + (k.factorial : ℝ) / (t / 4) ^ k) := by gcongr

/-- For any finite Borel measure $P_0$ on $\mathbb{R}$, $t > 0$, $b \in \mathbb{R}$, and
$k \in \mathbb{N}$, the polynomial-tilted integrand $x \mapsto x^k \exp(b x - t x^2 / 2)$ belongs
to $L^1(P_0)$ without any moment assumption on $P_0$. -/
theorem integrable_pow_mul_exp_tilted (P₀ : Measure ℝ) [IsFiniteMeasure P₀] {t : ℝ} (ht : 0 < t)
    (b : ℝ) (k : ℕ) :
    Integrable (fun x ↦ x ^ k * Real.exp (b * x - t * x ^ 2 / 2)) P₀ := by
  refine Integrable.of_bound (by fun_prop)
    (Real.exp (b ^ 2 / t) * (1 + (k.factorial : ℝ) / (t / 4) ^ k)) (ae_of_all P₀ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact abs_pow_mul_exp_tilted_le ht b k x

/-- For any finite Borel measure $P_0$ on $\mathbb{R}$, $t > 0$, and $b \in \mathbb{R}$, the
Gaussian-tilted likelihood $x \mapsto \exp(b x - t x^2 / 2)$ belongs to $L^1(P_0)$. -/
theorem integrable_exp_tilted (P₀ : Measure ℝ) [IsFiniteMeasure P₀] {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun x ↦ Real.exp (b * x - t * x ^ 2 / 2)) P₀ := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_tilted P₀ ht b 0

/-- For any finite Borel measure $P_0$ on $\mathbb{R}$, $t > 0$, and $b \in \mathbb{R}$, the
first-moment tilted integrand $x \mapsto x \exp(b x - t x^2 / 2)$ belongs to $L^1(P_0)$. -/
theorem integrable_mul_exp_tilted (P₀ : Measure ℝ) [IsFiniteMeasure P₀] {t : ℝ} (ht : 0 < t)
    (b : ℝ) : Integrable (fun x ↦ x * Real.exp (b * x - t * x ^ 2 / 2)) P₀ := by
  simpa only [pow_one] using integrable_pow_mul_exp_tilted P₀ ht b 1

/-- The scalar Gaussian-tilted partition function $\mathcal{Z}_{P_0}(t, b)$ is nonnegative for
every Borel measure $P_0$ and all $t, b \in \mathbb{R}$. -/
theorem tiltedPartitionZ_nonneg (P₀ : Measure ℝ) (t b : ℝ) : 0 ≤ tiltedPartitionZ P₀ t b :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The scalar posterior overlap $\Lambda_{P_0}(t)$ is nonnegative for every Borel measure $P_0$
and every $t \in \mathbb{R}$. -/
theorem scalarOverlapLambda_nonneg (P₀ : Measure ℝ) (t : ℝ) : 0 ≤ scalarOverlapLambda P₀ t :=
  integral_nonneg fun _ ↦ mul_nonneg (tiltedPartitionZ_nonneg P₀ t _) (sq_nonneg _)

/-- For any nonzero finite Borel measure $P_0$ on $\mathbb{R}$, $t > 0$, and $b \in \mathbb{R}$,
the partition function $\mathcal{Z}_{P_0}(t, b)$ is strictly positive. -/
theorem tiltedPartitionZ_pos_of_pos (P₀ : Measure ℝ) [IsFiniteMeasure P₀] [NeZero P₀] {t : ℝ}
    (ht : 0 < t) (b : ℝ) : 0 < tiltedPartitionZ P₀ t b :=
  MeasureTheory.integral_exp_pos (integrable_exp_tilted P₀ ht b)

/-- At $(t, b) = (0, 0)$, the partition function of any probability measure $P_0$ equals $1$. -/
@[simp, grind =] theorem tiltedPartitionZ_zero_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    tiltedPartitionZ P₀ 0 0 = 1 := by simp [tiltedPartitionZ_def]

/-- For a probability measure $P_0$ on $\mathbb{R}$, $\mathcal{Z}_{P_0}(t, b) > 0$ whenever
$t > 0$ or $(t, b) = (0, 0)$. -/
theorem tiltedPartitionZ_pos (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {t b : ℝ}
    (h : 0 < t ∨ t = 0 ∧ b = 0) : 0 < tiltedPartitionZ P₀ t b := by
  rcases h with ht | ⟨rfl, rfl⟩; · exact tiltedPartitionZ_pos_of_pos P₀ ht b
  simp

/-- For any nonzero finite Borel measure $P_0$ on $\mathbb{R}$, $t > 0$, and $b \in \mathbb{R}$,
the normalized tilted posterior `ProbabilityTheory.tiltedPosterior` is a probability measure. -/
theorem isProbabilityMeasure_tiltedPosterior (P₀ : Measure ℝ) [IsFiniteMeasure P₀] [NeZero P₀]
    {t : ℝ} (ht : 0 < t) (b : ℝ) : IsProbabilityMeasure (tiltedPosterior P₀ t b) :=
  MeasureTheory.isProbabilityMeasure_tilted (integrable_exp_tilted P₀ ht b)

/-- At $(t, b) = (0, 0)$, the tilted posterior of a probability measure $P_0$ coincides with
$P_0$. -/
@[simp, grind =] theorem tiltedPosterior_zero_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    tiltedPosterior P₀ 0 0 = P₀ := by simp [tiltedPosterior_def]

/-- Integrating the identity against `ProbabilityTheory.tiltedPosterior` yields
`ProbabilityTheory.tiltedPosteriorMean`. -/
theorem integral_id_tiltedPosterior (P₀ : Measure ℝ) (t b : ℝ) :
    ∫ x, x ∂tiltedPosterior P₀ t b = tiltedPosteriorMean P₀ t b := by
  rw [tiltedPosterior_def, MeasureTheory.integral_tilted, tiltedPosteriorMean_def,
    tiltedPartitionZ_def, ← integral_div]
  exact integral_congr_ae (ae_of_all P₀ fun x ↦ by simp only [smul_eq_mul]; ring)

/-- At $(t, b) = (0, 0)$, the tilted posterior mean of a probability measure $P_0$ equals the
prior expectation $\int_{\mathbb{R}} x\,\mathrm{d}P_0(x)$. -/
@[simp, grind =] theorem tiltedPosteriorMean_zero_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    tiltedPosteriorMean P₀ 0 0 = ∫ x, x ∂P₀ := by simp [tiltedPosteriorMean_def]

/-- At $t = 0$, the scalar log-partition potential of any probability measure $P_0$ vanishes:
$\Psi_{P_0}(0) = 0$. -/
@[simp, grind =] theorem scalarPotentialPsi_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    scalarPotentialPsi P₀ 0 = 0 := by simp [scalarPotentialPsi_def]

/-- At $t = 0$, the scalar posterior overlap of any probability measure $P_0$ equals the squared
prior expectation: $\Lambda_{P_0}(0) = (\int_{\mathbb{R}} x\,\mathrm{d}P_0(x))^2$. -/
@[simp, grind =] theorem scalarOverlapLambda_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    scalarOverlapLambda P₀ 0 = (∫ x, x ∂P₀) ^ 2 := by simp [scalarOverlapLambda_def]

/-- At $t = 0$, the scalar posterior overlap $\Lambda_{P_0}(0)$ of a probability measure $P_0$
vanishes if and only if $\int_{\mathbb{R}} x\,\mathrm{d}P_0(x) = 0$. -/
theorem scalarOverlapLambda_zero_eq_zero_iff (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    scalarOverlapLambda P₀ 0 = 0 ↔ ∫ x, x ∂P₀ = 0 := by
  rw [scalarOverlapLambda_zero, sq_eq_zero_iff]

private lemma integral_exp_tilted_gaussianReal_eq_one {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ ξ, Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂gaussianReal 0 1 = 1 := by
  have h_mgf : ∫ ξ, Real.exp ((Real.sqrt t * x) * ξ) ∂gaussianReal 0 1 =
      Real.exp ((Real.sqrt t * x) ^ 2 / 2) := by
    simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (Real.sqrt t * x)
  rw [show (fun ξ ↦ Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2)) =
      fun ξ ↦ Real.exp (-(t * x ^ 2 / 2)) * Real.exp ((Real.sqrt t * x) * ξ) by
      ext ξ; rw [← Real.exp_add]; ring_nf,
    integral_const_mul, h_mgf, ← Real.exp_add, mul_pow, Real.sq_sqrt ht]
  ring_nf; exact Real.exp_zero

/-- Joint product integrability on $P_0 \otimes \mathcal{N}(0, 1)$ of a $P_0$-integrable weight
$w(x)$ multiplied by the Gaussian-tilted likelihood $\exp(\sqrt{t}\,\xi x - t x^2 / 2)$ for
$t \ge 0$. -/
lemma integrable_prod_mul_exp_tilted_gaussianReal (P₀ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : ℝ → ℝ} (hw : Integrable w P₀) :
    Integrable (fun p : ℝ × ℝ ↦ w p.1 * Real.exp (Real.sqrt t * p.2 * p.1 - t * p.1 ^ 2 / 2))
      (P₀.prod (gaussianReal 0 1)) := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ w p.1 * Real.exp (Real.sqrt t * p.2 * p.1 - t * p.1 ^ 2 / 2))
      (P₀.prod (gaussianReal 0 1)) :=
    hw.aestronglyMeasurable.comp_fst.mul (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff hm]
  refine ⟨ae_of_all P₀ fun x ↦ ?_, hw.norm.congr (ae_of_all P₀ fun x ↦ ?_)⟩
  · rw [show (fun ξ ↦ w x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2)) =
      fun ξ ↦ (w x * Real.exp (-(t * x ^ 2 / 2))) * Real.exp ((Real.sqrt t * x) * ξ) by
      ext ξ; symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact (integrable_exp_mul_gaussianReal (Real.sqrt t * x)).const_mul _
  · dsimp only
    rw [show (fun y ↦ ‖w x * Real.exp (Real.sqrt t * y * x - t * x ^ 2 / 2)‖) =
      fun y ↦ ‖w x‖ * Real.exp (Real.sqrt t * y * x - t * x ^ 2 / 2) by
      ext y; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le],
      integral_const_mul, integral_exp_tilted_gaussianReal_eq_one ht x, mul_one]

/-- Fubini–Nishimori identity averaging a weighted Gaussian-tilted integral over
$\xi \sim \mathcal{N}(0, 1)$ for any s-finite measure $P_0$ and $t \ge 0$. -/
lemma integral_gaussianReal_integral_mul_exp_tilted (P₀ : Measure ℝ) [SFinite P₀] {t : ℝ}
    (ht : 0 ≤ t) {w : ℝ → ℝ} (hw : Integrable w P₀) :
    ∫ ξ, (∫ x, w x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) ∂gaussianReal 0 1 =
      ∫ x, w x ∂P₀ := by
  have h_prod := integrable_prod_mul_exp_tilted_gaussianReal P₀ ht hw
  rw [← MeasureTheory.integral_integral_swap (f := fun x ξ ↦
    w x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2)) h_prod]
  refine integral_congr_ae (ae_of_all P₀ fun x ↦ ?_)
  dsimp only
  rw [integral_const_mul, integral_exp_tilted_gaussianReal_eq_one ht x, mul_one]

/-- Under $\xi \sim \mathcal{N}(0, 1)$, the random partition function
$\xi \mapsto \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)$ is integrable for every probability measure
$P_0$ and every $t \ge 0$. -/
theorem integrable_tiltedPartitionZ_gaussianReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) (gaussianReal 0 1) := by
  simpa only [Function.comp_def, Prod.swap_prod_mk, one_mul, tiltedPartitionZ_def] using
    (integrable_prod_mul_exp_tilted_gaussianReal P₀ ht (integrable_const (1 : ℝ))).swap
      |>.integral_prod_left

/-- Nishimori marginal normalization identity: for every probability measure $P_0$ on
$\mathbb{R}$ and every $t \ge 0$,
$\int_{\mathbb{R}} \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)\,\mathrm{d}\mathcal{N}(0, 1)(\xi) = 1$. -/
theorem integral_tiltedPartitionZ_gaussianReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {t : ℝ} (ht : 0 ≤ t) : ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) ∂gaussianReal 0 1 = 1 := by
  simpa only [one_mul, tiltedPartitionZ_def, integral_const, probReal_univ, smul_eq_mul] using
    integral_gaussianReal_integral_mul_exp_tilted P₀ ht (integrable_const (1 : ℝ))

/-- Ratio representation of $\mathcal{Z}_{P_0}(t, b)\,f_{P_0}(t, b)^2$ for any nonzero finite
measure $P_0$ and $t > 0$. -/
lemma tiltedPartitionZ_mul_tiltedPosteriorMean_sq (P₀ : Measure ℝ) [IsFiniteMeasure P₀]
    [NeZero P₀] {t : ℝ} (ht : 0 < t) (b : ℝ) :
    tiltedPartitionZ P₀ t b * tiltedPosteriorMean P₀ t b ^ 2 =
      (∫ x, x * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀) ^ 2 / tiltedPartitionZ P₀ t b := by
  set Z := tiltedPartitionZ P₀ t b with hZ_def
  set N := ∫ x, x * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀ with hN_def
  have hZ : Z ≠ 0 := (tiltedPartitionZ_pos_of_pos P₀ ht b).ne'
  rw [tiltedPosteriorMean_def, ← hZ_def, ← hN_def]; field_simp [hZ]

private lemma tiltedPartitionZ_mul_tiltedPosteriorMean_sq_le (P₀ : Measure ℝ) [IsFiniteMeasure P₀]
    {t : ℝ} (ht : 0 < t) (b : ℝ) :
    tiltedPartitionZ P₀ t b * tiltedPosteriorMean P₀ t b ^ 2 ≤
      ∫ x, x ^ 2 * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀ := by
  rcases eq_zero_or_neZero P₀ with rfl | hP₀
  · simp
  have hZ := tiltedPartitionZ_pos_of_pos P₀ ht b
  set m := tiltedPosteriorMean P₀ t b with hm_def
  have h_int0 := integrable_exp_tilted P₀ ht b
  have h_int1 := integrable_mul_exp_tilted P₀ ht b
  have h_int2 := integrable_pow_mul_exp_tilted P₀ ht b 2
  have h_sub_int : Integrable (fun x ↦ x ^ 2 * Real.exp (b * x - t * x ^ 2 / 2) -
      2 * m * (x * Real.exp (b * x - t * x ^ 2 / 2))) P₀ := h_int2.sub (h_int1.const_mul (2 * m))
  have h_nn : 0 ≤ ∫ x, (x - m) ^ 2 * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀ :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [show (fun x ↦ (x - m) ^ 2 * Real.exp (b * x - t * x ^ 2 / 2)) =
      fun x ↦ (x ^ 2 * Real.exp (b * x - t * x ^ 2 / 2) -
        2 * m * (x * Real.exp (b * x - t * x ^ 2 / 2))) +
        m ^ 2 * Real.exp (b * x - t * x ^ 2 / 2) by ext x; ring,
    integral_add h_sub_int (h_int0.const_mul (m ^ 2)),
    integral_sub h_int2 (h_int1.const_mul (2 * m)), integral_const_mul, integral_const_mul,
    ← tiltedPartitionZ_def,
    show ∫ x, x * Real.exp (b * x - t * x ^ 2 / 2) ∂P₀ = m * tiltedPartitionZ P₀ t b by
      rw [hm_def, tiltedPosteriorMean_def, div_mul_cancel₀ _ hZ.ne']] at h_nn
  nlinarith

/-- For any probability measure $P_0$ on $\mathbb{R}$ with finite second moment (`MemLp id 2 P₀`)
and any $t \ge 0$, the scalar posterior overlap never exceeds the prior second moment:
$\Lambda_{P_0}(t) \le \int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x)$. -/
theorem scalarOverlapLambda_le_integral_sq (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp (fun x ↦ x) 2 P₀) {t : ℝ} (ht : 0 ≤ t) :
    scalarOverlapLambda P₀ t ≤ ∫ x, x ^ 2 ∂P₀ := by
  have h_sq_int : Integrable (fun x ↦ x ^ 2) P₀ := hX.integrable_sq
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [scalarOverlapLambda_zero]
    have h_id_int : Integrable (fun x ↦ x) P₀ := hX.integrable one_le_two
    set m := ∫ x, x ∂P₀
    have h_sub_int : Integrable (fun x ↦ x ^ 2 - 2 * m * x) P₀ :=
      h_sq_int.sub (h_id_int.const_mul (2 * m))
    have h_nn : 0 ≤ ∫ x, (x - m) ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun x ↦ (x - m) ^ 2) = fun x ↦ (x ^ 2 - 2 * m * x) + m ^ 2 by ext x; ring,
      integral_add h_sub_int (integrable_const (m ^ 2)),
      integral_sub h_sq_int (h_id_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h_nn
    nlinarith
  · rw [scalarOverlapLambda_def, ← integral_gaussianReal_integral_mul_exp_tilted P₀ ht h_sq_int]
    exact integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ mul_nonneg (tiltedPartitionZ_nonneg P₀ t _) (sq_nonneg _))
      (by simpa only [Function.comp_def, Prod.swap_prod_mk] using
        (integrable_prod_mul_exp_tilted_gaussianReal P₀ ht h_sq_int).swap.integral_prod_left)
      (ae_of_all _ fun _ ↦ tiltedPartitionZ_mul_tiltedPosteriorMean_sq_le P₀ ht_pos _)

end TiltedChannelDefsAndNishimori

/-! ### Exact closed forms and derivatives for centered Gaussian priors -/

section CenteredGaussianClosedForms

private lemma gaussianPDFReal_mul_exp_tilted_eq {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ}
    (ht : 0 < 1 + (v : ℝ) * t) (b x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (b * x - t * x ^ 2 / 2) =
      ((Real.sqrt (1 + (v : ℝ) * t))⁻¹ * Real.exp ((v : ℝ) * b ^ 2 / (2 * (1 + (v : ℝ) * t)))) *
        gaussianPDFReal ((v : ℝ) * b / (1 + (v : ℝ) * t)) (v / (1 + (v : ℝ) * t).toNNReal) x := by
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  rw [gaussianPDFReal, gaussianPDFReal, NNReal.coe_div, Real.coe_toNNReal _ ht.le]
  have h_sqrt : (Real.sqrt (2 * Real.pi * v))⁻¹ = (Real.sqrt (1 + (v : ℝ) * t))⁻¹ *
      (Real.sqrt (2 * Real.pi * ((v : ℝ) / (1 + (v : ℝ) * t))))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul ht.le]; congr 2; field_simp [ht.ne']
  have h_exp : Real.exp (-(x - 0) ^ 2 / (2 * v)) * Real.exp (b * x - t * x ^ 2 / 2) =
      Real.exp ((v : ℝ) * b ^ 2 / (2 * (1 + (v : ℝ) * t))) *
        Real.exp (-(x - (v : ℝ) * b / (1 + (v : ℝ) * t)) ^ 2 /
          (2 * ((v : ℝ) / (1 + (v : ℝ) * t)))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hv_ne, ht.ne']; ring
  rw [mul_assoc, h_sqrt, h_exp]; ring

/-- Closed form of the scalar Gaussian-tilted partition function for a centered Gaussian prior
$\mathcal{N}(0, v)$: whenever $1 + v t > 0$,
$\mathcal{Z}_{\mathcal{N}(0, v)}(t, b) = (1 + v t)^{-1/2} \exp(v b^2 / (2 (1 + v t)))$. -/
theorem tiltedPartitionZ_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < 1 + (v : ℝ) * t) (b : ℝ) :
    tiltedPartitionZ (gaussianReal 0 v) t b =
      (Real.sqrt (1 + (v : ℝ) * t))⁻¹ * Real.exp ((v : ℝ) * b ^ 2 / (2 * (1 + (v : ℝ) * t))) := by
  by_cases hv : v = 0
  · subst hv; simp [tiltedPartitionZ_def]
  · rw [tiltedPartitionZ_def, integral_gaussianReal_eq_integral_smul hv,
      show (fun x ↦ gaussianPDFReal 0 v x • Real.exp (b * x - t * x ^ 2 / 2)) =
        fun x ↦ ((Real.sqrt (1 + (v : ℝ) * t))⁻¹ *
          Real.exp ((v : ℝ) * b ^ 2 / (2 * (1 + (v : ℝ) * t)))) *
          gaussianPDFReal ((v : ℝ) * b / (1 + (v : ℝ) * t)) (v / (1 + (v : ℝ) * t).toNNReal) x by
        ext x; rw [smul_eq_mul]; exact gaussianPDFReal_mul_exp_tilted_eq hv ht b x,
      integral_const_mul,
      integral_gaussianPDFReal_eq_one _ (div_ne_zero hv (Real.toNNReal_pos.mpr ht).ne'), mul_one]

/-- Closed form of the scalar Gaussian-tilted posterior measure for a centered Gaussian prior
$\mathcal{N}(0, v)$: whenever $1 + v t > 0$,
$Q_{\mathcal{N}(0, v)}(\cdot; t, b) = \mathcal{N}(v b / (1 + v t), v / (1 + v t))$. -/
theorem tiltedPosterior_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < 1 + (v : ℝ) * t) (b : ℝ) :
    tiltedPosterior (gaussianReal 0 v) t b =
      gaussianReal ((v : ℝ) * b / (1 + (v : ℝ) * t)) (v / (1 + (v : ℝ) * t).toNNReal) := by
  by_cases hv : v = 0
  · subst hv; rw [tiltedPosterior_def, gaussianReal_zero_var]
    have h_ae : (fun x : ℝ ↦ b * x - t * x ^ 2 / 2) =ᵐ[Measure.dirac 0] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq,
        ae_dirac_iff (isClosed_eq (by fun_prop) continuous_const).measurableSet]; simp
    simp [MeasureTheory.tilted_congr h_ae]
  · have hv_post : v / (1 + (v : ℝ) * t).toNNReal ≠ 0 :=
      div_ne_zero hv (Real.toNNReal_pos.mpr ht).ne'
    set Z := (Real.sqrt (1 + (v : ℝ) * t))⁻¹ *
      Real.exp ((v : ℝ) * b ^ 2 / (2 * (1 + (v : ℝ) * t))) with hZ_def
    have hZ_pos : 0 < Z := by rw [hZ_def]; positivity
    rw [tiltedPosterior_def, Measure.tilted, show ∫ x, Real.exp (b * x - t * x ^ 2 / 2)
        ∂gaussianReal 0 v = Z by rw [← tiltedPartitionZ_def, tiltedPartitionZ_gaussianReal v ht b],
      gaussianReal_of_var_ne_zero 0 hv,
      ← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop),
      gaussianReal_of_var_ne_zero _ hv_post]
    congr 1; ext x; rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]; congr 1
    rw [mul_div_assoc', gaussianPDFReal_mul_exp_tilted_eq hv ht b x, ← hZ_def,
      mul_div_cancel_left₀ _ hZ_pos.ne']

/-- Closed form of the scalar Gaussian-tilted posterior mean for a centered Gaussian prior
$\mathcal{N}(0, v)$: whenever $1 + v t > 0$, $f_{\mathcal{N}(0, v)}(t, b) = v b / (1 + v t)$. -/
theorem tiltedPosteriorMean_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < 1 + (v : ℝ) * t) (b : ℝ) :
    tiltedPosteriorMean (gaussianReal 0 v) t b = (v : ℝ) * b / (1 + (v : ℝ) * t) := by
  rw [← integral_id_tiltedPosterior, tiltedPosterior_gaussianReal v ht b, integral_id_gaussianReal]

private lemma gaussianPDFReal_std_mul_tiltedPartitionZ_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (ξ : ℝ) :
    gaussianPDFReal 0 1 ξ * tiltedPartitionZ (gaussianReal 0 v) t (Real.sqrt t * ξ) =
      gaussianPDFReal 0 (1 + (v : ℝ) * t).toNNReal ξ := by
  have ht1 : 0 < 1 + (v : ℝ) * t := by positivity
  rw [tiltedPartitionZ_gaussianReal v ht1 (Real.sqrt t * ξ), gaussianPDFReal, gaussianPDFReal,
    NNReal.coe_one, Real.coe_toNNReal _ ht1.le]
  simp_rw [mul_one, sub_zero, mul_pow, Real.sq_sqrt ht]
  have h_exp : Real.exp (-ξ ^ 2 / 2) *
      Real.exp ((v : ℝ) * (t * ξ ^ 2) / (2 * (1 + (v : ℝ) * t))) =
      Real.exp (-ξ ^ 2 / (2 * (1 + (v : ℝ) * t))) := by
    rw [← Real.exp_add]; congr 1; field_simp [ht1.ne']; ring
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ξ ^ 2 / 2) *
      ((Real.sqrt (1 + (v : ℝ) * t))⁻¹ *
        Real.exp ((v : ℝ) * (t * ξ ^ 2) / (2 * (1 + (v : ℝ) * t)))) =
    ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 + (v : ℝ) * t))⁻¹) *
      (Real.exp (-ξ ^ 2 / 2) * Real.exp ((v : ℝ) * (t * ξ ^ 2) / (2 * (1 + (v : ℝ) * t)))) by ring,
    ← mul_inv, ← Real.sqrt_mul (by positivity), h_exp]

private lemma integral_sq_gaussianReal_zero (u : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 u = (u : ℝ) := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 u

/-- Closed form of the scalar posterior overlap map for a centered Gaussian prior
$\mathcal{N}(0, v)$: for all $t \ge 0$, $\Lambda_{\mathcal{N}(0, v)}(t) = v^2 t / (1 + v t)$. -/
theorem scalarOverlapLambda_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    scalarOverlapLambda (gaussianReal 0 v) t = (v : ℝ) ^ 2 * t / (1 + (v : ℝ) * t) := by
  have ht1 : 0 < 1 + (v : ℝ) * t := by positivity
  set u : ℝ≥0 := (1 + (v : ℝ) * t).toNNReal with hu_def
  have hu : u ≠ 0 := by rw [hu_def]; exact (Real.toNNReal_pos.mpr ht1).ne'
  rw [scalarOverlapLambda_def, integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun ξ ↦ gaussianPDFReal 0 1 ξ •
        (tiltedPartitionZ (gaussianReal 0 v) t (Real.sqrt t * ξ) *
          tiltedPosteriorMean (gaussianReal 0 v) t (Real.sqrt t * ξ) ^ 2)) =
      fun ξ ↦ ((v : ℝ) ^ 2 * t / (1 + (v : ℝ) * t) ^ 2) * (gaussianPDFReal 0 u ξ • ξ ^ 2) by
      ext ξ; rw [smul_eq_mul, smul_eq_mul, tiltedPosteriorMean_gaussianReal v ht1 (Real.sqrt t * ξ),
        div_pow, mul_pow, mul_pow, Real.sq_sqrt ht, ← mul_assoc,
        gaussianPDFReal_std_mul_tiltedPartitionZ_gaussianReal v ht ξ, ← hu_def]; ring,
    integral_const_mul, ← integral_gaussianReal_eq_integral_smul hu,
    integral_sq_gaussianReal_zero u, hu_def, Real.coe_toNNReal _ ht1.le]
  field_simp [ht1.ne']

/-- Closed form of the scalar posterior overlap map for the standard Gaussian prior
$\mathcal{N}(0, 1)$: for all $t \ge 0$, $\Lambda_{\mathcal{N}(0, 1)}(t) = t / (1 + t)$. -/
theorem scalarOverlapLambda_gaussianReal_std {t : ℝ} (ht : 0 ≤ t) :
    scalarOverlapLambda (gaussianReal 0 1) t = t / (1 + t) := by
  simpa using scalarOverlapLambda_gaussianReal 1 ht

/-- Closed form of the scalar log-partition potential for a centered Gaussian prior
$\mathcal{N}(0, v)$: for all $t \ge 0$,
$\Psi_{\mathcal{N}(0, v)}(t) = (v t - \log(1 + v t)) / 2$. -/
theorem scalarPotentialPsi_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    scalarPotentialPsi (gaussianReal 0 v) t = ((v : ℝ) * t - Real.log (1 + (v : ℝ) * t)) / 2 := by
  have ht1 : 0 < 1 + (v : ℝ) * t := by positivity
  set u : ℝ≥0 := (1 + (v : ℝ) * t).toNNReal with hu_def
  have hu : u ≠ 0 := by rw [hu_def]; exact (Real.toNNReal_pos.mpr ht1).ne'
  rw [scalarPotentialPsi_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h_eq : (fun ξ ↦ gaussianPDFReal 0 1 ξ •
      (tiltedPartitionZ (gaussianReal 0 v) t (Real.sqrt t * ξ) *
        Real.log (tiltedPartitionZ (gaussianReal 0 v) t (Real.sqrt t * ξ)))) =
      fun ξ ↦ (-Real.log (1 + (v : ℝ) * t) / 2) * gaussianPDFReal 0 u ξ +
        ((v : ℝ) * t / (2 * (1 + (v : ℝ) * t))) * (gaussianPDFReal 0 u ξ • ξ ^ 2) := by
    ext ξ; rw [smul_eq_mul, smul_eq_mul, ← mul_assoc,
      gaussianPDFReal_std_mul_tiltedPartitionZ_gaussianReal v ht ξ, ← hu_def,
      tiltedPartitionZ_gaussianReal v ht1 (Real.sqrt t * ξ),
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr ht1).ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt ht1.le, Real.log_exp, mul_pow, Real.sq_sqrt ht]; ring
  have h_int1 : Integrable (fun ξ ↦ (-Real.log (1 + (v : ℝ) * t) / 2) * gaussianPDFReal 0 u ξ) :=
    (integrable_gaussianPDFReal 0 u).const_mul _
  have h_sq_u : Integrable (fun ξ ↦ ξ ^ 2) (gaussianReal 0 u) :=
    (memLp_id_gaussianReal (μ := 0) (v := u) 2).integrable_sq
  have h_int2 : Integrable (fun ξ ↦
      ((v : ℝ) * t / (2 * (1 + (v : ℝ) * t))) * (gaussianPDFReal 0 u ξ • ξ ^ 2)) := by
    refine Integrable.const_mul ?_ _
    rw [gaussianReal_of_var_ne_zero 0 hu,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 u).aemeasurable
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h_sq_u
    simpa only [toReal_gaussianPDF] using h_sq_u
  rw [h_eq, integral_add h_int1 h_int2, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 hu, ← integral_gaussianReal_eq_integral_smul hu,
    integral_sq_gaussianReal_zero u, hu_def, Real.coe_toNNReal _ ht1.le]
  field_simp [ht1.ne']; ring

/-- Closed form of the scalar log-partition potential for the standard Gaussian prior
$\mathcal{N}(0, 1)$: for all $t \ge 0$, $\Psi_{\mathcal{N}(0, 1)}(t) = (t - \log(1 + t)) / 2$. -/
theorem scalarPotentialPsi_gaussianReal_std {t : ℝ} (ht : 0 ≤ t) :
    scalarPotentialPsi (gaussianReal 0 1) t = (t - Real.log (1 + t)) / 2 := by
  simpa using scalarPotentialPsi_gaussianReal 1 ht

/-- Right-derivative identity $\Psi_{\mathcal{N}(0, v)}'(t) = \frac{1}{2}
\Lambda_{\mathcal{N}(0, v)}(t)$ within $[0, \infty)$ for a centered Gaussian prior
$\mathcal{N}(0, v)$. -/
theorem hasDerivWithinAt_scalarPotentialPsi_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (scalarPotentialPsi (gaussianReal 0 v))
      (scalarOverlapLambda (gaussianReal 0 v) t / 2) (Set.Ici 0) t := by
  have ht1 : 0 < 1 + (v : ℝ) * t := by positivity
  have h_v : HasDerivAt (fun s : ℝ ↦ (v : ℝ) * s) (v : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (v : ℝ)
  have h_main : HasDerivAt (fun s : ℝ ↦ ((v : ℝ) * s - Real.log (1 + (v : ℝ) * s)) / 2)
      (scalarOverlapLambda (gaussianReal 0 v) t / 2) t :=
    ((h_v.sub ((h_v.const_add 1).log ht1.ne')).div_const 2).congr_deriv
      (by rw [scalarOverlapLambda_gaussianReal v ht]; field_simp [ht1.ne']; ring)
  exact h_main.hasDerivWithinAt.congr (fun s hs ↦ scalarPotentialPsi_gaussianReal v hs)
    (scalarPotentialPsi_gaussianReal v ht)

/-- Two-sided derivative identity $\Psi_{\mathcal{N}(0, v)}'(t) = \frac{1}{2}
\Lambda_{\mathcal{N}(0, v)}(t)$ on $(0, \infty)$ for a centered Gaussian prior
$\mathcal{N}(0, v)$. -/
theorem hasDerivAt_scalarPotentialPsi_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scalarPotentialPsi (gaussianReal 0 v))
      (scalarOverlapLambda (gaussianReal 0 v) t / 2) t :=
  (hasDerivWithinAt_scalarPotentialPsi_gaussianReal v ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Explicit `deriv` formula for `ProbabilityTheory.scalarPotentialPsi` at $t > 0$ under a centered
Gaussian prior $\mathcal{N}(0, v)$. -/
theorem deriv_scalarPotentialPsi_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    deriv (scalarPotentialPsi (gaussianReal 0 v)) t =
      scalarOverlapLambda (gaussianReal 0 v) t / 2 :=
  (hasDerivAt_scalarPotentialPsi_gaussianReal v ht).deriv

/-- Right-derivative $\Lambda_{\mathcal{N}(0, v)}'(t) = v^2 / (1 + v t)^2$ within $[0, \infty)$
for a centered Gaussian prior $\mathcal{N}(0, v)$. -/
theorem hasDerivWithinAt_scalarOverlapLambda_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (scalarOverlapLambda (gaussianReal 0 v))
      ((v : ℝ) ^ 2 / (1 + (v : ℝ) * t) ^ 2) (Set.Ici 0) t := by
  have ht1 : 0 < 1 + (v : ℝ) * t := by positivity
  have h_num : HasDerivAt (fun s : ℝ ↦ (v : ℝ) ^ 2 * s) ((v : ℝ) ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul ((v : ℝ) ^ 2)
  have h_den : HasDerivAt (fun s : ℝ ↦ 1 + (v : ℝ) * s) (v : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (v : ℝ)).const_add 1
  exact ((h_num.div h_den ht1.ne').congr_deriv (by congr 1; ring)).hasDerivWithinAt.congr
    (fun s hs ↦ scalarOverlapLambda_gaussianReal v hs) (scalarOverlapLambda_gaussianReal v ht)

/-- Two-sided derivative $\Lambda_{\mathcal{N}(0, v)}'(t) = v^2 / (1 + v t)^2$ on $(0, \infty)$
for a centered Gaussian prior $\mathcal{N}(0, v)$. -/
theorem hasDerivAt_scalarOverlapLambda_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scalarOverlapLambda (gaussianReal 0 v))
      ((v : ℝ) ^ 2 / (1 + (v : ℝ) * t) ^ 2) t :=
  (hasDerivWithinAt_scalarOverlapLambda_gaussianReal v ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Explicit `deriv` formula for `ProbabilityTheory.scalarOverlapLambda` at $t > 0$ under a
centered Gaussian prior $\mathcal{N}(0, v)$. -/
theorem deriv_scalarOverlapLambda_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    deriv (scalarOverlapLambda (gaussianReal 0 v)) t = (v : ℝ) ^ 2 / (1 + (v : ℝ) * t) ^ 2 :=
  (hasDerivAt_scalarOverlapLambda_gaussianReal v ht).deriv

/-- At $t = 0$, the right-derivative of $\Lambda_{\mathcal{N}(0, v)}(t)$ within $[0, \infty)$
equals $(\int x^2\,\mathrm{d}\mathcal{N}(0, v)(x))^2 = v^2$. -/
theorem hasDerivWithinAt_scalarOverlapLambda_gaussianReal_zero (v : ℝ≥0) :
    HasDerivWithinAt (scalarOverlapLambda (gaussianReal 0 v))
      ((∫ x, x ^ 2 ∂gaussianReal 0 v) ^ 2) (Set.Ici 0) 0 := by
  rw [integral_sq_gaussianReal_zero v]
  simpa using hasDerivWithinAt_scalarOverlapLambda_gaussianReal v le_rfl

end CenteredGaussianClosedForms

/-! ### Sub-Gaussian priors and zero-SNR right-derivative of the overlap map -/

section SubgaussianZeroSNRDerivative

/-- Every centered Gaussian law $\mathcal{N}(0, v)$ ($v \ge 0$) satisfies
`ProbabilityTheory.HasSubgaussianMGF` with sub-Gaussian variance parameter $v$. -/
theorem hasSubgaussianMGF_id_gaussianReal (v : ℝ≥0) :
    HasSubgaussianMGF (fun x ↦ x) v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by simp [mgf_fun_id_gaussianReal]

/-- Jensen lower bound $\mathcal{Z}_{P_0}(t, b) \ge \exp(-t m_2 / 2)$ for any centered
square-integrable probability measure $P_0$ on $\mathbb{R}$ and $t > 0$. -/
lemma tiltedPartitionZ_ge_exp_neg_mul_of_integral_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX2 : MemLp (fun x ↦ x) 2 P₀) (h0 : ∫ x, x ∂P₀ = 0) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Real.exp (-t * (∫ x, x ^ 2 ∂P₀) / 2) ≤ tiltedPartitionZ P₀ t b := by
  have h_int1 : Integrable (fun x ↦ x) P₀ := hX2.integrable one_le_two
  have h_int2 : Integrable (fun x ↦ x ^ 2) P₀ := hX2.integrable_sq
  have h_eq : (fun x ↦ b * x - t * x ^ 2 / 2) = fun x ↦ b * x - (t / 2) * x ^ 2 := by ext x; ring
  have h_jen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all P₀ fun _ ↦ Set.mem_univ _)
    (h_eq ▸ (h_int1.const_mul b).sub (h_int2.const_mul (t / 2))) (integrable_exp_tilted P₀ ht b)
  rw [h_eq, integral_sub (h_int1.const_mul b) (h_int2.const_mul (t / 2)), integral_const_mul,
    integral_const_mul, h0, mul_zero, zero_sub] at h_jen
  exact (le_of_eq (by congr 1; ring)).trans h_jen

/-- Elementary first-order exponential remainder bound: for every $u \in \mathbb{R}$,
$|\exp(u) - 1| \le |u| \exp(\max(u, 0))$. -/
theorem abs_exp_sub_one_le_mul_exp_max (u : ℝ) :
    |Real.exp u - 1| ≤ |u| * Real.exp (max u 0) := by
  have h_low : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have h_up : Real.exp u - 1 ≤ u * Real.exp u := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-u)] : 1 - Real.exp (-u) ≤ u) (Real.exp_pos u).le
    have h2 : Real.exp u * (1 - Real.exp (-u)) = Real.exp u - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rwa [h2, mul_comm] at h1
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg (hu.trans h_low), abs_of_nonneg hu, max_eq_left hu]; exact h_up
  · rw [abs_of_nonpos (h_up.trans (mul_nonpos_of_nonpos_of_nonneg hu.le (Real.exp_pos u).le)),
      abs_of_neg hu, max_eq_right hu.le, Real.exp_zero, mul_one]
    linarith

private lemma abs_tilted_diff_quotient_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ξ x : ℝ) :
    |x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t)| ≤
      (|ξ| * x ^ 2 + |x| ^ 3 / 2) * Real.exp (Real.sqrt t * |ξ| * |x|) := by
  set u := Real.sqrt t * ξ * x - t * x ^ 2 / 2 with hu_def
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hst_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hu_max : max u 0 ≤ Real.sqrt t * |ξ| * |x| := max_le (by
    have h1 := (le_abs_self (Real.sqrt t * ξ * x)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_pos hst_pos])
    rw [hu_def]; linarith [show 0 ≤ t * x ^ 2 / 2 by positivity]) (by positivity)
  have hu_div : |u| / Real.sqrt t ≤ |ξ| * |x| + x ^ 2 / 2 := by
    rw [← abs_of_pos hst_pos, ← abs_div, show u / Real.sqrt t = ξ * x - Real.sqrt t * (x ^ 2 / 2)
      by rw [hu_def, show t * x ^ 2 / 2 = Real.sqrt t ^ 2 * x ^ 2 / 2 by rw [Real.sq_sqrt ht0.le]];
         field_simp [hst_pos.ne']]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos hst_pos, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
      nlinarith [sq_nonneg x])
  rw [abs_mul, abs_div, abs_of_pos hst_pos]
  calc |x| * (|Real.exp u - 1| / Real.sqrt t)
      ≤ |x| * ((|u| * Real.exp (max u 0)) / Real.sqrt t) := by
        gcongr; exact abs_exp_sub_one_le_mul_exp_max u
    _ = |x| * (|u| / Real.sqrt t) * Real.exp (max u 0) := by ring
    _ ≤ |x| * (|ξ| * |x| + x ^ 2 / 2) * Real.exp (Real.sqrt t * |ξ| * |x|) := by gcongr
    _ = (|ξ| * x ^ 2 + |x| ^ 3 / 2) * Real.exp (Real.sqrt t * |ξ| * |x|) := by
        have hx2 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
        have hx3 : |x| * x ^ 2 = |x| ^ 3 := by rw [← sq_abs, ← pow_succ']
        rw [show |x| * (|ξ| * |x| + x ^ 2 / 2) = |ξ| * (|x| * |x|) + (|x| * x ^ 2) / 2 by ring,
          hx2, hx3]

private lemma exp_mul_abs_le_add (a x : ℝ) :
    Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp (-a * x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-a * x)]
  · rw [abs_of_neg hx, show a * -x = -a * x by ring]; linarith [Real.exp_pos (a * x)]

/-- For any random variable $X$ with a sub-Gaussian moment-generating function with respect to a
measure $\mu$ and any $a \in \mathbb{R}$, $\omega \mapsto \exp(a |X(\omega)|)$ is
$\mu$-integrable. -/
theorem HasSubgaussianMGF.integrable_exp_mul_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * |X ω|)) μ :=
  ProbabilityTheory.integrable_exp_mul_abs (hX.integrable_exp_mul a) (hX.integrable_exp_mul (-a))

/-- For any random variable $X$ with a sub-Gaussian moment-generating function with respect to a
measure $\mu$ and any $a \in \mathbb{R}$, $\omega \mapsto \exp(a |X(\omega)|)$ belongs to
$L^2(\mu)$. -/
theorem HasSubgaussianMGF.memLp_two_exp_mul_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (a : ℝ) :
    MemLp (fun ω ↦ Real.exp (a * |X ω|)) 2 μ := by
  rw [memLp_two_iff_integrable_sq (hX.integrable_exp_mul_abs a).aestronglyMeasurable]
  refine (hX.integrable_exp_mul_abs (2 * a)).congr (ae_of_all μ fun ω ↦ ?_)
  dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring

/-- For any random variable $X$ with a sub-Gaussian moment-generating function with respect to a
measure $\mu$ and any $k \ne 0$, the power $\omega \mapsto |X(\omega)|^k$ belongs to
$L^2(\mu)$. -/
theorem HasSubgaussianMGF.memLp_two_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {k : ℕ} (hk : k ≠ 0) :
    MemLp (fun ω ↦ |X ω| ^ k) 2 μ := by
  rw [memLp_two_iff_integrable_sq (by have := hX.aestronglyMeasurable; fun_prop)]
  have hm : MemLp X ((2 * k : ℕ) : ℝ≥0∞) μ := by simpa [Nat.cast_mul] using hX.memLp (2 * k)
  refine (hm.integrable_norm_pow (mul_ne_zero two_ne_zero hk)).congr (ae_of_all μ fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, mul_comm 2 k, pow_mul]

private lemma memLp_two_tilted_poly_bound {P₀ : Measure ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF (fun x ↦ x) c P₀) (ξ : ℝ) :
    MemLp (fun x ↦ |ξ| * x ^ 2 + |x| ^ 3 / 2) 2 P₀ := by
  have h2 : MemLp (fun x ↦ x ^ 2) 2 P₀ := by
    simpa only [sq_abs] using hX.memLp_two_abs_pow (k := 2) (by norm_num)
  have h3 := (hX.memLp_two_abs_pow (k := 3) (by norm_num)).const_mul (1 / 2 : ℝ)
  refine ((h2.const_mul |ξ|).add h3).congr_norm (by fun_prop) (ae_of_all P₀ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]; congr 1; ring

/-- For any random variable $X$ with a sub-Gaussian moment-generating function of parameter $c$
with respect to a measure $\mu$ and any $a \in \mathbb{R}$,
$\int \exp(a |X(\omega)|)\,\mathrm{d}\mu(\omega) \le 2 \exp(c a^2 / 2)$. -/
theorem HasSubgaussianMGF.integral_exp_mul_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (a : ℝ) :
    ∫ ω, Real.exp (a * |X ω|) ∂μ ≤ 2 * Real.exp ((c : ℝ) * a ^ 2 / 2) := by
  have hsum : Integrable (fun ω ↦ Real.exp (a * X ω) + Real.exp (-a * X ω)) μ :=
    (hX.integrable_exp_mul a).add (hX.integrable_exp_mul (-a))
  exact (integral_mono (hX.integrable_exp_mul_abs a) hsum
    fun ω ↦ exp_mul_abs_le_add a (X ω)).trans (by
      rw [integral_add (hX.integrable_exp_mul a) (hX.integrable_exp_mul (-a)), ← mgf, ← mgf]
      exact (add_le_add (hX.mgf_le a) (hX.mgf_le (-a))).trans_eq (by rw [neg_sq]; ring))

private lemma tilted_diff_quotient_integral_eq {P₀ : Measure ℝ} [IsProbabilityMeasure P₀] {c : ℝ≥0}
    (hX : HasSubgaussianMGF (fun x ↦ x) c P₀) {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t =
      ∫ x, x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t) ∂P₀ := by
  have h0 : ∫ x, x ∂P₀ = 0 := hX.integral_eq_zero
  rw [← sub_zero (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀), ← h0,
    ← integral_sub (integrable_mul_exp_tilted P₀ ht (Real.sqrt t * ξ)) hX.integrable,
    ← integral_div]
  exact integral_congr_ae (ae_of_all P₀ fun _ ↦ by ring)

private lemma tendsto_tilted_diff_quotient_zero {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {c : ℝ≥0} (hX : HasSubgaussianMGF (fun x ↦ x) c P₀) (ξ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦
      ((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t) ^ 2 /
        tiltedPartitionZ P₀ t (Real.sqrt t * ξ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∫ x, x ^ 2 ∂P₀) ^ 2 * ξ ^ 2)) := by
  have hZ_lim : Filter.Tendsto (fun t : ℝ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    rw [show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂P₀ by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Real.exp (|ξ| * |x|)) (Filter.Eventually.of_forall fun _ ↦
        (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
      ?_ (hX.integrable_exp_mul_abs |ξ|) (ae_of_all P₀ fun x ↦ ?_)
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
        ae_of_all P₀ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have h_le1 : Real.sqrt t * ξ * x ≤ |ξ| * |x| :=
        ((le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
          mul_assoc])).trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht.2.le)
            (by positivity)).trans_eq (one_mul _))
      linarith [mul_nonneg ht.1.le (sq_nonneg x)]
    · simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h_dom_int : Integrable
      (fun x ↦ (|ξ| * x ^ 2 + |x| ^ 3 / 2) * Real.exp (|ξ| * |x|)) P₀ :=
    ((memLp_two_tilted_poly_bound hX ξ).integrable_mul
      (hX.memLp_two_exp_mul_abs |ξ|)).congr (ae_of_all P₀ fun _ ↦ rfl)
  have hN_lim : Filter.Tendsto
      (fun t : ℝ ↦
        ∫ x, x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t) ∂P₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ξ * ∫ x, x ^ 2 ∂P₀)) := by
    rw [show ξ * ∫ x, x ^ 2 ∂P₀ = ∫ x, x * (ξ * x) ∂P₀ by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all P₀ fun _ ↦ by ring)]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (|ξ| * x ^ 2 + |x| ^ 3 / 2) * Real.exp (|ξ| * |x|))
      (Filter.Eventually.of_forall fun _ ↦
        (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
      ?_ h_dom_int (ae_of_all P₀ fun x ↦ ?_)
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
        ae_of_all P₀ fun x ↦ ?_
      rw [Real.norm_eq_abs]
      refine (abs_tilted_diff_quotient_le ht.1 ht.2.le ξ x).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [Real.sqrt_le_one.mpr ht.2.le, mul_nonneg (abs_nonneg ξ) (abs_nonneg x)]
    · set φ : ℝ → ℝ := fun s ↦ Real.exp (s * (ξ * x) - s ^ 2 * (x ^ 2 / 2))
      have h_deriv : HasDerivAt φ (ξ * x) 0 := by
        simpa [φ] using (((hasDerivAt_id (0 : ℝ)).mul_const (ξ * x)).sub
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (x ^ 2 / 2))).exp
      have h_sqrt_lim : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 {0}ᶜ) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt
        (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht using (Real.sqrt_pos.mpr ht).ne')
      refine (((hasDerivAt_iff_tendsto_slope_zero.mp h_deriv).comp h_sqrt_lim).const_mul x).congr'
        ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_def, φ]
      rw [zero_add, Real.sq_sqrt ht.le,
        show Real.exp ((0 : ℝ) * (ξ * x) - (0 : ℝ) ^ 2 * (x ^ 2 / 2)) = 1 by simp, smul_eq_mul,
        show Real.sqrt t * (ξ * x) - t * (x ^ 2 / 2) = Real.sqrt t * ξ * x - t * x ^ 2 / 2 by ring]
      ring
  have hN_eq := hN_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht
    using (tilted_diff_quotient_integral_eq hX ht ξ).symm)
  convert (hN_eq.pow 2).div hZ_lim one_ne_zero using 2; ring

private lemma integrable_tilted_dom_gaussianReal (m₂ m₄ m₆ : ℝ) :
    Integrable
      (fun ξ ↦ Real.exp (m₂ / 2) * (2 * (2 * m₄ * ξ ^ 2 + m₆) * Real.exp (ξ ^ 2 / 4)))
      (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have h_e0 : Integrable (fun ξ : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h_e2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (s := 2) (by positivity)
      (by norm_num)
  refine (((h_e2.const_mul (2 * m₄)).add (h_e0.const_mul m₆)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (m₂ / 2) * 2)).congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, smul_eq_mul]
  simp_rw [mul_one, sub_zero]
  have h_exp : Real.exp (-ξ ^ 2 / 2) * Real.exp (ξ ^ 2 / 4) =
      Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [show ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (m₂ / 2) * 2) *
      (2 * m₄ * (ξ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) + m₆ * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (m₂ / 2) * 2 * (2 * m₄ * ξ ^ 2 + m₆) *
      Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) by ring, ← h_exp]
  ring

/-- For any probability measure $P_0$ on $\mathbb{R}$ whose identity variable satisfies
`ProbabilityTheory.HasSubgaussianMGF`, the scalar posterior overlap map $\Lambda_{P_0}$ has
right-derivative within $[0, \infty)$ at $t = 0$ equal to
$(\int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x))^2$. -/
theorem hasDerivWithinAt_scalarOverlapLambda_zero_of_hasSubgaussianMGF (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] {c : ℝ≥0} (hX : HasSubgaussianMGF (fun x ↦ x) c P₀) :
    HasDerivWithinAt (scalarOverlapLambda P₀) ((∫ x, x ^ 2 ∂P₀) ^ 2) (Set.Ici 0) 0 := by
  have h0 : ∫ x, x ∂P₀ = 0 := hX.integral_eq_zero
  have hLam0 : scalarOverlapLambda P₀ 0 = 0 := by rw [scalarOverlapLambda_zero, h0, sq, mul_zero]
  set m₂ := ∫ x, x ^ 2 ∂P₀
  have hm₂_nonneg : 0 ≤ m₂ := integral_nonneg fun x ↦ sq_nonneg x
  have h_int4 : Integrable (fun x ↦ x ^ 4) P₀ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mp
      (hX.memLp_two_abs_pow (k := 2) (by norm_num))).congr
      (ae_of_all P₀ fun x ↦ by dsimp only; rw [sq_abs]; ring)
  have h_int6 : Integrable (fun x ↦ x ^ 6) P₀ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mp
      (hX.memLp_two_abs_pow (k := 3) (by norm_num))).congr
      (ae_of_all P₀ fun x ↦ by dsimp only; rw [← pow_mul, mul_comm 3 2, pow_mul, sq_abs]; ring)
  set m₄ := ∫ x, x ^ 4 ∂P₀; set m₆ := ∫ x, x ^ 6 ∂P₀
  have hm4_nonneg : 0 ≤ m₄ := integral_nonneg fun _ ↦ by positivity
  have hm6_nonneg : 0 ≤ m₆ := integral_nonneg fun _ ↦ by positivity
  set δ := min (1 : ℝ) (1 / (8 * ((c : ℝ) + 1)))
  have hδ_pos : 0 < δ := by positivity
  set B : ℝ → ℝ := fun ξ ↦
    Real.exp (m₂ / 2) * (2 * (2 * m₄ * ξ ^ 2 + m₆) * Real.exp (ξ ^ 2 / 4))
  set F : ℝ → ℝ → ℝ := fun t ξ ↦
    ((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t) ^ 2 /
      tiltedPartitionZ P₀ t (Real.sqrt t * ξ)
  have hF_lim : Filter.Tendsto (fun t ↦ ∫ ξ, F t ξ ∂gaussianReal 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m₂ ^ 2)) := by
    rw [show m₂ ^ 2 = ∫ ξ, m₂ ^ 2 * ξ ^ 2 ∂gaussianReal 0 1 by
      rw [integral_const_mul, integral_sq_gaussianReal_zero 1, NNReal.coe_one, mul_one]]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_
      (integrable_tilted_dom_gaussianReal m₂ m₄ m₆)
      (ae_of_all _ fun ξ ↦ tendsto_tilted_diff_quotient_zero hX ξ)
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun t ht ↦ ?_
      have hN_meas : AEStronglyMeasurable
          (fun ξ ↦ ∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀)
          (gaussianReal 0 1) := by
        simpa only [Function.comp_def, Prod.swap_prod_mk] using
          (integrable_prod_mul_exp_tilted_gaussianReal P₀ ht.1.le hX.integrable).swap
            |>.integral_prod_left.aestronglyMeasurable
      have hZ_inv := (measurable_inv.comp_aemeasurable
        (integrable_tiltedPartitionZ_gaussianReal P₀ ht.1.le).aestronglyMeasurable.aemeasurable
        ).aestronglyMeasurable
      exact ((((by simpa only [div_eq_mul_inv] using hN_meas.mul_const (Real.sqrt t)⁻¹ :
        AEStronglyMeasurable (fun ξ ↦ (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀)
          / Real.sqrt t) (gaussianReal 0 1)).pow 2).mul hZ_inv).congr
        (ae_of_all _ fun _ ↦ by dsimp [F]; ring))
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun t ht ↦ ae_of_all _ fun ξ ↦ ?_
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
      have ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1)) := ht.2.le.trans (min_le_right _ _)
      have hZ_pos : 0 < tiltedPartitionZ P₀ t (Real.sqrt t * ξ) :=
        tiltedPartitionZ_pos_of_pos P₀ ht0 _
      have hZ_ge : Real.exp (-m₂ / 2) ≤ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) :=
        (Real.exp_le_exp.mpr (by nlinarith)).trans
          (tiltedPartitionZ_ge_exp_neg_mul_of_integral_zero P₀ (hX.memLp 2) h0 ht0 _)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hZ_pos.le)]
      have h_poly_lp := memLp_two_tilted_poly_bound hX ξ
      have h_exp_lp : MemLp (fun x ↦ Real.exp (Real.sqrt t * |ξ| * |x|)) 2 P₀ := by
        simpa only [mul_assoc] using hX.memLp_two_exp_mul_abs (Real.sqrt t * |ξ|)
      have h_prod_int : Integrable
          (fun x ↦ (|ξ| * x ^ 2 + |x| ^ 3 / 2) * Real.exp (Real.sqrt t * |ξ| * |x|)) P₀ :=
        (h_poly_lp.integrable_mul h_exp_lp).congr (ae_of_all P₀ fun _ ↦ rfl)
      have hN_abs :
          |∫ x, x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t) ∂P₀| ≤
            ∫ x, (|ξ| * x ^ 2 + |x| ^ 3 / 2) * Real.exp (Real.sqrt t * |ξ| * |x|) ∂P₀ :=
        abs_integral_le_integral_abs.trans (integral_mono
          (h_prod_int.mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
            (ae_of_all P₀ fun x ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le
              (abs_tilted_diff_quotient_le ht0 ht1 ξ x)))
          h_prod_int fun x ↦ abs_tilted_diff_quotient_le ht0 ht1 ξ x)
      have hN_sq :
          ((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t) ^ 2 ≤
            (2 * m₄ * ξ ^ 2 + m₆) * (2 * Real.exp (ξ ^ 2 / 4)) := by
        rw [tilted_diff_quotient_integral_eq hX ht0 ξ, ← sq_abs]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hN_abs 2
        have h2 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h_poly_lp h_exp_lp
        have h_poly_le : ∫ x, (|ξ| * x ^ 2 + |x| ^ 3 / 2) ^ 2 ∂P₀ ≤ 2 * m₄ * ξ ^ 2 + m₆ := by
          have h_rhs : Integrable (fun x ↦ (2 * ξ ^ 2) * x ^ 4 + x ^ 6) P₀ :=
            (h_int4.const_mul (2 * ξ ^ 2)).add h_int6
          refine (integral_mono ((memLp_two_iff_integrable_sq h_poly_lp.aestronglyMeasurable).mp
            h_poly_lp) h_rhs fun x ↦ ?_).trans_eq
            (by rw [integral_add (h_int4.const_mul (2 * ξ ^ 2)) h_int6, integral_const_mul]; ring)
          have hexp : (|ξ| * x ^ 2 + |x| ^ 3 / 2) ^ 2 + (|ξ| * x ^ 2 - |x| ^ 3 / 2) ^ 2 =
            2 * |ξ| ^ 2 * x ^ 4 + (|x| ^ 2) ^ 3 / 2 := by ring
          rw [sq_abs, sq_abs, show (x ^ 2) ^ 3 = x ^ 6 by ring] at hexp
          linarith [sq_nonneg (|ξ| * x ^ 2 - |x| ^ 3 / 2), show 0 ≤ x ^ 6 by positivity]
        have h_exp_le : ∫ x, Real.exp (Real.sqrt t * |ξ| * |x|) ^ 2 ∂P₀ ≤
            2 * Real.exp (ξ ^ 2 / 4) := by
          rw [show (fun x ↦ Real.exp (Real.sqrt t * |ξ| * |x|) ^ 2) =
            fun x ↦ Real.exp ((2 * Real.sqrt t * |ξ|) * |x|) by
            ext x; rw [sq, ← Real.exp_add]; congr 1; ring]
          refine (hX.integral_exp_mul_abs_le _).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
          rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, sq_abs]
          have hc1 : 0 < 8 * ((c : ℝ) + 1) := by positivity
          have hc_le : (c : ℝ) * t ≤ 1 / 8 := ((mul_le_mul (by linarith : (c : ℝ) ≤ (c : ℝ) + 1)
            ht_c ht0.le (by positivity)).trans_eq (by field_simp [hc1.ne']))
          nlinarith [sq_nonneg ξ]
        exact h1.trans (h2.trans (mul_le_mul h_poly_le h_exp_le
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)))
      exact (div_le_div₀ (by positivity) hN_sq (Real.exp_pos _) hZ_ge).trans_eq
        (by dsimp [B]; rw [div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg]; ring)
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext t; simp [lt_iff_le_and_ne, eq_comm]]
  refine hF_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, hLam0, sub_zero, sub_zero, scalarOverlapLambda_def, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [F]
  set Z := tiltedPartitionZ P₀ t (Real.sqrt t * ξ) with hZ_def
  set N := ∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀ with hN_def
  have hZ : Z ≠ 0 := (tiltedPartitionZ_pos_of_pos P₀ ht _).ne'
  rw [tiltedPartitionZ_mul_tiltedPosteriorMean_sq P₀ ht _, ← hZ_def, ← hN_def, div_pow,
    Real.sq_sqrt ht.le]; field_simp [hZ, ht.ne']

end SubgaussianZeroSNRDerivative

end ProbabilityTheory
