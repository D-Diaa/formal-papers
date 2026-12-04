module

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Local Polynomial Weighted Least Squares, Compact Lipschitz Kernels, and Taylor Bias Bounds

Finite-sample univariate local polynomial weighted least-squares (WLS) regression and derivative
estimation around a query point $x_0 \in \mathbb{R}$, together with compactly supported Lipschitz
smoothing kernels, the Epanechnikov kernel, equivalent-kernel linear smoother weights, exact
polynomial reproduction up to degree $d$, and $(d + 1)$-st order Taylor remainder bias bounds via
`TauCeti.abs_sub_taylorWithinEval_le`.

## Main declarations

- `ProbabilityTheory.IsCompactLipschitzKernel`, `ProbabilityTheory.epanechnikovKernel`,
  `ProbabilityTheory.isDensityKernel_epanechnikovKernel`,
  `ProbabilityTheory.isSecondOrderKernel_epanechnikovKernel`,
  `ProbabilityTheory.isCompactLipschitzKernel_epanechnikovKernel`: compactly supported Lipschitz
  density kernels strictly bounded below on $[-\tfrac{1}{2}, \tfrac{1}{2}]$, together with the
  Epanechnikov kernel $K(z) = \frac{3}{4} \max(0, 1 - z^2)$ with $c_{K,+} = \frac{9}{16}$ and
  $L_K = \frac{3}{2}$.
- `ProbabilityTheory.localPolyDesign`, `ProbabilityTheory.localPolyWeightMat`,
  `ProbabilityTheory.localPolyGram`, `ProbabilityTheory.localPolyWLSObj`,
  `ProbabilityTheory.localPolyCoeffs`, `ProbabilityTheory.localPolyWeights`,
  `ProbabilityTheory.localPolyEstimator`,
  `ProbabilityTheory.localPolyEstimator_eq_sum_mul`: local polynomial design matrix, diagonal
  rescaled-kernel weight matrix, local Gram matrix, weighted least-squares objective, closed-form
  coefficient vector, equivalent-kernel linear smoother weights, and $k$-th derivative estimator.
- `ProbabilityTheory.isHermitian_localPolyGram`, `ProbabilityTheory.posSemidef_localPolyGram`,
  `ProbabilityTheory.isMinOn_localPolyWLSObj_iff_eq_localPolyCoeffs`,
  `ProbabilityTheory.existsUnique_isMinOn_localPolyWLSObj`: symmetry, positive semidefiniteness,
  and unique global minimization of `localPolyWLSObj` under positive definiteness of
  `localPolyGram`.
- `ProbabilityTheory.sum_localPolyWeights_mul_pow_eq`,
  `ProbabilityTheory.localPolyWeights_eq_zero_of_bandwidth_le`,
  `ProbabilityTheory.abs_bias_localPolyEstimator_le`: exact polynomial reproduction up to degree
  $d$, vanishing of weights outside the bandwidth window, and $(d + 1)$-st order Taylor bias bound.
- `ProbabilityTheory.localPoly_fin_three_quadratic_witness`,
  `ProbabilityTheory.not_posDef_localPolyGram_fin_one_quadratic`: concrete `Fin 3` positive-definite
  exact derivative recovery witness and `M = 1` singular sharpness witness for quadratic local
  polynomial fits.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix Nat

namespace ProbabilityTheory

/-! ### 1. Compactly Supported Lipschitz Kernels and the Epanechnikov Kernel -/

/-- A smoothing kernel $K : \mathbb{R} \to \mathbb{R}$ is a compactly supported Lipschitz density
kernel with central lower bound $c_{K,+} > 0$ and Lipschitz constant $L_K \ge 0$ if $K \ge 0$,
$K(z) = 0$ for $|z| \ge 1$, $K$ is Lebesgue integrable with $\int_{\mathbb{R}} K = 1$,
$|K(z_1) - K(z_2)| \le L_K |z_1 - z_2|$ on $\mathbb{R}$, and $K(z) \ge c_{K,+}$ for all
$z \in [-\tfrac{1}{2}, \tfrac{1}{2}]$. -/
def IsCompactLipschitzKernel (K : ℝ → ℝ) (cKpos LK : ℝ) : Prop :=
  (∀ z, 0 ≤ K z) ∧ (∀ z, 1 ≤ |z| → K z = 0) ∧ Integrable K volume ∧ (∫ z, K z = 1) ∧
    (0 ≤ LK ∧ ∀ z₁ z₂, |K z₁ - K z₂| ≤ LK * |z₁ - z₂|) ∧
    (0 < cKpos ∧ ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), cKpos ≤ K z)

/-- Unfolding lemma for `IsCompactLipschitzKernel`. -/
lemma isCompactLipschitzKernel_def (K : ℝ → ℝ) (cKpos LK : ℝ) :
    IsCompactLipschitzKernel K cKpos LK =
      ((∀ z, 0 ≤ K z) ∧ (∀ z, 1 ≤ |z| → K z = 0) ∧ Integrable K volume ∧ (∫ z, K z = 1) ∧
        (0 ≤ LK ∧ ∀ z₁ z₂, |K z₁ - K z₂| ≤ LK * |z₁ - z₂|) ∧
        (0 < cKpos ∧ ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), cKpos ≤ K z)) := by rfl

/-- Characterization of `IsCompactLipschitzKernel`. -/
@[simp, grind =]
lemma isCompactLipschitzKernel_iff {K : ℝ → ℝ} {cKpos LK : ℝ} :
    IsCompactLipschitzKernel K cKpos LK ↔
      (∀ z, 0 ≤ K z) ∧ (∀ z, 1 ≤ |z| → K z = 0) ∧ Integrable K volume ∧ (∫ z, K z = 1) ∧
        (0 ≤ LK ∧ ∀ z₁ z₂, |K z₁ - K z₂| ≤ LK * |z₁ - z₂|) ∧
        (0 < cKpos ∧ ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), cKpos ≤ K z) := by exact Iff.rfl

section CompactLipschitzProjections

variable {K : ℝ → ℝ} {cKpos LK : ℝ}

/-- Pointwise nonnegativity of a compactly supported Lipschitz kernel. -/
lemma IsCompactLipschitzKernel.nonneg (hK : IsCompactLipschitzKernel K cKpos LK) (z : ℝ) :
    0 ≤ K z := hK.1 z

/-- Vanishing of a compactly supported Lipschitz kernel outside $(-1, 1)$. -/
lemma IsCompactLipschitzKernel.eq_zero_of_one_le (hK : IsCompactLipschitzKernel K cKpos LK)
    {z : ℝ} (hz : 1 ≤ |z|) : K z = 0 := hK.2.1 z hz

/-- Lebesgue integrability of a compactly supported Lipschitz kernel. -/
lemma IsCompactLipschitzKernel.integrable (hK : IsCompactLipschitzKernel K cKpos LK) :
    Integrable K volume := hK.2.2.1

/-- Unit total Lebesgue integral of a compactly supported Lipschitz kernel. -/
lemma IsCompactLipschitzKernel.integral_eq_one (hK : IsCompactLipschitzKernel K cKpos LK) :
    ∫ z, K z = 1 := hK.2.2.2.1

/-- Nonnegativity of the Lipschitz constant `LK`. -/
lemma IsCompactLipschitzKernel.lip_nonneg (hK : IsCompactLipschitzKernel K cKpos LK) :
    0 ≤ LK := hK.2.2.2.2.1.1

/-- Global Lipschitz bound `|K z₁ - K z₂| ≤ LK * |z₁ - z₂|` of `IsCompactLipschitzKernel`. -/
lemma IsCompactLipschitzKernel.abs_sub_le (hK : IsCompactLipschitzKernel K cKpos LK)
    (z₁ z₂ : ℝ) : |K z₁ - K z₂| ≤ LK * |z₁ - z₂| := hK.2.2.2.2.1.2 z₁ z₂

/-- Strict positivity of the central lower-bound parameter `cKpos`. -/
lemma IsCompactLipschitzKernel.cKpos_pos (hK : IsCompactLipschitzKernel K cKpos LK) :
    0 < cKpos := hK.2.2.2.2.2.1

/-- Central lower bound `cKpos ≤ K z` for all `z ∈ [-1/2, 1/2]`. -/
lemma IsCompactLipschitzKernel.cKpos_le (hK : IsCompactLipschitzKernel K cKpos LK)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : cKpos ≤ K z := hK.2.2.2.2.2.2 z hz

/-- Every compactly supported Lipschitz kernel is a probability density kernel
(`ProbabilityTheory.IsDensityKernel`). -/
theorem IsCompactLipschitzKernel.isDensityKernel (hK : IsCompactLipschitzKernel K cKpos LK) :
    IsDensityKernel K :=
  ⟨hK.integrable, hK.nonneg, hK.integral_eq_one⟩

/-- Continuity of any compactly supported Lipschitz kernel. -/
theorem IsCompactLipschitzKernel.continuous (hK : IsCompactLipschitzKernel K cKpos LK) :
    Continuous K := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / (LK + 1), div_pos hε (by linarith [hK.lip_nonneg]), fun w hw ↦ ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have h1 : |K w - K z| ≤ LK * |w - z| := hK.abs_sub_le w z
  have h2 : LK * |w - z| ≤ (LK + 1) * |w - z| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h3 : (LK + 1) * |w - z| < ε := by
    have hpos : 0 < LK + 1 := by linarith [hK.lip_nonneg]
    calc (LK + 1) * |w - z| < (LK + 1) * (ε / (LK + 1)) :=
          mul_lt_mul_of_pos_left hw hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  linarith

/-- Uniform pointwise upper bound `K z ≤ LK` for any compactly supported Lipschitz kernel, obtained
by comparing `z` to the nearest boundary point `±1` where `K` vanishes. -/
theorem IsCompactLipschitzKernel.le_lip (hK : IsCompactLipschitzKernel K cKpos LK) (z : ℝ) :
    K z ≤ LK := by
  by_cases hz1 : 1 ≤ |z|
  · rw [hK.eq_zero_of_one_le hz1]
    exact hK.lip_nonneg
  · push Not at hz1
    rcases abs_lt.mp hz1 with ⟨hlo, hhi⟩
    by_cases hz0 : 0 ≤ z
    · have hK1 : K 1 = 0 := hK.eq_zero_of_one_le (by norm_num)
      have hlip := hK.abs_sub_le z 1
      rw [hK1, sub_zero, abs_of_nonneg (hK.nonneg z), abs_sub_comm,
        abs_of_nonneg (by linarith)] at hlip
      nlinarith [hK.lip_nonneg]
    · have hKm1 : K (-1) = 0 := hK.eq_zero_of_one_le (by norm_num)
      have hlip := hK.abs_sub_le z (-1)
      rw [hKm1, sub_zero, abs_of_nonneg (hK.nonneg z),
        show z - -1 = z + 1 by ring, abs_of_nonneg (by linarith)] at hlip
      nlinarith [hK.lip_nonneg]

/-- Uniform absolute bound `|K z| ≤ LK` for any compactly supported Lipschitz kernel. -/
lemma IsCompactLipschitzKernel.abs_le_lip (hK : IsCompactLipschitzKernel K cKpos LK) (z : ℝ) :
    |K z| ≤ LK := by
  rw [abs_of_nonneg (hK.nonneg z)]
  exact hK.le_lip z

end CompactLipschitzProjections

/-- The Epanechnikov parabolic smoothing kernel
$K_{\mathrm{Epa}}(z) = \frac{3}{4} \max(0, 1 - z^2)$ on $\mathbb{R}$. -/
def epanechnikovKernel (z : ℝ) : ℝ :=
  (3 / 4 : ℝ) * max 0 (1 - z ^ 2)

/-- Unfolding lemma for `epanechnikovKernel`. -/
lemma epanechnikovKernel_def :
    epanechnikovKernel = fun z ↦ (3 / 4 : ℝ) * max 0 (1 - z ^ 2) := by rfl

/-- Pointwise evaluation of `epanechnikovKernel`. -/
@[simp, grind =]
lemma epanechnikovKernel_apply (z : ℝ) :
    epanechnikovKernel z = (3 / 4 : ℝ) * max 0 (1 - z ^ 2) := by rfl

/-- The Epanechnikov kernel is pointwise nonnegative. -/
theorem epanechnikovKernel_nonneg (z : ℝ) : 0 ≤ epanechnikovKernel z :=
  mul_nonneg (by norm_num) (le_max_left 0 _)

/-- The Epanechnikov kernel vanishes whenever `1 ≤ |z|`. -/
theorem epanechnikovKernel_eq_zero_of_one_le {z : ℝ} (hz : 1 ≤ |z|) :
    epanechnikovKernel z = 0 := by
  rw [epanechnikovKernel_apply]
  have hsq : 1 ≤ z ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num) hz 2
    simpa [sq_abs] using h
  rw [max_eq_left (by linarith), mul_zero]

/-- The Epanechnikov kernel is an even function:
`epanechnikovKernel (-z) = epanechnikovKernel z`. -/
theorem epanechnikovKernel_even (z : ℝ) :
    epanechnikovKernel (-z) = epanechnikovKernel z := by
  simp [epanechnikovKernel_apply]

/-- Indicator representation of `epanechnikovKernel` on `[-1, 1]`. -/
private lemma epanechnikovKernel_eq_indicator :
    epanechnikovKernel =
      (Set.Icc (-1 : ℝ) 1).indicator (fun z ↦ (3 / 4 : ℝ) * (1 - z ^ 2)) := by
  ext z
  by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hz, epanechnikovKernel_apply]
    have hsq : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    rw [max_eq_right (by linarith)]
  · rw [Set.indicator_of_notMem hz]
    apply epanechnikovKernel_eq_zero_of_one_le
    by_contra hlt
    push Not at hlt
    exact hz ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

private lemma integrable_epanechnikovKernel : Integrable epanechnikovKernel volume := by
  rw [epanechnikovKernel_eq_indicator]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

private lemma integral_epanechnikovKernel_eq_one : ∫ z, epanechnikovKernel z = 1 := by
  rw [epanechnikovKernel_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_pow]
  norm_num

/-- The Epanechnikov kernel is a probability density kernel (`IsDensityKernel`). -/
theorem isDensityKernel_epanechnikovKernel : IsDensityKernel epanechnikovKernel :=
  ⟨integrable_epanechnikovKernel, epanechnikovKernel_nonneg, integral_epanechnikovKernel_eq_one⟩

/-- The Epanechnikov kernel is a second-order smoothing kernel (`IsSecondOrderKernel`). -/
theorem isSecondOrderKernel_epanechnikovKernel : IsSecondOrderKernel epanechnikovKernel := by
  refine isSecondOrderKernel_of_even epanechnikovKernel_even
    integrable_epanechnikovKernel integral_epanechnikovKernel_eq_one ?_ ?_
  · have heq : (fun u ↦ u * epanechnikovKernel u) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u * ((3 / 4 : ℝ) * (1 - u ^ 2))) := by
      ext u
      rw [epanechnikovKernel_eq_indicator]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]
    rw [heq]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  · have heq : (fun u ↦ u ^ 2 * epanechnikovKernel u) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u ^ 2 * ((3 / 4 : ℝ) * (1 - u ^ 2))) := by
      ext u
      rw [epanechnikovKernel_eq_indicator]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]
    rw [heq]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

/-- Clamp helper projecting any `z : ℝ` onto `[-1, 1]`. -/
private def clampUnit (z : ℝ) : ℝ := max (-1) (min 1 z)

private lemma abs_clampUnit_le_one (z : ℝ) : |clampUnit z| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 z)⟩

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]; simp
  · rw [min_eq_left ha, min_eq_right hb, abs_le]
    exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]
    exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
  · rw [min_eq_right ha, min_eq_right hb]

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_le]
    exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
  · rw [max_eq_left ha, max_eq_right hb, abs_le]
    exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
  · rw [max_eq_left ha, max_eq_left hb]; simp

private lemma abs_clampUnit_sub_le (z₁ z₂ : ℝ) :
    |clampUnit z₁ - clampUnit z₂| ≤ |z₁ - z₂| :=
  (abs_max_sub_max_le (-1) (min 1 z₁) (min 1 z₂)).trans (abs_min_sub_min_le 1 z₁ z₂)

private lemma epanechnikovKernel_eq_at_clampUnit (z : ℝ) :
    epanechnikovKernel z = (3 / 4 : ℝ) * (1 - clampUnit z ^ 2) := by
  rcases lt_trichotomy z (-1) with hlt | rfl | hgt
  · have hmin : min 1 z = z := min_eq_right (by linarith)
    have hcl : clampUnit z = -1 := by rw [clampUnit, hmin, max_eq_left hlt.le]
    have hz1 : 1 ≤ |z| := by rw [abs_of_neg (by linarith)]; linarith
    rw [epanechnikovKernel_eq_zero_of_one_le hz1, hcl]
    norm_num
  · have hcl : clampUnit (-1) = -1 := by norm_num [clampUnit]
    rw [hcl, epanechnikovKernel_apply]
    norm_num
  · rcases le_or_gt z 1 with hle1 | hgt1
    · have hmin : min 1 z = z := min_eq_right hle1
      have hcl : clampUnit z = z := by rw [clampUnit, hmin, max_eq_right hgt.le]
      have hsq : z ^ 2 ≤ 1 := by nlinarith
      rw [hcl, epanechnikovKernel_apply, max_eq_right (by linarith)]
    · have hmin : min 1 z = 1 := min_eq_left hgt1.le
      have hcl : clampUnit z = 1 := by rw [clampUnit, hmin, max_eq_right (by norm_num)]
      have hz1 : 1 ≤ |z| := by rw [abs_of_pos (by linarith)]; linarith
      rw [epanechnikovKernel_eq_zero_of_one_le hz1, hcl]
      norm_num

/-- The Epanechnikov kernel satisfies `IsCompactLipschitzKernel` with central lower bound
$c_{K,+} = \frac{9}{16}$ on $[-\tfrac{1}{2}, \tfrac{1}{2}]$ and global Lipschitz constant
$L_K = \frac{3}{2}$. -/
theorem isCompactLipschitzKernel_epanechnikovKernel :
    IsCompactLipschitzKernel epanechnikovKernel (9 / 16) (3 / 2) := by
  refine ⟨epanechnikovKernel_nonneg, fun z hz ↦ epanechnikovKernel_eq_zero_of_one_le hz,
    integrable_epanechnikovKernel, integral_epanechnikovKernel_eq_one, ⟨by norm_num, ?_⟩,
    ⟨by norm_num, ?_⟩⟩
  · intro z₁ z₂
    rw [epanechnikovKernel_eq_at_clampUnit z₁, epanechnikovKernel_eq_at_clampUnit z₂]
    have hdiff : (3 / 4 : ℝ) * (1 - clampUnit z₁ ^ 2) - (3 / 4 : ℝ) * (1 - clampUnit z₂ ^ 2) =
        -(3 / 4 : ℝ) * (clampUnit z₁ + clampUnit z₂) * (clampUnit z₁ - clampUnit z₂) := by ring
    have hsum : |clampUnit z₁ + clampUnit z₂| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [abs_clampUnit_le_one z₁, abs_clampUnit_le_one z₂])
    rw [hdiff, abs_mul, abs_mul, show |-(3 / 4 : ℝ)| = 3 / 4 by norm_num]
    calc (3 / 4 : ℝ) * |clampUnit z₁ + clampUnit z₂| * |clampUnit z₁ - clampUnit z₂|
        ≤ (3 / 4 : ℝ) * 2 * |z₁ - z₂| := by
          have h1 : (3 / 4 : ℝ) * |clampUnit z₁ + clampUnit z₂| ≤ (3 / 4 : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
          exact mul_le_mul h1 (abs_clampUnit_sub_le z₁ z₂) (abs_nonneg _) (by norm_num)
      _ = (3 / 2 : ℝ) * |z₁ - z₂| := by ring
  · intro z hz
    rw [epanechnikovKernel_apply]
    have hsq : z ^ 2 ≤ 1 / 4 := by nlinarith [hz.1, hz.2]
    have hmax : max 0 (1 - z ^ 2) = 1 - z ^ 2 := max_eq_right (by linarith)
    rw [hmax]
    linarith

/-! ### 2. Local Polynomial Weighted Least Squares (WLS) -/

/-- Local polynomial design matrix $X(x, x_0, d) \in \mathbb{R}^{M \times (d + 1)}$ with entries
$X_{i, j} = (x_i - x_0)^j$ for sample points $x : \mathrm{Fin}\,M \to \mathbb{R}$, query point
$x_0 \in \mathbb{R}$, and polynomial degree $d \in \mathbb{N}$. -/
def localPolyDesign {M : ℕ} (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    Matrix (Fin M) (Fin (d + 1)) ℝ :=
  Matrix.of fun (i : Fin M) (j : Fin (d + 1)) ↦ (x i - x₀) ^ (j : ℕ)

/-- Unfolding lemma for `localPolyDesign`. -/
lemma localPolyDesign_def {M : ℕ} (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    localPolyDesign x x₀ d =
      Matrix.of fun (i : Fin M) (j : Fin (d + 1)) ↦ (x i - x₀) ^ (j : ℕ) := by rfl

/-- Entrywise evaluation of `localPolyDesign`. -/
@[simp, grind =]
lemma localPolyDesign_apply {M : ℕ} (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (i : Fin M) (j : Fin (d + 1)) :
    localPolyDesign x x₀ d i j = (x i - x₀) ^ (j : ℕ) := by rfl

/-- Diagonal local kernel weight matrix
$W_K(w, x, x_0) = \mathrm{diag}(K_w(x_i - x_0))$ with diagonal entries
`scaledKernel K w (x i - x₀)`. -/
def localPolyWeightMat {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ scaledKernel K w (x i - x₀)

/-- Unfolding lemma for `localPolyWeightMat`. -/
lemma localPolyWeightMat_def {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) :
    localPolyWeightMat K w x x₀ = Matrix.diagonal fun i ↦ scaledKernel K w (x i - x₀) := by rfl

/-- Diagonal entry evaluation of `localPolyWeightMat`. -/
@[simp, grind =]
lemma localPolyWeightMat_apply_same {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ)
    (i : Fin M) :
    localPolyWeightMat K w x x₀ i i = scaledKernel K w (x i - x₀) := by
  simp [localPolyWeightMat_def]

/-- Entrywise evaluation of `localPolyWeightMat`. -/
lemma localPolyWeightMat_apply {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ)
    (i i' : Fin M) :
    localPolyWeightMat K w x x₀ i i' =
      if i = i' then scaledKernel K w (x i - x₀) else 0 := by
  simp [localPolyWeightMat_def, Matrix.diagonal_apply]

/-- Local polynomial weighted Gram matrix
$G_K(w, x, x_0, d) = X^{\mathsf{T}} W_K X \in \mathbb{R}^{(d + 1) \times (d + 1)}$. -/
def localPolyGram {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (localPolyDesign x x₀ d)ᵀ * localPolyWeightMat K w x x₀ * localPolyDesign x x₀ d

/-- Unfolding lemma for `localPolyGram`. -/
lemma localPolyGram_def {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    localPolyGram K w x x₀ d =
      (localPolyDesign x x₀ d)ᵀ * localPolyWeightMat K w x x₀ * localPolyDesign x x₀ d := by rfl

/-- Entrywise moment-sum evaluation of `localPolyGram`. -/
@[simp, grind =]
lemma localPolyGram_apply {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (j l : Fin (d + 1)) :
    localPolyGram K w x x₀ d j l =
      ∑ i : Fin M, (x i - x₀) ^ (j : ℕ) * scaledKernel K w (x i - x₀) * (x i - x₀) ^ (l : ℕ) := by
  rw [localPolyGram_def, localPolyWeightMat_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp

/-- Local polynomial weighted least-squares (WLS) objective
$\sum_{i = 0}^{M - 1} \bigl(y_i - \sum_{j = 0}^d b_j (x_i - x_0)^j\bigr)^2 K_w(x_i - x_0)$. -/
def localPolyWLSObj {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (b : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i : Fin M,
    (y i - ∑ j : Fin (d + 1), b j * (x i - x₀) ^ (j : ℕ)) ^ 2 * scaledKernel K w (x i - x₀)

/-- Unfolding lemma for `localPolyWLSObj`. -/
lemma localPolyWLSObj_def {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (b : Fin (d + 1) → ℝ) :
    localPolyWLSObj K w x y x₀ d b =
      ∑ i : Fin M,
        (y i - ∑ j : Fin (d + 1), b j * (x i - x₀) ^ (j : ℕ)) ^ 2 *
          scaledKernel K w (x i - x₀) := by rfl

/-- Pointwise evaluation of `localPolyWLSObj`. -/
@[simp, grind =]
lemma localPolyWLSObj_apply {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (b : Fin (d + 1) → ℝ) :
    localPolyWLSObj K w x y x₀ d b =
      ∑ i : Fin M,
        (y i - ∑ j : Fin (d + 1), b j * (x i - x₀) ^ (j : ℕ)) ^ 2 *
          scaledKernel K w (x i - x₀) := by rfl

/-- Closed-form local polynomial WLS coefficient vector
$\hat{b} = (X^{\mathsf{T}} W_K X)^{-1} X^{\mathsf{T}} W_K y \in \mathbb{R}^{d + 1}$. -/
def localPolyCoeffs {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    Fin (d + 1) → ℝ :=
  (localPolyGram K w x x₀ d)⁻¹ *ᵥ ((localPolyDesign x x₀ d)ᵀ *ᵥ (localPolyWeightMat K w x x₀ *ᵥ y))

/-- Unfolding lemma for `localPolyCoeffs`. -/
lemma localPolyCoeffs_def {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    localPolyCoeffs K w x y x₀ d =
      (localPolyGram K w x x₀ d)⁻¹ *ᵥ
        ((localPolyDesign x x₀ d)ᵀ *ᵥ (localPolyWeightMat K w x x₀ *ᵥ y)) := by rfl

/-- Coordinatewise evaluation of `localPolyCoeffs`. -/
@[simp, grind =]
lemma localPolyCoeffs_apply {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (j : Fin (d + 1)) :
    localPolyCoeffs K w x y x₀ d j =
      ((localPolyGram K w x x₀ d)⁻¹ *ᵥ
        ((localPolyDesign x x₀ d)ᵀ *ᵥ (localPolyWeightMat K w x x₀ *ᵥ y))) j := by rfl

/-- Equivalent-kernel linear smoother weights $W_{d, k, i}(x, x_0)$ for estimating the $k$-th
derivative $g^{(k)}(x_0)$ by degree-$d$ local polynomial regression ($0$ if $k \ge d + 1$). -/
def localPolyWeights {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) (d k : ℕ)
    (i : Fin M) : ℝ :=
  if hk : k < d + 1 then
    (k ! : ℝ) *
      (((localPolyGram K w x x₀ d)⁻¹ *ᵥ (fun j : Fin (d + 1) ↦ (x i - x₀) ^ (j : ℕ))) ⟨k, hk⟩) *
      scaledKernel K w (x i - x₀)
  else 0

/-- Unfolding lemma for `localPolyWeights`. -/
lemma localPolyWeights_def {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) (d k : ℕ) :
    localPolyWeights K w x x₀ d k = fun i ↦
      if hk : k < d + 1 then
        (k ! : ℝ) *
          (((localPolyGram K w x x₀ d)⁻¹ *ᵥ (fun j : Fin (d + 1) ↦ (x i - x₀) ^ (j : ℕ)))
            ⟨k, hk⟩) *
          scaledKernel K w (x i - x₀)
      else 0 := by rfl

/-- Pointwise evaluation of `localPolyWeights`. -/
@[grind =]
lemma localPolyWeights_apply {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) (d k : ℕ)
    (i : Fin M) :
    localPolyWeights K w x x₀ d k i =
      if hk : k < d + 1 then
        (k ! : ℝ) *
          (((localPolyGram K w x x₀ d)⁻¹ *ᵥ (fun j : Fin (d + 1) ↦ (x i - x₀) ^ (j : ℕ)))
            ⟨k, hk⟩) *
          scaledKernel K w (x i - x₀)
      else 0 := by rfl

/-- Evaluation of `localPolyWeights` when `k < d + 1`. -/
@[simp]
lemma localPolyWeights_of_lt {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) {d k : ℕ}
    (hk : k < d + 1) (i : Fin M) :
    localPolyWeights K w x x₀ d k i =
      (k ! : ℝ) *
        (((localPolyGram K w x x₀ d)⁻¹ *ᵥ (fun j : Fin (d + 1) ↦ (x i - x₀) ^ (j : ℕ)))
          ⟨k, hk⟩) *
        scaledKernel K w (x i - x₀) := by
  simp [localPolyWeights_apply, hk]

/-- Vanishing of `localPolyWeights` when `d + 1 ≤ k`. -/
@[simp]
lemma localPolyWeights_of_le {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ) {d k : ℕ}
    (hk : d + 1 ≤ k) (i : Fin M) :
    localPolyWeights K w x x₀ d k i = 0 := by
  simp [localPolyWeights_apply, not_lt.mpr hk]

/-- Degree-$d$ local polynomial estimator $\hat{g}^{(k)}(x_0) = k! \hat{b}_k$ of the $k$-th
derivative at $x_0$ ($0$ when $k \ge d + 1$). -/
def localPolyEstimator {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ) (d k : ℕ) : ℝ :=
  if hk : k < d + 1 then (k ! : ℝ) * localPolyCoeffs K w x y x₀ d ⟨k, hk⟩ else 0

/-- Unfolding lemma for `localPolyEstimator`. -/
lemma localPolyEstimator_def {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ)
    (d k : ℕ) :
    localPolyEstimator K w x y x₀ d k =
      if hk : k < d + 1 then (k ! : ℝ) * localPolyCoeffs K w x y x₀ d ⟨k, hk⟩ else 0 := by rfl

/-- Pointwise evaluation of `localPolyEstimator`. -/
@[grind =]
lemma localPolyEstimator_apply {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ)
    (d k : ℕ) :
    localPolyEstimator K w x y x₀ d k =
      if hk : k < d + 1 then (k ! : ℝ) * localPolyCoeffs K w x y x₀ d ⟨k, hk⟩ else 0 := by rfl

/-- Evaluation of `localPolyEstimator` when `k < d + 1`. -/
@[simp]
lemma localPolyEstimator_of_lt {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ)
    {d k : ℕ} (hk : k < d + 1) :
    localPolyEstimator K w x y x₀ d k = (k ! : ℝ) * localPolyCoeffs K w x y x₀ d ⟨k, hk⟩ := by
  simp [localPolyEstimator_apply, hk]

/-- Vanishing of `localPolyEstimator` when `d + 1 ≤ k`. -/
@[simp]
lemma localPolyEstimator_of_le {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ) (x₀ : ℝ)
    {d k : ℕ} (hk : d + 1 ≤ k) :
    localPolyEstimator K w x y x₀ d k = 0 := by
  simp [localPolyEstimator_apply, not_lt.mpr hk]

/-! ### 3. Linear Smoother Representation, Symmetry, PSD, and Unique WLS Optimality -/

/-- **Linear smoother representation**: the $k$-th derivative local polynomial estimator equals the
weighted sample sum $\sum_{i = 0}^{M - 1} W_{d, k, i}(x, x_0)\,y_i$. -/
theorem localPolyEstimator_eq_sum_mul {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ)
    (x₀ : ℝ) (d k : ℕ) :
    localPolyEstimator K w x y x₀ d k = ∑ i : Fin M, localPolyWeights K w x x₀ d k i * y i := by
  by_cases hk : k < d + 1
  · have hwy : localPolyWeightMat K w x x₀ *ᵥ y = fun i ↦ scaledKernel K w (x i - x₀) * y i := by
      ext i
      rw [localPolyWeightMat_def, Matrix.mulVec_diagonal]
    rw [localPolyEstimator_of_lt K w x y x₀ hk, localPolyCoeffs_apply, hwy]
    simp only [localPolyWeights_of_lt K w x x₀ hk, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, localPolyDesign_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hle : d + 1 ≤ k := not_lt.mp hk
    rw [localPolyEstimator_of_le K w x y x₀ hle]
    simp [localPolyWeights_of_le K w x x₀ hle]

/-- The local polynomial Gram matrix `localPolyGram K w x x₀ d` is real symmetric
(`IsHermitian`). -/
theorem isHermitian_localPolyGram {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ)
    (d : ℕ) :
    (localPolyGram K w x x₀ d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, localPolyGram_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, localPolyWeightMat_def,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Quadratic form identity for `localPolyGram`:
$v^{\mathsf{T}} G_K v = \sum_{i = 0}^{M - 1} (X v)_i^2 K_w(x_i - x_0)$. -/
theorem dotProduct_localPolyGram_mulVec {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x : Fin M → ℝ) (x₀ : ℝ)
    (d : ℕ) (v : Fin (d + 1) → ℝ) :
    v ⬝ᵥ (localPolyGram K w x x₀ d *ᵥ v) =
      ∑ i : Fin M, (localPolyDesign x x₀ d *ᵥ v) i ^ 2 * scaledKernel K w (x i - x₀) := by
  rw [localPolyGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, localPolyWeightMat_def]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $K \ge 0$ and $w \ge 0$, the local polynomial Gram matrix is positive semidefinite. -/
theorem posSemidef_localPolyGram {M : ℕ} {K : ℝ → ℝ} (hK : ∀ z, 0 ≤ K z) {w : ℝ}
    (hw : 0 ≤ w) (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ) :
    (localPolyGram K w x x₀ d).PosSemidef := by
  let S : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.diagonal fun i ↦ Real.sqrt (scaledKernel K w (x i - x₀))
  have hsq : Sᵀ * S = localPolyWeightMat K w x x₀ := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, localPolyWeightMat_def]
    congr 1
    ext i
    exact Real.mul_self_sqrt (scaledKernel_nonneg hK hw (x i - x₀))
  have hfac : localPolyGram K w x x₀ d =
      (S * localPolyDesign x x₀ d)ᴴ * (S * localPolyDesign x x₀ d) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (localPolyDesign x x₀ d)ᵀ Sᵀ S, hsq, localPolyGram_def]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma localPolyDesign_mulVec_apply {M : ℕ} (x : Fin M → ℝ) (x₀ : ℝ) (d : ℕ)
    (b : Fin (d + 1) → ℝ) (i : Fin M) :
    (localPolyDesign x x₀ d *ᵥ b) i = ∑ j : Fin (d + 1), b j * (x i - x₀) ^ (j : ℕ) := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma localPolyWLSObj_add_perturbation {M : ℕ} (K : ℝ → ℝ) (w : ℝ) (x y : Fin M → ℝ)
    (x₀ : ℝ) (d : ℕ) (b₀ δ : Fin (d + 1) → ℝ) :
    localPolyWLSObj K w x y x₀ d (b₀ + δ) =
      localPolyWLSObj K w x y x₀ d b₀ +
        (δ ⬝ᵥ (localPolyGram K w x x₀ d *ᵥ δ)) +
        2 * (δ ⬝ᵥ (localPolyGram K w x x₀ d *ᵥ b₀ -
          (localPolyDesign x x₀ d)ᵀ *ᵥ (localPolyWeightMat K w x x₀ *ᵥ y))) := by
  let X := localPolyDesign x x₀ d
  let W := localPolyWeightMat K w x x₀
  have hobj : ∀ b : Fin (d + 1) → ℝ, localPolyWLSObj K w x y x₀ d b =
      ∑ i : Fin M, (y i - (X *ᵥ b) i) ^ 2 * scaledKernel K w (x i - x₀) := by
    intro b
    simp [localPolyWLSObj_apply, X, localPolyDesign_mulVec_apply]
  rw [hobj (b₀ + δ), hobj b₀, dotProduct_localPolyGram_mulVec]
  have hterm : ∀ i : Fin M,
      (y i - (X *ᵥ (b₀ + δ)) i) ^ 2 * scaledKernel K w (x i - x₀) =
        (y i - (X *ᵥ b₀) i) ^ 2 * scaledKernel K w (x i - x₀) +
          (X *ᵥ δ) i ^ 2 * scaledKernel K w (x i - x₀) +
          2 * ((X *ᵥ δ) i * (scaledKernel K w (x i - x₀) * ((X *ᵥ b₀) i - y i))) := fun i ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  have hcross :
      (∑ i : Fin M, (X *ᵥ δ) i * (scaledKernel K w (x i - x₀) * ((X *ᵥ b₀) i - y i))) =
        (X *ᵥ δ) ⬝ᵥ (W *ᵥ (X *ᵥ b₀ - y)) := by
    simp [W, localPolyWeightMat_def, dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
  rw [hcross, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

/-- Under positive definiteness of `localPolyGram K w x x₀ d`, `localPolyCoeffs` satisfies the
weighted normal equations $G_K \hat{b} = X^{\mathsf{T}} W_K y$. -/
theorem localPolyGram_mulVec_localPolyCoeffs {M : ℕ} {K : ℝ → ℝ} {w : ℝ} {x : Fin M → ℝ}
    {x₀ : ℝ} {d : ℕ} (hG : (localPolyGram K w x x₀ d).PosDef) (y : Fin M → ℝ) :
    localPolyGram K w x x₀ d *ᵥ localPolyCoeffs K w x y x₀ d =
      (localPolyDesign x x₀ d)ᵀ *ᵥ (localPolyWeightMat K w x x₀ *ᵥ y) := by
  have hdet : IsUnit (localPolyGram K w x x₀ d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [localPolyCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Quadratic excess decomposition around `localPolyCoeffs`: when `localPolyGram` is positive
definite, $\mathcal{L}(b) = \mathcal{L}(\hat{b}) + (b - \hat{b})^{\mathsf{T}} G_K (b - \hat{b})$. -/
theorem localPolyWLSObj_eq_add_quad {M : ℕ} {K : ℝ → ℝ} {w : ℝ} {x : Fin M → ℝ}
    {x₀ : ℝ} {d : ℕ} (hG : (localPolyGram K w x x₀ d).PosDef) (y : Fin M → ℝ)
    (b : Fin (d + 1) → ℝ) :
    localPolyWLSObj K w x y x₀ d b =
      localPolyWLSObj K w x y x₀ d (localPolyCoeffs K w x y x₀ d) +
        (b - localPolyCoeffs K w x y x₀ d) ⬝ᵥ
          (localPolyGram K w x x₀ d *ᵥ (b - localPolyCoeffs K w x y x₀ d)) := by
  set bhat := localPolyCoeffs K w x y x₀ d
  have hb : b = bhat + (b - bhat) := (add_sub_cancel bhat b).symm
  conv_lhs => rw [hb]
  rw [localPolyWLSObj_add_perturbation, localPolyGram_mulVec_localPolyCoeffs hG y, sub_self,
    dotProduct_zero, mul_zero, add_zero]

/-- Characterization of global WLS minimizers under positive definiteness of `localPolyGram`:
`b` minimizes `localPolyWLSObj K w x y x₀ d` on `Set.univ` if and only if
`b = localPolyCoeffs K w x y x₀ d`. -/
theorem isMinOn_localPolyWLSObj_iff_eq_localPolyCoeffs {M : ℕ} {K : ℝ → ℝ}
    {w : ℝ} {x : Fin M → ℝ} {x₀ : ℝ} {d : ℕ}
    (hG : (localPolyGram K w x x₀ d).PosDef) (y : Fin M → ℝ) (b : Fin (d + 1) → ℝ) :
    IsMinOn (localPolyWLSObj K w x y x₀ d) Set.univ b ↔ b = localPolyCoeffs K w x y x₀ d := by
  set bhat := localPolyCoeffs K w x y x₀ d
  refine ⟨fun hmin ↦ ?_, fun hb c _ ↦ ?_⟩
  · by_contra hne
    have hsub_ne : b - bhat ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (b - bhat) ⬝ᵥ (localPolyGram K w x x₀ d *ᵥ (b - bhat)) := by
      simpa [star_trivial] using hG.dotProduct_mulVec_pos hsub_ne
    have hle : localPolyWLSObj K w x y x₀ d b ≤ localPolyWLSObj K w x y x₀ d bhat :=
      hmin (Set.mem_univ bhat)
    rw [localPolyWLSObj_eq_add_quad hG y b] at hle
    linarith
  · subst hb
    change localPolyWLSObj K w x y x₀ d bhat ≤ localPolyWLSObj K w x y x₀ d c
    rw [localPolyWLSObj_eq_add_quad hG y c]
    have hnn : 0 ≤ (c - bhat) ⬝ᵥ (localPolyGram K w x x₀ d *ᵥ (c - bhat)) := by
      simpa [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (c - bhat)
    linarith

/-- `localPolyCoeffs K w x y x₀ d` minimizes `localPolyWLSObj K w x y x₀ d` on `Set.univ` whenever
`(localPolyGram K w x x₀ d).PosDef`. -/
theorem isMinOn_localPolyWLSObj_localPolyCoeffs {M : ℕ} {K : ℝ → ℝ}
    {w : ℝ} {x : Fin M → ℝ} {x₀ : ℝ} {d : ℕ}
    (hG : (localPolyGram K w x x₀ d).PosDef) (y : Fin M → ℝ) :
    IsMinOn (localPolyWLSObj K w x y x₀ d) Set.univ (localPolyCoeffs K w x y x₀ d) :=
  (isMinOn_localPolyWLSObj_iff_eq_localPolyCoeffs hG y _).mpr rfl

/-- **Unique global WLS minimizer**: whenever `∀ z, 0 ≤ K z`, `0 ≤ w`, and
`(localPolyGram K w x x₀ d).PosDef`, `localPolyCoeffs K w x y x₀ d` is the unique minimizer of
`localPolyWLSObj K w x y x₀ d` over `Set.univ`. -/
theorem existsUnique_isMinOn_localPolyWLSObj {M : ℕ} {K : ℝ → ℝ} (hK : ∀ z, 0 ≤ K z)
    {w : ℝ} (hw : 0 ≤ w) {x : Fin M → ℝ} {x₀ : ℝ} {d : ℕ}
    (hG : (localPolyGram K w x x₀ d).PosDef) (y : Fin M → ℝ) :
    ∃! b : Fin (d + 1) → ℝ, IsMinOn (localPolyWLSObj K w x y x₀ d) Set.univ b := by
  have hpsd := posSemidef_localPolyGram hK hw x x₀ d
  refine ⟨localPolyCoeffs K w x y x₀ d, fun c _ ↦ ?_,
    fun b hb ↦ (isMinOn_localPolyWLSObj_iff_eq_localPolyCoeffs hG y b).mp hb⟩
  change localPolyWLSObj K w x y x₀ d (localPolyCoeffs K w x y x₀ d) ≤
    localPolyWLSObj K w x y x₀ d c
  rw [localPolyWLSObj_eq_add_quad hG y c]
  have hnn : 0 ≤ (c - localPolyCoeffs K w x y x₀ d) ⬝ᵥ
      (localPolyGram K w x x₀ d *ᵥ (c - localPolyCoeffs K w x y x₀ d)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (c - localPolyCoeffs K w x y x₀ d)
  linarith

/-! ### 4. Exact Polynomial Reproduction, Support Localization, and Taylor Bias Bound -/

/-- Exact noiseless polynomial coefficient recovery: when `IsUnit (localPolyGram K w x x₀ d)`,
fitting `y = localPolyDesign x x₀ d *ᵥ b` recovers `localPolyCoeffs K w x y x₀ d = b`. -/
theorem localPolyCoeffs_mulVec_localPolyDesign {M : ℕ} {K : ℝ → ℝ} {w : ℝ} {x : Fin M → ℝ}
    {x₀ : ℝ} {d : ℕ} (hG : IsUnit (localPolyGram K w x x₀ d)) (b : Fin (d + 1) → ℝ) :
    localPolyCoeffs K w x (localPolyDesign x x₀ d *ᵥ b) x₀ d = b := by
  have hdet : IsUnit (localPolyGram K w x x₀ d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hgram : (localPolyDesign x x₀ d)ᵀ *ᵥ
      (localPolyWeightMat K w x x₀ *ᵥ (localPolyDesign x x₀ d *ᵥ b)) =
        localPolyGram K w x x₀ d *ᵥ b := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, localPolyGram_def]
  rw [localPolyCoeffs_def, hgram, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- **Exact polynomial reproduction** (`IsUnit` form): whenever
`IsUnit (localPolyGram K w x x₀ d)`, `k < d + 1`, and `j < d + 1`,
$\sum_{i = 0}^{M - 1} W_{d, k, i}(x, x_0)\,(x_i - x_0)^j = k!\,\delta_{j, k}$. -/
theorem sum_localPolyWeights_mul_pow_eq_of_isUnit {M : ℕ} {K : ℝ → ℝ} {w : ℝ}
    {x : Fin M → ℝ} {x₀ : ℝ} {d k j : ℕ} (hG : IsUnit (localPolyGram K w x x₀ d))
    (hk : k < d + 1) (hj : j < d + 1) :
    ∑ i : Fin M, localPolyWeights K w x x₀ d k i * (x i - x₀) ^ j =
      if j = k then (k ! : ℝ) else 0 := by
  let ej : Fin (d + 1) → ℝ := Pi.single ⟨j, hj⟩ 1
  have hcol : (fun i : Fin M ↦ (x i - x₀) ^ j) = localPolyDesign x x₀ d *ᵥ ej := by
    ext i
    rw [localPolyDesign_mulVec_apply, Finset.sum_eq_single ⟨j, hj⟩]
    · simp [ej]
    · intro l _ hl
      simp [ej, Pi.single_eq_of_ne hl]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [← localPolyEstimator_eq_sum_mul, hcol, localPolyEstimator_of_lt _ _ _ _ _ hk,
    localPolyCoeffs_mulVec_localPolyDesign hG ej]
  by_cases hjk : j = k
  · subst hjk
    simp [ej]
  · simp [ej, hjk]

/-- **Exact polynomial reproduction** (`PosDef` form): whenever
`(localPolyGram K w x x₀ d).PosDef`, `k < d + 1`, and `j < d + 1`,
$\sum_{i = 0}^{M - 1} W_{d, k, i}(x, x_0)\,(x_i - x_0)^j = k!\,\delta_{j, k}$. -/
theorem sum_localPolyWeights_mul_pow_eq {M : ℕ} {K : ℝ → ℝ} {w : ℝ} {x : Fin M → ℝ}
    {x₀ : ℝ} {d k j : ℕ} (hG : (localPolyGram K w x x₀ d).PosDef)
    (hk : k < d + 1) (hj : j < d + 1) :
    ∑ i : Fin M, localPolyWeights K w x x₀ d k i * (x i - x₀) ^ j =
      if j = k then (k ! : ℝ) else 0 :=
  sum_localPolyWeights_mul_pow_eq_of_isUnit hG.isUnit hk hj

/-- **Bandwidth localization of `localPolyWeights`**: if $K(z) = 0$ for $1 \le |z|$, $w > 0$, and
$w \le |x_i - x_0|$, then `localPolyWeights K w x x₀ d k i = 0`. -/
theorem localPolyWeights_eq_zero_of_bandwidth_le {M : ℕ} {K : ℝ → ℝ}
    (hKsupp : ∀ z, 1 ≤ |z| → K z = 0) {w : ℝ} (hw : 0 < w) (x : Fin M → ℝ) (x₀ : ℝ)
    (d k : ℕ) {i : Fin M} (hfar : w ≤ |x i - x₀|) :
    localPolyWeights K w x x₀ d k i = 0 := by
  by_cases hk : k < d + 1
  · rw [localPolyWeights_of_lt K w x x₀ hk i, scaledKernel_apply]
    have h1 : 1 ≤ |(x i - x₀) / w| := by
      rw [abs_div, abs_of_pos hw]
      exact (one_le_div hw).mpr hfar
    rw [hKsupp _ h1, mul_zero, mul_zero]
  · exact localPolyWeights_of_le K w x x₀ (not_lt.mp hk) i

/-- **Taylor remainder bias bound for `localPolyEstimator`**: let $g : \mathbb{R} \to \mathbb{R}$
be $C^{d + 1}$ at every point of $[a, b]$ with $|g^{(d + 1)}(t)| \le M_{\mathrm{deriv}}$ on
$[a, b]$. If $x_0 \in [a, b]$, $x_i \in [a, b]$ for all $i$, $w > 0$, $K$ vanishes outside
$(-1, 1)$, `(localPolyGram K w x x₀ d).PosDef`, and $k < d + 1$, then
$$\Bigl|\sum_{i = 0}^{M - 1} W_{d, k, i}(x, x_0)\,g(x_i) - g^{(k)}(x_0)\Bigr|
  \le \frac{M_{\mathrm{deriv}}}{(d + 1)!}\,w^{d + 1}\sum_{i = 0}^{M - 1} |W_{d, k, i}(x, x_0)|.$$ -/
theorem abs_bias_localPolyEstimator_le {M : ℕ} {K : ℝ → ℝ} {w a b Mderiv : ℝ}
    {x : Fin M → ℝ} {x₀ : ℝ} {d k : ℕ} {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ (d + 1) g t)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (d + 1) g t| ≤ Mderiv)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : ∀ i, x i ∈ Set.Icc a b)
    (hw : 0 < w) (hKsupp : ∀ z, 1 ≤ |z| → K z = 0)
    (hG : (localPolyGram K w x x₀ d).PosDef) (hk : k < d + 1) :
    |(∑ i : Fin M, localPolyWeights K w x x₀ d k i * g (x i)) - iteratedDeriv k g x₀| ≤
      (Mderiv / ((d + 1)! : ℝ)) * w ^ (d + 1) *
        ∑ i : Fin M, |localPolyWeights K w x x₀ d k i| := by
  have hM_nn : 0 ≤ Mderiv := (abs_nonneg _).trans (hM x₀ hx₀)
  let T : ℝ → ℝ := fun t ↦ taylorWithinEval g d Set.univ x₀ t
  have hT_expand : ∀ t : ℝ, T t =
      ∑ j ∈ Finset.range (d + 1),
        (((j ! : ℝ)⁻¹ * iteratedDeriv j g x₀) * (t - x₀) ^ j) := fun t ↦ by
    simp only [T, taylor_within_apply, iteratedDerivWithin_univ, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrepro : ∑ i : Fin M, localPolyWeights K w x x₀ d k i * T (x i) =
      iteratedDeriv k g x₀ := by
    simp_rw [hT_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (∑ i : Fin M,
          localPolyWeights K w x x₀ d k i *
            (((j ! : ℝ)⁻¹ * iteratedDeriv j g x₀) * (x i - x₀) ^ j)) =
          if j = k then iteratedDeriv k g x₀ else 0 := by
      intro j hj
      have hj_lt : j < d + 1 := Finset.mem_range.mp hj
      have hpull :
          (∑ i : Fin M,
            localPolyWeights K w x x₀ d k i *
              (((j ! : ℝ)⁻¹ * iteratedDeriv j g x₀) * (x i - x₀) ^ j)) =
            ((j ! : ℝ)⁻¹ * iteratedDeriv j g x₀) *
              ∑ i : Fin M, localPolyWeights K w x x₀ d k i * (x i - x₀) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull, sum_localPolyWeights_mul_pow_eq hG hk hj_lt]
      by_cases hjk : j = k
      · subst hjk
        have hfac_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        simp only [↓reduceIte]
        rw [mul_comm ((j ! : ℝ)⁻¹) (iteratedDeriv j g x₀), mul_assoc,
          inv_mul_cancel₀ hfac_ne, mul_one]
      · simp [hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (d + 1)) k]
    simp [Finset.mem_range.mpr hk]
  have hdiff :
      (∑ i : Fin M, localPolyWeights K w x x₀ d k i * g (x i)) - iteratedDeriv k g x₀ =
        ∑ i : Fin M, localPolyWeights K w x x₀ d k i * (g (x i) - T (x i)) := by
    rw [← hrepro, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
  rw [hdiff, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hfar : w ≤ |x i - x₀|
  · rw [localPolyWeights_eq_zero_of_bandwidth_le hKsupp hw x x₀ d k hfar]
    simp
  · push Not at hfar
    have hrem : |g (x i) - T (x i)| ≤
        Mderiv * |x i - x₀| ^ (d + 1) / ((d + 1)! : ℝ) :=
      TauCeti.abs_sub_taylorWithinEval_le
        (fun t ht ↦ hg t (uIcc_subset_Icc hx₀ (hx i) ht))
        (fun t ht ↦ hM t (uIcc_subset_Icc hx₀ (hx i) (uIoo_subset_uIcc_self ht)))
    have hpow : |x i - x₀| ^ (d + 1) ≤ w ^ (d + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hfar.le (d + 1)
    have hrem_w : |g (x i) - T (x i)| ≤ (Mderiv / ((d + 1)! : ℝ)) * w ^ (d + 1) := by
      refine hrem.trans ?_
      calc Mderiv * |x i - x₀| ^ (d + 1) / ((d + 1)! : ℝ)
          ≤ Mderiv * w ^ (d + 1) / ((d + 1)! : ℝ) := by gcongr
        _ = (Mderiv / ((d + 1)! : ℝ)) * w ^ (d + 1) := by ring
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hrem_w (abs_nonneg _)).trans_eq (mul_comm _ _)

/-! ### 5. Concrete `Fin 3` Positive Witness and `M = 1` Singular Sharpness Witness -/

/-- **Positive witness on `Fin 3` (`d = 2`)**: for query point $x_0 = \tfrac{1}{2}$, bandwidth
$w = 1$, sample grid $x = (0, \tfrac{1}{2}, 1)$, and $K = K_{\mathrm{Epa}}$, the quadratic local
polynomial Gram matrix is positive definite (`PosDef`) and `localPolyEstimator` recovers the exact
first and second derivatives $g'(1 / 2) = 5$ and $g''(1 / 2) = 6$ of $g(t) = 1 + 2t + 3t^2$. -/
theorem localPoly_fin_three_quadratic_witness :
    let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let g : ℝ → ℝ := fun t ↦ 1 + 2 * t + 3 * t ^ 2
    let y : Fin 3 → ℝ := fun i ↦ g (x i)
    (localPolyGram epanechnikovKernel 1 x (1 / 2) 2).PosDef ∧
      localPolyEstimator epanechnikovKernel 1 x y (1 / 2) 2 1 = iteratedDeriv 1 g (1 / 2) ∧
      localPolyEstimator epanechnikovKernel 1 x y (1 / 2) 2 2 = iteratedDeriv 2 g (1 / 2) ∧
      iteratedDeriv 1 g (1 / 2) = 5 ∧
      iteratedDeriv 2 g (1 / 2) = 6 := by
  intro x g y
  have hK0 : scaledKernel epanechnikovKernel 1 (x 0 - 1 / 2) = 9 / 16 := by
    norm_num [x, scaledKernel_apply, epanechnikovKernel_apply]
  have hK1 : scaledKernel epanechnikovKernel 1 (x 1 - 1 / 2) = 3 / 4 := by
    norm_num [x, scaledKernel_apply, epanechnikovKernel_apply]
  have hK2 : scaledKernel epanechnikovKernel 1 (x 2 - 1 / 2) = 9 / 16 := by
    norm_num [x, scaledKernel_apply, epanechnikovKernel_apply]
  have hpd : (localPolyGram epanechnikovKernel 1 x (1 / 2) 2).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_localPolyGram _ _ _ _ _, fun v hv ↦ ?_⟩
    rw [star_trivial, dotProduct_localPolyGram_mulVec, Fin.sum_univ_three, hK0, hK1, hK2]
    have hd0 : (localPolyDesign x (1 / 2) 2 *ᵥ v) 0 =
        v 0 - (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2 := by
      rw [localPolyDesign_mulVec_apply, Fin.sum_univ_three]
      simp only [x, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have hd1 : (localPolyDesign x (1 / 2) 2 *ᵥ v) 1 = v 0 := by
      rw [localPolyDesign_mulVec_apply, Fin.sum_univ_three]
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      ring
    have hd2 : (localPolyDesign x (1 / 2) 2 *ᵥ v) 2 =
        v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2 := by
      have hx2 : x 2 = 1 := rfl
      rw [localPolyDesign_mulVec_apply, Fin.sum_univ_three]
      change v 0 * (x 2 - 1 / 2) ^ 0 + v 1 * (x 2 - 1 / 2) ^ 1 + v 2 * (x 2 - 1 / 2) ^ 2 = _
      rw [hx2]
      ring
    rw [hd0, hd1, hd2]
    by_contra hle
    have h0 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
      constructor
      · nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2), sq_nonneg (v 0),
          sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2)]
      · have hv0 : v 0 = 0 := by
          nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2), sq_nonneg (v 0),
            sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2)]
        have ha : v 0 - (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2 = 0 := by
          nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2), sq_nonneg (v 0),
            sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2)]
        have hb : v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2 = 0 := by
          nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2), sq_nonneg (v 0),
            sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2)]
        exact ⟨by linarith, by linarith⟩
    apply hv
    ext j
    fin_cases j
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
  have hg_expand : ∀ t : ℝ, g t =
      (11 / 4 : ℝ) + 5 * (t - 1 / 2) + 3 * (t - 1 / 2) ^ 2 := fun t ↦ by
    dsimp [g]; ring
  have hy_eq : y = localPolyDesign x (1 / 2) 2 *ᵥ ![(11 / 4 : ℝ), 5, 3] := by
    let b₀ : Fin 3 → ℝ := ![(11 / 4 : ℝ), 5, 3]
    have hb0 : b₀ 0 = 11 / 4 := rfl
    have hb1 : b₀ 1 = 5 := rfl
    have hb2 : b₀ 2 = 3 := rfl
    ext i
    rw [localPolyDesign_mulVec_apply, Fin.sum_univ_three]
    change g (x i) = b₀ 0 * (x i - 1 / 2) ^ 0 + b₀ 1 * (x i - 1 / 2) ^ 1 +
      b₀ 2 * (x i - 1 / 2) ^ 2
    rw [hg_expand (x i), hb0, hb1, hb2]
    ring
  have hd1_g : deriv g = fun t ↦ 2 + 6 * t := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + 2 * s) (0 + 2 * 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul 3
    have h12 : HasDerivAt g ((0 + 2 * 1) + 3 * (2 * t ^ 1)) t := h1.add h2
    exact h12.deriv.trans (by ring)
  have hd2_g : deriv (deriv g) = fun _ ↦ 6 := by
    ext t
    rw [hd1_g]
    have h : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) + 6 * s) (0 + 6 * 1) t :=
      (hasDerivAt_const t (2 : ℝ)).add ((hasDerivAt_id t).const_mul 6)
    exact h.deriv.trans (by ring)
  have hit1 : iteratedDeriv 1 g (1 / 2) = 5 := by
    rw [iteratedDeriv_one, hd1_g]
    norm_num
  have hit2 : iteratedDeriv 2 g (1 / 2) = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_g]
  have hest1 : localPolyEstimator epanechnikovKernel 1 x y (1 / 2) 2 1 = 5 := by
    rw [hy_eq, localPolyEstimator_of_lt _ _ _ _ _ (by omega : 1 < 2 + 1),
      localPolyCoeffs_mulVec_localPolyDesign hpd.isUnit]
    norm_num
  have hest2 : localPolyEstimator epanechnikovKernel 1 x y (1 / 2) 2 2 = 6 := by
    rw [hy_eq, localPolyEstimator_of_lt _ _ _ _ _ (by omega : 2 < 2 + 1),
      localPolyCoeffs_mulVec_localPolyDesign hpd.isUnit]
    norm_num
  exact ⟨hpd, hest1.trans hit1.symm, hest2.trans hit2.symm, hit1, hit2⟩

/-- **Negative sharpness witness (`M = 1`, `d = 2`)**: with a single sample point
$x : \mathrm{Fin}\,1 \to \mathbb{R}$, the quadratic ($3 \times 3$) local polynomial Gram matrix has
rank at most $1$ and is never positive definite (`¬ PosDef`). -/
theorem not_posDef_localPolyGram_fin_one_quadratic (K : ℝ → ℝ) (w : ℝ) (x : Fin 1 → ℝ)
    (x₀ : ℝ) :
    ¬ (localPolyGram K w x x₀ 2).PosDef := by
  intro hpd
  let v : Fin 3 → ℝ := ![-(x 0 - x₀), 1, 0]
  have hv0 : v 0 = -(x 0 - x₀) := rfl
  have hv1 : v 1 = 1 := rfl
  have hv2 : v 2 = 0 := rfl
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 : v 1 = 0 := congrFun h 1
    linarith
  have hXv : localPolyDesign x x₀ 2 *ᵥ v = 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [localPolyDesign_mulVec_apply, Fin.sum_univ_three]
    change v 0 * (x 0 - x₀) ^ 0 + v 1 * (x 0 - x₀) ^ 1 + v 2 * (x 0 - x₀) ^ 2 = 0
    rw [hv0, hv1, hv2]
    ring
  have hquad_pos : 0 < v ⬝ᵥ (localPolyGram K w x x₀ 2 *ᵥ v) := by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hv_ne
  rw [dotProduct_localPolyGram_mulVec, hXv] at hquad_pos
  simp at hquad_pos

end ProbabilityTheory
