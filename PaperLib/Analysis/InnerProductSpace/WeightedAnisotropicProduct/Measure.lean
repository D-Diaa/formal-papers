/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Analysis.InnerProductSpace.WeightedAnisotropicProduct.Dilation
public import PaperLib.Analysis.InnerProductSpace.WeightedAnisotropicProduct.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Homogeneous Dimension, Product Haar Scaling, and Ahlfors–Doubling Geometry

This module couples the metric geometry of `PaperLib.Metric.WeightedAnisotropicProd` and the
coordinatewise dilation group `PaperLib.NormedSpace.anisotropicDilate` to finite product measures
and Euclidean Lebesgue volume: anisotropic homogeneous dimension
$Q_{\mathrm{hom}}(\alpha, Q) = \sum_i Q_i / \alpha_i$, product metric measures and closed/open-ball
box sandwiches, weight-independent global volume doubling, upper/lower/two-sided Ahlfors regularity
and exact Hausdorff–Assouad dimension
$\dim_{\mathrm{H}} = \dim_{\mathrm{A}} = \sum_i Q_i / \alpha_i$, exact Lebesgue Jacobian outer
measure and Bochner integral scaling under $\delta_t^a$, and parabolic dimension separation on
$(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.anisotropicHomogeneousDim`: anisotropic homogeneous dimension
  $Q_{\mathrm{hom}}(\alpha, Q) = \sum_i Q_i / \alpha_i$.
* `PaperLib.MeasureTheory.weightedAnisotropicProdMeasure`: product measure on
  `PaperLib.Metric.WeightedAnisotropicProd p w α X` pushed forward along `ofProd`.
* `PaperLib.MeasureTheory.anisotropicUpperAhlforsConst`,
  `PaperLib.MeasureTheory.anisotropicLowerAhlforsConst`: explicit upper and lower Ahlfors
  regularity constants for weighted anisotropic product measures.

## Main results

* `PaperLib.MeasureTheory.weightedAnisotropicProdMeasure_closedBall_le`,
  `PaperLib.MeasureTheory.prod_closedBall_le_weightedAnisotropicProdMeasure_closedBall`,
  `PaperLib.MeasureTheory.weightedAnisotropicProdMeasure_closedBall_top_eq`: two-sided closed-ball
  box measure bounds and exact identity at $p = \infty$.
* `PaperLib.MeasureTheory.isDoublingMeasureWith_weightedAnisotropicProdMeasure`,
  `PaperLib.MeasureTheory.isDoublingMeasureWith_weightedAnisotropicProdMeasure_top`,
  `PaperLib.MeasureTheory.instIsDoublingMeasureWeightedAnisotropicProdMeasure`: weight-independent
  global volume doubling on anisotropic products.
* `PaperLib.MeasureTheory.isUpperAhlforsRegularWith_weightedAnisotropicProdMeasure`,
  `PaperLib.MeasureTheory.ediam_univ_weightedAnisotropicProd_eq_top`,
  `PaperLib.MeasureTheory.le_weightedAnisotropicProdMeasure_closedBall`,
  `PaperLib.MeasureTheory.isLowerAhlforsRegularWith_weightedAnisotropicProdMeasure`,
  `PaperLib.MeasureTheory.isAhlforsRegularWith_weightedAnisotropicProdMeasure`,
  `PaperLib.MeasureTheory.dimH_univ_weightedAnisotropicProd_eq`,
  `PaperLib.MeasureTheory.assouadDim_univ_weightedAnisotropicProd_eq`: anisotropic product Ahlfors
  regularity and exact Hausdorff and Assouad dimension formulas.
* `PaperLib.MeasureTheory.map_anisotropicDilate_volume`,
  `PaperLib.MeasureTheory.map_anisotropicDilate_inv_volume`,
  `PaperLib.MeasureTheory.volume_image_anisotropicDilate`,
  `PaperLib.MeasureTheory.volume_preimage_anisotropicDilate`,
  `PaperLib.MeasureTheory.integral_comp_anisotropicDilate`,
  `PaperLib.MeasureTheory.integral_comp_anisotropicDilate_inv`: exact Lebesgue Jacobian and Bochner
  integral scaling under anisotropic dilations.
* `PaperLib.MeasureTheory.isAhlforsRegular_three_parabolic_fin_two`,
  `PaperLib.MeasureTheory.dimH_univ_parabolic_fin_two`,
  `PaperLib.MeasureTheory.assouadDim_univ_parabolic_fin_two`,
  `PaperLib.MeasureTheory.not_isUpperAhlforsRegular_two_parabolic_fin_two`,
  `PaperLib.MeasureTheory.not_isLowerAhlforsRegular_two_parabolic_fin_two`,
  `PaperLib.MeasureTheory.not_isAhlforsRegular_two_parabolic_fin_two`: parabolic dimension
  separation on $(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$.

## References

* [P. Assouad, *Densité et dimension*][assouad1983] (1983), Annales de l'Institut Fourier 33(3),
  233-282, §1–2, doi:10.5802/aif.938.
* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995), Cambridge
  University Press, Cambridge, Ch. 4–5, doi:10.1017/cbo9780511623813, ISBN 0-521-46576-1.
* [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen2001] (2001), Springer-Verlag, New
  York, Ch. 1; Ch. 10, doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0, MR1800917.
* [V. I. Bogachev, *Measure Theory, Vol. I*][bogachev2007] (2007), Springer-Verlag, Berlin, Ch. 3,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

anisotropic product, homogeneous dimension, doubling measure, Ahlfors regularity, Hausdorff
dimension, Assouad dimension, Lebesgue Jacobian, parabolic metric
-/

public section

open Bornology Filter Function Metric MeasureTheory PaperLib.Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Homogeneous Dimension and Product Measure -/

section HomogeneousDim
variable {ι : Type*} [Fintype ι]

/-- The anisotropic homogeneous dimension $Q_{\mathrm{hom}}(\alpha, Q) = \sum_{i \in \iota}
Q_i / \alpha_i$ associated with anisotropy exponents $\alpha : \iota \to \mathbb{R}$ and factor
dimensions $Q : \iota \to \mathbb{R}$. -/
noncomputable def anisotropicHomogeneousDim (α Q : ι → ℝ) : ℝ :=
  ∑ i, Q i / α i

/-- Explicit unfolding formula for `PaperLib.MeasureTheory.anisotropicHomogeneousDim`. -/
theorem anisotropicHomogeneousDim_def (α Q : ι → ℝ) :
    anisotropicHomogeneousDim α Q = ∑ i, Q i / α i := by rfl

/-- On an empty index type, `anisotropicHomogeneousDim α Q` vanishes. -/
@[simp] theorem anisotropicHomogeneousDim_isEmpty [IsEmpty ι] (α Q : ι → ℝ) :
    anisotropicHomogeneousDim α Q = 0 := by simp [anisotropicHomogeneousDim_def]

/-- When all factor dimensions vanish ($Q = 0$), `anisotropicHomogeneousDim α 0` vanishes. -/
@[simp] theorem anisotropicHomogeneousDim_zero_right (α : ι → ℝ) :
    anisotropicHomogeneousDim α 0 = 0 := by simp [anisotropicHomogeneousDim_def]

/-- In the isotropic case $\alpha = 1$, `anisotropicHomogeneousDim 1 Q` equals $\sum_i Q_i$. -/
@[simp] theorem anisotropicHomogeneousDim_one_left (Q : ι → ℝ) :
    anisotropicHomogeneousDim 1 Q = ∑ i, Q i := by simp [anisotropicHomogeneousDim_def]

/-- Nonnegativity of `anisotropicHomogeneousDim α Q` when $\alpha_i > 0$ and $Q_i \ge 0$. -/
theorem anisotropicHomogeneousDim_nonneg {α Q : ι → ℝ} (hα : ∀ i, 0 < α i) (hQ : ∀ i, 0 ≤ Q i) :
    0 ≤ anisotropicHomogeneousDim α Q :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (hQ i) (hα i).le

/-- Strict positivity of `anisotropicHomogeneousDim α Q` when $\alpha_i > 0$, $Q_i \ge 0$, and at
least one factor has $Q_{i_0} > 0$. -/
theorem anisotropicHomogeneousDim_pos_of_exists_pos {α Q : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hQ : ∀ i, 0 ≤ Q i) (hpos : ∃ i, 0 < Q i) :
    0 < anisotropicHomogeneousDim α Q := by
  rcases hpos with ⟨i₀, hi₀⟩
  rw [anisotropicHomogeneousDim_def]
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (hQ i) (hα i).le)
    ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (hα i₀)⟩

/-- Dilation-exponent parameterization: for $\alpha_i = a_i^{-1}$,
$Q_{\mathrm{hom}}(a^{-1}, Q) = \sum_{i \in \iota} a_i Q_i$. -/
theorem anisotropicHomogeneousDim_inv_left (a Q : ι → ℝ) :
    anisotropicHomogeneousDim (fun i ↦ (a i)⁻¹) Q = ∑ i, a i * Q i := by
  rw [anisotropicHomogeneousDim_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [div_inv_eq_mul, mul_comm]

/-- Additivity of `anisotropicHomogeneousDim` in the factor-dimension vector $Q$. -/
theorem anisotropicHomogeneousDim_add_right (α Q₁ Q₂ : ι → ℝ) :
    anisotropicHomogeneousDim α (Q₁ + Q₂) =
      anisotropicHomogeneousDim α Q₁ + anisotropicHomogeneousDim α Q₂ := by
  simp only [anisotropicHomogeneousDim_def, Pi.add_apply, add_div, Finset.sum_add_distrib]

/-- Scalar homogeneity of `anisotropicHomogeneousDim` in the factor-dimension vector $Q$. -/
theorem anisotropicHomogeneousDim_smul_right (α : ι → ℝ) (c : ℝ) (Q : ι → ℝ) :
    anisotropicHomogeneousDim α (c • Q) = c * anisotropicHomogeneousDim α Q := by
  simp only [anisotropicHomogeneousDim_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    Finset.mul_sum]
end HomogeneousDim

section ProdMeasure
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The product measure on `PaperLib.Metric.WeightedAnisotropicProd p w α X`, defined by pushing
forward `Measure.pi μ` along `PaperLib.Metric.WeightedAnisotropicProd.ofProd`. -/
noncomputable def weightedAnisotropicProdMeasure (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) : Measure (WeightedAnisotropicProd p w α X) :=
  Measure.map WeightedAnisotropicProd.ofProd (Measure.pi μ)

/-- Explicit unfolding formula for `PaperLib.MeasureTheory.weightedAnisotropicProdMeasure`. -/
theorem weightedAnisotropicProdMeasure_def (p : ℝ≥0∞) (w α : ι → ℝ) (μ : ∀ i, Measure (X i)) :
    weightedAnisotropicProdMeasure p w α μ =
      Measure.map WeightedAnisotropicProd.ofProd (Measure.pi μ) := by rfl

/-- Exact outer-measure evaluation of `weightedAnisotropicProdMeasure` on any subset `S` via
preimage under `ofProd`. -/
theorem weightedAnisotropicProdMeasure_apply (p : ℝ≥0∞) (w α : ι → ℝ) (μ : ∀ i, Measure (X i))
    (S : Set (WeightedAnisotropicProd p w α X)) :
    weightedAnisotropicProdMeasure p w α μ S =
      Measure.pi μ (WeightedAnisotropicProd.ofProd ⁻¹' S) := by
  have heq : (WeightedAnisotropicProd.ofProd : (∀ i, X i) → WeightedAnisotropicProd p w α X) =
      WeightedAnisotropicProd.measurableEquivPi.symm :=
    funext fun x ↦ (WeightedAnisotropicProd.measurableEquivPi_symm_apply x).symm
  rw [weightedAnisotropicProdMeasure_def, heq, MeasurableEquiv.map_apply]

/-- `WeightedAnisotropicProd.ofProd` is measure-preserving from `Measure.pi μ` to
`weightedAnisotropicProdMeasure p w α μ`. -/
theorem measurePreserving_ofProd (p : ℝ≥0∞) (w α : ι → ℝ) (μ : ∀ i, Measure (X i)) :
    MeasurePreserving WeightedAnisotropicProd.ofProd (Measure.pi μ)
      (weightedAnisotropicProdMeasure p w α μ) :=
  ⟨WeightedAnisotropicProd.measurable_ofProd, rfl⟩

/-- `WeightedAnisotropicProd.measurableEquivPi` is measure-preserving from
`weightedAnisotropicProdMeasure p w α μ` to `Measure.pi μ`. -/
theorem measurePreserving_measurableEquivPi (p : ℝ≥0∞) (w α : ι → ℝ) (μ : ∀ i, Measure (X i)) :
    MeasurePreserving WeightedAnisotropicProd.measurableEquivPi
      (weightedAnisotropicProdMeasure p w α μ) (Measure.pi μ) := by
  refine ⟨WeightedAnisotropicProd.measurableEquivPi.measurable, ?_⟩
  rw [weightedAnisotropicProdMeasure_def,
    Measure.map_map WeightedAnisotropicProd.measurableEquivPi.measurable
      WeightedAnisotropicProd.measurable_ofProd]
  have hcomp : WeightedAnisotropicProd.measurableEquivPi ∘
      (WeightedAnisotropicProd.ofProd : (∀ i, X i) → WeightedAnisotropicProd p w α X) = id :=
    funext fun x ↦ by simp
  rw [hcomp, Measure.map_id]

/-- `WeightedAnisotropicProd.toProd` is measure-preserving from
`weightedAnisotropicProdMeasure p w α μ` to `Measure.pi μ`. -/
theorem measurePreserving_toProd (p : ℝ≥0∞) (w α : ι → ℝ) (μ : ∀ i, Measure (X i)) :
    MeasurePreserving WeightedAnisotropicProd.toProd
      (weightedAnisotropicProdMeasure p w α μ) (Measure.pi μ) :=
  measurePreserving_measurableEquivPi p w α μ

/-- Product evaluation of `weightedAnisotropicProdMeasure` on Cartesian boxes (preimage form) for
$\sigma$-finite factor measures, valid for arbitrary factor subsets `s : ∀ i, Set (X i)`. -/
@[simp] theorem weightedAnisotropicProdMeasure_preimage_toProd_pi (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (s : ∀ i, Set (X i)) :
    weightedAnisotropicProdMeasure p w α μ
        (WeightedAnisotropicProd.toProd ⁻¹' Set.univ.pi s) = ∏ i, μ i (s i) := by
  rw [weightedAnisotropicProdMeasure_apply]
  exact Measure.pi_pi μ s

/-- Product evaluation of `weightedAnisotropicProdMeasure` on Cartesian boxes (`ofProd` image form)
for $\sigma$-finite factor measures, valid for arbitrary factor subsets `s : ∀ i, Set (X i)`. -/
@[simp] theorem weightedAnisotropicProdMeasure_image_ofProd_pi (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (s : ∀ i, Set (X i)) :
    weightedAnisotropicProdMeasure p w α μ
        (WeightedAnisotropicProd.ofProd '' Set.univ.pi s) = ∏ i, μ i (s i) := by
  rw [WeightedAnisotropicProd.image_ofProd_eq_preimage,
    weightedAnisotropicProdMeasure_preimage_toProd_pi]

/-- Total mass of `weightedAnisotropicProdMeasure` on `Set.univ` for $\sigma$-finite factors. -/
theorem weightedAnisotropicProdMeasure_univ (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] :
    weightedAnisotropicProdMeasure p w α μ Set.univ = ∏ i, μ i Set.univ := by
  rw [weightedAnisotropicProdMeasure_apply]
  exact Measure.pi_univ μ

/-- `weightedAnisotropicProdMeasure` inherits `SigmaFinite` from $\sigma$-finite factor measures. -/
instance instSigmaFiniteWeightedAnisotropicProdMeasure (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] :
    SigmaFinite (weightedAnisotropicProdMeasure p w α μ) := by
  have heq : weightedAnisotropicProdMeasure p w α μ =
      Measure.map WeightedAnisotropicProd.measurableEquivPi.symm (Measure.pi μ) := by
    rw [weightedAnisotropicProdMeasure_def]
    exact congrArg (Measure.map · (Measure.pi μ))
      (funext fun x ↦ (WeightedAnisotropicProd.measurableEquivPi_symm_apply x).symm)
  rw [heq]
  exact WeightedAnisotropicProd.measurableEquivPi.symm.sigmaFinite_map

/-- `weightedAnisotropicProdMeasure` inherits `IsFiniteMeasure` from finite factor measures. -/
instance instIsFiniteMeasureWeightedAnisotropicProdMeasure (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)] :
    IsFiniteMeasure (weightedAnisotropicProdMeasure p w α μ) :=
  ⟨weightedAnisotropicProdMeasure_univ p w α μ ▸
    ENNReal.prod_lt_top fun i _ ↦ measure_lt_top (μ i) _⟩

/-- `weightedAnisotropicProdMeasure` inherits `IsProbabilityMeasure` from probability factor
measures. -/
instance instIsProbabilityMeasureWeightedAnisotropicProdMeasure (p : ℝ≥0∞) (w α : ι → ℝ)
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (weightedAnisotropicProdMeasure p w α μ) :=
  ⟨by simp [weightedAnisotropicProdMeasure_univ]⟩
end ProdMeasure

section BallBounds
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}
  [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- Closed-ball upper product measure bound in the metric regime:
$\mu_{\otimes}(\overline{B}_{p, w, \alpha}(x, r)) \le \prod_i \mu_i(\overline{B}(x_i,
(r / w_i)^{1 / \alpha_i}))$. -/
theorem weightedAnisotropicProdMeasure_closedBall_le
    (x : WeightedAnisotropicProd p w α X) (r : ℝ) :
    weightedAnisotropicProdMeasure p w α μ (closedBall x r) ≤
      ∏ i, μ i (closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) :=
  (measure_mono (WeightedAnisotropicProd.closedBall_subset_pi_closedBall x r)).trans_eq
    (weightedAnisotropicProdMeasure_preimage_toProd_pi p w α μ _)

/-- Closed-ball lower product measure bound for $r \ge 0$ in the metric regime
($m = \max(1, |\iota|)$): $\prod_i \mu_i(\overline{B}(x_i, (r / (m w_i))^{1 / \alpha_i})) \le
\mu_{\otimes}(\overline{B}_{p, w, \alpha}(x, r))$. -/
theorem prod_closedBall_le_weightedAnisotropicProdMeasure_closedBall
    (x : WeightedAnisotropicProd p w α X) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i, μ i (closedBall (x.toProd i)
        ((r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹))) ≤
      weightedAnisotropicProdMeasure p w α μ (closedBall x r) :=
  (weightedAnisotropicProdMeasure_preimage_toProd_pi p w α μ _).symm.trans_le
    (measure_mono (WeightedAnisotropicProd.pi_closedBall_subset_closedBall x hr))

/-- Open-ball upper product measure bound in the metric regime:
$\mu_{\otimes}(B_{p, w, \alpha}(x, r)) \le \prod_i \mu_i(B(x_i, (r / w_i)^{1 / \alpha_i}))$. -/
theorem weightedAnisotropicProdMeasure_ball_le
    (x : WeightedAnisotropicProd p w α X) (r : ℝ) :
    weightedAnisotropicProdMeasure p w α μ (ball x r) ≤
      ∏ i, μ i (ball (x.toProd i) ((r / w i) ^ (α i)⁻¹)) :=
  (measure_mono (WeightedAnisotropicProd.ball_subset_pi_ball x r)).trans_eq
    (weightedAnisotropicProdMeasure_preimage_toProd_pi p w α μ _)

/-- Open-ball lower product measure bound for $r > 0$ in the metric regime ($m = \max(1, |\iota|)$):
$\prod_i \mu_i(B(x_i, (r / (m w_i))^{1 / \alpha_i})) \le
\mu_{\otimes}(B_{p, w, \alpha}(x, r))$. -/
theorem prod_ball_le_weightedAnisotropicProdMeasure_ball
    (x : WeightedAnisotropicProd p w α X) {r : ℝ} (hr : 0 < r) :
    (∏ i, μ i (ball (x.toProd i)
        ((r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹))) ≤
      weightedAnisotropicProdMeasure p w α μ (ball x r) :=
  (weightedAnisotropicProdMeasure_preimage_toProd_pi p w α μ _).symm.trans_le
    (measure_mono (WeightedAnisotropicProd.pi_ball_subset_ball x hr))
end BallBounds

/-- Exact closed-ball product measure identity at $p = \infty$ and $r \ge 0$:
$\mu_{\otimes}(\overline{B}_{\infty, w, \alpha}(x, r)) =
\prod_i \mu_i(\overline{B}(x_i, (r / w_i)^{1 / \alpha_i}))$. -/
theorem weightedAnisotropicProdMeasure_closedBall_top_eq {ι : Type*} [Fintype ι] {w α : ι → ℝ}
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (x : WeightedAnisotropicProd ∞ w α X) {r : ℝ} (hr : 0 ≤ r) :
    weightedAnisotropicProdMeasure ∞ w α μ (closedBall x r) =
      ∏ i, μ i (closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  rw [WeightedAnisotropicProd.closedBall_top_eq_pi_closedBall x hr,
    weightedAnisotropicProdMeasure_preimage_toProd_pi]

/-! ### 2. Weight-Independent Global Volume Doubling -/

section ProductDoubling
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}
  [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

/-- Weight-independent global volume doubling on `WeightedAnisotropicProd p w α X`: if each
$\sigma$-finite factor measure $\mu_i$ is globally doubling with constant $D_i$ and
$(2 \max(1, |\iota|))^{1 / \alpha_i} \le 2^{k_i}$, then `weightedAnisotropicProdMeasure p w α μ` is
globally doubling with constant $\prod_i D_i^{k_i}$, completely independent of $w$. -/
theorem isDoublingMeasureWith_weightedAnisotropicProdMeasure
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {D : ι → ℝ≥0} (hD : ∀ i, IsDoublingMeasureWith (D i) (μ i))
    {k : ι → ℕ} (hk : ∀ i, (2 * max 1 (Fintype.card ι : ℝ)) ^ (α i)⁻¹ ≤ (2 : ℝ) ^ k i) :
    IsDoublingMeasureWith (∏ i, D i ^ k i) (weightedAnisotropicProdMeasure p w α μ) := by
  have hw : ∀ i, 0 < w i := Fact.out
  let m : ℝ := max 1 (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [isDoublingMeasureWith_iff]
  intro x r hr
  let rad : ι → ℝ := fun i ↦ (r / (m * w i)) ^ (α i)⁻¹
  have hrad_pos : ∀ i, 0 < rad i :=
    fun i ↦ Real.rpow_pos_of_pos (div_pos hr (mul_pos hm_pos (hw i))) _
  have h2r_le : ∀ i, (2 * r / w i) ^ (α i)⁻¹ ≤ (2 : ℝ) ^ k i * rad i := fun i ↦ by
    have hwi := hw i
    have heq : 2 * r / w i = (2 * m) * (r / (m * w i)) := by
      have := hm_pos.ne'; have := hwi.ne'; field_simp
    rw [heq, Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right (hk i) (hrad_pos i).le
  calc weightedAnisotropicProdMeasure p w α μ (closedBall x (2 * r))
    _ ≤ ∏ i, μ i (closedBall (x.toProd i) ((2 * r / w i) ^ (α i)⁻¹)) :=
      weightedAnisotropicProdMeasure_closedBall_le μ x (2 * r)
    _ ≤ ∏ i, μ i (closedBall (x.toProd i) ((2 : ℝ) ^ k i * rad i)) :=
      Finset.prod_le_prod fun i _ ↦
        measure_mono (closedBall_subset_closedBall (h2r_le i))
    _ ≤ ∏ i, ((D i : ℝ≥0∞) ^ k i * μ i (closedBall (x.toProd i) (rad i))) :=
      Finset.prod_le_prod fun i _ ↦
        (hD i).measure_closedBall_two_pow_mul_le (k i) (x.toProd i) (hrad_pos i)
    _ = ((∏ i, D i ^ k i : ℝ≥0) : ℝ≥0∞) * ∏ i, μ i (closedBall (x.toProd i) (rad i)) := by
      rw [Finset.prod_mul_distrib]; push_cast; rfl
    _ ≤ ((∏ i, D i ^ k i : ℝ≥0) : ℝ≥0∞) *
          weightedAnisotropicProdMeasure p w α μ (closedBall x r) :=
      mul_le_mul_right (prod_closedBall_le_weightedAnisotropicProdMeasure_closedBall μ x hr.le) _

/-- Qualitative permanence of global volume doubling on `WeightedAnisotropicProd p w α X` for
$\sigma$-finite globally doubling factor measures, registered as a typeclass instance. -/
instance instIsDoublingMeasureWeightedAnisotropicProdMeasure
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsDoublingMeasure (μ i)] :
    IsDoublingMeasure (weightedAnisotropicProdMeasure p w α μ) := by
  choose k hk using fun i : ι ↦
    pow_unbounded_of_one_lt ((2 * max 1 (Fintype.card ι : ℝ)) ^ (α i)⁻¹) one_lt_two
  exact (isDoublingMeasureWith_weightedAnisotropicProdMeasure
    (fun i ↦ isDoublingMeasureWith_doublingMeasureConstant (μ i))
    (fun i ↦ (hk i).le)).isDoublingMeasure
end ProductDoubling

/-- Sharper weight-independent global volume doubling at $p = \infty$: whenever
$2^{1 / \alpha_i} \le 2^{k_i}$ for each $i \in \iota$, `weightedAnisotropicProdMeasure ∞ w α μ` is
globally doubling with constant $\prod_i D_i^{k_i}$. -/
theorem isDoublingMeasureWith_weightedAnisotropicProdMeasure_top {ι : Type*} [Fintype ι]
    {w α : ι → ℝ} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {D : ι → ℝ≥0} (hD : ∀ i, IsDoublingMeasureWith (D i) (μ i))
    {k : ι → ℕ} (hk : ∀ i, (2 : ℝ) ^ (α i)⁻¹ ≤ (2 : ℝ) ^ k i) :
    IsDoublingMeasureWith (∏ i, D i ^ k i) (weightedAnisotropicProdMeasure ∞ w α μ) := by
  have hw : ∀ i, 0 < w i := Fact.out
  rw [isDoublingMeasureWith_iff]
  intro x r hr
  let rad : ι → ℝ := fun i ↦ (r / w i) ^ (α i)⁻¹
  have hrad_pos : ∀ i, 0 < rad i := fun i ↦ Real.rpow_pos_of_pos (div_pos hr (hw i)) _
  have h2r_le : ∀ i, (2 * r / w i) ^ (α i)⁻¹ ≤ (2 : ℝ) ^ k i * rad i := fun i ↦ by
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (div_nonneg hr.le (hw i).le)]
    exact mul_le_mul_of_nonneg_right (hk i) (hrad_pos i).le
  calc weightedAnisotropicProdMeasure ∞ w α μ (closedBall x (2 * r))
    _ = ∏ i, μ i (closedBall (x.toProd i) ((2 * r / w i) ^ (α i)⁻¹)) :=
      weightedAnisotropicProdMeasure_closedBall_top_eq μ x (by positivity)
    _ ≤ ∏ i, μ i (closedBall (x.toProd i) ((2 : ℝ) ^ k i * rad i)) :=
      Finset.prod_le_prod fun i _ ↦
        measure_mono (closedBall_subset_closedBall (h2r_le i))
    _ ≤ ∏ i, ((D i : ℝ≥0∞) ^ k i * μ i (closedBall (x.toProd i) (rad i))) :=
      Finset.prod_le_prod fun i _ ↦
        (hD i).measure_closedBall_two_pow_mul_le (k i) (x.toProd i) (hrad_pos i)
    _ = ((∏ i, D i ^ k i : ℝ≥0) : ℝ≥0∞) *
          weightedAnisotropicProdMeasure ∞ w α μ (closedBall x r) := by
      rw [Finset.prod_mul_distrib, weightedAnisotropicProdMeasure_closedBall_top_eq μ x hr.le]
      push_cast; rfl

/-! ### 3. Product Ahlfors Regularity and Dimension -/

section AhlforsConstants
variable {ι : Type*} [Fintype ι]

/-- Upper Ahlfors regularity constant $\prod_{i \in \iota} C_{2, i} \, w_i^{-Q_i / \alpha_i}$ of
an anisotropic product measure. -/
noncomputable def anisotropicUpperAhlforsConst (w α Q : ι → ℝ) (C₂ : ι → ℝ≥0) : ℝ≥0 :=
  ∏ i, C₂ i * Real.toNNReal (w i ^ (-Q i / α i))

/-- Explicit unfolding formula for `PaperLib.MeasureTheory.anisotropicUpperAhlforsConst`. -/
theorem anisotropicUpperAhlforsConst_def (w α Q : ι → ℝ) (C₂ : ι → ℝ≥0) :
    anisotropicUpperAhlforsConst w α Q C₂ =
      ∏ i, C₂ i * Real.toNNReal (w i ^ (-Q i / α i)) := by rfl

/-- On an empty index type, `anisotropicUpperAhlforsConst` equals `1`. -/
@[simp] theorem anisotropicUpperAhlforsConst_isEmpty [IsEmpty ι] (w α Q : ι → ℝ) (C₂ : ι → ℝ≥0) :
    anisotropicUpperAhlforsConst w α Q C₂ = 1 := by simp [anisotropicUpperAhlforsConst_def]

/-- Coercion of `anisotropicUpperAhlforsConst` to `ℝ` when $w_i \ge 0$ for all $i \in \iota$. -/
theorem coe_anisotropicUpperAhlforsConst {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α Q : ι → ℝ)
    (C₂ : ι → ℝ≥0) :
    (anisotropicUpperAhlforsConst w α Q C₂ : ℝ) =
      ∏ i, (C₂ i : ℝ) * w i ^ (-Q i / α i) := by
  rw [anisotropicUpperAhlforsConst_def, NNReal.coe_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (hw i) _)]

/-- Strict positivity of `anisotropicUpperAhlforsConst` when $w_i > 0$ and $C_{2, i} > 0$. -/
theorem anisotropicUpperAhlforsConst_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (α Q : ι → ℝ)
    {C₂ : ι → ℝ≥0} (hC₂ : ∀ i, 0 < C₂ i) :
    0 < anisotropicUpperAhlforsConst w α Q C₂ := by
  rw [anisotropicUpperAhlforsConst_def]
  exact Finset.prod_pos fun i _ ↦
    mul_pos (hC₂ i) (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (hw i) _))

/-- Lower Ahlfors regularity constant
$\prod_{i \in \iota} C_{1, i} \, (\max(1, |\iota|) \, w_i)^{-Q_i / \alpha_i}$ of an anisotropic
product measure. -/
noncomputable def anisotropicLowerAhlforsConst (w α Q : ι → ℝ) (C₁ : ι → ℝ≥0) : ℝ≥0 :=
  ∏ i, C₁ i * Real.toNNReal ((max 1 (Fintype.card ι : ℝ) * w i) ^ (-Q i / α i))

/-- Explicit unfolding formula for `PaperLib.MeasureTheory.anisotropicLowerAhlforsConst`. -/
theorem anisotropicLowerAhlforsConst_def (w α Q : ι → ℝ) (C₁ : ι → ℝ≥0) :
    anisotropicLowerAhlforsConst w α Q C₁ =
      ∏ i, C₁ i * Real.toNNReal ((max 1 (Fintype.card ι : ℝ) * w i) ^ (-Q i / α i)) := by rfl

/-- On an empty index type, `anisotropicLowerAhlforsConst` equals `1`. -/
@[simp] theorem anisotropicLowerAhlforsConst_isEmpty [IsEmpty ι] (w α Q : ι → ℝ) (C₁ : ι → ℝ≥0) :
    anisotropicLowerAhlforsConst w α Q C₁ = 1 := by simp [anisotropicLowerAhlforsConst_def]

/-- Coercion of `anisotropicLowerAhlforsConst` to `ℝ` when $w_i \ge 0$ for all $i \in \iota$. -/
theorem coe_anisotropicLowerAhlforsConst {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α Q : ι → ℝ)
    (C₁ : ι → ℝ≥0) :
    (anisotropicLowerAhlforsConst w α Q C₁ : ℝ) =
      ∏ i, (C₁ i : ℝ) * (max 1 (Fintype.card ι : ℝ) * w i) ^ (-Q i / α i) := by
  have hm0 : (0 : ℝ) ≤ max 1 (Fintype.card ι : ℝ) := zero_le_one.trans (le_max_left _ _)
  rw [anisotropicLowerAhlforsConst_def, NNReal.coe_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (mul_nonneg hm0 (hw i)) _)]

/-- Strict positivity of `anisotropicLowerAhlforsConst` when $w_i > 0$ and $C_{1, i} > 0$. -/
theorem anisotropicLowerAhlforsConst_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (α Q : ι → ℝ)
    {C₁ : ι → ℝ≥0} (hC₁ : ∀ i, 0 < C₁ i) :
    0 < anisotropicLowerAhlforsConst w α Q C₁ := by
  have hm_pos : (0 : ℝ) < max 1 (Fintype.card ι : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [anisotropicLowerAhlforsConst_def]
  exact Finset.prod_pos fun i _ ↦
    mul_pos (hC₁ i) (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos hm_pos (hw i)) _))

private lemma prod_ahlfors_scale_eq {u α Q : ι → ℝ} (hu : ∀ i, 0 < u i) (C : ι → ℝ≥0)
    {r : ℝ} (hr : 0 < r) :
    (∏ i, ((C i : ℝ≥0∞) * ENNReal.ofReal ((r / u i) ^ (α i)⁻¹) ^ Q i)) =
      (anisotropicUpperAhlforsConst u α Q C : ℝ≥0∞) *
        ENNReal.ofReal r ^ anisotropicHomogeneousDim α Q := by
  have hterm : ∀ i, (C i : ℝ≥0∞) * ENNReal.ofReal ((r / u i) ^ (α i)⁻¹) ^ Q i =
      ENNReal.ofReal (((C i : ℝ) * u i ^ (-Q i / α i)) * r ^ (Q i / α i)) := fun i ↦ by
    have hrad : 0 < (r / u i) ^ (α i)⁻¹ := Real.rpow_pos_of_pos (div_pos hr (hu i)) _
    rw [ENNReal.ofReal_rpow_of_pos hrad, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (C i).coe_nonneg]
    congr 1
    rw [← Real.rpow_mul (div_nonneg hr.le (hu i).le), inv_mul_eq_div, div_eq_mul_inv,
      Real.mul_rpow hr.le (inv_nonneg.mpr (hu i).le), Real.inv_rpow (hu i).le,
      ← Real.rpow_neg (hu i).le, neg_div']
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (C i).coe_nonneg (Real.rpow_nonneg (hu i).le _))
        (Real.rpow_nonneg hr.le _),
    Finset.prod_mul_distrib, ← coe_anisotropicUpperAhlforsConst (fun i ↦ (hu i).le),
    ← Real.rpow_sum_of_pos hr, ← anisotropicHomogeneousDim_def,
    ENNReal.ofReal_mul (anisotropicUpperAhlforsConst u α Q C).coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hr]
end AhlforsConstants

section UpperAhlfors
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}
  [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

/-- Upper Ahlfors $Q_{\mathrm{hom}}$-regularity of `weightedAnisotropicProdMeasure`: if each
$\sigma$-finite factor measure $\mu_i$ is upper Ahlfors $Q_i$-regular with constant $C_{2, i}$,
then $\mu_{\otimes}$ is upper Ahlfors $Q_{\mathrm{hom}}(\alpha, Q)$-regular with constant
`anisotropicUpperAhlforsConst w α Q C₂`. -/
theorem isUpperAhlforsRegularWith_weightedAnisotropicProdMeasure
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {Q : ι → ℝ} {C₂ : ι → ℝ≥0} (hC₂ : ∀ i, IsUpperAhlforsRegularWith (Q i) (C₂ i) (μ i)) :
    IsUpperAhlforsRegularWith (anisotropicHomogeneousDim α Q)
      (anisotropicUpperAhlforsConst w α Q C₂) (weightedAnisotropicProdMeasure p w α μ) := by
  have hw : ∀ i, 0 < w i := Fact.out
  rw [isUpperAhlforsRegularWith_iff]
  refine ⟨anisotropicUpperAhlforsConst_pos hw α Q fun i ↦ (hC₂ i).pos, fun x r hr ↦ ?_⟩
  calc weightedAnisotropicProdMeasure p w α μ (closedBall x r)
    _ ≤ ∏ i, μ i (closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) :=
      weightedAnisotropicProdMeasure_closedBall_le μ x r
    _ ≤ ∏ i, ((C₂ i : ℝ≥0∞) * ENNReal.ofReal ((r / w i) ^ (α i)⁻¹) ^ Q i) :=
      Finset.prod_le_prod fun i _ ↦
        (hC₂ i).measure_closedBall_le (x.toProd i) (Real.rpow_pos_of_pos (div_pos hr (hw i)) _)
    _ = (anisotropicUpperAhlforsConst w α Q C₂ : ℝ≥0∞) *
          ENNReal.ofReal r ^ anisotropicHomogeneousDim α Q :=
      prod_ahlfors_scale_eq hw C₂ hr

/-- Qualitative upper Ahlfors $Q_{\mathrm{hom}}$-regularity of `weightedAnisotropicProdMeasure`,
registered as a typeclass instance. -/
instance instIsUpperAhlforsRegularWeightedAnisotropicProdMeasure
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : ι → ℝ) [∀ i, IsUpperAhlforsRegular (Q i) (μ i)] :
    IsUpperAhlforsRegular (anisotropicHomogeneousDim α Q)
      (weightedAnisotropicProdMeasure p w α μ) :=
  (isUpperAhlforsRegularWith_weightedAnisotropicProdMeasure fun i ↦
    isUpperAhlforsRegularWith_upperAhlforsRegularConstant (Q i) (μ i)).isUpperAhlforsRegular
end UpperAhlfors

/-- Infinite-diameter transfer: if every factor $X_i$ is nonempty and at least one factor satisfies
$\mathrm{ediam}(X_{i_0}) = \infty$, then $\mathrm{ediam}(\prod_i^{p, w, \alpha} X_i) = \infty$. -/
theorem ediam_univ_weightedAnisotropicProd_eq_top {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {w α : ι → ℝ} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, Nonempty (X i)]
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    (hdiam : ∃ i, ediam (univ : Set (X i)) = ⊤) :
    ediam (univ : Set (WeightedAnisotropicProd p w α X)) = ⊤ := by
  classical
  have hp : 1 ≤ p := Fact.out
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  rcases hdiam with ⟨i₀, hi₀⟩
  let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  let R : ℝ := (((b : ℝ) + 1) / w i₀) ^ (α i₀)⁻¹
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (by positivity) (hw i₀)) _
  obtain ⟨u, v, hdist_uv⟩ : ∃ u v : X i₀, R < dist u v := by
    by_contra! hall
    have hle := ediam_le_of_forall_dist_le (s := (univ : Set (X i₀))) fun u _ v _ ↦ hall u v
    exact (hi₀ ▸ ENNReal.ofReal_lt_top).not_ge hle
  let y : WeightedAnisotropicProd p w α X :=
    WeightedAnisotropicProd.ofProd (Function.update x₀ i₀ u)
  let z : WeightedAnisotropicProd p w α X :=
    WeightedAnisotropicProd.ofProd (Function.update x₀ i₀ v)
  have hdist_yz : (b : ℝ) < dist y z := by
    rw [WeightedAnisotropicProd.dist_ofProd,
      weightedAnisotropicDist_update hp (hw i₀).le hα x₀ u v]
    have hrpow : (b : ℝ) + 1 < w i₀ * dist u v ^ α i₀ := calc
      (b : ℝ) + 1 = w i₀ * R ^ α i₀ := by
        dsimp [R]
        rw [Real.rpow_inv_rpow (div_nonneg (by positivity) (hw i₀).le) (hα i₀).ne',
          mul_div_cancel₀ _ (hw i₀).ne']
      _ < w i₀ * dist u v ^ α i₀ :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hR_pos.le hdist_uv (hα i₀)) (hw i₀)
    linarith
  calc (b : ℝ≥0∞) < ENNReal.ofReal (dist y z) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt b.coe_nonneg hdist_yz)).mpr hdist_yz
    _ = edist y z := (edist_dist y z).symm
    _ ≤ ediam (univ : Set (WeightedAnisotropicProd p w α X)) :=
        edist_le_ediam_of_mem (mem_univ y) (mem_univ z)

section UnboundedAhlfors
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}
  [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

/-- Unguarded closed-ball lower bound on products of unbounded lower Ahlfors regular
factors: for every center `x` and every positive radius `0 < r`,
`anisotropicLowerAhlforsConst w α Q C₁ * r ^ Q_hom ≤ μ_⊗ (closedBall x r)`. -/
theorem le_weightedAnisotropicProdMeasure_closedBall
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤)
    {Q : ι → ℝ} {C₁ : ι → ℝ≥0} (hC₁ : ∀ i, IsLowerAhlforsRegularWith (Q i) (C₁ i) (μ i))
    (x : WeightedAnisotropicProd p w α X) {r : ℝ} (hr : 0 < r) :
    (anisotropicLowerAhlforsConst w α Q C₁ : ℝ≥0∞) *
        ENNReal.ofReal r ^ anisotropicHomogeneousDim α Q ≤
      weightedAnisotropicProdMeasure p w α μ (closedBall x r) := by
  have hw : ∀ i, 0 < w i := Fact.out
  let m : ℝ := max 1 (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu : ∀ i, 0 < m * w i := fun i ↦ mul_pos hm_pos (hw i)
  have hconst : anisotropicLowerAhlforsConst w α Q C₁ =
      anisotropicUpperAhlforsConst (fun i ↦ m * w i) α Q C₁ := rfl
  calc (anisotropicLowerAhlforsConst w α Q C₁ : ℝ≥0∞) *
        ENNReal.ofReal r ^ anisotropicHomogeneousDim α Q
    _ = ∏ i, ((C₁ i : ℝ≥0∞) * ENNReal.ofReal ((r / (m * w i)) ^ (α i)⁻¹) ^ Q i) := by
      rw [hconst, ← prod_ahlfors_scale_eq hu C₁ hr]
    _ ≤ ∏ i, μ i (closedBall (x.toProd i) ((r / (m * w i)) ^ (α i)⁻¹)) :=
      Finset.prod_le_prod fun i _ ↦
        (hC₁ i).le_measure_closedBall (x.toProd i)
          (Real.rpow_pos_of_pos (div_pos hr (hu i)) _) (hdiam i ▸ ENNReal.ofReal_lt_top)
    _ ≤ weightedAnisotropicProdMeasure p w α μ (closedBall x r) :=
      prod_closedBall_le_weightedAnisotropicProdMeasure_closedBall μ x hr.le

/-- Lower Ahlfors $Q_{\mathrm{hom}}$-regularity of `weightedAnisotropicProdMeasure` when every
factor $(X_i, d_i)$ has infinite diameter and $\mu_i$ is lower Ahlfors $Q_i$-regular
with constant $C_{1, i}$ (valid for both empty and nonempty index sets $\iota$). -/
theorem isLowerAhlforsRegularWith_weightedAnisotropicProdMeasure
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤)
    {Q : ι → ℝ} {C₁ : ι → ℝ≥0} (hC₁ : ∀ i, IsLowerAhlforsRegularWith (Q i) (C₁ i) (μ i)) :
    IsLowerAhlforsRegularWith (anisotropicHomogeneousDim α Q)
      (anisotropicLowerAhlforsConst w α Q C₁) (weightedAnisotropicProdMeasure p w α μ) := by
  have hw : ∀ i, 0 < w i := Fact.out
  rw [isLowerAhlforsRegularWith_iff]
  exact ⟨anisotropicLowerAhlforsConst_pos hw α Q fun i ↦ (hC₁ i).pos, fun x _ hr _ ↦
    le_weightedAnisotropicProdMeasure_closedBall hdiam hC₁ x hr⟩

/-- Qualitative lower Ahlfors $Q_{\mathrm{hom}}$-regularity of `weightedAnisotropicProdMeasure` on
unbounded factor spaces. -/
theorem isLowerAhlforsRegular_weightedAnisotropicProdMeasure
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤)
    (Q : ι → ℝ) [∀ i, IsLowerAhlforsRegular (Q i) (μ i)] :
    IsLowerAhlforsRegular (anisotropicHomogeneousDim α Q)
      (weightedAnisotropicProdMeasure p w α μ) :=
  (isLowerAhlforsRegularWith_weightedAnisotropicProdMeasure hdiam fun i ↦
    isLowerAhlforsRegularWith_lowerAhlforsRegularConstant (Q i) (μ i)).isLowerAhlforsRegular

/-- Two-sided Ahlfors $Q_{\mathrm{hom}}$-regularity of `weightedAnisotropicProdMeasure` with
explicit constants `anisotropicLowerAhlforsConst` and `anisotropicUpperAhlforsConst`. -/
theorem isAhlforsRegularWith_weightedAnisotropicProdMeasure
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤)
    {Q : ι → ℝ} {C₁ C₂ : ι → ℝ≥0}
    (hreg : ∀ i, IsAhlforsRegularWith (Q i) (C₁ i) (C₂ i) (μ i)) :
    IsAhlforsRegularWith (anisotropicHomogeneousDim α Q)
      (anisotropicLowerAhlforsConst w α Q C₁) (anisotropicUpperAhlforsConst w α Q C₂)
      (weightedAnisotropicProdMeasure p w α μ) :=
  isAhlforsRegularWith_iff.mpr
    ⟨isLowerAhlforsRegularWith_weightedAnisotropicProdMeasure hdiam
      fun i ↦ (hreg i).isLowerAhlforsRegularWith,
     isUpperAhlforsRegularWith_weightedAnisotropicProdMeasure
      fun i ↦ (hreg i).isUpperAhlforsRegularWith⟩

/-- Qualitative two-sided Ahlfors $Q_{\mathrm{hom}}$-regularity of
`weightedAnisotropicProdMeasure` on unbounded factor spaces. -/
theorem isAhlforsRegular_weightedAnisotropicProdMeasure
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤)
    (Q : ι → ℝ) [∀ i, IsAhlforsRegular (Q i) (μ i)] :
    IsAhlforsRegular (anisotropicHomogeneousDim α Q)
      (weightedAnisotropicProdMeasure p w α μ) :=
  (isAhlforsRegularWith_weightedAnisotropicProdMeasure hdiam fun i ↦
    isAhlforsRegularWith_constants (Q i) (μ i)).isAhlforsRegular
end UnboundedAhlfors

private lemma secondCountableTopology_of_isDoubling (Z : Type*) [PseudoMetricSpace Z]
    [Metric.IsDoubling Z] : SecondCountableTopology Z := by
  have : TopologicalSpace.SeparableSpace Z := by
    rcases isEmpty_or_nonempty Z with hE | hNE
    · exact ⟨⟨∅, countable_empty, fun z ↦ isEmptyElim z⟩⟩
    · obtain ⟨z₀⟩ := hNE
      rw [← TopologicalSpace.isSeparable_univ_iff]
      have huniv : (univ : Set Z) = ⋃ n : ℕ, closedBall z₀ n := by
        ext z; simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
        exact exists_nat_ge (dist z z₀)
      rw [huniv]
      exact TopologicalSpace.IsSeparable.iUnion fun _ ↦
        (Metric.IsBounded.totallyBounded_of_isDoubling isBounded_closedBall).isSeparable
  exact UniformSpace.secondCountable_of_separable Z

section DimensionFormula
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}
  [∀ i, MetricSpace (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)]
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

private lemma dimH_and_assouadDim_weightedAnisotropicProd_aux
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i) [∀ i, IsAhlforsRegular (Q i) (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤) :
    dimH (univ : Set (WeightedAnisotropicProd p w α X)) =
        ENNReal.ofReal (anisotropicHomogeneousDim α Q) ∧
      Metric.assouadDim (univ : Set (WeightedAnisotropicProd p w α X)) =
        ENNReal.ofReal (anisotropicHomogeneousDim α Q) := by
  have hsc : ∀ i, SecondCountableTopology (X i) := fun i ↦ by
    have := IsAhlforsRegular.isDoubling (μ i) (hQ i)
    exact secondCountableTopology_of_isDoubling (X i)
  have hreg : IsAhlforsRegular (anisotropicHomogeneousDim α Q)
      (weightedAnisotropicProdMeasure p w α μ) :=
    isAhlforsRegular_weightedAnisotropicProdMeasure μ hdiam Q
  have hQhom : 0 ≤ anisotropicHomogeneousDim α Q := anisotropicHomogeneousDim_nonneg Fact.out hQ
  have hdiam_or : 0 < ediam (univ : Set (WeightedAnisotropicProd p w α X)) ∨
      anisotropicHomogeneousDim α Q = 0 := by
    rcases isEmpty_or_nonempty ι with hE | hNE
    · exact Or.inr (anisotropicHomogeneousDim_isEmpty α Q)
    · obtain ⟨i₀⟩ := hNE
      refine Or.inl ?_
      rw [ediam_univ_weightedAnisotropicProd_eq_top ⟨i₀, hdiam i₀⟩]
      exact ENNReal.zero_lt_top
  exact IsAhlforsRegular.dimH_univ_eq_and_assouadDim_univ_eq
    (weightedAnisotropicProdMeasure p w α μ) hQhom hdiam_or

/-- Exact Hausdorff dimension formula on `WeightedAnisotropicProd p w α X`: for nonempty Borel
Ahlfors $Q_i$-regular metric factor spaces ($Q_i \ge 0$) of infinite diameter,
$\dim_{\mathrm{H}}(\prod_i^{p, w, \alpha} X_i) = \sum_i Q_i / \alpha_i$. -/
theorem dimH_univ_weightedAnisotropicProd_eq
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i) [∀ i, IsAhlforsRegular (Q i) (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤) :
    dimH (univ : Set (WeightedAnisotropicProd p w α X)) =
      ENNReal.ofReal (anisotropicHomogeneousDim α Q) :=
  (dimH_and_assouadDim_weightedAnisotropicProd_aux μ hQ hdiam).1

/-- Exact Assouad dimension formula on `WeightedAnisotropicProd p w α X`: for nonempty Borel
Ahlfors $Q_i$-regular metric factor spaces ($Q_i \ge 0$) of infinite diameter,
$\dim_{\mathrm{A}}(\prod_i^{p, w, \alpha} X_i) = \sum_i Q_i / \alpha_i$. -/
theorem assouadDim_univ_weightedAnisotropicProd_eq
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i) [∀ i, IsAhlforsRegular (Q i) (μ i)]
    (hdiam : ∀ i, ediam (univ : Set (X i)) = ⊤) :
    Metric.assouadDim (univ : Set (WeightedAnisotropicProd p w α X)) =
      ENNReal.ofReal (anisotropicHomogeneousDim α Q) :=
  (dimH_and_assouadDim_weightedAnisotropicProd_aux μ hQ hdiam).2
end DimensionFormula

/-! ### 4. Lebesgue Jacobian Scaling under Dilations -/

section LebesgueJacobian
variable {ι : Type*} [Fintype ι]

private noncomputable def anisotropicDilateMeasurableEquiv (n : ι → ℕ) (a : ι → ℝ) {t : ℝ}
    (ht : 0 < t) : (∀ i, Fin (n i) → ℝ) ≃ᵐ (∀ i, Fin (n i) → ℝ) :=
  (PaperLib.NormedSpace.anisotropicDilateCLE (E := fun i ↦ Fin (n i) → ℝ) a ht)
    |>.toHomeomorph.toMeasurableEquiv

private lemma coe_anisotropicDilateMeasurableEquiv (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (anisotropicDilateMeasurableEquiv n a ht :
        (∀ i, Fin (n i) → ℝ) → ∀ i, Fin (n i) → ℝ) =
      PaperLib.NormedSpace.anisotropicDilate a t :=
  funext fun x ↦ PaperLib.NormedSpace.anisotropicDilateCLE_apply a ht x

/-- Pushforward of product Lebesgue measure on $\prod_{i \in \iota} \mathbb{R}^{n_i}$ under the
anisotropic dilation $\delta_t^a$ ($t > 0$):
$(\delta_t^a)_* \mathcal{L} = t^{-\sum_i a_i n_i} \mathcal{L}$. -/
theorem map_anisotropicDilate_volume (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Measure.map (PaperLib.NormedSpace.anisotropicDilate (E := fun i ↦ Fin (n i) → ℝ) a t) volume =
      ENNReal.ofReal (t ^ (-(∑ i, a i * (n i : ℝ)))) •
        (volume : Measure (∀ i, Fin (n i) → ℝ)) := by
  have hdil : PaperLib.NormedSpace.anisotropicDilate (E := fun i ↦ Fin (n i) → ℝ) a t =
      fun x i ↦ (t ^ a i) • x i :=
    funext fun x ↦ PaperLib.NormedSpace.anisotropicDilate_def a t x
  have hfac : ∀ i, Measure.map ((t ^ a i) • ·) (volume : Measure (Fin (n i) → ℝ)) =
      ENNReal.ofReal (t ^ (-(a i * (n i : ℝ)))) • volume := fun i ↦ by
    have hpos : 0 < t ^ a i := Real.rpow_pos_of_pos ht (a i)
    rw [Measure.map_addHaar_smul volume hpos.ne', Module.finrank_fin_fun]
    congr 2
    rw [abs_inv, abs_of_pos (pow_pos hpos (n i)), ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
  have hsig : ∀ i, SigmaFinite
      (Measure.map ((t ^ a i) • ·) (volume : Measure (Fin (n i) → ℝ))) := fun i ↦ by
    let u : ℝˣ := Units.mk0 (t ^ a i) (Real.rpow_pos_of_pos ht (a i)).ne'
    let e : (Fin (n i) → ℝ) ≃ᵐ (Fin (n i) → ℝ) := (Homeomorph.smul u).toMeasurableEquiv
    exact e.sigmaFinite_map
  have : ∀ i, SigmaFinite
      (ENNReal.ofReal (t ^ (-(a i * (n i : ℝ)))) • (volume : Measure (Fin (n i) → ℝ))) :=
    fun i ↦ hfac i ▸ hsig i
  change Measure.map (PaperLib.NormedSpace.anisotropicDilate a t) (Measure.pi fun _ ↦ volume) =
    ENNReal.ofReal (t ^ (-(∑ i, a i * (n i : ℝ)))) • Measure.pi fun _ ↦ volume
  rw [hdil, Measure.pi_map_pi fun i ↦ (measurable_const_smul (t ^ a i)).aemeasurable]
  simp_rw [hfac]
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul]
  have hprod : ENNReal.ofReal (t ^ (-(∑ i, a i * (n i : ℝ)))) =
      ∏ i, ENNReal.ofReal (t ^ (-(a i * (n i : ℝ)))) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos ht,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg ht.le _]
  rw [hprod, ← Finset.prod_mul_distrib]

/-- Pushforward of product Lebesgue measure on $\prod_{i \in \iota} \mathbb{R}^{n_i}$ under the
inverse anisotropic dilation $\delta_{t^{-1}}^a$ ($t > 0$):
$(\delta_{t^{-1}}^a)_* \mathcal{L} = t^{\sum_i a_i n_i} \mathcal{L}$. -/
theorem map_anisotropicDilate_inv_volume (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Measure.map
        (PaperLib.NormedSpace.anisotropicDilate (E := fun i ↦ Fin (n i) → ℝ) a t⁻¹) volume =
      ENNReal.ofReal (t ^ (∑ i, a i * (n i : ℝ))) •
        (volume : Measure (∀ i, Fin (n i) → ℝ)) := by
  rw [map_anisotropicDilate_volume n a (inv_pos.mpr ht), Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le, neg_neg]

/-- Exact Lebesgue outer-measure scaling of preimages under $\delta_t^a$ ($t > 0$) for every subset
$S \subseteq \prod_{i \in \iota} \mathbb{R}^{n_i}$:
$\mathcal{L}((\delta_t^a)^{-1}(S)) = t^{-\sum_i a_i n_i} \mathcal{L}(S)$. -/
theorem volume_preimage_anisotropicDilate (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (S : Set (∀ i, Fin (n i) → ℝ)) :
    volume (PaperLib.NormedSpace.anisotropicDilate a t ⁻¹' S) =
      ENNReal.ofReal (t ^ (-(∑ i, a i * (n i : ℝ)))) * volume S := by
  calc volume (PaperLib.NormedSpace.anisotropicDilate a t ⁻¹' S)
    _ = Measure.map (PaperLib.NormedSpace.anisotropicDilate a t) volume S := by
      rw [← coe_anisotropicDilateMeasurableEquiv n a ht,
        (anisotropicDilateMeasurableEquiv n a ht).map_apply]
    _ = ENNReal.ofReal (t ^ (-(∑ i, a i * (n i : ℝ)))) * volume S := by
      rw [map_anisotropicDilate_volume n a ht, smul_apply, smul_eq_mul]

/-- Exact Lebesgue outer-measure scaling of images under $\delta_t^a$ ($t > 0$) for every subset
$S \subseteq \prod_{i \in \iota} \mathbb{R}^{n_i}$:
$\mathcal{L}(\delta_t^a(S)) = t^{\sum_i a_i n_i} \mathcal{L}(S)$. -/
theorem volume_image_anisotropicDilate (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (S : Set (∀ i, Fin (n i) → ℝ)) :
    volume (PaperLib.NormedSpace.anisotropicDilate a t '' S) =
      ENNReal.ofReal (t ^ (∑ i, a i * (n i : ℝ))) * volume S := by
  let e : (∀ i, Fin (n i) → ℝ) ≃L[ℝ] (∀ i, Fin (n i) → ℝ) :=
    PaperLib.NormedSpace.anisotropicDilateCLE a ht
  have himg : PaperLib.NormedSpace.anisotropicDilate a t '' S =
      PaperLib.NormedSpace.anisotropicDilate a t⁻¹ ⁻¹' S := by
    have h1 : (e : (∀ i, Fin (n i) → ℝ) → ∀ i, Fin (n i) → ℝ) =
        PaperLib.NormedSpace.anisotropicDilate a t :=
      funext fun x ↦ PaperLib.NormedSpace.anisotropicDilateCLE_apply a ht x
    have h2 : (e.symm : (∀ i, Fin (n i) → ℝ) → ∀ i, Fin (n i) → ℝ) =
        PaperLib.NormedSpace.anisotropicDilate a t⁻¹ :=
      funext fun x ↦ PaperLib.NormedSpace.anisotropicDilateCLE_symm_apply a ht x
    rw [← h1, ContinuousLinearEquiv.image_eq_preimage_symm e S, h2]
  rw [himg, volume_preimage_anisotropicDilate n a (inv_pos.mpr ht), Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le, neg_neg]

/-- Bochner integral change-of-variables formula under $\delta_t^a$ ($t > 0$) on
$\prod_{i \in \iota} \mathbb{R}^{n_i}$:
$\int f(\delta_t^a x) \, \mathrm{d}x = t^{-\sum_i a_i n_i} \int f(x) \, \mathrm{d}x$. -/
theorem integral_comp_anisotropicDilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (f : (∀ i, Fin (n i) → ℝ) → F) :
    ∫ x, f (PaperLib.NormedSpace.anisotropicDilate a t x) =
      (t ^ (-(∑ i, a i * (n i : ℝ)))) • ∫ x, f x := by
  have hemb : MeasurableEmbedding (PaperLib.NormedSpace.anisotropicDilate
      (E := fun i ↦ Fin (n i) → ℝ) a t) :=
    coe_anisotropicDilateMeasurableEquiv n a ht ▸
      (anisotropicDilateMeasurableEquiv n a ht).measurableEmbedding
  rw [← hemb.integral_map f, map_anisotropicDilate_volume n a ht, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]

/-- Bochner integral change-of-variables formula under $\delta_{t^{-1}}^a$ ($t > 0$) on
$\prod_{i \in \iota} \mathbb{R}^{n_i}$:
$\int f(\delta_{t^{-1}}^a x) \, \mathrm{d}x = t^{\sum_i a_i n_i} \int f(x) \, \mathrm{d}x$. -/
theorem integral_comp_anisotropicDilate_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ι → ℕ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (f : (∀ i, Fin (n i) → ℝ) → F) :
    ∫ x, f (PaperLib.NormedSpace.anisotropicDilate a t⁻¹ x) =
      (t ^ (∑ i, a i * (n i : ℝ))) • ∫ x, f x := by
  rw [integral_comp_anisotropicDilate n a (inv_pos.mpr ht) f, Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le, neg_neg]
end LebesgueJacobian

/-! ### 5. Parabolic Homogeneous Dimension Separation -/

end PaperLib.MeasureTheory

namespace PaperLib.Metric.WeightedAnisotropicProd

/-- Positivity fact `∀ i, 0 < (![1, 1 / 2] : Fin 2 → ℝ) i` for parabolic space-time exponents
$\alpha = (1, 1/2)$. -/
scoped instance instFactForallPosParabolicFinTwo :
    Fact (∀ i : Fin 2, 0 < (![1, 1 / 2] : Fin 2 → ℝ) i) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num⟩

/-- Concavity fact `∀ i, (![1, 1 / 2] : Fin 2 → ℝ) i ≤ 1` for parabolic space-time exponents
$\alpha = (1, 1/2)$. -/
scoped instance instFactForallLeOneParabolicFinTwo :
    Fact (∀ i : Fin 2, (![1, 1 / 2] : Fin 2 → ℝ) i ≤ 1) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num⟩

end PaperLib.Metric.WeightedAnisotropicProd

section ParabolicWitness
open scoped PaperLib.Metric.WeightedAnisotropicProd

namespace PaperLib.MeasureTheory

private lemma const_one_eq_vec_fin_two : (fun _ : Fin 2 ↦ (1 : ℝ)) = ![1, 1] := by
  ext i
  fin_cases i <;> rfl

private lemma ediam_univ_parabolic_fin_two :
    ediam (univ : Set (WeightedAnisotropicProd 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] (fun _ ↦ ℝ))) =
      ⊤ :=
  ediam_univ_weightedAnisotropicProd_eq_top ⟨0, ediam_univ_of_noncompact⟩

/-- The anisotropic homogeneous dimension of $\mathbb{R} \times \mathbb{R}$ with parabolic
exponents $\alpha = (1, 1/2)$ and factor dimensions $Q = (1, 1)$ equals $3$. -/
theorem anisotropicHomogeneousDim_parabolic_fin_two :
    anisotropicHomogeneousDim (![1, 1 / 2] : Fin 2 → ℝ) ![1, 1] = 3 := by
  rw [anisotropicHomogeneousDim_def, Fin.sum_univ_two]
  norm_num

/-- Product Lebesgue measure on the parabolic space-time product
`PaperLib.Metric.WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 2] (fun _ ↦ ℝ)` is two-sided Ahlfors
$3$-regular. -/
theorem isAhlforsRegular_three_parabolic_fin_two :
    IsAhlforsRegular 3
      (weightedAnisotropicProdMeasure 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2]
        (fun _ ↦ (volume : Measure ℝ))) := by
  have h := isAhlforsRegular_weightedAnisotropicProdMeasure
    (p := 1) (w := (![1, 1] : Fin 2 → ℝ)) (α := ![1, 1 / 2])
    (X := fun _ ↦ ℝ) (fun _ ↦ (volume : Measure ℝ))
    (fun _ ↦ ediam_univ_of_noncompact) (fun _ ↦ (1 : ℝ))
  rwa [const_one_eq_vec_fin_two, anisotropicHomogeneousDim_parabolic_fin_two] at h

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}} = 3$ of the parabolic space-time product
$(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$. -/
theorem dimH_univ_parabolic_fin_two :
    dimH (univ : Set (WeightedAnisotropicProd 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] (fun _ ↦ ℝ))) =
      3 := by
  have h := dimH_univ_weightedAnisotropicProd_eq
    (p := 1) (w := (![1, 1] : Fin 2 → ℝ)) (α := ![1, 1 / 2]) (X := fun _ ↦ ℝ)
    (fun _ ↦ (volume : Measure ℝ)) (Q := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ ediam_univ_of_noncompact)
  rw [h, const_one_eq_vec_fin_two, anisotropicHomogeneousDim_parabolic_fin_two]
  norm_num

/-- Exact Assouad dimension $\dim_{\mathrm{A}} = 3$ of the parabolic space-time product
$(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$. -/
theorem assouadDim_univ_parabolic_fin_two :
    Metric.assouadDim
        (univ : Set (WeightedAnisotropicProd 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] (fun _ ↦ ℝ))) =
      3 := by
  have h := assouadDim_univ_weightedAnisotropicProd_eq
    (p := 1) (w := (![1, 1] : Fin 2 → ℝ)) (α := ![1, 1 / 2]) (X := fun _ ↦ ℝ)
    (fun _ ↦ (volume : Measure ℝ)) (Q := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ ediam_univ_of_noncompact)
  rw [h, const_one_eq_vec_fin_two, anisotropicHomogeneousDim_parabolic_fin_two]
  norm_num

private lemma ofReal_rpow_le_imp_real {A B : ℝ≥0} {p₁ p₂ r : ℝ} (hr : 0 < r)
    (hle : (A : ℝ≥0∞) * ENNReal.ofReal r ^ p₁ ≤ (B : ℝ≥0∞) * ENNReal.ofReal r ^ p₂) :
    (A : ℝ) * r ^ p₁ ≤ (B : ℝ) * r ^ p₂ := by
  rw [ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul A.coe_nonneg, ← ENNReal.ofReal_mul B.coe_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Product Lebesgue measure on the parabolic space-time product
$(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$ is not upper Ahlfors $2$-regular. -/
theorem not_isUpperAhlforsRegular_two_parabolic_fin_two :
    ¬ IsUpperAhlforsRegular 2
      (weightedAnisotropicProdMeasure 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2]
        (fun _ ↦ (volume : Measure ℝ))) := by
  intro hupp
  rcases isUpperAhlforsRegular_iff.mp hupp with ⟨C₂, hC₂⟩
  rcases isAhlforsRegular_iff.mp isAhlforsRegular_three_parabolic_fin_two with ⟨C₁, -, hC₁, -⟩
  have hC₁_pos : (0 : ℝ) < C₁ := hC₁.pos
  let x₀ : WeightedAnisotropicProd 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] (fun _ ↦ ℝ) := default
  let r : ℝ := ((C₂ : ℝ) + 1) / (C₁ : ℝ)
  have hr : 0 < r := div_pos (by positivity) hC₁_pos
  have hreal := ofReal_rpow_le_imp_real hr
    ((hC₁.le_measure_closedBall x₀ hr (ediam_univ_parabolic_fin_two ▸ ENNReal.ofReal_lt_top)).trans
      (hC₂.measure_closedBall_le x₀ hr))
  rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hr, Real.rpow_one, ← mul_assoc] at hreal
  have hCr : (C₁ : ℝ) * r ≤ C₂ := le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos hr 2)
  have hCr_eq : (C₁ : ℝ) * r = (C₂ : ℝ) + 1 := mul_div_cancel₀ _ hC₁_pos.ne'
  linarith

/-- Product Lebesgue measure on the parabolic space-time product
$(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$ is not lower Ahlfors $2$-regular. -/
theorem not_isLowerAhlforsRegular_two_parabolic_fin_two :
    ¬ IsLowerAhlforsRegular 2
      (weightedAnisotropicProdMeasure 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2]
        (fun _ ↦ (volume : Measure ℝ))) := by
  intro hlow
  rcases isLowerAhlforsRegular_iff.mp hlow with ⟨C₁, hC₁⟩
  rcases isAhlforsRegular_iff.mp isAhlforsRegular_three_parabolic_fin_two with ⟨-, C₂, -, hC₂⟩
  have hC₁_pos : (0 : ℝ) < C₁ := hC₁.pos
  let x₀ : WeightedAnisotropicProd 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] (fun _ ↦ ℝ) := default
  let r : ℝ := (C₁ : ℝ) / (2 * ((C₂ : ℝ) + 1))
  have hden_pos : (0 : ℝ) < 2 * ((C₂ : ℝ) + 1) := by positivity
  have hr : 0 < r := div_pos hC₁_pos hden_pos
  have hreal := ofReal_rpow_le_imp_real hr
    ((hC₁.le_measure_closedBall x₀ hr (ediam_univ_parabolic_fin_two ▸ ENNReal.ofReal_lt_top)).trans
      (hC₂.measure_closedBall_le x₀ hr))
  rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hr, Real.rpow_one, ← mul_assoc] at hreal
  have hCr : (C₁ : ℝ) ≤ (C₂ : ℝ) * r := le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos hr 2)
  have hlt : (C₂ : ℝ) * r < (C₁ : ℝ) := by
    dsimp [r]; rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; nlinarith [hC₁_pos, C₂.coe_nonneg]
  linarith

/-- Product Lebesgue measure on the parabolic space-time product
$(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/2)}$ is not two-sided Ahlfors $2$-regular. -/
theorem not_isAhlforsRegular_two_parabolic_fin_two :
    ¬ IsAhlforsRegular 2
      (weightedAnisotropicProdMeasure 1 (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2]
        (fun _ ↦ (volume : Measure ℝ))) :=
  fun h ↦ not_isUpperAhlforsRegular_two_parabolic_fin_two h.toIsUpperAhlforsRegular
end PaperLib.MeasureTheory
end ParabolicWitness

end
